namespace MiniLean

abbrev Name := String

structure FVarId where
  id : Nat
  deriving Repr, BEq, DecidableEq, Hashable

structure FVarGen where
  next : Nat := 0
  deriving Repr, Inhabited, BEq

namespace FVarGen
  def fresh (g : FVarGen) : FVarId × FVarGen :=
    let id := g.next
    let newGen := { next := id + 1 }
    ({ id := id }, newGen)
end FVarGen

inductive Expr where
  | bvar (idx : Nat)
  | fvar (id : FVarId)
  | sort (lvl : Nat)
  | app (fn arg : Expr)
  | lam (name : Name) (dom body : Expr)
  | pi (name : Name) (dom body : Expr)
  deriving Repr, Inhabited

namespace Expr

  def arrow (dom cod : Expr) : Expr :=
    pi "_" dom cod

  -- Keep the generated matcher free of axioms.
  set_option backward.match.sparseCases false in
  def alphaEq (e1 e2 : Expr) : Bool :=
    match e1, e2 with
    | bvar i1, bvar i2 => i1 == i2
    | fvar id1, fvar id2 => id1 == id2
    | sort l1, sort l2 => l1 == l2
    | app fn1 arg1, app fn2 arg2 => alphaEq fn1 fn2 && alphaEq arg1 arg2
    | lam _ dom1 body1, lam _ dom2 body2 => alphaEq dom1 dom2 && alphaEq body1 body2
    | pi _ dom1 body1, pi _ dom2 body2 => alphaEq dom1 dom2 && alphaEq body1 body2
    | _, _ => false

  theorem alphaEq_refl (e : Expr) : e.alphaEq e := by
    have natBeqRefl (n : Nat) : Nat.beq n n = true := by
      induction n with
      | zero => rfl
      | succ _ ih => exact ih
    induction e with
    | bvar idx => exact natBeqRefl idx
    | fvar id =>
      cases id with
      | mk n => exact natBeqRefl n
    | sort lvl => exact natBeqRefl lvl
    | app fn arg ihFn ihArg =>
      change (fn.alphaEq fn && arg.alphaEq arg) = true
      rw [ihFn, ihArg]
      rfl
    | lam _ dom body ihDom ihBody =>
      change (dom.alphaEq dom && body.alphaEq body) = true
      rw [ihDom, ihBody]
      rfl
    | pi _ dom body ihDom ihBody =>
      change (dom.alphaEq dom && body.alphaEq body) = true
      rw [ihDom, ihBody]
      rfl

  -- Nat.beq_refl introduces a dependency on propext.
  theorem alphaEq_refl_simp (e : Expr) : e.alphaEq e := by
    induction e <;> simp only [alphaEq, *, Bool.and_true]
    case bvar idx => exact Nat.beq_refl idx
    case fvar id =>
      cases id with
      | mk n => exact Nat.beq_refl n
    case sort lvl => exact Nat.beq_refl lvl

  private def isLocallyClosedAt (e : Expr) (depth : Nat) : Bool :=
    match e with
    | bvar idx => idx < depth
    | fvar _ => true
    | sort _ => true
    | app fn arg => isLocallyClosedAt fn depth && isLocallyClosedAt arg depth
    | lam _ dom body => isLocallyClosedAt dom depth && isLocallyClosedAt body (depth + 1)
    | pi _ dom body => isLocallyClosedAt dom depth && isLocallyClosedAt body (depth + 1)

  def isLocallyClosed (e : Expr) : Bool :=
    isLocallyClosedAt e 0

  def hasFVar (e : Expr) (id : FVarId) : Bool :=
    match e with
    | bvar _ => false
    | fvar id' => id == id'
    | sort _ => false
    | app fn arg => hasFVar fn id || hasFVar arg id
    | lam _ dom body => hasFVar dom id || hasFVar body id
    | pi _ dom body => hasFVar dom id || hasFVar body id

  def hasFVars (e : Expr) : Bool :=
    match e with
    | bvar _ => false
    | fvar _ => true
    | sort _ => false
    | app fn arg => hasFVars fn || hasFVars arg
    | lam _ dom body => hasFVars dom || hasFVars body
    | pi _ dom body => hasFVars dom || hasFVars body

  def isClosed (e : Expr) : Bool :=
    isLocallyClosed e && !hasFVars e

  -- forall x,y if x not equal y then fvar x not equal fvar y
  theorem fvar_neq_of_ne {x y : FVarId} (h : x ≠ y) :
      (fvar x).alphaEq (fvar y) = false := by
    cases x with
    | mk n1 =>
      cases y with
      | mk n2 =>
        change Nat.beq n1 n2 = false
        apply Bool.of_not_eq_true
        intro heq
        exact h (congrArg FVarId.mk (Nat.eq_of_beq_eq_true heq))

  private def liftLooseBVars (e : Expr) (cutoff amount : Nat) : Expr :=
    match e with
    | .bvar i => if i < cutoff then e else .bvar (i + amount)
    | .fvar _ | .sort _ => e
    | .app fn arg => .app (liftLooseBVars fn cutoff amount) (liftLooseBVars arg cutoff amount)
    | .lam name dom b => .lam name (liftLooseBVars dom cutoff amount) (liftLooseBVars b (cutoff + 1) amount)
    | .pi name dom b => .pi name (liftLooseBVars dom cutoff amount) (liftLooseBVars b (cutoff + 1) amount)

  def instantiate1 (body val : Expr) : Expr :=
    let valAtDepth : Nat → Expr :=
      if val.isLocallyClosed then
        fun _ => val
      else
        fun depth => liftLooseBVars val 0 depth
    let rec go (e : Expr) (depth : Nat) : Expr :=
      match e with
      | .bvar i =>
        match compare i depth with
        | .lt => e
        | .eq => valAtDepth depth
        | .gt => .bvar (i - 1)
      | .fvar _ | .sort _ => e
      | .app fn arg => .app (go fn depth) (go arg depth)
      | .lam name dom b => .lam name (go dom depth) (go b (depth + 1))
      | .pi name dom b => .pi name (go dom depth) (go b (depth + 1))
    go body 0

  def abstract1 (e : Expr) (target : FVarId) : Expr :=
    let rec go (e : Expr) (depth : Nat) : Expr :=
      match e with
      | .sort _ => e
      | .bvar i => if i < depth then e else .bvar (i + 1)
      | .fvar id => if id == target then .bvar depth else e
      | .app fn arg => .app (go fn depth) (go arg depth)
      | .lam name dom b => .lam name (go dom depth) (go b (depth + 1))
      | .pi name dom b => .pi name (go dom depth) (go b (depth + 1))
    go e 0

  def substFVar (e : Expr) (target : FVarId) (val : Expr) : Expr :=
    let valAtDepth : Nat → Expr :=
      if val.isLocallyClosed then
        fun _ => val
      else
        fun depth => liftLooseBVars val 0 depth
    let rec go (e : Expr) (depth : Nat) : Expr :=
      match e with
      | .fvar id => if id == target then valAtDepth depth else e
      | .sort _ | .bvar _ => e
      | .app fn arg => .app (go fn depth) (go arg depth)
      | .lam name dom b => .lam name (go dom depth) (go b (depth + 1))
      | .pi name dom b => .pi name (go dom depth) (go b (depth + 1))
    go e 0

end Expr


end MiniLean
