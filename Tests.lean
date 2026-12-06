import MiniLean

namespace MiniLean.Tests

private def polyId : Expr :=
  .lam "A" (.sort 1) (.lam "x" (.bvar 0) (.bvar 0))

private def polyIdType : Expr :=
  .pi "A" (.sort 1) (.pi "x" (.bvar 0) (.bvar 1))

private def constantFn : Expr :=
  .lam "A" (.sort 1) (.lam "x" (.bvar 0) (.lam "y" (.bvar 1) (.bvar 1)))

private def openPi : Expr :=
  .pi "x" (.fvar ⟨1⟩) (.app (.fvar ⟨2⟩) (.bvar 0))

-- Closed and locally closed expressions
#guard Expr.isClosed (.sort 1)
#guard !Expr.isClosed (.fvar ⟨1⟩)
#guard !Expr.isClosed (.bvar 0)
#guard polyId.isClosed
#guard polyIdType.isClosed
#guard !openPi.isClosed
#guard Expr.isClosed
  (.lam "A" (.sort 1) (.lam "x" (.bvar 0) (.lam "y" (.bvar 1) (.bvar 1))))

#guard Expr.isLocallyClosed (.fvar ⟨1⟩)
#guard openPi.isLocallyClosed
#guard !Expr.isLocallyClosed (.bvar 0)
#guard !Expr.isLocallyClosed (.app (.fvar ⟨1⟩) (.bvar 0))
#guard !Expr.isLocallyClosed (.app (.bvar 0) (.fvar ⟨1⟩))
#guard !Expr.isLocallyClosed (.lam "x" (.sort 1) (.bvar 1))

-- A binder is in scope in its body only.
#guard !Expr.isLocallyClosed (.lam "x" (.bvar 0) (.bvar 0))
#guard !Expr.isLocallyClosed (.pi "x" (.bvar 0) (.bvar 0))
#guard !Expr.isLocallyClosed (.lam "x" (.sort 1) (.lam "y" (.bvar 1) (.bvar 0)))

-- Free variable lookup
#guard openPi.hasFVar ⟨1⟩
#guard openPi.hasFVar ⟨2⟩
#guard !openPi.hasFVar ⟨3⟩

-- Alpha equivalence ignores binder names.
#guard polyId.alphaEq (.lam "B" (.sort 1) (.lam "y" (.bvar 0) (.bvar 0)))
#guard polyIdType.alphaEq (.pi "B" (.sort 1) (.pi "y" (.bvar 0) (.bvar 1)))
#guard Expr.alphaEq
  (.app (.pi "A" (.sort 1) (.bvar 0)) (.fvar ⟨1⟩))
  (.app (.pi "B" (.sort 1) (.bvar 0)) (.fvar ⟨1⟩))
#guard Expr.alphaEq
  (.pi "x" (.pi "y" (.bvar 1) (.bvar 0)) (.bvar 1))
  (.pi "a" (.pi "b" (.bvar 1) (.bvar 0)) (.bvar 1))
#guard Expr.alphaEq (.pi "A" (.sort 1) (.arrow (.bvar 0) (.bvar 1))) polyIdType

-- Alpha equivalence compares constructors, domains, bodies, and variable IDs.
#guard !polyId.alphaEq (.lam "A" (.sort 2) (.lam "x" (.bvar 0) (.bvar 0)))
#guard !polyIdType.alphaEq (.pi "A" (.sort 2) (.pi "x" (.bvar 0) (.bvar 1)))
#guard !polyId.alphaEq (.lam "A" (.sort 1) (.lam "x" (.bvar 0) (.bvar 1)))
#guard !polyIdType.alphaEq (.pi "A" (.sort 1) (.pi "x" (.bvar 0) (.bvar 0)))
#guard !Expr.alphaEq (.lam "x" (.sort 1) (.bvar 0)) (.pi "x" (.sort 1) (.bvar 0))
#guard !Expr.alphaEq (.fvar ⟨0⟩) (.fvar ⟨1⟩)

-- The two groupings of f a b produce distinct expression trees.
#guard
  let f := Expr.fvar ⟨1⟩
  let a := Expr.fvar ⟨2⟩
  let b := Expr.fvar ⟨3⟩
  !Expr.alphaEq (.app (.app f a) b) (.app f (.app a b))

-- Capture avoidance
#guard
  let body := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 1)
  let instantiated := body.instantiate1 (.fvar ⟨2⟩)
  let expected := Expr.lam "y" (.fvar ⟨1⟩) (.fvar ⟨2⟩)
  Expr.alphaEq instantiated expected && instantiated.isLocallyClosed && instantiated.hasFVar ⟨2⟩

#guard
  let body := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 1)
  let instantiated := body.instantiate1 (.fvar ⟨2⟩)
  let notExpected := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 0)
  !Expr.alphaEq instantiated notExpected

#guard
  let body := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 1)
  let instantiated := body.instantiate1 (.bvar 0)
  let expected := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 1)
  let captured := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 0)
  Expr.alphaEq instantiated expected && !Expr.alphaEq instantiated captured

-- Capture avoidance / liftLooseBVars with non-locally-closed lam and pi values (direct expected AST)
#guard
  let valLam := Expr.lam "w" (.bvar 0) (.bvar 0)
  let body := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 1)
  let res := body.instantiate1 valLam
  let expected := Expr.lam "y" (.fvar ⟨1⟩) (.lam "w" (.bvar 1) (.bvar 0))
  let wrongBodyShifted := Expr.lam "y" (.fvar ⟨1⟩) (.lam "w" (.bvar 1) (.bvar 1))
  let wrongDomUnshifted := Expr.lam "y" (.fvar ⟨1⟩) (.lam "w" (.bvar 0) (.bvar 0))
  !valLam.isLocallyClosed &&
  Expr.alphaEq res expected &&
  !Expr.alphaEq res wrongBodyShifted &&
  !Expr.alphaEq res wrongDomUnshifted

#guard
  let valPi := Expr.pi "w" (.bvar 0) (.bvar 0)
  let body := Expr.lam "y" (.fvar ⟨1⟩) (.bvar 1)
  let res := body.instantiate1 valPi
  let expected := Expr.lam "y" (.fvar ⟨1⟩) (.pi "w" (.bvar 1) (.bvar 0))
  let wrongBodyShifted := Expr.lam "y" (.fvar ⟨1⟩) (.pi "w" (.bvar 1) (.bvar 1))
  let wrongDomUnshifted := Expr.lam "y" (.fvar ⟨1⟩) (.pi "w" (.bvar 0) (.bvar 0))
  !valPi.isLocallyClosed &&
  Expr.alphaEq res expected &&
  !Expr.alphaEq res wrongBodyShifted &&
  !Expr.alphaEq res wrongDomUnshifted

#guard
  let valLam :=
    Expr.lam "w" (.bvar 0)
      (.app (.bvar 1) (.app (.bvar 0) (.app (.fvar ⟨5⟩) (.bvar 1))))
  let body := Expr.lam "x" (.fvar ⟨1⟩) (.lam "y" (.fvar ⟨2⟩) (.bvar 2))
  let res := body.instantiate1 valLam
  let expected :=
    Expr.lam "x" (.fvar ⟨1⟩)
      (.lam "y" (.fvar ⟨2⟩)
        (.lam "w" (.bvar 2)
          (.app (.bvar 3) (.app (.bvar 0) (.app (.fvar ⟨5⟩) (.bvar 3))))))
  Expr.alphaEq res expected

#guard
  let valPi :=
    Expr.pi "w" (.bvar 0)
      (.app (.bvar 1) (.app (.bvar 0) (.app (.sort 0) (.bvar 1))))
  let body := Expr.pi "x" (.fvar ⟨1⟩) (.pi "y" (.fvar ⟨2⟩) (.bvar 2))
  let res := body.instantiate1 valPi
  let expected :=
    Expr.pi "x" (.fvar ⟨1⟩)
      (.pi "y" (.fvar ⟨2⟩)
        (.pi "w" (.bvar 2)
          (.app (.bvar 3) (.app (.bvar 0) (.app (.sort 0) (.bvar 3))))))
  Expr.alphaEq res expected

-- Internal binder preservation
#guard
  let val := Expr.lam "z" (.sort 0) (.bvar 0)
  let body := Expr.lam "y" (.fvar ⟨1⟩) (.app (.bvar 1) (.bvar 0))
  let res := body.instantiate1 val
  let expected := Expr.lam "y" (.fvar ⟨1⟩) (.app val (.bvar 0))
  val.isLocallyClosed && Expr.alphaEq res expected && res.isLocallyClosed

#guard
  let body := Expr.lam "a" (.sort 1) (.lam "b" (.bvar 0) (.app (.bvar 2) (.bvar 0)))
  let res := body.instantiate1 polyId
  let expected := Expr.lam "a" (.sort 1) (.lam "b" (.bvar 0) (.app polyId (.bvar 0)))
  polyId.isLocallyClosed && Expr.alphaEq res expected && res.isLocallyClosed

-- Domain substitution (dom at depth vs body at depth + 1, for both lam and pi)
#guard
  let body := Expr.lam "y" (.bvar 0) (.app (.bvar 1) (.bvar 0))
  let res := body.instantiate1 (.fvar ⟨10⟩)
  let expected := Expr.lam "y" (.fvar ⟨10⟩) (.app (.fvar ⟨10⟩) (.bvar 0))
  Expr.alphaEq res expected && res.isLocallyClosed

#guard
  let body := Expr.lam "y" (.bvar 0) (.bvar 0)
  let res := body.instantiate1 (.fvar ⟨10⟩)
  let expected := Expr.lam "y" (.fvar ⟨10⟩) (.bvar 0)
  let wrong := Expr.lam "y" (.fvar ⟨10⟩) (.fvar ⟨10⟩)
  Expr.alphaEq res expected && !Expr.alphaEq res wrong && res.isLocallyClosed

#guard
  let body := Expr.lam "y" (.bvar 1) (.bvar 1)
  let res := body.instantiate1 (.fvar ⟨10⟩)
  let expected := Expr.lam "y" (.bvar 0) (.fvar ⟨10⟩)
  Expr.alphaEq res expected

#guard
  let body := Expr.pi "y" (.bvar 0) (.app (.bvar 1) (.bvar 0))
  let res := body.instantiate1 (.fvar ⟨10⟩)
  let expected := Expr.pi "y" (.fvar ⟨10⟩) (.app (.fvar ⟨10⟩) (.bvar 0))
  Expr.alphaEq res expected && res.isLocallyClosed

#guard
  let body := Expr.pi "y" (.bvar 0) (.bvar 0)
  let res := body.instantiate1 (.fvar ⟨10⟩)
  let expected := Expr.pi "y" (.fvar ⟨10⟩) (.bvar 0)
  let wrong := Expr.pi "y" (.fvar ⟨10⟩) (.fvar ⟨10⟩)
  Expr.alphaEq res expected && !Expr.alphaEq res wrong && res.isLocallyClosed

#guard
  let body := Expr.pi "y" (.bvar 1) (.bvar 1)
  let res := body.instantiate1 (.fvar ⟨10⟩)
  let expected := Expr.pi "y" (.bvar 0) (.fvar ⟨10⟩)
  Expr.alphaEq res expected

-- Repeated occurrences and unused binder
#guard
  let body := Expr.app (.app (.bvar 0) (.bvar 0)) (.bvar 0)
  let res := body.instantiate1 (.fvar ⟨7⟩)
  let expected := Expr.app (.app (.fvar ⟨7⟩) (.fvar ⟨7⟩)) (.fvar ⟨7⟩)
  Expr.alphaEq res expected && res.isLocallyClosed

#guard
  let body :=
    Expr.app (.bvar 0)
      (.lam "x" (.bvar 0) (.pi "y" (.bvar 1) (.app (.bvar 2) (.bvar 0))))
  let res := body.instantiate1 (.fvar ⟨7⟩)
  let expected :=
    Expr.app (.fvar ⟨7⟩)
      (.lam "x" (.fvar ⟨7⟩) (.pi "y" (.fvar ⟨7⟩) (.app (.fvar ⟨7⟩) (.bvar 0))))
  Expr.alphaEq res expected && res.isLocallyClosed

#guard
  let res := polyId.instantiate1 (.fvar ⟨99⟩)
  Expr.alphaEq res polyId && !res.hasFVar ⟨99⟩

#guard
  let res := openPi.instantiate1 (.fvar ⟨99⟩)
  Expr.alphaEq res openPi && !res.hasFVar ⟨99⟩

#guard
  let body := Expr.lam "y" (.sort 0) (.app (.bvar 2) (.bvar 0))
  let res := body.instantiate1 (.fvar ⟨99⟩)
  let expected := Expr.lam "y" (.sort 0) (.app (.bvar 1) (.bvar 0))
  Expr.alphaEq res expected && !res.hasFVar ⟨99⟩

-- Direct abstract1 expected AST (loose bvar shifting at i >= depth vs bound i < depth)
#guard
  let eLam :=
    Expr.lam "x" (.app (.fvar ⟨1⟩) (.bvar 0))
      (.app (.app (.fvar ⟨1⟩) (.bvar 0))
        (.app (.bvar 1) (.app (.fvar ⟨2⟩) (.bvar 2))))
  let res := eLam.abstract1 ⟨1⟩
  let expected :=
    Expr.lam "x" (.app (.bvar 0) (.bvar 1))
      (.app (.app (.bvar 1) (.bvar 0))
        (.app (.bvar 2) (.app (.fvar ⟨2⟩) (.bvar 3))))
  Expr.alphaEq res expected && !res.hasFVar ⟨1⟩ && res.hasFVar ⟨2⟩

#guard
  let ePi :=
    Expr.pi "x" (.app (.fvar ⟨1⟩) (.bvar 0))
      (.app (.app (.fvar ⟨1⟩) (.bvar 0))
        (.app (.bvar 1) (.app (.sort 1) (.bvar 2))))
  let res := ePi.abstract1 ⟨1⟩
  let expected :=
    Expr.pi "x" (.app (.bvar 0) (.bvar 1))
      (.app (.app (.bvar 1) (.bvar 0))
        (.app (.bvar 2) (.app (.sort 1) (.bvar 3))))
  Expr.alphaEq res expected && !res.hasFVar ⟨1⟩

-- Round-trip law 1: abstract1 (instantiate1 body (fvar x)) x == body (when x is fresh)
#guard
  let polyIdBody := Expr.lam "x" (.bvar 0) (.bvar 0)
  let rt := (polyIdBody.instantiate1 (.fvar ⟨10⟩)).abstract1 ⟨10⟩
  Expr.alphaEq rt polyIdBody

#guard
  let constBody1 := Expr.lam "x" (.bvar 0) (.lam "y" (.bvar 1) (.bvar 1))
  let rt1 := (constBody1.instantiate1 (.fvar ⟨10⟩)).abstract1 ⟨10⟩
  let constBody2 := Expr.lam "y" (.fvar ⟨10⟩) (.bvar 1)
  let rt2 := (constBody2.instantiate1 (.fvar ⟨11⟩)).abstract1 ⟨11⟩
  Expr.alphaEq rt1 constBody1 && Expr.alphaEq rt2 constBody2

#guard
  let polyIdTypeBody := Expr.pi "x" (.bvar 0) (.bvar 1)
  let rt := (polyIdTypeBody.instantiate1 (.fvar ⟨10⟩)).abstract1 ⟨10⟩
  Expr.alphaEq rt polyIdTypeBody

#guard
  let depPiBody :=
    Expr.pi "x" (.bvar 0)
      (.lam "y" (.app (.fvar ⟨1⟩) (.bvar 0))
        (.pi "z" (.bvar 2) (.app (.bvar 2) (.bvar 0))))
  let rt := (depPiBody.instantiate1 (.fvar ⟨10⟩)).abstract1 ⟨10⟩
  Expr.alphaEq rt depPiBody

#guard
  let multiLooseBody :=
    Expr.lam "x" (.bvar 1) (.app (.bvar 0) (.app (.bvar 1) (.bvar 2)))
  let rt := (multiLooseBody.instantiate1 (.fvar ⟨10⟩)).abstract1 ⟨10⟩
  Expr.alphaEq rt multiLooseBody

#guard
  let nonFreshBody := Expr.app (.fvar ⟨10⟩) (.bvar 0)
  let rt := (nonFreshBody.instantiate1 (.fvar ⟨10⟩)).abstract1 ⟨10⟩
  !Expr.alphaEq rt nonFreshBody

-- Round-trip law 2: instantiate1 (abstract1 e x) (fvar x) == e
#guard
  Expr.alphaEq ((polyId.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) polyId &&
  Expr.alphaEq ((constantFn.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) constantFn &&
  Expr.alphaEq ((polyIdType.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) polyIdType

#guard
  let openedPolyId := Expr.lam "x" (.fvar ⟨10⟩) (.bvar 0)
  let openedConst := Expr.lam "x" (.fvar ⟨10⟩) (.lam "y" (.fvar ⟨10⟩) (.bvar 1))
  let openedDepPi :=
    Expr.pi "x" (.fvar ⟨10⟩)
      (.pi "y" (.app (.fvar ⟨11⟩) (.bvar 0)) (.app (.fvar ⟨10⟩) (.bvar 1)))
  Expr.alphaEq ((openedPolyId.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) openedPolyId &&
  Expr.alphaEq ((openedConst.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) openedConst &&
  Expr.alphaEq ((openedDepPi.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) openedDepPi

#guard
  let nested :=
    Expr.lam "a" (.fvar ⟨10⟩)
      (.pi "b" (.app (.fvar ⟨10⟩) (.bvar 0))
        (.lam "c" (.fvar ⟨11⟩) (.app (.bvar 2) (.fvar ⟨10⟩))))
  Expr.alphaEq ((nested.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) nested

#guard
  let looseLam :=
    Expr.lam "x" (.app (.fvar ⟨10⟩) (.bvar 0))
      (.app (.bvar 0) (.app (.fvar ⟨10⟩) (.app (.bvar 1) (.bvar 2))))
  let loosePi :=
    Expr.pi "x" (.app (.fvar ⟨10⟩) (.bvar 0))
      (.app (.bvar 0) (.app (.fvar ⟨10⟩) (.app (.bvar 1) (.bvar 2))))
  !looseLam.isLocallyClosed && !loosePi.isLocallyClosed &&
  Expr.alphaEq ((looseLam.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) looseLam &&
  Expr.alphaEq ((loosePi.abstract1 ⟨10⟩).instantiate1 (.fvar ⟨10⟩)) loosePi

-- substFVar t id val == instantiate1 (abstract1 t id) val
#guard
  let tLam :=
    Expr.lam "a" (.fvar ⟨1⟩)
      (.lam "b" (.app (.fvar ⟨1⟩) (.bvar 0)) (.app (.fvar ⟨2⟩) (.fvar ⟨1⟩)))
  let v1 := Expr.fvar ⟨9⟩
  let v2 := polyId
  let v3 := Expr.lam "z" (.bvar 0) (.bvar 1)
  Expr.alphaEq (tLam.substFVar ⟨1⟩ v1) ((tLam.abstract1 ⟨1⟩).instantiate1 v1) &&
  Expr.alphaEq (tLam.substFVar ⟨1⟩ v2) ((tLam.abstract1 ⟨1⟩).instantiate1 v2) &&
  Expr.alphaEq (tLam.substFVar ⟨1⟩ v3) ((tLam.abstract1 ⟨1⟩).instantiate1 v3)

#guard
  let tPi :=
    Expr.pi "a" (.fvar ⟨1⟩)
      (.pi "b" (.app (.fvar ⟨1⟩) (.bvar 0)) (.app (.fvar ⟨1⟩) (.bvar 1)))
  let v1 := Expr.fvar ⟨9⟩
  let v2 := polyIdType
  let v3 := Expr.pi "z" (.bvar 0) (.bvar 1)
  Expr.alphaEq (tPi.substFVar ⟨1⟩ v1) ((tPi.abstract1 ⟨1⟩).instantiate1 v1) &&
  Expr.alphaEq (tPi.substFVar ⟨1⟩ v2) ((tPi.abstract1 ⟨1⟩).instantiate1 v2) &&
  Expr.alphaEq (tPi.substFVar ⟨1⟩ v3) ((tPi.abstract1 ⟨1⟩).instantiate1 v3)

#guard
  let tMixed :=
    Expr.lam "a" (.fvar ⟨1⟩)
      (.pi "b" (.app (.fvar ⟨2⟩) (.fvar ⟨1⟩))
        (.lam "c" (.bvar 0) (.app (.fvar ⟨1⟩) (.bvar 2))))
  let v := constantFn
  Expr.alphaEq (tMixed.substFVar ⟨1⟩ v) ((tMixed.abstract1 ⟨1⟩).instantiate1 v) &&
  Expr.alphaEq (tMixed.substFVar ⟨99⟩ v) ((tMixed.abstract1 ⟨99⟩).instantiate1 v) &&
  Expr.alphaEq (tMixed.substFVar ⟨99⟩ v) tMixed

-- Direct substFVar expected AST with non-locally-closed lam/pi values and loose bvars in target
#guard
  let t :=
    Expr.lam "x" (.app (.fvar ⟨1⟩) (.bvar 0))
      (.pi "y" (.fvar ⟨1⟩) (.app (.fvar ⟨1⟩) (.app (.bvar 0) (.bvar 2))))
  let valLam := Expr.lam "w" (.bvar 0) (.app (.bvar 1) (.bvar 0))
  let res := t.substFVar ⟨1⟩ valLam
  let expected :=
    Expr.lam "x" (.app (.lam "w" (.bvar 0) (.app (.bvar 1) (.bvar 0))) (.bvar 0))
      (.pi "y" (.lam "w" (.bvar 1) (.app (.bvar 2) (.bvar 0)))
        (.app (.lam "w" (.bvar 2) (.app (.bvar 3) (.bvar 0))) (.app (.bvar 0) (.bvar 2))))
  Expr.alphaEq res expected &&
  Expr.alphaEq res ((t.abstract1 ⟨1⟩).instantiate1 valLam)

#guard
  let t :=
    Expr.lam "x" (.fvar ⟨1⟩)
      (.pi "y" (.fvar ⟨1⟩) (.fvar ⟨1⟩))
  let valPi := Expr.pi "w" (.bvar 0) (.app (.bvar 1) (.bvar 0))
  let res := t.substFVar ⟨1⟩ valPi
  let expected :=
    Expr.lam "x" (.pi "w" (.bvar 0) (.app (.bvar 1) (.bvar 0)))
      (.pi "y" (.pi "w" (.bvar 1) (.app (.bvar 2) (.bvar 0)))
        (.pi "w" (.bvar 2) (.app (.bvar 3) (.bvar 0))))
  Expr.alphaEq res expected &&
  Expr.alphaEq res ((t.abstract1 ⟨1⟩).instantiate1 valPi)

-- FVarGen monotonicity
#guard
  let g0 : FVarGen := {}
  let (id0, g1) := g0.fresh
  let (id1, g2) := g1.fresh
  let (id2, g3) := g2.fresh
  let (id3, g4) := g3.fresh
  id0 == ⟨0⟩ && id1 == ⟨1⟩ && id2 == ⟨2⟩ && id3 == ⟨3⟩ &&
  id0.id < id1.id && id1.id < id2.id && id2.id < id3.id &&
  g0.next < g1.next && g1.next < g2.next && g2.next < g3.next && g3.next < g4.next &&
  g4.next == 4

#guard
  let g0 : FVarGen := { next := 42 }
  let (id0, g1) := g0.fresh
  let (id1, g2) := g1.fresh
  id0 == ⟨42⟩ && id1 == ⟨43⟩ && id0.id < id1.id && g1.next == 43 && g2.next == 44

end MiniLean.Tests

def main : IO Unit :=
  IO.println "MiniLean test suite: ok"
