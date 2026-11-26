import MiniLean

namespace MiniLean.Tests

private def polyId : Expr :=
  .lam "A" (.sort 1) (.lam "x" (.bvar 0) (.bvar 0))

private def polyIdType : Expr :=
  .pi "A" (.sort 1) (.pi "x" (.bvar 0) (.bvar 1))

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

end MiniLean.Tests

def main : IO Unit :=
  IO.println "MiniLean test suite: ok"
