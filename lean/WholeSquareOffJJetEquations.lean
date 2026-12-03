import WholeSquareOffJRankData

/-! Coefficient operations on series modulo h⁴ and on their derivatives modulo h³. -/

namespace OMA.SemiMagicCubes.OffJ

@[ext] structure Jet (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

namespace Jet

def constant {R : Type*} [Zero R] (x : R) : Jet R := ⟨x, 0, 0, 0⟩

instance {R : Type*} [Add R] : Add (Jet R) where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

instance {R : Type*} [Sub R] : Sub (Jet R) where
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩

instance {R : Type*} [Add R] [Mul R] : Mul (Jet R) where
  mul a b := ⟨a.c0 * b.c0,
    a.c0 * b.c1 + a.c1 * b.c0,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
    a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩

def cube {R : Type*} [Add R] [Mul R] (a : Jet R) : Jet R := a * a * a

def derivative {R : Type*} [CommRing R] (a : Jet R) : Jet R :=
  ⟨a.c1, 2 * a.c2, 3 * a.c3, 0⟩

def throughTwo {R : Type*} (a : Jet R) : R × R × R := (a.c0, a.c1, a.c2)

end Jet

def monomialValue {R : Type*} [CommRing R] (v : Fin 4 → R) (e : Exponent) : R :=
  v 0 ^ e.1.val * v 1 ^ e.2.1.val * v 2 ^ e.2.2.1.val * v 3 ^ e.2.2.2.val

def evaluateRow {R : Type*} [CommRing R] {n : ℕ} (mons : Vector Exponent n)
    (row : Vector F n) (v : Fin 4 → R) : R :=
  (List.finRange n).foldr (fun j rest => (row[j].val : R) * monomialValue v mons[j] + rest) 0

end OMA.SemiMagicCubes.OffJ
