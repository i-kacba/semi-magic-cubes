import ThirdRowProductData

/-! Bounded outer steps on the scale-133 diagonal cubics. -/

namespace OMA.SemiMagicCubes.SlopeDenominatorSieve

open ThirdRowProduct

/-- Candidate root and its scaled cube. -/
def terms (B a : Nat) : List (Nat × Nat) :=
  (candidates (Nat.nthRoot 3 (B/a))).map fun x => (x,a*x^3)

def misses (a : Nat) (outer other : Nat × Nat) : Bool :=
  outer.1 == other.1 || outer.2 ≤ other.2 ||
    (let d := outer.2-other.2
     d%a != 0 || !cubeBits (d/a) || (Nat.nthRoot 3 (d/a))^3 != d/a)

/-- Enumerate one inner factor and the outer factor. The remaining cube is
recovered by exact division. -/
def check (B a b c : Nat) : Bool :=
  let inner := terms B b
  (terms B c).all fun outer => inner.all (misses a outer)

end OMA.SemiMagicCubes.SlopeDenominatorSieve
