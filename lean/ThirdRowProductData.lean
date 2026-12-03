import Mathlib.Data.Nat.NthRoot.Defs

/-! Finite two-root search for a bounded product of three diagonal factors. -/

namespace OMA.SemiMagicCubes.ThirdRowProduct

def limit : Nat := 100000000

def inert : List Nat := [5,11,17,23,29,41,47,53,59,71,83,89]

def candidates (hi : Nat) :=
  ((List.range ((hi-1)/6)).map (fun i => 6*(i+1)+1)).filter (fun n => decide (97<n) && inert.all (fun p => n%p != 0))

def cubeBits (n : Nat) :=
  (4647714918928220419:Nat).testBit (n%63) && (4387:Nat).testBit (n%13) &&
    (268675:Nat).testBit (n%19)

def fits (op : Nat → Nat → Nat) (a b c x y : Nat) : Bool :=
  x < y && x*y*y ≤ limit && x.gcd y == 1 &&
    (let f := op (a*x^3) (b*y^3)
     f%c == 0 && cubeBits (f/c) &&
       (let z := Nat.nthRoot 3 (f/c)
        y < z && x*y*z ≤ limit && z%6 == 1 && c*z^3 == f))

def lane (op : Nat → Nat → Nat) (a b c : Nat) : Bool :=
  let ys := candidates 1000
  (candidates 464).all fun x => ys.all (fun y => !fits op a b c x y)

def clearClass (a b c : Nat) : Bool :=
  lane (·+·) a b c && lane (·+·) b a c &&
  lane (fun u v => v-u) a c b && lane (·-·) c a b &&
  lane (fun u v => v-u) b c a && lane (·-·) c b a

end OMA.SemiMagicCubes.ThirdRowProduct
