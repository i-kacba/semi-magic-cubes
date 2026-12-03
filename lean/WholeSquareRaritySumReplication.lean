import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace OMA.SemiMagicCubes.WholeSquareRaritySumReplication

/-- Eight roots in the additive chart with the southeast position omitted. -/
structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  level : ℕ
  tag : ℕ

def masked (r : Row) : Bool :=
  let roots := [r.a, r.b, r.c, r.d, r.e, r.f, r.g, r.h]
  let (a, b, c, d, e, f, g, h) :=
    (r.a ^ 3, r.b ^ 3, r.c ^ 3, r.d ^ 3, r.e ^ 3, r.f ^ 3, r.g ^ 3, r.h ^ 3)
  roots.all (· > 0) && decide roots.Nodup && roots.foldl Nat.gcd 0 == 1 &&
    a + e == b + d && a + f == c + d && a + h == b + g &&
    a + f + h == r.level && b + f + g == r.level &&
    c + d + h == r.level && c + e + g == r.level

/-- The gap pair of an axis, divided by its content. -/
def primitivePair (p q : ℕ) : ℕ × ℕ :=
  let d := p.gcd q
  (p / d, q / d)

theorem primitivePair_scale (c p q : ℕ) (hc : 0 < c) :
    primitivePair (c * p) (c * q) = primitivePair p q := by
  simp [primitivePair, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hc]

def isCubeClass (p s : ℕ) : Bool :=
  let x := s % p
  x == 0 || x ^ ((p - 1) / 3) % p == 1

def cubesMod (p : ℕ) : List ℕ := (List.range p).map (fun x => x ^ 3 % p)

theorem residue_test_37 :
    (List.range 37).all (fun s => isCubeClass 37 s == (cubesMod 37).contains s) = true := by
  decide +kernel

theorem residue_test_67 :
    (List.range 67).all (fun s => isCubeClass 67 s == (cubesMod 67).contains s) = true := by
  decide +kernel

theorem opposite_zero_iff {R : Type*} [AddGroup R] {a e s x : R}
    (h : a + e + x = s) : a + e = 0 ↔ x = s := by
  constructor
  · intro hz
    simpa [hz] using h
  · intro hx
    have hc : (a + e) + s = 0 + s := by simpa [hx] using h
    exact add_right_cancel hc

/-- Length, pass counts, zero counts, and the number of simultaneous passes. -/
def report (rows : List Row) : List ℕ :=
  [rows.length,
   rows.countP (fun r => isCubeClass 37 r.level),
   rows.countP (fun r => isCubeClass 67 r.level),
   rows.countP (fun r => r.level % 37 == 0),
   rows.countP (fun r => r.level % 67 == 0),
   rows.countP (fun r => isCubeClass 37 r.level && isCubeClass 67 r.level)]

/-- All rows, rows carrying a nonzero tag, and representatives carrying tag 2. -/
def taggedReport (rows : List Row) : List ℕ :=
  report rows ++ report (rows.filter (·.tag != 0)) ++ report (rows.filter (·.tag == 2))

def mergeReports (reports : List (List ℕ)) : List ℕ :=
  reports.foldl (List.zipWith (· + ·)) (List.replicate 18 0)

def checkedMask (rows : List Row) : Bool :=
  rows.all (fun r => masked r && r.tag ≤ 2)

#print axioms residue_test_37
#print axioms residue_test_67
#print axioms opposite_zero_iff
#print axioms primitivePair_scale

end OMA.SemiMagicCubes.WholeSquareRaritySumReplication
