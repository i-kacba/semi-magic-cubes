import Mathlib

/-! Exact predicates and counting on the saved axial census records. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck

abbrev Mark := ℕ × ℕ
abbrev Counts := List ℕ

def secant (pts : List Mark) : Bool :=
  match pts with
  | [(x₀,y₀),(x₁,y₁),(x₂,y₂)] =>
      ((x₂-x₁)*(y₁+x₀) == (y₂-y₁)*(x₁+y₀))
  | _ => false

def difference (p : Mark) : ℕ := p.2^3-p.1^3

def validMarks (d : ℕ) (ps : List Mark) : Bool :=
  ps.all (fun p => decide (0 < p.1 ∧ p.1 < p.2) && p.1^3+d == p.2^3) &&
  (ps.zip ps.tail).all (fun (p,q) => decide (p.1 < q.1 ∧ p.2 < q.2))

theorem triples_complete {t xs : List Mark} :
    t ∈ xs.sublistsLen 3 ↔ List.Sublist t xs ∧ t.length = 3 := List.mem_sublistsLen

theorem triples_unique {xs : List Mark} (h : xs.Nodup) :
    (xs.sublistsLen 3).Nodup := List.nodup_sublistsLen 3 h

/-- The arithmetic cutoff used by the external scan. Its bound is on the
gap, with the full positive range of starts for each increment. -/
theorem scan_bound {x h L : ℕ} (hp : 0 < h) :
    (x+h)^3 ≤ x^3+L ↔ 3*(2*x+h)^2+h^2 ≤ 4*(L/h) := by
  let Q := 3*x^2+3*x*h+h^2
  rw [show (x+h)^3 = x^3+Q*h by dsimp [Q]; ring, Nat.add_le_add_iff_left,
    ← Nat.le_div_iff_mul_le hp, show 3*(2*x+h)^2+h^2 = 4*Q by dsimp [Q]; ring]
  exact (Nat.mul_le_mul_left_iff (by decide : 0 < (4:ℕ))).symm

def sumCounts (n : ℕ) (rows : List Counts) : Counts :=
  rows.foldl (List.zipWith (· + ·)) (List.replicate n 0)

def countBucket (n k : ℕ) : Counts :=
  (List.range n).map fun i => if i = k then 1 else 0

structure GridRecord where
  roots : Array ℕ
  missingValue : ℕ
  floor : ℕ

def GridRecord.cell (g : GridRecord) (i j : ℕ) : ℕ :=
  let z := g.roots[3*i+j]!
  if z = 0 then g.missingValue else z^3

def axis : List ℕ := [0,1,2]

def GridRecord.valid (g : GridRecord) (prim : Bool) : Bool :=
  g.roots.size == 9 && (g.roots.toList.count 0 == 1) &&
  (!prim || g.roots.toList.foldl Nat.gcd 0 == 1) &&
  decide (g.floor^3 < g.missingValue ∧ g.missingValue < (g.floor+1)^3) &&
  decide (((List.range 9).map fun k => g.cell (k/3) (k%3)).Nodup) &&
  axis.all (fun i => axis.all fun j =>
    g.cell i j + g.cell 0 0 == g.cell i 0 + g.cell 0 j) &&
  axis.all (fun i => decide (g.cell i 0 < g.cell i 1 ∧ g.cell i 1 < g.cell i 2 ∧
                              g.cell 0 i < g.cell 1 i ∧ g.cell 1 i < g.cell 2 i))

/-- The two complete columns and the two complete rows are selected from
the missing index in the independent sorted additive coordinate system. -/
def GridRecord.marks (g : GridRecord) : List Mark × List Mark :=
  let hole := ((List.range 9).find? fun k => g.roots[k]! == 0).getD 0
  let rows := axis.filter (· != hole/3)
  let cols := axis.filter (· != hole%3)
  (axis.map (fun i => (g.roots[3*i+cols[0]!]!,g.roots[3*i+cols[1]!]!)),
   axis.map (fun j => (g.roots[3*rows[0]!+j]!,g.roots[3*rows[1]!+j]!)))

def GridRecord.check (g : GridRecord) (prim : Bool) : Option Counts :=
  let (h,v) := g.marks
  let (dH,dV) := (difference h[0]!, difference v[0]!)
  if g.valid prim && validMarks dH h && validMarks dV v then
    let (a,b) := (if secant h then 1 else 0, if secant v then 1 else 0)
    some (countBucket 4 (a+2*b) ++ countBucket 4 (if dH ≤ dV then a+2*b else b+2*a))
  else none

def gridBlock (prim : Bool) (xs : List GridRecord) : Option Counts :=
  (xs.mapM (fun x => GridRecord.check x prim)).map (sumCounts 8)

abbrev GapRecord := ℕ × List Mark

def gapStats (r : GapRecord) : Counts :=
  let ts := r.2.sublistsLen 3
  let s := (ts.filter secant).length
  let n := ts.length
  let disjoint := (ts.filter fun t => decide (t.flatMap (fun p => [p.1,p.2])).Nodup).length
  [1,n,s,if s=n then 1 else 0,if 0<s ∧ s<n then 1 else 0,if s=0 then 1 else 0,disjoint]

def gapBlock (lo hi : ℕ) (xs : List GapRecord) : Option Counts :=
  if (xs.zip xs.tail).all (fun (x,y) => decide (x.1 < y.1)) &&
    xs.all (fun r => decide (lo ≤ r.1 ∧ r.1 < hi ∧ 3 ≤ r.2.length) && validMarks r.1 r.2) then
    some (sumCounts 7 (xs.map gapStats))
  else none

def combine (n : ℕ) (rows : List (Option Counts)) : Option Counts :=
  (rows.mapM id).map (sumCounts n)

abbrev GapBlockSpec := ℕ × ℕ × List GapRecord

def runSpec (s : GapBlockSpec) : Option Counts := gapBlock s.1 s.2.1 s.2.2

def decadeCount (d : ℕ) (xs : List GapBlockSpec) : Option Counts :=
  if xs.all (fun s => decide (d ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ 10*d)) &&
      (xs.zip xs.tail).all (fun (s,t) => decide (s.2.1 ≤ t.1)) then
    combine 7 (xs.map runSpec)
  else none

def abscissa (p : Mark) : ℕ := 12*(p.1^2+p.1*p.2+p.2^2)

/-- The three supplied rows are checked as evaluations of 2-torsion square
class characters over good finite reductions on the actual three marks. -/
def checkReduction (d : ℕ) (pts : List Mark) (row : ℕ × ℕ × List ℕ) : Bool :=
  let (p,r,bits) := row
  decide (Nat.Prime p ∧ 3 < p ∧ r < p ∧ (6*d)%p ≠ 0) && r^3%p == (432*d^2)%p &&
  bits.length == 3 && (pts.zip bits).all (fun (mark,b) =>
    let a := (abscissa mark + p - r) % p
    decide (0 < a ∧ b ≤ 1) && a^((p-1)/2)%p == (if b=0 then 1 else p-1))

def determinant (rows : List (ℕ × ℕ × List ℕ)) : ℤ :=
  match rows.map (·.2.2.map Int.ofNat) with
  | [[a,b,c],[d,e,f],[g,h,i]] => a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
  | _ => 0

def rankCheck (d : ℕ) (pts : List Mark) (fac : List (ℕ × ℕ))
    (rows : List (ℕ × ℕ × List ℕ)) : Bool :=
  decide (2 < d) && pts.length == 3 && validMarks d pts && !secant pts &&
  fac.all (fun (p,e) => decide (Nat.Prime p ∧ 0 < e ∧ e < 3)) &&
  (fac.zip fac.tail).all (fun (p,q) => decide (p.1 < q.1)) &&
  (fac.map (fun (p,e) => p^e)).prod == d && rows.all (checkReduction d pts) &&
  (determinant rows)%2 == 1

#print axioms triples_complete
#print axioms triples_unique
#print axioms scan_bound

end OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck
