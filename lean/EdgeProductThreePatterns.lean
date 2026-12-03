import Mathlib

/-! A finite calculation on rooted trees with six labelled leaves. Nodes are
bit masks on labels 0..5. The arithmetic interpretation of these trees as
residue balls is a separate mathematical obligation. -/
namespace OMA.SemiMagicCubes.ThreeAdicPatterns

abbrev Tree := List Nat

private def single (s : Nat) : Bool := s != 0 && (s &&& (s-1)) == 0

/-- Unordered partitions into two or three nonempty children, sorted by mask. -/
def children (s : Nat) : List (List Nat) := Id.run do
  let mut ps := []
  for a in [1:s] do
    if a &&& s == a then
      let rest := s ^^^ a
      if a < rest then ps := [a, rest] :: ps
      for b in [a+1:rest] do
        let c := rest ^^^ b
        if b &&& rest == b && b < c then ps := [a, b, c] :: ps
  return ps

/-- The list stores internal nodes before their descendants. A tree with six
leaves has at most five internal nodes along any branch. -/
def trees : Nat → Nat → List Tree
  | 0, s => if single s then [[]] else []
  | n+1, s => if single s then [[]] else
      (children s).flatMap fun cs =>
        match cs with
        | [a,b] => (trees n a).flatMap fun l =>
            (trees n b).map fun r => s :: (l ++ r)
        | [a,b,c] => (trees n a).flatMap fun l =>
            (trees n b).flatMap fun m => (trees n c).map fun r => s :: (l ++ m ++ r)
        | _ => []

private def threePairs (a b c : Nat) : List (Nat × Nat) := [(a,b), (a,c), (b,c)]
private def rows := threePairs 1 2 4
private def cols := threePairs 8 16 32

/-- Column k is one for assignments in which the k-th node has odd depth. -/
private def parityColumns : List Nat := [2863311530,3435973836,4042322160,4278255360,4294901760]
private def allAssignments : Nat := 4294967295

/-- The first component is the least ball containing the queried leaves.
The second is its column in the truth table of all 32 depth parities. -/
private def ball (nodes : List (Nat × Nat)) (query : Nat) : Nat × Nat :=
  nodes.foldl (fun acc n => if n.1 &&& query == query then n else acc) (0,0)

/-- Test all parity assignments simultaneously and record the class-27 cells. -/
def classify (t : Tree) : Nat × Nat := Id.run do
  let nodes := t.zip parityColumns
  let mut assignments := allAssignments
  let mut mask := 0
  for (a,b) in rows do
    for (c,d) in cols do
      let r := ball nodes (a ||| b)
      let s := ball nodes (c ||| d)
      let inside := fun (leaf node : Nat) => (leaf &&& node == 0).toNat
      let e := inside a s.1 + inside b s.1 + inside c r.1 + inside d r.1
      let odd := e % 2
      let h := r.2 ^^^ s.2 ^^^ (ball nodes (a ||| c ||| d)).2 ^^^
               (ball nodes (b ||| c ||| d)).2 ^^^ (ball nodes (a ||| b ||| c)).2 ^^^
               (ball nodes (a ||| b ||| d)).2
      let target := (2 + odd + e) / 2 % 2
      assignments := assignments &&& (if target == 1 then h else allAssignments ^^^ h)
      mask := 2*mask + odd
  return (assignments, mask)

/-- Bits in row-major order; one marks a rectangle of class 27. -/
def allowedMask (mask : Nat) : Bool := Id.run do
  let mut allowed := mask == 0
  for i in [0:3] do
    for j in [0:3] do
      let mut block := 0
      let mut omitOne := 0
      let mut omitRow := 0
      let mut omitCol := 0
      for r in [0:3] do
        for c in [0:3] do
          block := 2*block + (r != i && c != j).toNat
          omitOne := 2*omitOne + (r != i || c != j).toNat
          omitRow := 2*omitRow + (r != i).toNat
          omitCol := 2*omitCol + (c != j).toNat
      allowed := allowed || mask == block || mask == omitOne || mask == omitRow || mask == omitCol
  return allowed

/-- A bit is set at index m exactly when a surviving tree has rectangle mask m. -/
private def rootSummary (cs : List Nat) : Nat × Nat := Id.run do
  let sub := match cs with
    | [a,b] => (trees 4 a).flatMap fun l => (trees 4 b).map fun r => 63 :: (l ++ r)
    | [a,b,c] => (trees 4 a).flatMap fun l =>
        (trees 4 b).flatMap fun m => (trees 4 c).map fun r => 63 :: (l ++ m ++ r)
    | _ => []
  let mut surviving := 0
  for t in sub do
    let (assignments, mask) := classify t
    if assignments != 0 then surviving := surviving ||| (1 <<< mask)
  return (sub.length, surviving)

private def combine (summaries : List (Nat × Nat)) : Nat × Nat :=
  summaries.foldl (fun (n, masks) (m, more) => (n+m, masks ||| more)) (0,0)

private def expected : Nat := Id.run do
  let mut bits := 0
  for m in [0:512] do
    if allowedMask m then bits := bits ||| (1 <<< m)
  return bits

open Lean Elab Command in
/-- Use evaluation only to propose the small certificates. Every proposed value
is proved separately by kernel reduction, including the final union. -/
elab "check_rectangle_tree_splits" : command => do
  let splits := children 63
  let splitList := quote splits
  let mut certs : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] := #[]
  for (cs, i) in splits.zipIdx do
    let name := mkIdent (Name.mkSimple s!"rootCertificate{i}")
    let (count, mask) := rootSummary cs
    let rhs := ← `(($(quote count), $(quote mask)))
    elabCommand (← `(private theorem $name : rootSummary $(quote cs) = $rhs := by decide +kernel))
    certs := certs.push (← `(Parser.Tactic.simpLemma| $name:term))
  let summary := combine (splits.map rootSummary)
  let mask := quote summary.2
  let finalName := mkIdent `finite_tree_certificate
  elabCommand (← `(theorem $finalName :
      combine ((children 63).map rootSummary) = (2485, expected) := by
    have splits_checked : children 63 = $splitList := by decide +kernel
    have expected_checked : expected = $mask := by decide +kernel
    rw [splits_checked, expected_checked]
    simp only [List.map_cons, List.map_nil, $[$certs],*]
    decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
check_rectangle_tree_splits

#print axioms finite_tree_certificate

end OMA.SemiMagicCubes.ThreeAdicPatterns
