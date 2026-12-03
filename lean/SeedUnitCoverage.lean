import SeedUnitRows

/-! A local obstruction for the exact saved list of six-cube gap pairs.
The file contains two decimal offsets per line. Failure rejects a pair at every
common integral scale for which the normalized roots are cross-coprime. -/

namespace OMA.SemiMagicCubes.SeedUnitCoverage

open SeedUnitRows

def tests : List (ℕ × ℕ) :=
  [(2,2),(3,9),(7,7),(13,13),(19,19),(31,31),(37,37),(61,61)]

def passes (H K : ℕ) : Bool :=
  tests.all fun (p,m) => fits (cubeResidues p m) m H K

theorem passes_of_rows {g H K : ℕ} {x y : Fin 3 → ℕ}
    (hx : Row g H K x) (hy : Row g H K y) (cross : ∀ i j, (x i).Coprime (y j)) :
    passes H K=true := by
  have good : tests.all (fun e => decide (e.1.Prime ∧ e.1∣e.2 ∧ e.2∣e.1^3))=true := by
    decide +kernel
  apply List.all_eq_true.mpr
  rintro ⟨p,m⟩ h
  obtain ⟨hp,pm,mp⟩ := of_decide_eq_true (List.all_eq_true.mp good _ h)
  exact necessary hp pm mp hx hy cross

/-- Parse exactly two unsigned decimal integers, separated by one space and
terminated by one newline, on every line of the saved ASCII file. -/
private def parseRows : List UInt8 → Option ℕ → ℕ → Bool → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], none, _, false, acc => some acc.reverse
  | [], _, _, _, _ => none
  | b::bs, first, n, digits, acc =>
    let c := b.toNat
    if 48≤c ∧ c≤57 then parseRows bs first (10*n+(c-48)) true acc
    else if c=32 ∧ digits ∧ first.isNone then parseRows bs (some n) 0 false acc
    else if c=10 ∧ digits then
      match first with
      | some h => parseRows bs none 0 false ((h,n)::acc)
      | none => none
    else none

/- Feed the kernel short string literals so that its UTF-8 conversion has
bounded stack usage. The elaborator only partitions the verbatim input. -/
open Lean Elab Term in
elab "seed_chunks% " input:term : term => do
  let e ← elabTerm input (some (mkConst ``String))
  let .lit (.strVal data)  := e.consumeMData | throwError "expected a string literal"
  let pieces := data.splitOn "\n"
  let mut chunks : Array String := #[]
  let mut last := ""
  for line in pieces.dropLast do
    last := last ++ line ++ "\n"
    if last.utf8ByteSize ≥ 400 then
      chunks := chunks.push last
      last := ""
  last := last ++ pieces.getLast!
  if !last.isEmpty then chunks := chunks.push last
  unless String.join chunks.toList == data do throwError "input mismatch"
  return toExpr chunks.toList

def chunks : List String := seed_chunks% (include_str "seeds-20000.txt")

def readBlock (block : String) : Option (List (ℕ × ℕ)) :=
  parseRows block.toUTF8.data.toList none 0 false []

def stats (rows : List (ℕ × ℕ)) : ℕ × ℕ :=
  (rows.length, (rows.filter (fun (h,k) => passes h k)).length)

def blockStats (s : String) : Option (ℕ × ℕ) := (readBlock s).map stats

def decodedPrefix : ℕ → Option (List (ℕ × ℕ))
  | 0 => some []
  | i+1 => do return (← decodedPrefix i) ++ (← readBlock chunks[i]!)

def countedPrefix : ℕ → Option (ℕ × ℕ)
  | 0 => some (0,0)
  | i+1 => do
    let a ← countedPrefix i
    let b ← blockStats chunks[i]!
    return (a.1+b.1, a.2+b.2)

def saved : Option (List (ℕ × ℕ)) := decodedPrefix chunks.length

def counts : Option (ℕ × ℕ) := saved.map stats

private theorem prefix_map (i : ℕ) : (decodedPrefix i).map stats = countedPrefix i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [countedPrefix,←ih,decodedPrefix,blockStats]
    cases a : decodedPrefix i <;> cases b : readBlock chunks[i]! <;>
      simp [stats,List.filter_append]

theorem counts_eq_prefix : counts=countedPrefix chunks.length := prefix_map _

theorem extend {i a b c d : ℕ} (prev : countedPrefix i=some (a,b))
    (current : blockStats chunks[i]! = some (c,d)) :
    countedPrefix (i+1)=some (a+c,b+d) := by rw [countedPrefix,prev,current]; rfl

#print axioms passes_of_rows
#print axioms counts_eq_prefix

end OMA.SemiMagicCubes.SeedUnitCoverage
