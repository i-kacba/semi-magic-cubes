import WholeSquareInertFourArmsResidual
import WholeSquareInertRectangleLoss
import WholeSquareIsolatedNonunits
import PrimitiveRootGrid

/-! Classification of the zero supports of a primitive additive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareInertDoubleLine

open ResearchClaims

inductive SupportKind
  | isolated | column | row | columnPair | rowPair | arms | rectangle | twoColumns | twoRows
  deriving DecidableEq

/-- A set of zero cells described in the original row and column coordinates. -/
def HasSupport (Z : Fin 3 → Fin 3 → Prop) : SupportKind → Prop
  | .isolated =>
      (∀ i k j, Z i j → Z k j → i = k) ∧ (∀ i j l, Z i j → Z i l → j = l)
  | .column => ∃ c, ∀ i j, Z i j ↔ j = c
  | .row => ∃ r, ∀ i j, Z i j ↔ i = r
  | .columnPair => ∃ r c l, l ≠ c ∧ ∃ extra : Bool,
      ∀ i j, Z i j ↔ (i ≠ r ∧ j = c) ∨ (i = r ∧ j = l ∧ extra = true)
  | .rowPair => ∃ r c k, k ≠ r ∧ ∃ extra : Bool,
      ∀ i j, Z i j ↔ (i = r ∧ j ≠ c) ∨ (i = k ∧ j = c ∧ extra = true)
  | .arms => ∃ r c, ∀ i j, Z i j ↔ (i = r ∧ j ≠ c) ∨ (i ≠ r ∧ j = c)
  | .rectangle => ∃ r c, ∃ extra : Bool,
      ∀ i j, Z i j ↔ (i ≠ r ∧ j ≠ c) ∨ (i = r ∧ j = c ∧ extra = true)
  | .twoColumns => ∃ c, ∀ i j, Z i j ↔ j ≠ c
  | .twoRows => ∃ r, ∀ i j, Z i j ↔ i ≠ r

def classified (Z : Fin 3 → Fin 3 → Prop) : Prop :=
  HasSupport Z .isolated ∨ HasSupport Z .column ∨ HasSupport Z .row ∨
    HasSupport Z .columnPair ∨ HasSupport Z .rowPair ∨ HasSupport Z .arms ∨
    HasSupport Z .rectangle ∨ HasSupport Z .twoColumns ∨ HasSupport Z .twoRows

/-- Three zero cells in a rectangle force the fourth to be zero. -/
def closes (Z : Fin 3 → Fin 3 → Prop) : Prop :=
  ∀ i k j l, Z i j → Z i l → Z k j → Z k l

private instance decHas (Z : Fin 3 → Fin 3 → Prop) [∀ i j, Decidable (Z i j)] (k : SupportKind) :
    Decidable (HasSupport Z k) := by cases k <;> unfold HasSupport <;> infer_instance
private instance decClassified (Z : Fin 3 → Fin 3 → Prop) [∀ i j, Decidable (Z i j)] :
    Decidable (classified Z) := by unfold classified; infer_instance
private instance decCloses (Z : Fin 3 → Fin 3 → Prop) [∀ i j, Decidable (Z i j)] :
    Decidable (closes Z) := by unfold closes; infer_instance

private def bits (a b c : Fin 8) (i j : Fin 3) : Bool := (![a,b,c] i).val.testBit j.val

private theorem finite_masks :
    ∀ a b c : Fin 8,
      let Z := fun i j => bits a b c i j = true
      closes Z → (∃ i j, ¬ Z i j) → classified Z := by
  decide +kernel

private def encode (f : Fin 3 → Bool) : Fin 8 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0),
    by split <;> split <;> split <;> decide⟩

private theorem decode_encode (f : Fin 3 → Bool) (j : Fin 3) :
    (encode f).val.testBit j.val = f j := by
  fin_cases j <;> cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;>
    simp [encode, h₀, h₁, h₂] <;> decide

private theorem mask_classification (z : Grid Bool)
    (h : closes fun i j => z i j = true)
    (unit : ∃ i j, z i j ≠ true) : classified fun i j => z i j = true := by
  have e : bits (encode (z 0)) (encode (z 1)) (encode (z 2)) = z := by
    funext i j
    fin_cases i <;> exact decode_encode _ _
  have claim := finite_masks (encode (z 0)) (encode (z 1)) (encode (z 2))
  dsimp only at claim
  rw [e] at claim
  exact claim h unit

/-- The classification uses cube additivity and primitivity. It holds at every prime. -/
theorem support_classification {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) : classified fun i j => (p : ℤ) ∣ g i j := by
  let z : Grid Bool := fun i j => decide ((p : ℤ) ∣ g i j)
  have closed : closes fun i j => z i j = true := by
    intro i k j l a b c
    simp only [z, decide_eq_true_eq] at a b c ⊢
    have e : g k l^3 = g i l^3+g k j^3-g i j^3 := by
      linear_combination AxialSearch.rectangle hg i k j l
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 3)
    rw [e]
    exact dvd_sub (dvd_add (dvd_pow b (by decide)) (dvd_pow c (by decide))) (dvd_pow a (by decide))
  have unit : ∃ i j, z i j ≠ true := by
    by_contra! h
    exact prim p hp (fun i j => of_decide_eq_true (h i j))
  have h := mask_classification z closed unit
  have e : (fun i j => z i j = true) = fun i j => (p : ℤ) ∣ g i j := by
    funext i j
    exact propext (by simp [z])
  rwa [e] at h

#print axioms support_classification

end OMA.SemiMagicCubes.WholeSquareInertDoubleLine
