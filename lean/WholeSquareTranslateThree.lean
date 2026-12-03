import WholeSquareTranslateSubresultant

/-! The three translated row certificates are the minors of two rows.
The same minors appear after evaluating at all nine actual roots. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslateThree

open ResearchClaims WholeSquareCubicSlopeDet WholeSquareTranslateSubresultant

def rowLead {R : Type} [CommRing R] (x : Fin 3 → R) : R :=
  (x 0+x 1+x 2)^2-3*(x 0*x 1+x 0*x 2+x 1*x 2)

def rowTail {R : Type} [CommRing R] (x : Fin 3 → R) : R :=
  (x 0+x 1+x 2)*(x 0*x 1+x 0*x 2+x 1*x 2)-9*x 0*x 1*x 2

def weight {R : Type} [CommRing R] (g : Grid R) (i : Fin 3) : R :=
  (rowLead (g i))^3

def evaluate {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) : R :=
  (rowTail (g i))^3-8*weight g i*(g i j)^3

def pairCert {R : Type} [CommRing R] (g : Grid R) (i k : Fin 3) : R :=
  weight g i*evaluate g k 0-weight g k*evaluate g i 0

def Additive {R : Type} [CommRing R] (g : Grid R) : Prop :=
  ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3

theorem certificate_eq (g : Grid ℤ) (i k : Fin 3) :
    pairCert g i k=rowCert (g i) (g k) (g k 0^3-g i 0^3) := by
  change weight g i * ((rowTail (g k))^3-8*weight g k*(g k 0)^3) -
    weight g k * ((rowTail (g i))^3-8*weight g i*(g i 0)^3) =
      (rowTail (g k))^3*(weight g i)-(rowTail (g i))^3*(weight g k) -
        8*(g k 0^3-g i 0^3)*(weight g i)*(weight g k)
  ring

theorem matched_divides {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : Fin 3) :
    ((pairGcd (g i) (g k) j : ℤ)^2) ∣ pairCert g i k := by
  rw [certificate_eq]
  exact grid_pair hg i k j

/-- The identities associated to the three row translations hold
already for the minors of two rows. -/
theorem cycle {R : Type} [CommRing R] (g : Grid R) :
    weight g 0*pairCert g 1 2-weight g 1*pairCert g 0 2+
      weight g 2*pairCert g 0 1=0 ∧
    evaluate g 0 0*pairCert g 1 2-evaluate g 1 0*pairCert g 0 2+
      evaluate g 2 0*pairCert g 0 1=0 := by
  constructor <;> unfold pairCert <;> ring

private theorem linear_at_root {R : Type} [CommRing R] (x : Fin 3 → R) (j : Fin 3) :
    rowTail x-2*rowLead x*x j =
      (x j-x (next j))*(x j-x (prev j))*(x (next j)+x (prev j)-2*x j) := by
  rcases three_cases j with rfl | rfl | rfl <;>
    simp only [next_zero,next_one,next_two,prev_zero,prev_one,prev_two,rowTail,rowLead] <;> ring

/-- Evaluation at every actual root retains its two incident ordinary
steps, before any choice of auxiliary column or any division. -/
theorem evaluated_factor {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) :
    evaluate g i j =
      (g i j-g i (next j))*(g i j-g i (prev j))*
      (g i (next j)+g i (prev j)-2*g i j)*
      ((rowTail (g i))^2+rowTail (g i)*(2*rowLead (g i)*g i j)+(2*rowLead (g i)*g i j)^2) := by
  rw [←linear_at_root (g i) j]
  unfold evaluate weight
  ring

theorem evaluate_translate {R : Type} [CommRing R] {g : Grid R} (h : Additive g)
    (i j : Fin 3) : evaluate g i j=evaluate g i 0-8*weight g i*(g 0 j^3-g 0 0^3) := by
  unfold evaluate
  linear_combination -8*weight g i*h i j

theorem pair_any_column {R : Type} [CommRing R] {g : Grid R} (h : Additive g)
    (i k j : Fin 3) :
    weight g i*evaluate g k j-weight g k*evaluate g i j=pairCert g i k := by
  rw [evaluate_translate h i j,evaluate_translate h k j]
  unfold pairCert
  ring

def evaluatedMinor {R : Type} [CommRing R] (g : Grid R) (i k j l : Fin 3) : R :=
  evaluate g i j*evaluate g k l-evaluate g i l*evaluate g k j

/-- All two-by-two minors of the nine evaluations use precisely the
original certificate and a single transverse cube gap. -/
theorem minor_factors {R : Type} [CommRing R] {g : Grid R} (h : Additive g)
    (i k j l : Fin 3) :
    evaluatedMinor g i k j l=8*(g 0 l^3-g 0 j^3)*pairCert g i k := by
  unfold evaluatedMinor
  rw [evaluate_translate h i j,evaluate_translate h k l,evaluate_translate h i l,
    evaluate_translate h k j]
  unfold pairCert
  ring

theorem determinant_zero {R : Type} [CommRing R] {g : Grid R} (h : Additive g) :
    (Matrix.of (evaluate g)).det=0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  rw [evaluate_translate h 0 1,evaluate_translate h 1 1,evaluate_translate h 2 1,
    evaluate_translate h 0 2,evaluate_translate h 1 2,evaluate_translate h 2 2]
  ring

theorem grid_additive {g : Grid ℤ} (hg : SortedRootGrid g) : Additive g :=
  hg.2.2.2.2

#print axioms WholeSquareTranslateSubresultant.grid_pair
#print axioms certificate_eq
#print axioms matched_divides
#print axioms cycle
#print axioms evaluated_factor
#print axioms evaluate_translate
#print axioms pair_any_column
#print axioms minor_factors
#print axioms determinant_zero
#print axioms grid_additive

end OMA.SemiMagicCubes.WholeSquareTranslateThree
