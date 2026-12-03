import WholeSquareCyclicTest

/-! Integral normalized arrays with unbounded cycles and exact factorization
of all nine complementary minors. The cube-weighted lift fails. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclicControl

open ResearchClaims PrimitiveRoots WholeSquareCanonicalFibres
open WholeSquareCyclicContent WholeSquareCyclicGrowth
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareCubicSlopeDet (three_cases next prev next_zero next_one next_two prev_zero prev_one prev_two)
open WholeSquareFaceNormCofactor (vertical horizontal diag anti)

def leftCoeff : ℤ := 7*141^3
def rightCoeff : ℤ := 208*74^3
def P : ℤ := 141*(2*rightCoeff-leftCoeff)
def Q : ℤ := 74*(rightCoeff-2*leftCoeff)
def W : ℤ := 67*(rightCoeff+leftCoeff)

def control (k : ℤ) : Grid ℤ :=
  ![![k*Q,k*W,k*P],![1,2,6],![1,1,1]]

theorem control_pos {k : ℤ} (kp : 0 < k) (i j : I) : 0 < control k i j := by
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    simp only [control,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
    first | decide | exact mul_pos kp (by norm_num [P,Q,W,leftCoeff,rightCoeff])

private theorem products (k : ℤ) :
    a (control k)=k*(2*Q) ∧ b (control k)=k*P ∧ c (control k)=k*(6*W) ∧
      x (control k)=k*W ∧ y (control k)=k*(6*Q) ∧ z (control k)=k*(2*P) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp [a,b,c,x,y,z,cycle,trGrid,control] <;> ring

theorem content_one (k : ℤ) : content (control k) = 1 := by
  have d := (content_iff (control k) (content (control k))).mp dvd_rfl 1 0 2 1 (by decide) (by decide)
  have e : (content (control k) : ℤ) ∣ (1 : ℤ) := by simpa [control] using d
  exact Nat.dvd_one.mp (Int.natCast_dvd.mp (show (content (control k) : ℤ) ∣ ((1:ℕ):ℤ) from e))

private theorem base_order : Comparisons (2*Q) P (6*W) W (6*Q) (2*P) := by
  norm_num [Comparisons,P,Q,W,leftCoeff,rightCoeff]

theorem unbounded_cycles {k : ℤ} (kp : 0 < k) :
    Comparisons (a (control k)) (b (control k)) (c (control k))
      (x (control k)) (y (control k)) (z (control k)) ∧
    (a (control k))^3+(b (control k))^3+(c (control k))^3 =
      (x (control k))^3+(y (control k))^3+(z (control k))^3 ∧
    k ≤ min (b (control k)) (c (control k)) := by
  obtain ⟨ea,eb,ec,ex,ey,ez⟩ := products k
  rw [ea,eb,ec,ex,ey,ez]
  refine ⟨?_,?_,?_⟩
  · simpa only [Comparisons,mul_pos_iff_of_pos_left kp,mul_lt_mul_iff_right₀ kp] using base_order
  · have eq : (2*Q)^3+P^3+(6*W)^3=W^3+(6*Q)^3+(2*P)^3 := by
      norm_num [P,Q,W,leftCoeff,rightCoeff]
    linear_combination k^3*eq
  · have one : (1:ℤ) ≤ P ∧ (1:ℤ) ≤ 6*W := by
      norm_num [P,W,leftCoeff,rightCoeff]
    exact le_min (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one.1 kp.le)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one.2 kp.le)

def S (k : ℤ) : I → ℤ :=
  ![1,k^3*((W^3-P^3)/208),k^3*((8*P^3-216*W^3)/208)]

def D : I → ℤ := ![208,-215,7]

theorem all_minor_factors (k : ℤ) (i j : I) :
    (anti (control k) i j)^3-(diag (control k) i j)^3 = S k i * D j := by
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    norm_num [anti,diag,control,S,D,P,Q,W,leftCoeff,rightCoeff,
      next_zero,next_one,next_two,prev_zero,prev_one,prev_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> ring

def alpha (k : ℤ) := k^3*((P^3-W^3)/208)
def beta (k : ℤ) := k^3*((216*W^3-8*P^3)/208)
def rho (k : ℤ) : I → ℤ := ![449*alpha k+2*beta k,449,2]
def gamma : I → ℤ := ![447,433,17]

/-- Every residual equation on both axes admits positive integer weights
before requiring the six weights to be cubes. -/
theorem linear_lift (k : ℤ) :
    (∀ i j, S k i*gamma j =
      rho k (next i)*(control k (prev i) j)^3 -
      rho k (prev i)*(control k (next i) j)^3) ∧
    (∀ i j, D j*rho k i =
      gamma (next j)*(control k i (prev j))^3 -
      gamma (prev j)*(control k i (next j))^3) := by
  constructor <;> intro i j <;>
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    norm_num [S,D,rho,gamma,alpha,beta,control,P,Q,W,leftCoeff,rightCoeff,
      next_zero,next_one,next_two,prev_zero,prev_one,prev_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem weights_pos {k : ℤ} (kp : 0 < k) :
    (∀ i, 0 < rho k i) ∧ (∀ j, 0 < gamma j) := by
  constructor
  · intro i
    rcases three_cases i with rfl | rfl | rfl
    · have eq : rho k 0 = k^3 * rho 1 0 := by
        norm_num [rho,alpha,beta,P,Q,W,leftCoeff,rightCoeff] <;> ring
      rw [eq]
      exact mul_pos (pow_pos kp 3) (by norm_num [rho,alpha,beta,P,Q,W,leftCoeff,rightCoeff])
    · change (0:ℤ) < 449
      norm_num
    · change (0:ℤ) < 2
      norm_num
  · intro j
    rcases three_cases j with rfl | rfl | rfl <;> norm_num [gamma,Matrix.cons_val_two]

theorem base_weights_coprime : ∀ i j : Sum I I, i ≠ j →
    (Sum.elim (rho 1) gamma i).natAbs.Coprime (Sum.elim (rho 1) gamma j).natAbs := by
  decide +kernel

def weightedValue (k : ℤ) (i j : I) : ℤ :=
  (rho k (next i)*rho k (prev i))*(gamma (next j)*gamma (prev j))*(control k i j)^3

theorem weighted_value_scale (k : ℤ) (i j : I) :
    weightedValue k i j = k^3*weightedValue 1 i j := by
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    norm_num [weightedValue,rho,gamma,alpha,beta,control,P,Q,W,leftCoeff,rightCoeff,
      next_zero,next_one,next_two,prev_zero,prev_one,prev_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> ring

private theorem weighted_base_gcd :
    (Finset.univ : Finset (I × I)).gcd (fun ij => (weightedValue 1 ij.1 ij.2).natAbs) = 1 := by
  decide +kernel

/-- The extra scalar is picked up by the primitiveness test on the
weighted cube values, even though the normalized opposite gcd is one. -/
theorem weighted_gcd (k : ℤ) :
    (Finset.univ : Finset (I × I)).gcd (fun ij => (weightedValue k ij.1 ij.2).natAbs) =
      k.natAbs^3 := by
  simp_rw [weighted_value_scale k,Int.natAbs_mul,Int.natAbs_pow]
  rw [Finset.gcd_mul_left,weighted_base_gcd,mul_one] <;> simp

/-- The two row-zero minors 208 and -215 force the vertical residual to
be one. The first weighted equation is then Fermat's cubic equation. -/
theorem no_lift {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (k : ℤ)
    (fac : ∀ i j, g i j = (scale g i * scale (WholeSquareCyclicContent.flip g) j)*control k i j) : False := by
  obtain ⟨s,es⟩ := gap_dvd hg prim 0
  have flip_prim : Primitive (WholeSquareCyclicContent.flip g) := fun p hp h => prim p hp (fun i j => h j i)
  have hdiv (j : I) : ((strip (WholeSquareCyclicContent.flip g) j : ℤ)*axis g)^3 ∣ horizontal g j := by
    change ((strip (WholeSquareCyclicContent.flip g) j : ℤ)*axis (WholeSquareCyclicContent.flip (WholeSquareCyclicContent.flip g)))^3 ∣ vertical (WholeSquareCyclicContent.flip g) j
    exact gap_dvd (g:=WholeSquareCyclicContent.flip g) (AxialSearch.transpose_grid hg) flip_prim j
  obtain ⟨d0,ed0⟩ := hdiv 0
  obtain ⟨d1,ed1⟩ := hdiv 1
  have f0 := residual_face hg 0 0 fac es ed0
  have f1 := residual_face hg 0 1 fac es ed1
  have u0 := all_minor_factors k 0 0
  have u1 := all_minor_factors k 0 1
  norm_num [S,D] at u0 u1
  have sd0 : s*d0=208 := by linarith only [f0,u0]
  have sd1 : s*d1= -215 := by linarith only [f1,u1]
  have one : s ∣ (1:ℤ) := ⟨92*d0+89*d1, by linear_combination -92*sd0 - 89*sd1⟩
  have colp : 0 < axis (WholeSquareCyclicContent.flip g) :=
    Finset.prod_pos fun i _ => by exact_mod_cast strip_pos (fun i j => hg.2.1 j i) i
  have rp : (0:ℤ) < strip g 0 := by exact_mod_cast strip_pos hg.2.1 0
  have vp : 0 < vertical g 0 := by
    unfold vertical
    rw [prev_zero,next_zero]
    exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
      (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2)))
  have sp := pos_of_mul_pos_right (es ▸ vp) (pow_pos (mul_pos rp colp) 3).le
  have se : s=1 := le_antisymm (Int.le_of_dvd (by decide) one) sp
  have gap := weighted_gap hg 0 0 fac es
  rw [se,mul_one] at gap
  change (strip (WholeSquareCyclicContent.flip g) 0 : ℤ)^3 =
    ((strip g 1 : ℤ)*1)^3-((strip g 2 : ℤ)*1)^3 at gap
  let m : ℤ := strip g 2
  let n : ℤ := strip (WholeSquareCyclicContent.flip g) 0
  let t : ℤ := strip g 1
  have mp : 0 < m := by dsimp [m]; exact_mod_cast strip_pos hg.2.1 2
  have np : 0 < n := by dsimp [n]; exact_mod_cast strip_pos (fun i j => hg.2.1 j i) 0
  have tp : 0 < t := by dsimp [t]; exact_mod_cast strip_pos hg.2.1 1
  have eq : m^3+n^3=t^3 := by
    dsimp only [m,n,t]
    linear_combination gap
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) (m:ℚ) (n:ℚ) (t:ℚ)
    (by exact_mod_cast mp.ne') (by exact_mod_cast np.ne') (by exact_mod_cast tp.ne')
  exact_mod_cast eq

#print axioms control_pos
#print axioms content_one
#print axioms unbounded_cycles
#print axioms all_minor_factors
#print axioms linear_lift
#print axioms weights_pos
#print axioms base_weights_coprime
#print axioms weighted_gcd
#print axioms no_lift
#print axioms fermatLastTheoremThree

end OMA.SemiMagicCubes.WholeSquareCyclicControl
