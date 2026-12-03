import WholeSquareRarityHeronCofactor
import WholeSquareDeterminantPaid
import WholeSquareAllSplitLocal

/-! The two entrywise Heron factors have full rank on the full cube cover.
The determinant budgets below retain the exact uncharged part. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityHeronFactors

open ResearchClaims (Grid SortedRootGrid)
open WholeSquareRarityHeronCofactor
open WholeSquareHeronPencil (middle)
open WholeSquareMixedMinor (minor m)
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquareDoubleLineCofactorAspect (afterInert)
abbrev F3 := Fin 3

def normGrid {R : Type} [CommRing R] (g : Grid R) : Grid R :=
  fun i j => rowPair g i j ^ 2 + rowPair g i j * colPair g i j + colPair g i j ^ 2

def normDet {R : Type} [CommRing R] (g : Grid R) : R := (Matrix.of (normGrid g)).det

private def vandermonde {R : Type} [CommRing R] (x : F3 → R) : R :=
  (x 1-x 0)*(x 2-x 0)*(x 2-x 1)

/-- Restoring the shared root to the two factors gives a determinant zero
and a Vandermonde product on every root array. -/
theorem restored_determinants {R : Type} [CommRing R] (g : Grid R) :
    let r := fun i => WholeSquareHeronPencil.prod3 (g i)
    let c := fun j => WholeSquareHeronPencil.prod3 (fun i => g i j)
    (Matrix.of (fun i j => g i j * reading g i j)).det = 0 ∧
      (Matrix.of (fun i j => g i j ^ 2 * normGrid g i j)).det =
        -vandermonde r * vandermonde c := by
  intro r c
  have hr (i j : F3) : g i j * rowPair g i j = r i := by
    fin_cases j <;> simp [r,rowPair,firstOther,secondOther,WholeSquareHeronPencil.prod3] <;> ring
  have hc (i j : F3) : g i j * colPair g i j = c j := by
    fin_cases i <;> simp [c,colPair,firstOther,secondOther,WholeSquareHeronPencil.prod3] <;> ring
  have a (i j : F3) : g i j * reading g i j = r i - c j := by
    rw [reading,mul_sub,hr,hc]
  have n (i j : F3) : g i j^2 * normGrid g i j = r i^2+r i*c j+c j^2 := by
    rw [←hr i j,←hc i j,normGrid]
    ring
  constructor
  · simp only [Matrix.det_fin_three,Matrix.of_apply,a]
    ring
  · simp only [Matrix.det_fin_three,Matrix.of_apply,n,vandermonde]
    ring

section Phase

variable {F : Type} [Field F]

/-- Row-scaled Fourier matrix, with cubed values constant along each row. -/
def phase (w t : F) : Grid F :=
  ![![1, 1, 1], ![1, w, w^2], ![t, t*w^2, t*w]]

private theorem phase_cubes (w t : F) (w3 : w^3=1) (i j : F3) :
    (phase w t i j)^3 = (![1,1,t^3] : F3 → F) i := by
  have w6 : (w^2)^3=1 := by rw [←pow_mul, show (2:ℕ)*3=3*2 by decide, pow_mul,w3,one_pow]
  fin_cases i <;> fin_cases j <;> simp [phase,w3,w6,mul_pow]

private theorem det_scaled (a b c w : F) (w3 : w^3=1) :
    (Matrix.of (![![a,a,a],![b,b*w,b*w^2],![c,c*w^2,c*w]] : Grid F)).det =
      3*a*b*c*w*(w-1) := by
  simp [Matrix.det_fin_three]
  linear_combination -(a*b*c*w)*w3

private theorem phase_data (w t : F) (w3 : w^3=1) :
    (Matrix.of (phase w t)).det = 3*t*w*(w-1) ∧
    minor (phase w t) = 3*t*w*(w-1) ∧
    readingDet (phase w t) = 3*w^2*(w^2-1)*(1-t)^2*(t^2-1) ∧
    normDet (phase w t) = 3*w*(w-1)*(1+t+t^2)^2*(t^4+t^2+1) := by
  have w4 : w^2*w^2=w := by
    calc
      w^2*w^2=w^3*w := by ring
      _=w := by rw [w3,one_mul]
  have w4' : (w^2)^2=w := by rw [pow_two,w4]
  have w4pow : w^4=w := by rw [show (4:ℕ)=3+1 by decide,pow_add,w3,one_mul,pow_one]
  have w6 : (w^2)^3=1 := by
    rw [←pow_mul, show (2:ℕ)*3=3*2 by decide,pow_mul,w3,one_pow]
  have row : rowPair (phase w t) =
      (![![1,1,1],![1,w^2,w],![t^2,t^2*w,t^2*w^2]] : Grid F) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowPair,firstOther,secondOther,phase] <;> ring_nf <;> simp [w3]
  have col : colPair (phase w t) =
      (![![t,t,t],![t,t*w^2,t*w],![1,w,w^2]] : Grid F) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [colPair,firstOther,secondOther,phase] <;> ring_nf <;> simp [w3]
  let a := 1-t
  let b := t^2-1
  let c := 1+t+t^2
  let d := t^4+t^2+1
  have ra : reading (phase w t) =
      (![![a,a,a],![a,a*w^2,a*w],![b,b*w,b*w^2]] : Grid F) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [reading,row,col,a,b] <;> ring
  have rn : normGrid (phase w t) =
      (![![c,c,c],![c,c*w,c*w^2],![d,d*w^2,d*w]] : Grid F) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [normGrid,row,col,c,d] <;>
      ring_nf <;> simp [w4pow]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [phase] using det_scaled 1 1 t w w3
  · simp [minor,m, phase]
    linear_combination -(t*w)*w3
  · rw [readingDet,ra]
    have det := det_scaled a a b (w^2) w6
    rw [w4'] at det
    rw [det]
    simp only [a,b]
    ring
  · rw [normDet,rn,det_scaled c c d w w3]
    simp only [c,d]
    ring

theorem phase_units (w t : F) (w3 : w^3=1) (w1 : w≠1) (c3 : (3:F)≠0)
    (t0 : t≠0) (t6 : t^6≠1) :
    (Matrix.of (phase w t)).det ≠ 0 ∧ minor (phase w t) ≠ 0 ∧
    readingDet (phase w t) ≠ 0 ∧ normDet (phase w t) ≠ 0 := by
  have w0 : w≠0 := by rintro rfl; norm_num at w3
  have w2 : w^2≠1 := by intro h; apply w1; rw [←w3,pow_succ,h,one_mul]
  have t2 : t^2≠1 := by
    intro h
    apply t6
    rw [show (6:ℕ)=2*3 by decide,pow_mul,h,one_pow]
  have t1 : t≠1 := by rintro rfl; exact t6 (by simp)
  have f : 1+t+t^2≠0 := by
    intro h
    have e : t^3=1 := by linear_combination (t-1)*h
    apply t6
    rw [show (6:ℕ)=3*2 by decide,pow_mul,e,one_pow]
  have f' : t^4+t^2+1≠0 := by
    intro h
    exact t6 (by linear_combination (t^2-1)*h)
  obtain ⟨hd,hk,ha,hn⟩ := phase_data w t w3
  have d : 3*t*w*(w-1)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero c3 t0) w0) (sub_ne_zero.mpr w1)
  rw [hd,hk,ha,hn]
  refine ⟨d,d,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero c3 (pow_ne_zero 2 w0)) (sub_ne_zero.mpr w2))
      (pow_ne_zero 2 (sub_ne_zero.mpr t1.symm))) (sub_ne_zero.mpr t2)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c3 w0)
      (sub_ne_zero.mpr w1)) (pow_ne_zero 2 f)) f'

/-- The asserted determinant vanishings fail on the actual nine-cube
equations, with all four determinants nonzero at the same point. -/
theorem nine_cube_specialization (w t : F) (w3 : w^3=1) (w1 : w≠1)
    (c3 : (3:F)≠0) (t0 : t≠0) (t6 : t^6≠1) :
    ∃ (g : Grid F) (p q : F3 → F),
      (∀ i j, g i j^3=p i-q j) ∧ (Matrix.of g).det ≠ 0 ∧ minor g ≠ 0 ∧
      readingDet g ≠ 0 ∧ normDet g ≠ 0 :=
  ⟨phase w t, ![1,1,t^3], fun _ => 0, fun i j => by simpa using phase_cubes w t w3 i j,
    phase_units w t w3 w1 c3 t0 t6⟩

private theorem phase_agreements (w t : F) (w3 : w^3=1) (w1 : w≠1)
    (t0 : t≠0) (t3 : t^3≠1) :
    (∀ i k j, i ≠ k → phase w t i j = phase w t k j → j = 0) ∧
    ∀ i j l, j ≠ l → phase w t i j = phase w t i l → i = 0 := by
  have w0 : w≠0 := by rintro rfl; norm_num at w3
  have w2 : w^2≠1 := by intro h; apply w1; rw [←w3,pow_succ,h,one_mul]
  have we : w^2≠w := by
    intro h
    apply w1
    apply mul_right_cancel₀ w0
    simpa [pow_two] using h
  constructor
  · intro i k j hk h
    have v := congrArg (fun z : F => z^3) h
    simp only [phase_cubes w t w3] at v
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp_all [phase,Ne.symm t3,Ne.symm w1,Ne.symm w2]
  · intro i j l hl h
    have a : Function.Injective (![1,w,w^2] : F3 → F) := by
      intro j l
      fin_cases j <;> fin_cases l <;> simp [w1,w2,we,Ne.symm w1,Ne.symm w2,Ne.symm we]
    have b : Function.Injective (![1,w^2,w] : F3 → F) := by
      intro j l
      fin_cases j <;> fin_cases l <;> simp [w1,w2,we,Ne.symm w1,Ne.symm w2,Ne.symm we]
    fin_cases i
    · rfl
    · exact (hl (a h)).elim
    · have row (j : F3) : phase w t 2 j = t * (![1,w^2,w] : F3 → F) j := by
        fin_cases j <;> simp [phase]
      change phase w t 2 j = phase w t 2 l at h
      rw [row,row] at h
      exact (hl (b (mul_left_cancel₀ t0 h))).elim

end Phase

section Local

/-- Integer values used to prescribe the p-adic cube equations. The column
gaps have arbitrary depth while the row offsets stay fixed. -/
def splitValues (p s : ℕ) (i j : F3) : ℤ :=
  (![1,1+(p:ℤ),8+2*(p:ℤ)] : F3 → ℤ) i + (p:ℤ)^s*(j.val:ℤ)

theorem split_gap_product (p s : ℕ) :
    let X := splitValues p s
    (X 1 0-X 0 0)*(X 2 0-X 0 0)*(X 2 0-X 1 0)*
      ((X 0 1-X 0 0)*(X 0 2-X 0 0)*(X 0 2-X 0 1)) =
      (p:ℤ)^(3*s+1) * (2*(7+2*(p:ℤ))*(7+(p:ℤ))) := by
  simp [splitValues,pow_add,pow_mul, mul_comm 3 s]
  ring

theorem split_gap_depth {p s : ℕ} [hp : Fact p.Prime] (p13 : 13 ≤ p) :
    let X := splitValues p s
    padicValInt p ((X 1 0-X 0 0)*(X 2 0-X 0 0)*(X 2 0-X 1 0)*
      ((X 0 1-X 0 0)*(X 0 2-X 0 0)*(X 0 2-X 0 1))) = 3*s+1 := by
  let U := 2*(7+2*(p:ℤ))*(7+(p:ℤ))
  have cast_ne (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 :=
    fun h => (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have hU : ¬ (p:ℤ) ∣ U := by
    intro h
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mpr h
    have un : (U : ZMod p) = (2:ZMod p)*7*7 := by push_cast [U]; simp
    rw [un] at v
    exact (mul_ne_zero (mul_ne_zero (cast_ne 2 (by decide) (by omega))
      (cast_ne 7 (by decide) (by omega))) (cast_ne 7 (by decide) (by omega))) v
  have p₀ : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have U₀ : U ≠ 0 := by intro h; exact hU (by rw [h]; exact dvd_zero _)
  change padicValInt p _ = _
  rw [split_gap_product p s]
  change padicValInt p ((p:ℤ)^(3*s+1)*U) = _
  rw [padicValInt.mul (pow_ne_zero _ p₀) U₀,
    WholeSquareBlackboard.padicValInt_pow p₀,padicValInt_self,
    padicValInt.eq_zero_of_not_dvd hU,mul_one,add_zero]

theorem split_lift {p s : ℕ} [hp : Fact p.Prime] (hsplit : p % 3=1)
    (p13 : 13 ≤ p) (s0 : 0 < s) :
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3=(splitValues p s i j : ℤ_[p])) ∧
      (∀ i j, PadicInt.toZMod (g i j) ≠ 0) ∧
      PadicInt.toZMod (Matrix.of g).det ≠ 0 ∧ PadicInt.toZMod (minor g) ≠ 0 ∧
      PadicInt.toZMod (readingDet g) ≠ 0 ∧ PadicInt.toZMod (normDet g) ≠ 0 ∧
      (∀ i k j, i ≠ k → PadicInt.toZMod (g i j) = PadicInt.toZMod (g k j) → j = 0) ∧
      ∀ i j l, j ≠ l → PadicInt.toZMod (g i j) = PadicInt.toZMod (g i l) → i = 0 := by
  obtain ⟨w,w3,w1⟩ := WholeSquareAllSplitLocal.exists_phase hsplit
  have cast_ne (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 :=
    fun h => (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have c2 : (2 : ZMod p) ≠ 0 := cast_ne 2 (by decide) (by omega)
  have c3 : (3 : ZMod p) ≠ 0 := cast_ne 3 (by decide) (by omega)
  have c7 : (7 : ZMod p) ≠ 0 := cast_ne 7 (by decide) (by omega)
  have c6 : (2 : ZMod p)^6 ≠ 1 := by
    intro h
    exact (mul_ne_zero (pow_ne_zero 2 c3) c7) (by linear_combination h)
  have c₃ : (2 : ZMod p)^3 ≠ 1 := by
    intro h
    exact c7 (by linear_combination h)
  have phaseNonzero (i j : F3) : phase w 2 i j ≠ 0 := by
    intro h
    have e := phase_cubes w (2:ZMod p) w3 i j
    rw [h,zero_pow (by decide : 3 ≠ 0)] at e
    fin_cases i <;> simp at e
    exact pow_ne_zero 3 c2 e.symm
  have step (i j : F3) :
      ∃ x : ℤ_[p], x^3=(splitValues p s i j : ℤ_[p]) ∧
        PadicInt.toZMod x=phase w 2 i j := by
    let B : ℤ := (phase w 2 i j).val
    have b : (B : ZMod p)=phase w 2 i j := by simp [B]
    have v : (splitValues p s i j : ZMod p)=(phase w 2 i j)^3 := by
      rw [phase_cubes w 2 w3]
      fin_cases i <;> simp [splitValues, s0.ne']
      all_goals norm_num
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near
      (p := p) (u := splitValues p s i j) (A := B)
      (by push_cast; rw [b]; exact mul_ne_zero c3 (pow_ne_zero 2 (phaseNonzero i j)))
      (by push_cast; rw [b,v,sub_self])
    exact ⟨x,hx,b ▸ hr⟩
  choose g gc gr using step
  obtain ⟨dn,kn,an,nn⟩ := phase_units w 2 w3 w1 c3 c2 c6
  obtain ⟨ra,ca⟩ := phase_agreements w 2 w3 w1 c2 c₃
  refine ⟨g,gc,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j h
    exact phaseNonzero i j (gr i j ▸ h)
  · simpa only [Matrix.det_fin_three, Matrix.of_apply, map_add, map_sub, map_mul, gr] using dn
  · simpa only [minor,m,map_add,map_sub,map_mul,gr] using kn
  · simpa only [readingDet,Matrix.det_fin_three,Matrix.of_apply,reading,rowPair,colPair,
      map_add,map_sub,map_mul,gr] using an
  · simpa only [normDet,Matrix.det_fin_three,Matrix.of_apply,normGrid,rowPair,colPair,
      map_add,map_sub,map_mul,map_pow,gr] using nn
  · intro i k j h e
    exact ra i k j h (by simpa only [gr] using e)
  · intro i j l h e
    exact ca i j l h (by simpa only [gr] using e)

end Local

section Kernel

variable {R : Type} [CommRing R] [IsDomain R]

def dot (x z : F3 → R) : R := x 0*z 0 + x 1*z 1 + x 2*z 2
def sum (z : F3 → R) : R := z 0 + z 1 + z 2

theorem right_kernel {p q z : F3 → R} (hS : WholeSquareHeronPencil.slope p q ≠ 0)
    (hp : p 0 ≠ p 1) :
    (∀ i, dot (reading (fun i j => p i-q j) i) z = 0) ↔
      sum z = 0 ∧ dot q z = 0 := by
  let S := WholeSquareHeronPencil.slope p q
  have entry (i : F3) :
      dot (reading (fun i j => p i-q j) i) z =
        (S*p i-middle p q)*sum z + S*dot q z := by
    simp only [dot, sum, reading_additive, S]
    ring
  simp only [entry]
  constructor
  · intro h
    have a : (S*(p 0-p 1))*sum z = 0 := by linear_combination h 0 - h 1
    have hz := (mul_eq_zero.mp a).resolve_left (mul_ne_zero hS (sub_ne_zero.mpr hp))
    have b : S*dot q z = 0 := by simpa [hz] using h 0
    exact ⟨hz, (mul_eq_zero.mp b).resolve_left hS⟩
  · rintro ⟨a,b⟩ i
    simp [a,b]

/-- Adjacent gaps after their common content has been removed. The Bézout
identity is available for any primitive pair. -/
theorem primitive_kernel_from_gaps {a b x y : ℤ} (h : a*x+b*y=1) (z : F3 → ℤ) :
    (sum z=0 ∧ a*z 0=b*z 2) ↔
    ∃ k : ℤ, z 0=k*b ∧ z 1= -k*(a+b) ∧ z 2=k*a := by
  constructor
  · rintro ⟨hz,e⟩
    let k := x*z 2+y*z 0
    have z0 : z 0=k*b := by dsimp [k]; linear_combination x*e - z 0*h
    have z2 : z 2=k*a := by dsimp [k]; linear_combination -y*e - z 2*h
    refine ⟨k,z0,?_,z2⟩
    unfold sum at hz
    linear_combination hz-z0-z2
  · rintro ⟨k,h0,h1,h2⟩
    unfold sum
    rw [h0,h1,h2]
    exact ⟨by ring, by ring⟩

theorem entry_divisors (p q : F3 → ℤ) (k : ℤ) :
    (∀ i j, k ∣ reading (fun i j => p i-q j) i j) ↔
    (k ∣ reading (fun i j => p i-q j) 0 0) ∧
      (∀ i, k ∣ WholeSquareHeronPencil.slope p q*(p i-p 0)) ∧
      (∀ j, k ∣ WholeSquareHeronPencil.slope p q*(q j-q 0)) := by
  let H := reading (fun i j => p i-q j)
  let S := WholeSquareHeronPencil.slope p q
  have row (i : F3) : H i 0-H 0 0 = S*(p i-p 0) := by
    simp only [H,S,reading_additive]; ring
  have col (j : F3) : H 0 j-H 0 0 = S*(q j-q 0) := by
    simp only [H,S,reading_additive]; ring
  change (∀ i j, k ∣ H i j) ↔ (k ∣ H 0 0) ∧
    (∀ i, k ∣ S*(p i-p 0)) ∧ (∀ j, k ∣ S*(q j-q 0))
  constructor
  · intro h
    exact ⟨h 0 0, fun i => row i ▸ dvd_sub (h i 0) (h 0 0),
      fun j => col j ▸ dvd_sub (h 0 j) (h 0 0)⟩
  · rintro ⟨hb,hr,hc⟩ i j
    have e : H i j=H 0 0+S*(p i-p 0)+S*(q j-q 0) := by
      simp only [H,S,reading_additive]; ring
    rw [e]
    exact dvd_add (dvd_add hb (hr i)) (hc j)

/-- The two null directions of the lifted value model do not grow with s. -/
theorem split_kernel_directions (p s : ℕ) :
    (∀ i, dot (reading (splitValues p s) i) ![1,-2,1] = 0) ∧
    (∀ j, dot (fun i => reading (splitValues p s) i j)
      ![7+(p:ℤ),-(7+2*(p:ℤ)),(p:ℤ)] = 0) := by
  let a : F3 → ℤ := ![1,1+(p:ℤ),8+2*(p:ℤ)]
  let b : F3 → ℤ := fun j => -((p:ℤ)^s*(j.val:ℤ))
  have x : splitValues p s = fun i j => a i-b j := by
    funext i j
    simp [splitValues,a,b]
  rw [x]
  constructor
  · intro i
    simp only [dot,reading_additive]
    simp [b]
    ring
  · intro j
    simp only [dot,reading_additive]
    simp [a]
    ring

end Kernel

section Height

private theorem det_interval (X : Grid ℤ) {W : ℤ} (w : 0 ≤ W)
    (h : ∀ i j, |X i j| ≤ W) : |(Matrix.of X).det| ≤ 6*W^3 := by
  have term (a b c d e f : F3) :
      -(W^3) ≤ X a b*X c d*X e f ∧ X a b*X c d*X e f≤ W^3 := by
    apply abs_le.mp
    rw [abs_mul, abs_mul, pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul (h a b) (h c d) (abs_nonneg _) w) (h e f)
      (abs_nonneg _) (mul_nonneg w w)
  simp only [Matrix.det_fin_three, Matrix.of_apply, abs_le]
  obtain ⟨l₁,u₁⟩ := term 0 0 1 1 2 2
  obtain ⟨l₂,u₂⟩ := term 0 1 1 2 2 0
  obtain ⟨l₃,u₃⟩ := term 0 2 1 0 2 1
  obtain ⟨l₄,u₄⟩ := term 0 0 1 2 2 1
  obtain ⟨l₅,u₅⟩ := term 0 1 1 0 2 2
  obtain ⟨l₆,u₆⟩ := term 0 2 1 1 2 0
  constructor <;> nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃,l₄,u₄,l₅,u₅,l₆,u₆]

private theorem det_nonnegative_interval (X : Grid ℤ) {W : ℤ} (w : 0 ≤ W)
    (h : ∀ i j, 0 ≤ X i j ∧ X i j ≤ W) : |(Matrix.of X).det| ≤ 3*W^3 := by
  have term (a b c d e f : F3) :
      0 ≤ X a b*X c d*X e f ∧ X a b*X c d*X e f≤ W^3 := by
    obtain ⟨a₀,a₁⟩ := h a b
    obtain ⟨b₀,b₁⟩ := h c d
    obtain ⟨c₀,c₁⟩ := h e f
    refine ⟨mul_nonneg (mul_nonneg a₀ b₀) c₀, ?_⟩
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul a₁ b₁ b₀ w) c₁ c₀ (mul_nonneg w w)
  simp only [Matrix.det_fin_three, Matrix.of_apply, abs_le]
  obtain ⟨l₁,u₁⟩ := term 0 0 1 1 2 2
  obtain ⟨l₂,u₂⟩ := term 0 1 1 2 2 0
  obtain ⟨l₃,u₃⟩ := term 0 2 1 0 2 1
  obtain ⟨l₄,u₄⟩ := term 0 0 1 2 2 1
  obtain ⟨l₅,u₅⟩ := term 0 1 1 0 2 2
  obtain ⟨l₆,u₆⟩ := term 0 2 1 1 2 0
  constructor <;> nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃,l₄,u₄,l₅,u₅,l₆,u₆]

theorem factor_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    |readingDet g| ≤ 6*(g 2 2^2-g 0 0^2)^3 ∧ |normDet g| ≤ 81*g 2 2^12 := by
  let Z := g 2 2
  let L := g 0 0
  have span (i j : F3) : L ≤ g i j ∧ g i j ≤ Z := by
    exact ⟨((hg.2.2.2.1 0).monotone (Fin.zero_le i)).trans
      ((hg.2.2.1 i).monotone (Fin.zero_le j)),
      ((hg.2.2.1 i).monotone (show j ≤ 2 from Fin.le_last j)).trans
        ((hg.2.2.2.1 2).monotone (show i ≤ 2 from Fin.le_last i))⟩
  have L₀ : 0 ≤ L := (hg.2.1 0 0).le
  have Z₀ : 0 ≤ Z := (hg.2.1 2 2).le
  have pair (i j k l : F3) : L^2 ≤ g i j*g k l ∧ g i j*g k l ≤ Z^2 := by
    rw [pow_two,pow_two]
    exact ⟨mul_le_mul (span i j).1 (span k l).1 L₀ (hg.2.1 i j).le,
      mul_le_mul (span i j).2 (span k l).2 (hg.2.1 k l).le Z₀⟩
  have W₀ : 0 ≤ Z^2-L^2 := sub_nonneg.mpr (pow_le_pow_left₀ L₀ (span 0 0).2 2)
  constructor
  · apply det_interval _ W₀
    intro i j
    have u := pair i (firstOther j) i (secondOther j)
    have v := pair (firstOther i) j (secondOther i) j
    unfold reading rowPair colPair
    exact abs_le.mpr ⟨by linarith only [u.1,v.2], by linarith only [u.2,v.1]⟩
  · have H : ∀ i j, 0 ≤ normGrid g i j ∧ normGrid g i j ≤ 3*Z^4 := by
      intro i j
      let u := rowPair g i j
      let v := colPair g i j
      have up : L^2 ≤ u ∧ u ≤ Z^2 := pair i (firstOther j) i (secondOther j)
      have vp : L^2 ≤ v ∧ v ≤ Z^2 := pair (firstOther i) j (secondOther i) j
      have u₀ := (sq_nonneg L).trans up.1
      have v₀ := (sq_nonneg L).trans vp.1
      change 0 ≤ u^2+u*v+v^2 ∧ u^2+u*v+v^2 ≤ 3*Z^4
      exact ⟨by positivity, by
        nlinarith only [pow_le_pow_left₀ u₀ up.2 2, pow_le_pow_left₀ v₀ vp.2 2,
          mul_le_mul up.2 vp.2 v₀ (sq_nonneg Z)]⟩
    calc
      |normDet g| ≤ 3*(3*Z^4)^3 := det_nonnegative_interval _ (by positivity) H
      _ = 81*Z^12 := by ring

open WholeSquareGapRemainder (remainder)

/-- Exact clipping of an arbitrary determinant charge with a positive carrier.
The multiplier is the full quotient by the paid gcd. -/
theorem conditional_charge {A M B : ℤ} (a : 0 < A) (m₀ : 0 < M) (h : M ≤ B) :
    A ≤ B * remainder A M := by
  let C : ℤ := Int.gcd A M
  have cg : C ∣ A := Int.gcd_dvd_left _ _
  have dg : C ∣ M := Int.gcd_dvd_right _ _
  have r₀ : 0 ≤ remainder A M := Int.ediv_nonneg a.le (Int.natCast_nonneg _)
  calc
    A = C * remainder A M := (Int.mul_ediv_cancel' cg).symm
    _ ≤ B * remainder A M := mul_le_mul_of_nonneg_right ((Int.le_of_dvd m₀ dg).trans h) r₀

theorem charge_depth {p : ℕ} [hp : Fact p.Prime] {A M : ℤ}
    (a : 0 < A) (m₀ : M ≠ 0) :
    padicValInt p (remainder A M) = padicValInt p A - padicValInt p M := by
  have rwN : remainder A M = ((A.natAbs / A.natAbs.gcd M.natAbs : ℕ) : ℤ) := by
    unfold remainder
    change A / (A.natAbs.gcd M.natAbs : ℤ) = _
    calc
      _ = (A.natAbs : ℤ) / (A.natAbs.gcd M.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg a.le]
      _ = _ := by norm_cast
  rw [rwN, padicValInt.of_nat, ← Nat.factorization_def _ hp.out,
    Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr a.ne') (Int.natAbs_ne_zero.mpr m₀),
    Finsupp.inf_apply, WholeSquarePhasePartition.factorization_natAbs,
    WholeSquarePhasePartition.factorization_natAbs]
  omega

def jointlyCharged (g : Grid ℤ) : ℤ := |readingDet g|^2 * |normDet g|

theorem pooled_width {g : Grid ℤ} (hg : SortedRootGrid g)
    {F : Finset ℕ} (h : 0 < jointlyCharged g) :
    let E := afterInert g F
    E^8 ≤ 2916*(g 2 2^2-g 0 0^2)^6*g 2 2^12 * remainder (E^8) (jointlyCharged g) := by
  obtain ⟨a,n⟩ := factor_height hg
  have upper : jointlyCharged g ≤ 2916*(g 2 2^2-g 0 0^2)^6*g 2 2^12 := by
    unfold jointlyCharged
    calc
      _ ≤ (6*(g 2 2^2-g 0 0^2)^3)^2*(81*g 2 2^12) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a 2) n (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  exact conditional_charge (pow_pos (WholeSquareUncreditedGap.Q_pos hg F) 8) h upper

theorem pooled_inequality {g : Grid ℤ} (hg : SortedRootGrid g)
    {F : Finset ℕ} (h : 0 < jointlyCharged g) :
    let E := afterInert g F
    E^8 ≤ 2916*g 2 2^24 * remainder (E^8) (jointlyCharged g) := by
  dsimp only
  have Zp := hg.2.1 2 2
  obtain ⟨a,n⟩ := factor_height hg
  have a' : |readingDet g| ≤ 6*g 2 2^6 := by
    calc
      _ ≤ 6*(g 2 2^2-g 0 0^2)^3 := a
      _ ≤ 6*(g 2 2^2)^3 := by
        apply mul_le_mul_of_nonneg_left _ (by decide)
        apply pow_le_pow_left₀ _ (sub_le_self _ (sq_nonneg _)) 3
        exact sub_nonneg.mpr (pow_le_pow_left₀ (hg.2.1 0 0).le
          (((hg.2.2.2.1 0).monotone (by decide : (0:F3)≤2)).trans
            ((hg.2.2.1 2).monotone (by decide : (0:F3)≤2))) 2)
      _ = _ := by ring
  have upper : jointlyCharged g ≤ 2916*g 2 2^24 := by
    unfold jointlyCharged
    calc
      _ ≤ (6*g 2 2^6)^2*(81*g 2 2^12) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a' 2) n (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  exact conditional_charge (pow_pos (WholeSquareUncreditedGap.Q_pos hg F) 8) h upper

theorem paid_floor_for_pool {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {F : Finset ℕ} (hF : Eligible g F)
    (h : 0 < jointlyCharged g) :
    (4*g 2 2*WholeSquareDeterminantPaid.unused g)^8 <
      2916*remainder ((afterInert g F)^8) (jointlyCharged g) := by
  let Z := g 2 2
  let N := WholeSquareDeterminantPaid.unused g
  have Zp : 0 < Z := hg.2.1 2 2
  have N₀ : 0 ≤ N := by
    unfold N WholeSquareDeterminantPaid.unused WholeSquarePhasePartition.determinantProduct
    exact Int.ediv_nonneg (mul_nonneg (RootDeterminant.det_pos_int hg).le
      (WholeSquareMixedMinor.minor_pos_int hg).le) (Int.natCast_nonneg _)
  have low := pow_lt_pow_left₀ (WholeSquareDeterminantPaid.quartic_unused hg prim hF)
    (by change 0 ≤ 4*Z^4*N; positivity) (by decide : 8 ≠ 0)
  have cmp := low.trans_le (pooled_inequality hg (F := F) h)
  apply lt_of_mul_lt_mul_left (a := Z^24) _ (pow_nonneg Zp.le 24)
  calc
    _ = (4*Z^4*N)^8 := by ring
    _ < 2916*Z^24 * remainder ((afterInert g F)^8) (jointlyCharged g) := cmp
    _ = _ := by ring

/-- On a primitive physical grid at least one prime power of E^8 is
missing from the two determinants, whenever their product is nonzero. -/
theorem pooled_remainder_gt_one {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {F : Finset ℕ} (hF : Eligible g F)
    (h : 0 < jointlyCharged g) :
    1 < remainder ((afterInert g F)^8) (jointlyCharged g) := by
  let Z := g 2 2
  have Zp : 0 < Z := hg.2.1 2 2
  have z1 : 1 ≤ Z := by omega
  have low := pow_lt_pow_left₀ (WholeSquareQuarticCofactor.quartic_floor hg prim hF)
    (by change 0 ≤ 4*Z^4; positivity) (by decide : 8 ≠ 0)
  have cmp := low.trans_le (pooled_inequality hg (F := F) h)
  have c : (4*Z)^8 < 2916*remainder ((afterInert g F)^8) (jointlyCharged g) := by
    apply lt_of_mul_lt_mul_left (a := Z^24) _ (pow_nonneg Zp.le 24)
    calc
      _ = (4*Z^4)^8 := by ring
      _ < 2916*Z^24 * remainder ((afterInert g F)^8) (jointlyCharged g) := cmp
      _ = _ := by ring
  have z := pow_le_pow_left₀ (by decide : (4:ℤ)≥0) (show 4 ≤ 4*Z by omega) 8
  norm_num at z
  omega

end Height

#print axioms restored_determinants
#print axioms phase_data
#print axioms phase_units
#print axioms nine_cube_specialization
#print axioms phase_agreements
#print axioms split_gap_product
#print axioms split_gap_depth
#print axioms split_lift
#print axioms right_kernel
#print axioms primitive_kernel_from_gaps
#print axioms entry_divisors
#print axioms split_kernel_directions
#print axioms factor_height
#print axioms conditional_charge
#print axioms charge_depth
#print axioms pooled_width
#print axioms pooled_inequality
#print axioms paid_floor_for_pool
#print axioms pooled_remainder_gt_one

end OMA.SemiMagicCubes.WholeSquareRarityHeronFactors
