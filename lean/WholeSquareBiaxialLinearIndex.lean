import SixGapProduct
import RectangleQuotientRankDual
import RowPrimePatternControl
import WholeSquareFaceNormChartMinimum
import WholeSquareCubicCofactor

/-! Full-depth accounting for the two axes and their Eisenstein linear factors. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialLinearIndex

open SixGaps (Grid gap gapProduct transpose AdditiveCubes)
open RectangleQuotientRankDual
open scoped BigOperators

def axisProduct (g : Grid ℤ) : ℤ := ∏ i, gap g i

def realProduct (g : Grid ℤ) : ℤ :=
  ∏ i : Fin 3, ∏ j : Fin 3, (g (indexPair i).2 j - g (indexPair i).1 j)

def lineProduct (x y : Fin 3 → ℤ) : ℤ × ℤ :=
  zmul (zmul (y 0, -x 0) (y 1, -x 1)) (y 2, -x 2)

def eisensteinProduct (g : Grid ℤ) : ℤ × ℤ :=
  let f (i : Fin 3) := lineProduct (g (indexPair i).1) (g (indexPair i).2)
  zmul (zmul (f 0) (f 1)) (f 2)

theorem edge_factor (x y : ℤ) :
    (y - x) * znorm (y, -x) = y^3 - x^3 := by
  simp only [znorm]
  ring

theorem edge_factor_scaled (t x y : ℤ) :
    (t*y)^3-(t*x)^3 = t^3 * ((y-x) * znorm (y,-x)) := by
  rw [edge_factor]
  ring

theorem axis_trace {g : Grid ℤ} (hg : AdditiveCubes g) :
    axisProduct g ^ 3 = realProduct g * znorm (eisensteinProduct g) := by
  have diff (i j : Fin 3) :
      g (indexPair i).2 j ^ 3 - g (indexPair i).1 j ^ 3 = gap g i := by
    unfold gap
    linarith only [hg (indexPair i).1 j, hg (indexPair i).2 j]
  have line (i : Fin 3) :
      (∏ j : Fin 3, (g (indexPair i).2 j - g (indexPair i).1 j)) *
        znorm (lineProduct (g (indexPair i).1) (g (indexPair i).2)) =
        gap g i ^ 3 := by
    simp only [Fin.prod_univ_three, lineProduct, znorm_zmul]
    calc
      _ = ∏ j : Fin 3, ((g (indexPair i).2 j - g (indexPair i).1 j) *
          znorm (g (indexPair i).2 j, -g (indexPair i).1 j)) := by
        rw [Fin.prod_univ_three]
        ring
      _ = _ := by simp [edge_factor, diff]
  rw [axisProduct, ← Finset.prod_pow]
  calc
    _ = ∏ i : Fin 3, ((∏ j : Fin 3, (g (indexPair i).2 j - g (indexPair i).1 j)) *
        znorm (lineProduct (g (indexPair i).1) (g (indexPair i).2))) :=
      Finset.prod_congr rfl fun i _ => (line i).symm
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp only [realProduct, eisensteinProduct, Fin.prod_univ_three, znorm_zmul]

/-- Orienting and multiplying both axes yields the same trace for every additive cube grid. -/
theorem biaxial_trace {g : Grid ℤ} (hg : AdditiveCubes g) :
    gapProduct g ^ 3 =
      (realProduct g * realProduct (transpose g)) *
        znorm (zmul (eisensteinProduct g) (eisensteinProduct (transpose g))) := by
  have ht : AdditiveCubes (transpose g) := fun i j => by
    simpa only [transpose, add_comm (g j 0 ^ 3) (g 0 i ^ 3)] using hg j i
  change (axisProduct g * axisProduct (transpose g)) ^ 3 = _
  rw [mul_pow, axis_trace hg, axis_trace ht, znorm_zmul]
  ring

/-- After removing the rational content of the joint oriented product, it contributes
twice its valuation to the norm. This holds for any exact content factorization. -/
theorem content_trace {g : Grid ℤ} (hg : AdditiveCubes g) {q : ℤ} {z : ℤ × ℤ}
    (h : zmul (eisensteinProduct g) (eisensteinProduct (transpose g)) = zsmul q z) :
    gapProduct g ^ 3 = (realProduct g * realProduct (transpose g)) * q^2 * znorm z := by
  rw [biaxial_trace hg, h, znorm_zsmul]
  ring

/-- The exact trace for the already credited residual, retaining all of the
rational content of the two-axis product. -/
theorem residual_trace {g : Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (S : Finset ℕ) {q : ℤ} {z : ℤ × ℤ}
    (h : zmul (eisensteinProduct g) (eisensteinProduct (transpose g)) = zsmul q z) :
    (WholeSquareTwoAgreementResidual.cofactor g S *
      (Int.gcd (gapProduct g) ((Matrix.of g).det * WholeSquareFaceNormJoint.previous g S) : ℤ))^3 =
      (realProduct g * realProduct (transpose g)) * q^2 * znorm z := by
  have credit := WholeSquareFaceNormChartMinimum.cofactor_complement hg S
  rw [WholeSquareFaceNormChartMinimum.complementary_credit_exact hg S] at credit
  let Δ := (gapProduct g).natAbs
  let E := (WholeSquareTwoAgreementResidual.cofactor g S).natAbs
  let β := Int.gcd (gapProduct g) ((Matrix.of g).det * WholeSquareFaceNormJoint.previous g S)
  change E * (Δ * β) = Δ^2 at credit
  have dp := ResidualGapProduct.gapProduct_pos hg
  have prod : E*β = Δ := by
    apply mul_left_cancel₀ (show Δ ≠ 0 from Int.natAbs_ne_zero.mpr dp.ne')
    calc
      Δ*(E*β) = E*(Δ*β) := by ac_rfl
      _ = Δ*Δ := by rw [credit, pow_two]
  have prodInt := congrArg (fun n : ℕ => (n : ℤ)) prod
  change (E : ℤ) * (β : ℤ) = (Δ : ℤ) at prodInt
  dsimp only [E, Δ] at prodInt
  rw [Int.natAbs_of_nonneg (WholeSquareCubicCofactor.pos hg S).le,
    Int.natAbs_of_nonneg dp.le] at prodInt
  rw [prodInt]
  exact content_trace hg.2.2.2.2 h

/-- The three physical gaps have their common depth plus at most one excess. The
positive integer inputs are the common factor and the two primitive adjacent gaps. -/
theorem primitive_axis_depth (p G a b : ℕ) (hp : p.Prime)
    (hG : G ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (cop : a.Coprime b) :
    ∃ i : Fin 3, ∃ e : ℕ, ∀ j : Fin 3,
      (G * (![a,b,a+b] : Fin 3 → ℕ) j).factorization p =
        G.factorization p + if j = i then e else 0 := by
  let f : Fin 3 → ℕ := ![a,b,a+b]
  have fn (j : Fin 3) : f j ≠ 0 := by
    fin_cases j <;> simp [f, ha, hb]
  have forbid (pa : p ∣ a) (pb : p ∣ b) : False := by
    have h := Nat.dvd_gcd pa pb
    rw [cop.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have ac (pa : p ∣ a) (pc : p ∣ a+b) : False := forbid pa ((Nat.dvd_add_right pa).mp pc)
  have bc (pb : p ∣ b) (pc : p ∣ a+b) : False :=
    forbid ((Nat.dvd_add_right pb).mp (by rwa [Nat.add_comm])) pb
  have one (i j : Fin 3) (pa : p ∣ f i) (pb : p ∣ f j) : j = i := by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (forbid pa pb)
      | exact False.elim (forbid pb pa)
      | exact False.elim (ac pa pb)
      | exact False.elim (ac pb pa)
      | exact False.elim (bc pa pb)
      | exact False.elim (bc pb pa)
  change ∃ i : Fin 3, ∃ e : ℕ, ∀ j : Fin 3,
    (G * f j).factorization p = G.factorization p + if j = i then e else 0
  by_cases hits : ∃ i : Fin 3, p ∣ f i
  · obtain ⟨i,hi⟩ := hits
    refine ⟨i, (f i).factorization p, fun j => ?_⟩
    rw [Nat.factorization_mul hG (fn j), Finsupp.add_apply]
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, Nat.factorization_eq_zero_of_not_dvd (fun h => hj (one i j hi h))]
  · refine ⟨0,0,fun j => ?_⟩
    rw [Nat.factorization_mul hG (fn j), Finsupp.add_apply]
    simp [Nat.factorization_eq_zero_of_not_dvd (fun h => hits ⟨j,h⟩)]

/-- The complete six-gap depth, valid in each of the four cases obtained by
allowing either primitive axis to have zero or positive excess. -/
theorem six_depth (h v e f : ℕ) (i j : Fin 3) :
    (∑ k : Fin 3, (h + if k = i then e else 0)) +
      (∑ k : Fin 3, (v + if k = j then f else 0)) = 3*h + 3*v + e + f := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  omega

/-- Rational content of the product is the two original contents plus exactly
the matching part of the opposite excess orientations. -/
theorem joint_content (a b c d : ℕ) :
    min (a+c) (b+d) =
      min a b + min c d + min (a-b) (d-c) + min (b-a) (c-d) := by
  omega

/-- Accounting for the surviving oriented norm after removing the joint
rational content. -/
theorem joint_norm_depth (a b c d : ℕ) :
    a + b + c + d =
      2 * min (a+c) (b+d) + ((a+c)-(b+d)) + ((b+d)-(a+c)) := by
  omega

/-- Imposing both conjugate congruences modulo the same modulus is exactly
rational divisibility on both Eisenstein coordinates. -/
theorem both_orientations {R : Type*} [CommRing R] {w : R} {x : ℤ × ℤ}
    (unit : IsUnit (w-w^2)) :
    (ev w x = 0 ∧ ev (w^2) x = 0) ↔ ((x.1 : R) = 0 ∧ (x.2 : R) = 0) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have t : (x.2 : R) * (w-w^2) = 0 := by
      unfold ev at h₁ h₂
      linear_combination h₁-h₂
    have h : (x.2 : R) = 0 := unit.mul_left_cancel (by simpa [mul_comm] using t)
    exact ⟨by simpa [ev,h] using h₁,h⟩
  · rintro ⟨h₁,h₂⟩
    simp [ev,h₁,h₂]

/-- The two conjugate evaluations are independent at every split prime power. -/
theorem orientations_bijective {R : Type*} [CommRing R] {w : R}
    (unit : IsUnit (w-w^2)) :
    Function.Bijective (fun x : R × R => (x.1+x.2*w,x.1+x.2*w^2)) := by
  constructor
  · intro x y heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    dsimp at h₁ h₂
    have t : (x.2-y.2)*(w-w^2)=0 := by linear_combination h₁-h₂
    have h : x.2-y.2=0 := unit.mul_left_cancel (by simpa [mul_comm] using t)
    have e : x.2=y.2 := sub_eq_zero.mp h
    exact Prod.ext (by simpa [e] using h₁) e
  · rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := unit
    let k := (a-b)*((u⁻¹ : Rˣ) : R)
    have hk : k*(w-w^2)=a-b := by
      rw [← hu]
      simp [k,mul_assoc]
    refine ⟨(a-k*w,k), Prod.ext (by simp) ?_⟩
    change (a-k*w)+k*w^2=b
    linear_combination -hk

/-- At a split unit collision exactly one of the three linear factors vanishes
on each chosen orientation. A nonzero reduced coordinate is required. -/
theorem split_unique_factor {F : Type*} [Field F] {w x y : F}
    (hw : w^2+w+1=0) (wn : w≠1) (hx : x≠0) (cube : y^3=x^3) :
    ∃! k : Fin 3, y-w^k.val*x=0 := by
  have three : w^3=1 := by linear_combination (w-1)*hw
  have w0 : w≠0 := by
    intro h
    simp [h] at three
  have wn2 : w^2≠1 := by
    intro h
    apply wn
    simpa [pow_succ w 2,h] using three
  have w12 : w^2≠w := by
    intro h
    apply wn
    exact mul_right_cancel₀ w0 (by simpa [pow_two] using h)
  have inject : Function.Injective (fun k : Fin 3 => w^k.val) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (wn (by simpa using h))
      | exact False.elim (wn (by simpa using h.symm))
      | exact False.elim (wn2 (by simpa using h))
      | exact False.elim (wn2 (by simpa using h.symm))
      | exact False.elim (w12 (by simpa using h))
      | exact False.elim (w12 (by simpa using h.symm))
  have eq : (y-x)*(y-w*x)*(y-w^2*x)=0 := by
    calc
      _ = (y-x)*(y^2+x*y+x^2) := by
        have w3x : w^2*w=1 := by simpa [pow_succ] using three
        linear_combination -(y-x)*x*y*hw + (y-x)*x^2*(w3x)
      _ = _ := by linear_combination cube
  have ex : ∃ k : Fin 3, y-w^k.val*x=0 := by
    rcases mul_eq_zero.mp eq with t | t
    · rcases mul_eq_zero.mp t with t | t
      · exact ⟨0,by simpa using t⟩
      · exact ⟨1,by simpa using t⟩
    · exact ⟨2,t⟩
  obtain ⟨k,hk⟩ := ex
  refine ⟨k,hk,fun j hj => inject (mul_right_cancel₀ hx ?_)⟩
  exact (sub_eq_zero.mp hj).symm.trans (sub_eq_zero.mp hk)

/-- Along a colliding row pair of the Fourier phase matrix, the three relative
branches use all three phases. Any row and column gauge preserves this count. -/
theorem fourier_pair (r c : ZMod 3 → ZMod 3) {i j : ZMod 3} (h : i ≠ j) :
    Function.Bijective (fun k : ZMod 3 => (j*k+r j+c k) - (i*k+r i+c k)) := by
  apply Finite.injective_iff_bijective.mp
  intro k l e
  have hp : (j-i)*(k-l) = 0 := by linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h.symm))

/-- On each pair of rows the whole cube gap depth occurs once in each phase
packet. The same statement applies to each pair of columns by symmetry. -/
theorem fourier_gap_packets (r c : ZMod 3 → ZMod 3) {i j : ZMod 3}
    (h : i ≠ j) (phase : ZMod 3) (depth : ℕ) :
    (∑ k : ZMod 3,
      if (j*k+r j+c k) - (i*k+r i+c k) = phase then depth else 0) = depth := by
  let e := Equiv.ofBijective _ (fourier_pair r c h)
  let f (z : ZMod 3) := if z = phase then depth else 0
  change (∑ k : ZMod 3, f (e k)) = _
  rw [e.sum_comp f]
  simp [f]

/-- Every additive array whose cube values are 1 modulo p admits any chosen
unit phase grid locally. There are no restrictions on the higher gap depths. -/
theorem lift_phase_grid {p : ℕ} [hp : Fact p.Prime] (h3 : (3 : ZMod p) ≠ 0)
    (A : Grid ℤ) (phase : Grid (ZMod p))
    (values : ∀ i j, (A i j : ZMod p) = 1)
    (roots : ∀ i j, (phase i j)^3 = 1) :
    ∃ g : Grid ℤ_[p], ∀ i j, g i j^3=(A i j : ℤ_[p]) ∧
      PadicInt.toZMod (g i j)=phase i j := by
  have localRoot (i j : Fin 3) :
      ∃ x : ℤ_[p], x^3=(A i j : ℤ_[p]) ∧ PadicInt.toZMod x=phase i j := by
    let b : ℤ := (phase i j).val
    have bcast : (b : ZMod p)=phase i j := by simp [b]
    have unit : phase i j ≠ 0 := by
      intro hz
      simpa [hz] using roots i j
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near (p := p) (u := A i j) (A := b)
      (by push_cast; rw [bcast]; exact mul_ne_zero h3 (pow_ne_zero 2 unit))
      (by push_cast; rw [bcast,values i j,roots i j,sub_self])
    exact ⟨x,hx,hr.trans bcast⟩
  choose g h using localRoot
  exact ⟨g,h⟩

#print axioms edge_factor
#print axioms edge_factor_scaled
#print axioms axis_trace
#print axioms biaxial_trace
#print axioms content_trace
#print axioms residual_trace
#print axioms primitive_axis_depth
#print axioms six_depth
#print axioms joint_content
#print axioms joint_norm_depth
#print axioms both_orientations
#print axioms orientations_bijective
#print axioms split_unique_factor
#print axioms fourier_pair
#print axioms fourier_gap_packets
#print axioms lift_phase_grid

end OMA.SemiMagicCubes.WholeSquareBiaxialLinearIndex
