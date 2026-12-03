import WholeSquareHeronTwoPackets
import WholeSquareHeronSingleQuotient

/-! Raw-mark fibres and quadratic-discriminant weights for Heron square counts. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronFieldFibres

open WholeSquareUnitaryCubes (I)
open WholeSquareUnitaryScale (ZTable)
open WholeSquareUnitaryScaleLocal (trace corner pair)
open WholeSquareHeronGlobalMenu (Square raw)
open scoped BigOperators

def firstTrace (g : ZTable) : ℤ := trace (fun i j => g i j^3) 0 0
def firstProduct (g : ZTable) : ℤ := g 0 0 * g 1 0 * (g 0 1 * g 1 1)

theorem first_curve (g : Square) : firstTrace g.val ^ 2 - raw g.val = 4*firstProduct g.val ^ 3 := by
  obtain ⟨S,h⟩ := g.property.2
  have eq := WholeSquareHeronSexticMenu.common_D (fun i j => g.val i j^3) S h.rows h.cols 0 0
  have pr : corner (fun i j => g.val i j^3) 0 0 = firstProduct g.val ^ 3 := by
    change g.val 0 0^3 * g.val 1 0^3 * (g.val 0 1^3 * g.val 1 1^3) = _
    simp [firstProduct,mul_pow]
  simpa only [firstTrace,raw,pr] using eq

theorem positive_pair_of_product_difference {x y u v : ℤ} (hy : 0<y) (hu : 0<u)
    (prod : x*y=u*v) (diff : x-y=u-v) : x=u ∧ y=v := by
  have zero : (x-u)*(y+u)=0 := by linear_combination prod + u*diff
  have eq : x=u := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (by omega))
  omega

/-- At fixed first trace, the four labelled roots in the marked rectangle
determine the missing entries of the first two rows and then the whole table. -/
theorem first_trace_corner_injective {g h : Square}
    (tr : firstTrace g.val=firstTrace h.val)
    (h00 : g.val 0 0=h.val 0 0) (h01 : g.val 0 1=h.val 0 1)
    (h10 : g.val 1 0=h.val 1 0) (h11 : g.val 1 1=h.val 1 1) : g=h := by
  obtain ⟨S,gp⟩ := g.property.2
  obtain ⟨T,hp⟩ := h.property.2
  have prod : g.val 0 2^3*g.val 1 2^3=h.val 0 2^3*h.val 1 2^3 := by
    change g.val 0 0^3*g.val 1 0^3+g.val 0 1^3*g.val 1 1^3-g.val 0 2^3*g.val 1 2^3 =
      h.val 0 0^3*h.val 1 0^3+h.val 0 1^3*h.val 1 1^3-h.val 0 2^3*h.val 1 2^3 at tr
    rw [h00,h01,h10,h11] at tr
    linarith
  have gr₀ := gp.rows 0
  have gr₁ := gp.rows 1
  have hr₀ := hp.rows 0
  have hr₁ := hp.rows 1
  simp only [Fin.sum_univ_three] at gr₀ gr₁ hr₀ hr₁
  rw [h00,h01] at gr₀
  rw [h10,h11] at gr₁
  have diff : g.val 0 2^3-g.val 1 2^3=h.val 0 2^3-h.val 1 2^3 := by
    linarith only [gr₀,gr₁,hr₀,hr₁]
  obtain ⟨top,_⟩ := positive_pair_of_product_difference
    (pow_pos (gp.pos 1 2) 3) (pow_pos (hp.pos 0 2) 3) prod diff
  have sum : S=T := by linarith only [gr₀,hr₀,top]
  have eg := WholeSquareHeronSexticMenu.chart_from_sums _ S gp.rows gp.cols
  have eh := WholeSquareHeronSexticMenu.chart_from_sums _ T hp.rows hp.cols
  rw [sum] at eg
  simp only [h00,h01,h10,h11] at eg
  have table := eg.trans eh.symm
  apply Subtype.ext
  funext i j
  exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd (3:ℕ))).injective (congrFun (congrFun table i) j)

theorem first_product_determined {g h : Square} (D : raw g.val=raw h.val)
    (T : firstTrace g.val=firstTrace h.val) : firstProduct g.val=firstProduct h.val := by
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd (3:ℕ))).injective
  have eg := first_curve g
  rw [D,T] at eg
  linarith only [eg,first_curve h]

def rawMark (g : Square) : ℤ × ℕ := (firstTrace g.val,(firstProduct g.val).natAbs)

private abbrev Divisors (m : ℤ × ℕ) := ↥m.2.divisors × ↥m.2.divisors × ↥m.2.divisors

private theorem mem_raw_divisors (g : Square) (z : ℤ) (d : z ∣ firstProduct g.val) :
    z.natAbs ∈ (rawMark g).2.divisors := by
  have p : 0<firstProduct g.val := by
    obtain ⟨_,h⟩ := g.property.2
    exact mul_pos (mul_pos (h.pos _ _) (h.pos _ _)) (mul_pos (h.pos _ _) (h.pos _ _))
  exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr d,Int.natAbs_ne_zero.mpr p.ne'⟩

private def encodeDivisors (g : Square) : Divisors (rawMark g) :=
  (⟨(g.val 0 0).natAbs,mem_raw_divisors g _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)⟩,
   ⟨(g.val 0 1).natAbs,mem_raw_divisors g _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)⟩,
   ⟨(g.val 1 0).natAbs,mem_raw_divisors g _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩)

/-- Complete transfer from a finite roster of first raw marks. The extra
predicate can impose the root height, gcd budgets or another fixed filter. -/
theorem raw_roster_count (D : ℤ) (Q : Square → Prop) (M : Finset (ℤ × ℕ))
    (cover : ∀ g : {g : Square // raw g.val=D ∧ Q g}, rawMark g.val ∈ M) :
    Finite {g : Square // raw g.val=D ∧ Q g} ∧
      Nat.card {g : Square // raw g.val=D ∧ Q g} ≤ ∑ m ∈ M, m.2.divisors.card^3 := by
  let code (g : {g : Square // raw g.val=D ∧ Q g}) : Σ m : ↥M, Divisors m.val :=
    ⟨⟨rawMark g.val,cover g⟩,encodeDivisors g.val⟩
  have inj : Function.Injective code := by
    intro g h eq
    have eTrace : firstTrace g.val.val=firstTrace h.val.val :=
      congrArg (fun u : Σ m : ↥M, Divisors m.val => u.1.val.1) eq
    have e₀₀ : (g.val.val 0 0).natAbs=(h.val.val 0 0).natAbs := by
      simpa only [code,encodeDivisors] using
        congrArg (fun u : Σ m : ↥M, Divisors m.val => u.2.1.val) eq
    have e₀₁ : (g.val.val 0 1).natAbs=(h.val.val 0 1).natAbs := by
      simpa only [code,encodeDivisors] using
        congrArg (fun u : Σ m : ↥M, Divisors m.val => u.2.2.1.val) eq
    have e₁₀ : (g.val.val 1 0).natAbs=(h.val.val 1 0).natAbs := by
      simpa only [code,encodeDivisors] using
        congrArg (fun u : Σ m : ↥M, Divisors m.val => u.2.2.2.val) eq
    have p := first_product_determined (g.property.1.trans h.property.1.symm) eTrace
    obtain ⟨_,gp⟩ := g.val.property.2
    obtain ⟨_,hp⟩ := h.val.property.2
    have eq_root {a b : ℤ} (ap : 0<a) (bp : 0<b) (e : a.natAbs=b.natAbs) : a=b := by omega
    have f00 := eq_root (gp.pos 0 0) (hp.pos 0 0) e₀₀
    have f01 := eq_root (gp.pos 0 1) (hp.pos 0 1) e₀₁
    have f10 := eq_root (gp.pos 1 0) (hp.pos 1 0) e₁₀
    have f11 : g.val.val 1 1=h.val.val 1 1 := by
      unfold firstProduct at p
      rw [f00,f01,f10] at p
      have nz : h.val.val 0 0*h.val.val 1 0*h.val.val 0 1 ≠ 0 :=
        (mul_pos (mul_pos (hp.pos _ _) (hp.pos _ _)) (hp.pos _ _)).ne'
      have zero : (h.val.val 0 0*h.val.val 1 0*h.val.val 0 1)*
          (g.val.val 1 1-h.val.val 1 1)=0 := by linear_combination p
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)
    exact Subtype.ext (first_trace_corner_injective eTrace f00 f01 f10 f11)
  refine ⟨Finite.of_injective code inj,(Nat.card_le_card_of_injective code inj).trans_eq ?_⟩
  rw [Nat.card_sigma]
  simp only [Divisors,Nat.card_prod,Nat.card_eq_finsetCard,pow_succ,pow_zero,one_mul]
  simpa only [mul_assoc] using Finset.sum_coe_sort M
    (fun m => m.2.divisors.card*m.2.divisors.card*m.2.divisors.card)

theorem cardano_discriminant {R : Type*} [CommRing R] (a P : R) :
    (a^3-3*P*a)^2-4*P^3=(a^2-4*P)*(a^2-P)^2 := by ring

/-- A nonzero conjugate difference in a neutral class gives a signed
divisor of the square scale and a quadratic test for the trace. -/
theorem neutral_factor {R : Type*} [CommRing R] {a b P δ s : R}
    (norm : a^2-δ*b^2=4*P) (diff : s=b*(a^2-P)) :
    b ∣ s ∧ 4*s=b*(3*a^2+δ*b^2) := by
  exact ⟨⟨_,diff⟩,by linear_combination 4*diff + b*norm⟩

/-- If the square of a cubic-order index divides the polynomial
discriminant then the index divides nine times the square scale. -/
theorem cubic_index_dvd {i s δ : ℕ} (ine : i≠0) (sne : s≠0) (sf : Squarefree δ)
    (index : i^2 ∣ 27*δ*s^2) : i ∣ 9*s := by
  have b : 27*δ≠0 := mul_ne_zero (by decide) sf.ne_zero
  have all := (Nat.factorization_le_iff_dvd (pow_ne_zero _ ine)
    (mul_ne_zero b (pow_ne_zero _ sne))).mpr index
  apply (Nat.factorization_le_iff_dvd ine (mul_ne_zero (by decide : (9:ℕ) ≠ 0) sne)).mp
  rw [Finsupp.le_def]
  intro p
  have h := Finsupp.le_def.mp all p
  rw [Nat.factorization_mul b (pow_ne_zero _ sne),
    Nat.factorization_mul (by decide : (27:ℕ) ≠ 0) sf.ne_zero,
    Nat.factorization_pow, Nat.factorization_pow] at h
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
  rw [Nat.factorization_mul (by decide : (9:ℕ) ≠ 0) sne,Finsupp.add_apply]
  rw [show (27:ℕ)=3^3 by decide,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  rw [show (9:ℕ)=3^2 by decide,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have small := sf.natFactorization_le_one p
  omega

/-- The split valuation test is unchanged for rational points with poles. -/
theorem rational_split_depth {x y w k : ℤ} (norm : x+y=3*w)
    (diff : x≠y → min x y=k) (noncube : x%3≠0) :
    min x y=k ∧ k%3≠0 ∧ 2*k<3*w := by
  have ne : x≠y := by omega
  have h := diff ne
  rcases lt_or_gt_of_ne ne with a | b
  · rw [min_eq_left a.le] at h ⊢
    omega
  · rw [min_eq_right b.le] at h ⊢
    omega

theorem square_and_sextic_digits (b : ℕ) :
    b%6=b%2+2*(b/2%3) ∧ b/2=b/2%3+3*(b/6) ∧
      ((b%6=2 ∨ b%6=4) → b/2%3≠0) := by omega

/-- The square-part convolution only uses a linear first-moment bound
on each fundamental-field interval. -/
theorem weighted_slice_bound {ι : Type*} (S : Finset ι) (count weight scale : ι → ℝ)
    {A X : ℝ} (pos : ∀ i ∈ S, 0<scale i)
    (slice : ∀ i ∈ S, count i ≤ weight i * (A*X/(scale i)^2)) :
    (∑ i ∈ S, count i) ≤ (A*X)*(∑ i ∈ S, weight i/(scale i)^2) := by
  calc
    _ ≤ ∑ i ∈ S, weight i * (A*X/(scale i)^2) := Finset.sum_le_sum slice
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [(pos i hi).ne']

/-- The two Davenport--Heilbronn constants apply to excess torsion. -/
theorem excess_moment_filters :
    (1:ℚ)/(3^3-1)=1/26 ∧ ((4:ℚ)/3-1)/(3^2-1)=1/24 := by norm_num

#print axioms first_curve
#print axioms positive_pair_of_product_difference
#print axioms first_trace_corner_injective
#print axioms first_product_determined
#print axioms raw_roster_count
#print axioms cardano_discriminant
#print axioms neutral_factor
#print axioms cubic_index_dvd
#print axioms rational_split_depth
#print axioms square_and_sextic_digits
#print axioms weighted_slice_bound
#print axioms excess_moment_filters

end OMA.SemiMagicCubes.WholeSquareHeronFieldFibres
