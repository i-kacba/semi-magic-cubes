import WholeSquareHeronSingleQuotient
import WholeSquareUnitaryMordellLedger

/-! Quadratic integral cube-root gaps and the simultaneous Heron descent classes. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronClassGroup

open WholeSquareUnitaryCubes (I)
open scoped BigOperators

theorem trace_discriminant_bound {a b c L : ℝ}
    (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (c₀ : 0 ≤ c)
    (aL : a ≤ L) (bL : b ≤ L) (cL : c ≤ L) :
    |a+b-c| ≤ 2*L ∧ |(a+b-c)^2-4*a*b| ≤ 3*L^2 := by
  have L₀ := a₀.trans aL
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    have a₂ := mul_nonneg (sub_nonneg.mpr aL) (show 0 ≤ L+a by linarith)
    have b₂ := mul_nonneg (sub_nonneg.mpr bL) (show 0 ≤ L+b by linarith)
    have c₂ := mul_nonneg (sub_nonneg.mpr cL) (show 0 ≤ L+c by linarith)
    constructor
    · nlinarith only [mul_nonneg c₀ (show 0 ≤ 2*L-a-b by linarith),
        mul_nonneg (sub_nonneg.mpr cL) (show 0 ≤ 3*L-c by linarith), sq_nonneg (a-b)]
    · nlinarith only [a₂,b₂,c₂,mul_nonneg a₀ b₀,mul_nonneg a₀ c₀,mul_nonneg b₀ c₀]

/-- Comparison of the two products with their images under the quadratic conjugation.
The common denominator four is cleared. -/
theorem signed_products {R : Type*} [CommRing R] (a b s : R) :
    (a+s)*(b+s)-(a-s)*(b-s)=2*s*(a+b) ∧
    (a+s)*(b-s)-(a-s)*(b+s)=2*s*(b-a) := by
  constructor <;> ring

/-- A nonzero integral coefficient of the square root gives at least the
quadratic lattice gap. The integer-lattice input is explicit. -/
theorem quadratic_gap (k : ℤ) (w : ℝ) (hw : 0 ≤ w) (hk : k ≠ 0) :
    w ≤ |(k:ℝ)| * w := by
  have h : (1:ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hk with neg | pos
    · rw [abs_of_neg neg]
      omega
    · rw [abs_of_pos pos]
      omega
  have h' : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast h
  nlinarith only [mul_nonneg (sub_nonneg.mpr h') hw]

theorem squarefree_coefficient {m n δ : ℕ} (cop : m.Coprime n) (sf : Squarefree δ)
    (clear : n^2 ∣ m^2*δ) : n=1 := by
  by_contra ne
  have dvd : n^2 ∣ δ := (Nat.Coprime.pow 2 2 cop.symm).dvd_of_dvd_mul_left clear
  obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd ne
  exact (Nat.squarefree_iff_prime_squarefree.mp sf p hp)
    (by simpa only [pow_two] using (pow_dvd_pow_of_dvd pn 2).trans dvd)

/-- In the nontrivial residue classes for a squarefree radicand,
the coefficient of the square root in the conjugate gap is even. -/
theorem odd_coefficient_discriminant_digit :
    ∀ a b d : ZMod 4, a^2=d*b^2 → b=1 ∨ b=3 → d=0 ∨ d=1 := by
  decide +kernel

/-- The gap bounds the signed squarefree absolute value for a global cube
of one or two norm factors. Use M=1 in the imaginary case and M=2 in the real case. -/
theorem cubic_gap_bound {M L δ : ℝ} (M₁ : 1 ≤ M) (L₀ : 0 ≤ L) (δ₀ : 0 ≤ δ)
    {u u' β β' : ℂ} (e : β^3=u) (e' : β'^3=u')
    (hu : ‖u‖ ≤ M^2*L^3) (hu' : ‖u'‖ ≤ M^2*L^3)
    (gap : Real.sqrt δ ≤ ‖β-β'‖) : δ ≤ 4*M^2*L^2 := by
  have one_bound {x a : ℂ} (he : x^3=a) (ha : ‖a‖ ≤ M^2*L^3) : ‖x‖ ≤ M*L := by
    have cap : M^2*L^3 ≤ (M*L)^3 := by
      rw [mul_pow]
      gcongr
      nlinarith only [mul_nonneg (show 0 ≤ M-1 by linarith) (sq_nonneg M)]
    rw [←he,norm_pow] at ha
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp (ha.trans cap)
  have bound : Real.sqrt δ ≤ 2*M*L := by
    have t := gap.trans (norm_sub_le β β')
    linarith only [t,one_bound e hu,one_bound e' hu']
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg δ) bound 2
  rw [Real.sq_sqrt δ₀] at sq
  calc
    δ ≤ (2*M*L)^2 := sq
    _ = 4*M^2*L^2 := by ring

theorem pair_cube_cap {M Z : ℝ} (M₁ : 1 ≤ M) (Z₁ : 1 ≤ Z) (a b : ℂ)
    (ha : ‖a‖ ≤ M*Z^6) (hb : ‖b‖ ≤ M*Z^6) :
    ‖a‖ ≤ M^2*Z^12 ∧ ‖a*b‖ ≤ M^2*Z^12 := by
  have B : 1 ≤ M*Z^6 := one_le_mul_of_one_le_of_one_le M₁ (one_le_pow₀ Z₁)
  have hsq : (M*Z^6)^2=M^2*Z^12 := by ring
  rw [←hsq,norm_mul,pow_two]
  exact ⟨ha.trans (by nlinarith only [mul_nonneg (show 0 ≤ M*Z^6 by positivity) (sub_nonneg.mpr B)]),
    mul_le_mul ha hb (norm_nonneg _) (by positivity)⟩

private theorem line_injective {V : Type*} [AddCommGroup V] (exp3 : ∀ a : V, a+a+a=0)
    {v : I → V} {t : I → ℚ} {D : ℚ}
    (agree : ∀ i j, v i=v j → t i=t j)
    (add : ∀ i, v i+v (i+1)+v (i+2)=0)
    (trace : ∀ i, t i*t (i+1)+t i*t (i+2)+t (i+1)*t (i+2)=-D)
    (disc : ∀ a : ℚ, D ≠ -3*a^2) : Function.Injective v := by
  intro i j eq
  by_contra ne
  have hnext (k : I) (same : v k=v (k+1)) : False := by
    have e₁ : t k=t (k+1) := agree _ _ same
    have e₂ : t k=t (k+2) := agree _ _ (by
      have h := add k
      rw [←same] at h
      exact add_left_cancel ((exp3 (v k)).trans h.symm))
    apply disc (t k)
    have h := trace k
    rw [←e₁,←e₂] at h
    linarith only [h, show (t k)^2 = t k*t k by ring]
  have cyclic : ∀ i j : I, i≠j → j=i+1 ∨ i=j+1 := by decide +kernel
  rcases cyclic i j ne with e | e
  · exact hnext i (e ▸ eq)
  · exact hnext j (e ▸ eq.symm)

/-- In an actual grid, off-axis trace injectivity and the six packet sums
force nine distinct signed classes whenever equality of classes forces equality of traces. -/
theorem nine_distinct_classes {V : Type*} [AddCommGroup V] (exp3 : ∀ a : V, a+a+a=0)
    (v : I → I → V) (t : I → I → ℚ) (D : ℚ)
    (agree : ∀ i j k l, v i j=v k l → t i j=t k l)
    (off : ∀ i j k l, i ≠ k → j ≠ l → t i j ≠ t k l)
    (rows : ∀ i j, v i j+v i (j+1)+v i (j+2)=0)
    (cols : ∀ i j, v i j+v (i+1) j+v (i+2) j=0)
    (row_trace : ∀ i j, t i j*t i (j+1)+t i j*t i (j+2)+t i (j+1)*t i (j+2)=-D)
    (col_trace : ∀ i j, t i j*t (i+1) j+t i j*t (i+2) j+t (i+1) j*t (i+2) j=-D)
    (disc : ∀ a : ℚ, D ≠ -3*a^2) :
    Function.Injective (fun rc : I × I => v rc.1 rc.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ same
  change v i j=v k l at same
  by_cases r : i=k
  · subst k
    have h := line_injective exp3 (agree i · i ·) (rows i) (row_trace i) disc same
    subst l
    rfl
  · by_cases c : j=l
    · subst l
      have h := line_injective exp3 (agree · j · j) (fun k => cols k j) (fun k => col_trace k j) disc same
      subst k
      rfl
    · exact (off i j k l r c (agree i j k l same)).elim

theorem no_nine_in_two_dimensions (v : I × I → Fin 2 → ZMod 3)
    (inj : Function.Injective v) (nz : ∀ p, v p ≠ 0) : False := by
  let f (p : I × I) : {x : Fin 2 → ZMod 3 // x ≠ 0} := ⟨v p,nz p⟩
  have fi : Function.Injective f := fun _ _ e => inj (congrArg Subtype.val e)
  have c := Fintype.card_le_of_injective f fi
  have e : Fintype.card {x : Fin 2 → ZMod 3 // x ≠ 0} = 8 := by decide +kernel
  rw [e,Fintype.card_prod] at c
  norm_num at c

/-- Four slots with full depth pay four times that depth in the product
of the nine actual cancellation gcds. -/
theorem four_depth_budget {ι : Type*} [Fintype ι] (f : ι → ℕ) (S : Finset ι) (k : ℕ)
    (four : 4 ≤ S.card) (depth : ∀ i ∈ S, k ≤ f i) : 4*k ≤ ∑ i, f i := by
  classical
  have a : S.card*k ≤ ∑ i ∈ S, f i := by
    calc
      S.card*k = ∑ i ∈ S, k := by simp
      _ ≤ ∑ i ∈ S, f i := Finset.sum_le_sum depth
  have b : ∑ i ∈ S, f i ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (by intros; omega)
  exact (Nat.mul_le_mul_right k four).trans (a.trans b)

theorem square_part_lower {D δ s C Z : ℝ} (nz : 0 < Z) (C₀ : 0 < C)
    (factor : |D|=δ*s^2) (small : δ ≤ C*Z^8) :
    |D|/(C*Z^8) ≤ s^2 := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [factor,mul_comm (s^2)]
  exact mul_le_mul_of_nonneg_right small (sq_nonneg _)

theorem cancellation_requires_square {D t P : ℤ} {p : ℕ} (hp : p.Prime)
    (curve : t^2-D=4*P^3) (hd : (p:ℤ) ∣ D) (hc : (p:ℤ) ∣ 4*P^3) :
    (p:ℤ)^2 ∣ D := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have hc₂ : (p:ℤ)^2 ∣ 4*P^3 := by
    rcases prime.dvd_or_dvd hc with h₄ | hP
    · have h₂ : (p:ℤ) ∣ (2:ℤ) := prime.dvd_of_dvd_pow (n:=2) (by norm_num; exact h₄)
      obtain ⟨k,hk⟩ := h₂
      apply dvd_mul_of_dvd_left _ (P^3)
      exact ⟨k^2,by calc
        (4:ℤ) = 2^2 := by norm_num
        _ = (p:ℤ)^2*k^2 := by rw [hk,mul_pow]⟩
    · obtain ⟨k,hk⟩ := prime.dvd_of_dvd_pow hP
      exact ⟨4*(p:ℤ)*k^3, by rw [hk]; ring⟩
  have ht : (p:ℤ) ∣ t := prime.dvd_of_dvd_pow (n:=2) (by
    rw [show t^2=D+4*P^3 by linarith]
    exact dvd_add hd hc)
  have result := dvd_sub (pow_dvd_pow_of_dvd ht 2) hc₂
  rwa [show t^2-4*P^3=D by linarith] at result

/-- Every cancellation gcd divides the cube of the square part of the raw
discriminant. The factorization data describe that square part exactly. -/
theorem gcd_dvd_square_part_cube {D t P : ℤ} (dn : D≠0) (curve : t^2-D=4*P^3)
    {s : ℕ} (sn : s≠0) (exp : ∀ p, s.factorization p=D.natAbs.factorization p/2) :
    D.gcd (4*P^3) ∣ s^3 := by
  let g := D.gcd (4*P^3)
  have gd : g ∣ D.natAbs := Int.gcd_dvd_natAbs_left _ _
  have dn' := Int.natAbs_ne_zero.mpr dn
  have gn : g≠0 := fun h => dn' (Nat.zero_dvd.mp (h ▸ gd))
  rw [← Nat.factorization_le_iff_dvd gn (pow_ne_zero _ sn), Finsupp.le_def]
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,exp]
  by_cases hp : p.Prime
  · by_cases zero : g.factorization p=0
    · omega
    · have pg : (p:ℤ) ∣ (g:ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_of_factorization_pos (by omega))
      have pd := cancellation_requires_square hp curve
        (pg.trans (Int.gcd_dvd_left _ _)) (pg.trans (Int.gcd_dvd_right _ _))
      have deep : 2 ≤ D.natAbs.factorization p :=
        (hp.pow_dvd_iff_le_factorization dn').mp (Int.natCast_dvd.mp (by exact_mod_cast pd))
      have top := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd gn dn').mpr gd) p
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

theorem square_part_factors {D δ s : ℕ} (sf : Squarefree δ) (sn : s≠0)
    (split : D=δ*s^2) (p : ℕ) : s.factorization p=D.factorization p/2 := by
  rw [split,Nat.factorization_mul sf.ne_zero (pow_ne_zero _ sn),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have h := sf.natFactorization_le_one p
  omega

theorem single_read_square_part_floor (g : WholeSquareHeronGlobalMenu.Square)
    (r c : I) (s : ℕ) (sn : s≠0)
    (exp : ∀ p, s.factorization p=(WholeSquareHeronGlobalMenu.raw g.val).natAbs.factorization p/2) :
    (WholeSquareHeronGlobalMenu.raw g.val).natAbs ≤
      ExclusiveDiagonalHeight.H (WholeSquareHeronSingleQuotient.quotient g r c) * s^3 := by
  let D := WholeSquareHeronGlobalMenu.raw g.val
  let t := WholeSquareUnitaryScaleLocal.trace (fun i j => g.val i j^3) r c
  let P := WholeSquareUnitaryScaleLocal.corner g.val r c
  obtain ⟨S,grid⟩ := g.property.2
  have curve : t^2-D=4*P^3 := by
    have h := WholeSquareHeronSexticMenu.common_D (fun i j => g.val i j^3) S grid.rows grid.cols r c
    simpa [t,D,P,WholeSquareHeronGlobalMenu.raw,WholeSquareUnitaryScaleLocal.corner,
      WholeSquareUnitaryScaleLocal.pair,mul_pow] using h
  have dvd := gcd_dvd_square_part_cube (WholeSquareHeronGlobalMenu.raw_ne_zero g) curve sn exp
  have read := WholeSquareHeronSingleQuotient.quotient_gcd_height g r c
  change ExclusiveDiagonalHeight.H (WholeSquareHeronSingleQuotient.quotient g r c) *
    D.gcd (4*P^3) = max (t.natAbs^2) D.natAbs at read
  calc
    D.natAbs ≤ max (t.natAbs^2) D.natAbs := le_max_right _ _
    _ = ExclusiveDiagonalHeight.H (WholeSquareHeronSingleQuotient.quotient g r c) *
      D.gcd (4*P^3) := read.symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) dvd)

theorem uncancelled_odd_digit {b a t : ℕ} (a₃ : a%3=0) (odd : b%2=1) (b₃ : b%3≠0)
    (order : a≠b → min a b = 2*t) :
    min a b % 6 = 0 ∧ (b-min a b)%6=b%6 ∧ b%6 ≤ b-min a b := by
  have ab : a≠b := by omega
  have eq := order ab
  have lt : a<b := by
    by_contra! h
    rw [min_eq_right h] at eq
    omega
  rw [min_eq_left lt.le]
  rw [min_eq_left lt.le] at eq
  omega

#print axioms trace_discriminant_bound
#print axioms signed_products
#print axioms quadratic_gap
#print axioms squarefree_coefficient
#print axioms odd_coefficient_discriminant_digit
#print axioms cubic_gap_bound
#print axioms pair_cube_cap
#print axioms nine_distinct_classes
#print axioms no_nine_in_two_dimensions
#print axioms four_depth_budget
#print axioms square_part_lower
#print axioms cancellation_requires_square
#print axioms gcd_dvd_square_part_cube
#print axioms square_part_factors
#print axioms single_read_square_part_floor
#print axioms uncancelled_odd_digit

end OMA.SemiMagicCubes.WholeSquareHeronClassGroup
