import WholeSquareShiftRank

/-! Characters of the three-cube shift cover, and arithmetic of its four CM factors. -/
namespace OMA.SemiMagicCubes.WholeSquareGenusTen

open CubeProgressions ThreeRationalTranslates
open scoped BigOperators

abbrev Character := Fin 4 → ZMod 3

private def supportSize (c : Character) : ℕ := (Finset.univ.filter fun i => c i ≠ 0).card

private def representative (c : Character) : Prop :=
  ∃ i : Fin 4, c i = 1 ∧ ∀ j : Fin 4, j < i → c j = 0

private instance (c : Character) : Decidable (representative c) := by
  unfold representative
  infer_instance

private def characterLines (n : ℕ) : Finset Character :=
  Finset.univ.filter fun c => (∑ i, c i) = 0 ∧ representative c ∧ supportSize c = n

/-- The nonzero balanced label is represented exactly once modulo simultaneous negation. -/
theorem sign_normalization : ∀ c : Character, c ≠ 0 →
    (representative c ↔ ¬ representative (-c)) := by
  decide +kernel

/-- The two-, three- and four-branch Kummer factors. Their genera `0,1,2`
come from the external Riemann--Hurwitz calculation. -/
theorem branch_support_counts : (characterLines 2).card = 6 ∧
    (characterLines 3).card = 4 ∧ (characterLines 4).card = 3 := by
  decide +kernel

theorem elliptic_character_roster : characterLines 3 =
    {(![0,1,1,1] : Character), ![1,0,1,1], ![1,1,0,1], ![1,1,1,0]} := by
  decide +kernel

theorem genus_two_character_roster : characterLines 4 =
    {(![1,1,2,2] : Character), ![1,2,1,2], ![1,2,2,1]} := by
  decide +kernel

/-- The diagonal cubic parameter is itself a noncube, even without a row. -/
theorem gap_triple_product_noncube {H K : ℚ} (hH : 0 < H) (hK : H < K) :
    ¬ CubeValue (H*K*(K-H)) := by
  obtain ⟨m,n,s,hm,hmn,co,hs,rfl,rfl⟩ := primitive_shape hH hK
  let l := n-m
  have ml : m+l=n := Nat.add_sub_of_le hmn.le
  have hl : 0 < l := Nat.sub_pos_of_lt hmn
  have cn : n.Coprime l := (Nat.coprime_self_sub_right hmn.le).mpr co.symm
  have cm : m.Coprime l := (Nat.coprime_sub_self_right hmn.le).mpr co
  rintro ⟨r, hr⟩
  have mlq : (m : ℚ) + (l : ℚ) = (n : ℚ) := by exact_mod_cast ml
  have el : (l : ℚ) = (n:ℚ)-m := by linarith
  have cube : (r/s)^3 = ((m*n*l : ℕ) : ℚ) := by
    push_cast
    rw [div_pow, hr, el]
    field_simp [hs.ne']
  let w := r/s
  have hd : w.den^3=1 := by
    rw [← Rat.den_pow, show w^3 = ((m*n*l : ℕ) : ℚ) from cube, Rat.den_natCast]
  have hd1 : w.den=1 := by
    rcases Nat.pow_eq_one.mp hd with h | h <;> omega
  have wc : (w.num : ℚ)=w := Rat.coe_int_num_of_den_eq_one hd1
  have zi : w.num^3 = ((m*n*l : ℕ) : ℤ) := by
    exact_mod_cast (show (w.num : ℚ)^3 = ((m*n*l : ℕ) : ℚ) by rw [wc]; exact cube)
  have ni : m*n*l = w.num.natAbs^3 := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using (congrArg Int.natAbs zi).symm
  have factor {a b : ℕ} (cp : a.Coprime b) (e : a*b = w.num.natAbs^3) :
      ∃ q : ℕ, a=q^3 := by
    apply exists_eq_pow_of_mul_eq_pow (c := w.num.natAbs) (k := 3) ?_ e
    change IsUnit (Nat.gcd a b)
    rw [cp.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a, ae⟩ := factor (co.mul_right cm) (by simpa [mul_assoc] using ni)
  obtain ⟨b, be⟩ := factor (cm.symm.mul_right cn.symm) (by simpa [mul_left_comm,mul_comm,mul_assoc] using ni)
  obtain ⟨c, ce⟩ := factor (co.symm.mul_right cn) (by simpa [mul_left_comm,mul_comm,mul_assoc] using ni)
  exact fermatLastTheoremThree a b c (by intro e; simp [e] at ae; omega)
    (by intro e; simp [e] at be; omega) (by intro e; simp [e] at ce; omega) (by omega)

/-- The class of the diagonal factor is the sum of the three gap classes.
This lists exactly the equalities that can yield repeated elliptic factors. -/
theorem no_repetition_iff {G : Type*} [AddCommGroup G] (a b c : G) :
    Function.Injective (![a,b,c,a+b+c] : Fin 4 → G) ↔
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b ≠ 0 ∧ a+c ≠ 0 ∧ b+c ≠ 0 := by
  have A : a = a+b+c ↔ b+c=0 := by
    rw [add_assoc, ← add_eq_left]
    exact eq_comm
  have B : b = a+b+c ↔ a+c=0 := by
    rw [add_comm a b, add_assoc, ← add_eq_left]
    exact eq_comm
  have C : c = a+b+c ↔ a+b=0 := by
    rw [add_comm (a+b) c, ← add_eq_left]
    exact eq_comm
  constructor
  · intro h
    have ne (i j : Fin 4) (e : i ≠ j) : (![a,b,c,a+b+c] : Fin 4 → G) i ≠
        (![a,b,c,a+b+c] : Fin 4 → G) j := fun z => e (h z)
    refine ⟨ne 0 1 (by decide), ne 0 2 (by decide), ne 1 2 (by decide), ?_, ?_, ?_⟩
    · exact fun z => ne 2 3 (by decide) (C.mpr z)
    · exact fun z => ne 1 3 (by decide) (B.mpr z)
    · exact fun z => ne 0 3 (by decide) (A.mpr z)
  · rintro ⟨hab,hac,hbc,hnab,hnac,hnbc⟩ i j e
    have na : a ≠ a+b+c := fun z => hnbc (A.mp z)
    have nb : b ≠ a+b+c := fun z => hnac (B.mp z)
    have nc : c ≠ a+b+c := fun z => hnab (C.mp z)
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]

/-- Adding the four elliptic and three genus-two contributions meets the genus-ten
threshold as soon as all three genus-two ranks are at least two. -/
theorem rank_barrier (e : Fin 4 → ℕ) (g : Fin 3 → ℕ)
    (he : ∀ i, 1 ≤ e i) (hg : ∀ i, 2 ≤ g i) :
    10 ≤ (∑ i,e i)+(∑ i,g i) := by
  have a : (∑ _ : Fin 4, (1 : ℕ)) ≤ ∑ i,e i := Finset.sum_le_sum fun i _ => he i
  have b : (∑ _ : Fin 3, (2 : ℕ)) ≤ ∑ i,g i := Finset.sum_le_sum fun i _ => hg i
  have ha : 4 ≤ ∑ i,e i := by simpa using a
  have hb : 6 ≤ ∑ i,g i := by simpa using b
  omega

/-- The reciprocal coordinate exchanges the constant and leading coefficients. -/
theorem reciprocal_sextic {F : Type*} [Field F] {a b u v : F} (hu : u ≠ 0)
    (h : v^2 = u^6+a*u^3+b^2) : (v/u^3)^2 = b^2*(u⁻¹)^6+a*(u⁻¹)^3+1 := by
  simp only [div_pow, inv_pow, ← div_eq_mul_inv]
  field_simp [hu]
  linear_combination h

/-- Clearing denominators on the reciprocal trigonal character used in descent. -/
theorem reciprocal_character_poly {F : Type*} [Field F] {t p q u : F} (hu : u ≠ 0)
    (h : u^3*t = (t+p)*(t+q)) : (((t+p)*(t+q))/u)^3 = t*(t+p)^2*(t+q)^2 := by
  calc
    _ = (u^2*t)^3 := by rw [← h]; field_simp [hu]
    _ = t*(u^3*t)^2 := by ring
    _ = _ := by rw [h]; ring

#print axioms reciprocal_character_poly
#print axioms reciprocal_sextic
/-- Each nonzero deck element belongs to four of the thirteen hyperplanes. -/
theorem norm_hyperplane_incidence : ∀ g : Fin 3 → ZMod 3,
    ((Finset.univ.filter fun c : Character => (∑ i, c i)=0 ∧ representative c ∧
      (∑ i : Fin 3, c i.castSucc * g i)=0).card) = if g=0 then 13 else 4 := by
  decide +kernel

#print axioms norm_hyperplane_incidence
#print axioms sign_normalization
#print axioms branch_support_counts
#print axioms elliptic_character_roster
#print axioms genus_two_character_roster
#print axioms gap_triple_product_noncube
#print axioms no_repetition_iff
#print axioms rank_barrier

end OMA.SemiMagicCubes.WholeSquareGenusTen
