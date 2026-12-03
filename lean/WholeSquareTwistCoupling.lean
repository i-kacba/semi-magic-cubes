import WholeSquareProjectiveUniform
import SixGapSharpness

/-! Arithmetic coupling of Picard twists in a rectangle, including its last corner. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistCoupling

open WholeSquareProjectiveUniform (tag pair_tag)

section Valuations
variable {p : ℕ} [Fact p.Prime] {a b : ℚ}

/-- Unequal endpoint valuations force the cube gap to have valuation divisible by three. -/
theorem unequal_gap (ha : a ≠ 0) (hb : b ≠ 0) (hg : b^3-a^3 ≠ 0)
    (ne : padicValRat p a ≠ padicValRat p b) :
    padicValRat p (b^3-a^3) = 3 * min (padicValRat p a) (padicValRat p b) := by
  rw [sub_eq_add_neg] at hg ⊢
  rw [padicValRat.add_eq_min hg (pow_ne_zero _ hb) (neg_ne_zero.mpr (pow_ne_zero _ ha)) (by
    rw [padicValRat.neg,padicValRat.pow,padicValRat.pow]; push_cast; omega),
    padicValRat.neg,padicValRat.pow,padicValRat.pow]
  push_cast; omega

theorem tag_val (ha : a ≠ 0) (hb : b ≠ 0) (hg : b^3-a^3 ≠ 0) :
    padicValRat p (tag (a/b)) = padicValRat p (b^3-a^3) + padicValRat p a - 4*padicValRat p b := by
  rw [pair_tag _ _ hb,padicValRat.div (mul_ne_zero ha hg) (pow_ne_zero _ hb),
    padicValRat.mul ha hg,padicValRat.pow]; push_cast; ring

/-- Exact disjointness: no cancellation between the raw gap and the endpoint ratio
can remove a prime of nonzero cube-class valuation. -/
theorem tag_digits (ha : a ≠ 0) (hb : b ≠ 0) (hg : b^3-a^3 ≠ 0) :
    let H := padicValRat p (b^3-a^3) % 3
    let R := padicValRat p (a/b) % 3
    (H=0 ∨ R=0) ∧ padicValRat p (tag (a/b)) % 3 = H+R := by
  dsimp only
  rw [tag_val ha hb hg, padicValRat.div ha hb]
  by_cases e : padicValRat p a = padicValRat p b
  · omega
  · have eq := unequal_gap ha hb hg e; omega

/-- Translation across any line retains every nonzero digit of the raw gap. -/
theorem retains_gap (ha : a ≠ 0) (hb : b ≠ 0) (hg : b^3-a^3 ≠ 0)
    (nz : padicValRat p (b^3-a^3) % 3 ≠ 0) :
    padicValRat p (tag (a/b)) % 3 = padicValRat p (b^3-a^3) % 3 := by
  obtain ⟨alt,e⟩ := tag_digits (p:=p) ha hb hg
  rw [alt.resolve_left nz,add_zero] at e; exact e
end Valuations

/-- The ninth corner enters in the mixed ratio of the outer rectangle. -/
theorem mixed_gap {a b c d : ℚ} (eq : a^3+d^3=b^3+c^3) :
    (b*c)^3-(a*d)^3=(b^3-a^3)*(c^3-a^3) := by linear_combination -a^3*eq

theorem mixed_tag {a b c d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (eq : a^3+d^3=b^3+c^3) :
    tag (a*d/(b*c)) = d/a * tag (a/b) * tag (a/c) := by
  rw [pair_tag _ _ (mul_ne_zero hb hc),mixed_gap eq,pair_tag _ _ hb,pair_tag _ _ hc]
  field_simp

/-- No unit hypothesis: even a nonunit ninth root cannot absorb a nonzero digit
of the product of the two perpendicular gaps. -/
theorem mixed_retains {p : ℕ} [Fact p.Prime] {a b c d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (eq : a^3+d^3=b^3+c^3) (hu : b^3-a^3 ≠ 0) (hv : c^3-a^3 ≠ 0)
    (nz : (padicValRat p (b^3-a^3)+padicValRat p (c^3-a^3)) % 3 ≠ 0) :
    padicValRat p (tag (a*d/(b*c))) % 3 = (padicValRat p (b^3-a^3)+padicValRat p (c^3-a^3)) % 3 := by
  have h := mixed_gap eq
  have he : padicValRat p ((b*c)^3-(a*d)^3) = _ := h ▸ padicValRat.mul hu hv
  rw [← he] at nz ⊢
  exact retains_gap (mul_ne_zero ha hd) (mul_ne_zero hb hc) (h ▸ mul_ne_zero hu hv) nz

/-- Divisor-free form of the alternating product of the four mixed tags.
The residual is the root cross-ratio of the inner rectangle. -/
theorem four_faces {a b c d e f g h i : ℚ} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0)
    (d0 : d ≠ 0) (g0 : g ≠ 0)
    (be : a^3+e^3=b^3+d^3) (cf : a^3+f^3=c^3+d^3)
    (bh : a^3+h^3=b^3+g^3) (ci : a^3+i^3=c^3+g^3) :
    tag (a*e/(b*d))*tag (a*i/(c*g))*(f*h) = tag (a*f/(c*d))*tag (a*h/(b*g))*(e*i) := by
  rw [mixed_tag a0 b0 d0 be,mixed_tag a0 c0 g0 ci,mixed_tag a0 c0 d0 cf,mixed_tag a0 b0 g0 bh]
  ring

/-- At a prime unique to a gap incident to the missing cell, local closure
follows from that gap whenever the known neighbor is a unit and p ≠ 3. -/
theorem local_ninth {p : ℕ} [Fact p.Prime] {a D : ℤ} (unit : ¬ (p:ℤ) ∣ 3*a^2)
    (gap : (p:ℤ) ∣ D) : ∃ w : ℤ_[p], w^3 = ((a^3+D : ℤ) : ℤ_[p]) := by
  apply SixGapSharpness.cube_of_mod_p unit
  simpa using (dvd_neg.mpr gap)

section Strip
variable {p : ℕ} (a b : Fin 3 → ℤ) {H : ℤ}

/-- If every translated pair has a nonunit endpoint, two on one side collide
modulo p; their cube difference is divisible by p³. -/
theorem three_pairs_collision (gap : ∀ i, b i^3-a i^3=H)
    (hit : ∀ i, (p:ℤ) ∣ a i ∨ (p:ℤ) ∣ b i) :
    ∃ i j : Fin 3, i < j ∧ (p:ℤ)^3 ∣ a j^3-a i^3 := by
  have sameA (i j : Fin 3) (ij : i<j) (ai : (p:ℤ) ∣ a i) (aj : (p:ℤ) ∣ a j) :
      ∃ i j : Fin 3, i<j ∧ (p:ℤ)^3 ∣ a j^3-a i^3 :=
    ⟨i,j,ij,dvd_sub (pow_dvd_pow_of_dvd aj 3) (pow_dvd_pow_of_dvd ai 3)⟩
  have sameB (i j : Fin 3) (ij : i<j) (bi : (p:ℤ) ∣ b i) (bj : (p:ℤ) ∣ b j) :
      ∃ i j : Fin 3, i<j ∧ (p:ℤ)^3 ∣ a j^3-a i^3 := by
    have e : a j^3-a i^3=b j^3-b i^3 := by linarith [gap j,gap i]
    exact ⟨i,j,ij,e ▸ dvd_sub (pow_dvd_pow_of_dvd bj 3) (pow_dvd_pow_of_dvd bi 3)⟩
  rcases hit 0 with h|h <;> rcases hit 1 with k|k <;> rcases hit 2 with l|l <;>
    first | exact sameA 0 1 (by decide) h k | exact sameA 0 2 (by decide) h l | exact sameA 1 2 (by decide) k l |
      exact sameB 0 1 (by decide) h k | exact sameB 0 2 (by decide) h l | exact sameB 1 2 (by decide) k l

/-- Outside the primes whose cubes divide a perpendicular gap, the minimum
digit of the three parallel Picard tags is exactly the raw gap digit. -/
theorem strip_minimum [Fact p.Prime] (gap : ∀ i, b i^3-a i^3=H) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hH : H ≠ 0) (noCollision : ∀ i j : Fin 3, i<j → ¬ (p:ℤ)^3 ∣ a j^3-a i^3) :
    IsLeast (Set.range fun i => padicValRat p (tag ((a i : ℚ)/(b i : ℚ))) % 3)
      (padicValRat p (H : ℚ) % 3) := by
  have digits (i : Fin 3) : padicValRat p (tag ((a i : ℚ)/(b i : ℚ))) % 3 =
      padicValRat p (H : ℚ)%3+padicValRat p ((a i : ℚ)/(b i : ℚ))%3 := by
    have h : (b i : ℚ)^3-(a i : ℚ)^3=(H:ℚ) := by exact_mod_cast gap i
    rw [← h]
    exact (tag_digits (by exact_mod_cast ha i) (by exact_mod_cast hb i)
      (h ▸ (by exact_mod_cast hH))).2
  have unitPair : ∃ i, ¬ (p:ℤ) ∣ a i ∧ ¬ (p:ℤ) ∣ b i := by
    by_contra! h
    obtain ⟨i,j,ij,hij⟩ := three_pairs_collision a b gap (fun i => (em _).imp_right (h i))
    exact noCollision i j ij hij
  obtain ⟨i,ui,vi⟩ := unitPair
  constructor
  · have zero {z : ℤ} (hz : ¬ (p:ℤ) ∣ z) : padicValRat p (z : ℚ) = 0 := by
      rw [padicValRat.of_int, SixGapSharpness.padicValInt_eq (z:=z) (n:=0) (by simp) (by simpa using hz)]; rfl
    refine ⟨i,?_⟩; dsimp only; rw [digits,padicValRat.div (by exact_mod_cast ha i) (by exact_mod_cast hb i),zero ui,zero vi]; simp
  · rintro _ ⟨j,rfl⟩; dsimp only; rw [digits]; omega
end Strip

#print axioms three_pairs_collision
#print axioms strip_minimum

#print axioms unequal_gap
#print axioms tag_val
#print axioms tag_digits
#print axioms retains_gap
#print axioms mixed_gap
#print axioms mixed_tag
#print axioms mixed_retains
#print axioms four_faces
#print axioms local_ninth

end OMA.SemiMagicCubes.WholeSquareTwistCoupling

