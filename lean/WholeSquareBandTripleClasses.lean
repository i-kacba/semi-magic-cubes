import WholeSquareBandAffineLifts

/-! Residue classes, centering and the physical sign obstruction for three marks. -/
namespace OMA.SemiMagicCubes.WholeSquareBandTripleClasses

section Group

variable {G : Type*} [AddCommGroup G]

theorem combination_translate (a : Fin 3 → ℤ) (P : Fin 3 → G) (T : G) :
    (∑ i, a i • (P i+T)) = (∑ i, a i • P i) + (∑ i, a i) • T := by
  simp only [smul_add, Finset.sum_add_distrib, Finset.sum_smul]

theorem sum_translate (P Q R T : G) :
    (P+T)+(Q+T)+(R+T) = P+Q+R+(3:ℤ) • T := by abel

/-- In the quotient by triples the total label is invariant under any common
translation. The existence of an exact center is precisely its vanishing. -/
theorem center_iff (P Q R : G) :
    (∃ T : G, (P+T)+(Q+T)+(R+T)=0) ↔ ∃ U : G, (3:ℤ) • U=P+Q+R := by
  simp only [sum_translate]
  constructor
  · rintro ⟨T, h⟩
    refine ⟨-T, ?_⟩
    simpa only [smul_neg] using (eq_neg_of_add_eq_zero_left h).symm
  · rintro ⟨U, h⟩
    exact ⟨-U, by rw [smul_neg, h, add_neg_cancel]⟩

/-- The exact identity for a height given by a symmetric pairing, such as the
Néron–Tate pairing on a Mordell–Weil lattice. -/
theorem height_budget (B : G →+ (G →+ ℝ)) (symm : ∀ P Q, B P Q = B Q P)
    (P Q R T : G) :
    let q := fun X : G => B X X
    3*(q (P+T)+q (Q+T)+q (R+T)) =
      q (P-Q)+q (P-R)+q (Q-R)+q (P+Q+R+(3:ℕ) • T) := by
  dsimp only
  simp only [map_add, map_sub, map_nsmul, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  rw [symm Q P, symm R P, symm R Q, symm T P, symm T Q, symm T R]
  ring

end Group

/-- For an affinely independent triple modulo three, dependence after
translation occurs exactly when the first translated label lies in
the plane of the two differences. This applies also to signed input labels. -/
theorem rank_drop_iff {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (P Q R T : V)
    (indep : ∀ a b : ZMod 3, a • (Q-P)+b • (R-P)=0 → a=0 ∧ b=0) :
    (∃ a b c : ZMod 3, (a≠0 ∨ b≠0 ∨ c≠0) ∧
      a • (P+T)+b • (Q+T)+c • (R+T)=0) ↔
      ∃ u v : ZMod 3, P+T=u • (Q-P)+v • (R-P) := by
  constructor
  · rintro ⟨a, b, c, nn, eq⟩
    let k := a+b+c
    have total : k • (P+T)+b • (Q-P)+c • (R-P)=0 := by
      calc
        _ = a • (P+T)+b • (Q+T)+c • (R+T) := by dsimp [k]; module
        _ = 0 := eq
    have kn : k ≠ 0 := by
      intro kz
      obtain ⟨bz, cz⟩ := indep b c (by simpa only [kz, zero_smul, zero_add] using total)
      have az : a=0 := by simpa [k, bz, cz] using kz
      simp [az, bz, cz] at nn
    have moved : k • (P+T) = (-b) • (Q-P)+(-c) • (R-P) := by
      calc
        _ = (k • (P+T)+b • (Q-P)+c • (R-P)) + ((-b) • (Q-P)+(-c) • (R-P)) := by module
        _ = _ := by rw [total, zero_add]
    have res := congrArg (fun p : V => k⁻¹ • p) moved
    simp only [smul_add, smul_smul, inv_mul_cancel₀ kn, one_smul] at res
    exact ⟨_, _, res⟩
  · rintro ⟨u, v, eq⟩
    refine ⟨1+u+v, -u, -v, ?_, ?_⟩
    · by_cases hu : u=0
      · by_cases hv : v=0
        · exact Or.inl (by simp [hu, hv])
        · exact Or.inr (Or.inr (neg_ne_zero.mpr hv))
      · exact Or.inr (Or.inl (neg_ne_zero.mpr hu))
    · calc
        _ = P+T-(u • (Q-P)+v • (R-P)) := by module
        _ = 0 := sub_eq_zero.mpr eq

section Positive

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem cube_mono : StrictMono (fun x : F => x^3) :=
  Odd.strictMono_pow (R := F) (by decide : Odd 3)

private def secantNorm (u v : F) : F := u^2+u*v+v^2

theorem positive_secant_slope {h x y u v m b : F} (hp : 0 < h) (up : 0 < u) (uv : u < v)
    (xline : x=m*u+b) (yline : y=m*v+b) (onx : x^3-u^3=h) (ony : y^3-v^3=h) :
    0 < m ∧ m < 1 := by
  have ux : u < x := cube_mono.lt_iff_lt.mp (by linarith only [onx, hp])
  have vy : v < y := cube_mono.lt_iff_lt.mp (by linarith only [ony, hp])
  have vp := up.trans uv
  have a : 0 < secantNorm u v := by
    unfold secantNorm
    positivity
  have less : secantNorm u v < secantNorm x y := by
    unfold secantNorm
    have xp := up.trans ux
    have yp := vp.trans vy
    have qx := mul_self_lt_mul_self up.le ux
    have qy := mul_self_lt_mul_self vp.le vy
    have mxy := mul_lt_mul ux vy.le vp xp.le
    nlinarith only [qx, qy, mxy]
  have dx : y-x=m*(v-u) := by rw [xline, yline]; ring
  have fact : (v-u)*(m*secantNorm x y-secantNorm u v)=0 := calc
    _ = (y-x)*secantNorm x y-(v-u)*secantNorm u v := by rw [dx]; ring
    _ = 0 := by unfold secantNorm; linear_combination ony-onx
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (sub_pos.mpr uv).ne')
  have pos := a.trans less
  rw [← eq_div_iff pos.ne'] at eq
  exact ⟨eq ▸ div_pos a pos, eq ▸ (div_lt_one pos).mpr less⟩

/-- The positive part of the Fermat difference cubic contains no third
point on a secant through two different positive points. The slope
certificate uses only the cube difference, so this applies to any third lift. -/
theorem no_three_positive_on_line {h m b u v w : F} (hp : 0 < h)
    (up : 0 < u) (uv : u < v) (vw : v < w)
    (hu : (m*u+b)^3-u^3=h) (hv : (m*v+b)^3-v^3=h) (hw : (m*w+b)^3-w^3=h) :
    False := by
  obtain ⟨mp, m1⟩ := positive_secant_slope hp up uv rfl rfl hu hv
  have vn := (sub_pos.mpr uv).ne'
  have wn := (sub_pos.mpr vw).ne'
  have un := (sub_pos.mpr (uv.trans vw)).ne'
  let A := m^3-1
  let B := 3*m^2*b
  let C := 3*m*b^2
  have E₀ : (v-u)*(A*secantNorm u v+B*(u+v)+C)=0 := by
    dsimp [A, B, C, secantNorm]
    linear_combination hv-hu
  have E₁ : (w-v)*(A*secantNorm v w+B*(v+w)+C)=0 := by
    dsimp [A, B, C, secantNorm]
    linear_combination hw-hv
  have e₀ := (mul_eq_zero.mp E₀).resolve_left vn
  have e₁ := (mul_eq_zero.mp E₁).resolve_left wn
  have fac : (w-u)*(A*(u+v+w)+B)=0 := by
    unfold secantNorm at e₀ e₁
    linear_combination e₁-e₀
  have e := (mul_eq_zero.mp fac).resolve_left un
  have co : C=A*(u*v+u*w+v*w) := by
    unfold secantNorm at e₀
    linear_combination e₀-(u+v)*e
  have neg : A < 0 := sub_neg.mpr (by simpa only [one_pow] using cube_mono m1)
  have vp := up.trans uv
  have wp := vp.trans vw
  have pp : 0 < u*v+u*w+v*w := by positivity
  have cn : 0 ≤ C := by dsimp [C]; positivity
  exact (not_lt_of_ge cn) (co ▸ mul_neg_of_neg_of_pos neg pp)

end Positive

/-- The order table at private simple branch points detects every nontrivial
Kummer character. Thus unramified characters in the table are zero. -/
theorem private_orders {n : ℕ} (a : Fin n → ZMod 3)
    (v : Fin n → Fin n → ZMod 3)
    (h : ∀ i j, v i j = if i=j then 1 else 0)
    (unramified : ∀ i, ∑ j, a j*v i j=0) : a=0 := by
  funext i
  simpa only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Pi.zero_apply] using unramified i

/-- The degree test for a proposed factorization through multiplication by
three. In degree nine the factor must have degree one. -/
theorem tripling_degree_excluded {d e g : ℕ} (de : d=3 ∨ d=9)
    (factor : d=9*e) (higher : 1 < g) (birational : e=1 → g=1) : False := by
  rcases de with rfl | rfl
  · omega
  · exact (Nat.ne_of_gt higher) (birational (by omega))

/-- An exact rational starting pair and shift for the simultaneous-translation
control. The second starting point has a positive third value as well. -/
theorem control_seed :
    (15:ℚ)^3-2^3=3367 ∧ (16:ℚ)^3-9^3=3367 ∧
      (9:ℚ)^3-2^3=721 ∧ (0:ℚ)<9^3+721 := by norm_num

section Lattice

private def length (n : ℕ) : ℤ := 3*(n:ℤ)+1

def labels (n : ℕ) : Fin 3 → Fin 3 → ℤ :=
  ![![length n,0,0], ![0,length n,0], ![-length n,-length n,1]]

theorem independent_mod_three (n : ℕ) (a : Fin 3 → ZMod 3)
    (zero : ∀ i : Fin 3, ∑ j, a j*(labels n j i : ZMod 3)=0) : a=0 := by
  have e₂ := zero 2
  simp [Fin.sum_univ_three, labels] at e₂
  have e₀ := zero 0
  have e₁ := zero 1
  simp [Fin.sum_univ_three, labels, length, e₂, show (3:ZMod 3)=0 by decide] at e₀ e₁
  funext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

def energy (n : ℕ) (T : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, ((labels n j i : ℝ)+T i)^2

theorem energy_formula (n : ℕ) (T : Fin 3 → ℝ) :
    energy n T=4*(3*(n:ℝ)+1)^2+1+
      3*((T 0)^2+(T 1)^2+(T 2)^2)+2*T 2 := by
  simp [energy, Fin.sum_univ_three, labels, length]
  ring

/-- Even unrestricted real centering can save at most a constant on this
family of triples whose three labels are independent modulo three. -/
theorem no_uniform_contraction (ρ : ℝ) (hr : ρ < 1) :
    ∃ n : ℕ, ∀ T : Fin 3 → ℝ, ρ*energy n 0 < energy n T := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(1-ρ))
  refine ⟨n, fun T => ?_⟩
  have big : 1 < (1-ρ)*(n:ℝ) := by
    have eq := (div_lt_iff₀ (sub_pos.mpr hr)).mp hn
    simpa only [mul_comm] using eq
  have le : (n:ℝ) ≤ 4*(3*(n:ℝ)+1)^2+1 := by
    nlinarith only [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
  have gain := (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hr.le)).trans_lt'
    big
  rw [energy_formula, energy_formula]
  simp only [Pi.zero_apply, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, mul_zero]
  nlinarith only [gain, sq_nonneg (T 0), sq_nonneg (T 1), sq_nonneg (3*T 2+1)]

end Lattice
end OMA.SemiMagicCubes.WholeSquareBandTripleClasses

#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.combination_translate
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.sum_translate
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.center_iff
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.height_budget
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.rank_drop_iff
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.positive_secant_slope
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.no_three_positive_on_line
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.private_orders
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.tripling_degree_excluded
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.control_seed
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.independent_mod_three
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.energy_formula
#print axioms OMA.SemiMagicCubes.WholeSquareBandTripleClasses.no_uniform_contraction
