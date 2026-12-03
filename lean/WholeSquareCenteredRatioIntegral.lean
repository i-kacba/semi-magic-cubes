import WholeSquareCenteredRatio

namespace OMA.SemiMagicCubes.WholeSquareCenteredRatio

open ResearchClaims WholeSquareMixedMinor

private theorem sorted_cast {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp only; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp only; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp only; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp only; exact_mod_cast hg.2.2.2.2 i j

/-- Every divisibility lower bound on a nonzero centered integer form can be
combined with the real quadratic estimate. -/
theorem centered_modulus_bound {g : Grid ℤ} (hg : SortedRootGrid g) {M : ℕ}
    (hd : (M : ℤ) ∣ centered g) (hn : centered g ≠ 0) :
    g 0 0 * (M : ℤ) ≤ 7000000 * minor g * (g 2 2 - g 0 0)^2 := by
  have natBound : M ≤ (centered g).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have lowerInt : (M : ℤ) ≤ |centered g| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast natBound
  have lowerCast : ((M : ℤ) : ℝ) ≤ ((|centered g| : ℤ) : ℝ) := Int.cast_le.mpr lowerInt
  have lower : (M : ℝ) ≤ |((centered g : ℤ) : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using lowerCast
  let f : Grid ℝ := fun i j => g i j
  rw [centered_cast] at lower
  have bound := lower.trans (centered_quadratic_bound (sorted_cast hg))
  change (M : ℝ) ≤ 7000000 * minor f * (f 2 2 - f 0 0)^2 / f 0 0 at bound
  have product := (le_div_iff₀ ((sorted_cast hg).2.1 0 0)).mp bound
  rw [mul_comm (M : ℝ)] at product
  unfold f minor m at product
  dsimp only at product
  unfold minor m
  exact_mod_cast product

private theorem delta_bound {A : Fin 3 → ℤ} (ha : StrictMono A) :
    0 ≤ delta A ∧ 4 * delta A ≤ (A 2 - A 0)^3 := by
  let x := A 1 - A 0
  let y := A 2 - A 1
  have hx : 0 ≤ x := sub_nonneg.mpr (ha (by decide : (0 : Fin 3) < 1)).le
  have hy : 0 ≤ y := sub_nonneg.mpr (ha (by decide : (1 : Fin 3) < 2)).le
  have h : A 2 - A 0 = x + y := by dsimp [x,y]; ring
  change 0 ≤ x*y*(A 2-A 0) ∧ 4*(x*y*(A 2-A 0)) ≤ (A 2-A 0)^3
  rw [h]
  exact ⟨by positivity,by nlinarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg hx hy)]⟩

private theorem gap_width_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    1024 * SixGaps.gapProduct g ≤ (g 2 2^3-g 0 0^3)^6 := by
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3
  let U := A 2-A 0
  let V := B 2-B 0
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have ha : StrictMono A := fun _ _ h => cube (hg.2.2.2.1 0 h)
  have hb : StrictMono B := fun _ _ h => cube (hg.2.2.1 0 h)
  have ap : 0 ≤ U := sub_nonneg.mpr (ha (by decide : (0 : Fin 3) < 2)).le
  have bp : 0 ≤ V := sub_nonneg.mpr (hb (by decide : (0 : Fin 3) < 2)).le
  obtain ⟨da,ua⟩ := delta_bound ha
  obtain ⟨db,vb⟩ := delta_bound hb
  have hmul := mul_le_mul ua vb (mul_nonneg (by decide : (0 : ℤ) ≤ 4) db) (pow_nonneg ap 3)
  have balance : 4*(U*V) ≤ (U+V)^2 := by nlinarith only [sq_nonneg (U-V)]
  have cubes := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(U*V)) balance 3
  have eq : SixGaps.gapProduct g = delta A * delta B := by
    simp only [SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
      indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,delta,A,B]
    ring
  have sum : U+V = g 2 2^3-g 0 0^3 := by
    dsimp [U,V,A,B]
    linarith only [hg.2.2.2.2 2 2]
  calc
    _ = 64*((4*delta A)*(4*delta B)) := by rw [eq]; ring
    _ ≤ 64*(U^3*V^3) := mul_le_mul_of_nonneg_left hmul (by decide)
    _ = (4*(U*V))^3 := by ring
    _ ≤ ((U+V)^2)^3 := cubes
    _ = _ := by rw [sum]; ring

/-- In the shallow range, combining the modulus with the six-gap product
imposes an eighth-power bound on the root width. -/
theorem centered_modulus_shallow_width {g : Grid ℤ} (hg : SortedRootGrid g)
    (shallow : 100*g 2 2 ≤ 101*g 0 0) {M : ℕ}
    (hd : (M : ℤ) ∣ centered g) (hn : centered g ≠ 0) :
    (M : ℤ)*(g 0 0)^5 < 600000*(g 2 2-g 0 0)^8 := by
  let a := g 0 0
  let Z := g 2 2
  let h := Z-a
  let K := minor g
  have ap : 0 < a := hg.2.1 0 0
  have az : a < Z := (hg.2.2.1 0 (by decide : (0 : Fin 3) < 2)).trans
    (hg.2.2.2.1 2 (by decide : (0 : Fin 3) < 2))
  have hp : 0 < h := sub_pos.mpr az
  have zp := ap.trans az
  have short : 10*Z ≤ 11*a := by change 100*Z ≤ 101*a at shallow; omega
  have quad : Z^2+Z*a+a^2 ≤ 4*a^2 := by
    have sq := mul_le_mul short short (by positivity : 0 ≤ 10*Z) (by positivity : 0 ≤ 11*a)
    have mix := mul_le_mul_of_nonneg_right short ap.le
    nlinarith only [sq,mix,sq_nonneg a]
  have cubeWidth : Z^3-a^3 ≤ 4*a^2*h := by
    calc
      _ = (Z^2+Z*a+a^2)*h := by dsimp [h]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right quad hp.le
  have nonneg : 0 ≤ Z^3-a^3 := sub_nonneg.mpr (pow_le_pow_left₀ ap.le az.le 3)
  have width6 := pow_le_pow_left₀ nonneg cubeWidth 6
  have minorBound : 243*a^4*K < 20*h^6 := by
    have scaled : (1024*a^12)*(243*a^4*K) < (1024*a^12)*(20*h^6) := calc
      _ = 1024*(243*a^16*K) := by ring
      _ < 1024*(5*SixGaps.gapProduct g) :=
        mul_lt_mul_of_pos_left (magnitude_int hg).1 (by decide)
      _ ≤ 5*(Z^3-a^3)^6 := by linarith only [gap_width_bound hg]
      _ ≤ 5*(4*a^2*h)^6 := mul_le_mul_of_nonneg_left width6 (by decide)
      _ = _ := by ring
    exact lt_of_mul_lt_mul_left scaled (by positivity)
  have bound : 243*((M : ℤ)*a^5) < 140000000*h^8 := calc
    _ = (243*a^4)*(a*(M : ℤ)) := by ring
    _ ≤ (243*a^4)*(7000000*K*h^2) :=
      mul_le_mul_of_nonneg_left (centered_modulus_bound hg hd hn) (by positivity)
    _ = (7000000*h^2)*(243*a^4*K) := by ring
    _ < (7000000*h^2)*(20*h^6) := mul_lt_mul_of_pos_left minorBound (by positivity)
    _ = _ := by ring
  linarith only [bound,pow_nonneg hp.le 8]

#print axioms centered_modulus_bound
#print axioms centered_modulus_shallow_width

end OMA.SemiMagicCubes.WholeSquareCenteredRatio
