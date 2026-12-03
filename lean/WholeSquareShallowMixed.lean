import WholeSquareMixedHeight

/-! A cubic bound in the outer mixed difference when the extreme roots are close. -/
namespace OMA.SemiMagicCubes.WholeSquareShallowMixed

open ResearchClaims WholeSquareMixedHeight WholeSquareMixedMinor

private theorem delta_bound {f : Fin 3 → ℤ} (hf : StrictMono f) :
    0 ≤ delta f ∧ 4*delta f ≤ (f 2-f 0)^3 := by
  let x := f 1-f 0
  let y := f 2-f 1
  have hx : 0 ≤ x := sub_nonneg.mpr (hf (by decide : (0 : Fin 3) < 1)).le
  have hy : 0 ≤ y := sub_nonneg.mpr (hf (by decide : (1 : Fin 3) < 2)).le
  have sum : f 2-f 0 = x+y := by dsimp [x,y]; ring
  change 0 ≤ x*y*(f 2-f 0) ∧ 4*(x*y*(f 2-f 0)) ≤ (f 2-f 0)^3
  rw [sum]
  exact ⟨by positivity, by nlinarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg hx hy)]⟩

private theorem gapProduct_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    16*SixGaps.gapProduct g ≤ ((g 0 2^3-g 0 0^3)*(g 2 0^3-g 0 0^3))^3 := by
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have aStrict : StrictMono A := fun _ _ h => cube (hg.2.2.2.1 0 h)
  have bStrict : StrictMono B := fun _ _ h => cube (hg.2.2.1 0 h)
  have a := delta_bound aStrict
  have b := delta_bound bStrict
  have eq : SixGaps.gapProduct g = delta A * delta B := by
    simp only [SixGaps.gapProduct, SixGaps.gap, SixGaps.transpose, Fin.prod_univ_three,
      indexPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, delta, A, B]
    ring
  rw [eq]
  change 16*(delta A*delta B) ≤ ((B 2-B 0)*(A 2-A 0))^3
  calc
    _ = (4*delta A)*(4*delta B) := by ring
    _ ≤ (A 2-A 0)^3*(B 2-B 0)^3 :=
      mul_le_mul a.2 b.2 (mul_nonneg (by decide) b.1)
        ((mul_nonneg (by decide) a.1).trans a.2)
    _ = _ := by ring

private theorem cube_gap_bound {a b Z : ℤ} (ha : 0 ≤ a) (ab : a ≤ b) (bZ : b ≤ Z) :
    b^3-a^3 ≤ 3*Z^2*(b-a) := by
  have hb := ha.trans ab
  have hz := hb.trans bZ
  have az := ab.trans bZ
  have aa := mul_le_mul az az ha hz
  have bb := mul_le_mul bZ bZ hb hz
  have ap := mul_le_mul az bZ hb hz
  have q : a^2+a*b+b^2 ≤ 3*Z^2 := by nlinarith only [aa,bb,ap]
  calc
    _ = (a^2+a*b+b^2)*(b-a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr ab)

/-- The coefficient 1460 follows from the sharp product bound for the six gaps
and the comparison between the extreme roots. -/
theorem height_strong {g : Grid ℤ} (hg : SortedRootGrid g)
    (shallow : 2*g 2 2 ≤ 3*g 0 0) :
    g 2 2 * minor g < 1460*(outer g)^3 := by
  let a := g 0 0
  let b := g 0 2
  let c := g 2 0
  let Z := g 2 2
  let S := outer g
  let K := minor g
  let U := b^3-a^3
  let V := c^3-a^3
  have ap : 0 < a := hg.2.1 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have kp : 0 < K := minor_pos_int hg
  have ab : a < b := hg.2.2.1 0 (by decide : (0 : Fin 3) < 2)
  have ac : a < c := hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 2)
  have bZ : b < Z := hg.2.2.2.1 2 (by decide : (0 : Fin 3) < 2)
  have cZ : c < Z := hg.2.2.1 2 (by decide : (0 : Fin 3) < 2)
  have eq : S = b+c-a-Z := rfl
  have cubeEq : a^3+Z^3=b^3+c^3 := by
    dsimp [a,b,c,Z]
    linarith only [AxialSearch.rectangle hg 0 2 0 2]
  have sp : 0 < S := mixed_difference_pos _ _ _ _ ap ab ac cubeEq
  have area : (b-a)*(c-a) < S*(Z+S) := by
    simpa only [eq,show Z+(b+c-a-Z)=b+c-a by ring] using area_upper ap ab ac cZ cubeEq
  change 2*Z ≤ 3*a at shallow
  have smax : 3*S ≤ Z := by linarith only [eq,bZ.le,cZ.le,shallow]
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have vp : 0 < V := sub_pos.mpr (cube ac)
  have product : U*V < 12*S*Z^5 := by
    calc
      _ ≤ (3*Z^2*(b-a))*(3*Z^2*(c-a)) :=
        mul_le_mul (cube_gap_bound ap.le ab.le bZ.le) (cube_gap_bound ap.le ac.le cZ.le)
          vp.le (mul_nonneg (by positivity) (sub_nonneg.mpr ab.le))
      _ = (9*Z^4)*((b-a)*(c-a)) := by ring
      _ < (9*Z^4)*(S*(Z+S)) := mul_lt_mul_of_pos_left area (by positivity)
      _ = (3*S*Z^4)*(3*(Z+S)) := by ring
      _ ≤ (3*S*Z^4)*(4*Z) :=
        mul_le_mul_of_nonneg_left (by linarith only [smax]) (by positivity)
      _ = _ := by ring
  have first : 3888*a^16*K < 8640*S^3*Z^15 := by
    calc
      _ = 16*(243*a^16*K) := by ring
      _ < 16*(5*SixGaps.gapProduct g) :=
        mul_lt_mul_of_pos_left (magnitude_int hg).1 (by decide)
      _ = 5*(16*SixGaps.gapProduct g) := by ring
      _ ≤ 5*(U*V)^3 := mul_le_mul_of_nonneg_left (gapProduct_bound hg) (by decide)
      _ < 5*(12*S*Z^5)^3 := mul_lt_mul_of_pos_left (cube product) (by decide)
      _ = _ := by ring
  have lower : (2 : ℤ)^16*Z^16 ≤ (3 : ℤ)^16*a^16 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : 0≤2*Z) shallow 16
  have scaled : (3888*2^16*Z^15)*(Z*K) < (3888*2^16*Z^15)*(1460*S^3) := by
    calc
      _ = (3888*K)*(2^16*Z^16) := by ring
      _ ≤ (3888*K)*(3^16*a^16) := mul_le_mul_of_nonneg_left lower (by positivity)
      _ = 3^16*(3888*a^16*K) := by ring
      _ < 3^16*(8640*S^3*Z^15) := mul_lt_mul_of_pos_left first (by decide)
      _ = (3^16*8640)*(S^3*Z^15) := by ring
      _ ≤ (3888*2^16*1460)*(S^3*Z^15) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left scaled (by positivity)

theorem height {g : Grid ℤ} (hg : SortedRootGrid g) (shallow : 2*g 2 2 ≤ 3*g 0 0) :
    g 2 2 * minor g ≤ 4800*(outer g)^3 := by
  have sp : 0 < outer g := lt_of_lt_of_le (by decide) (SpreadHeight.outer_mixed_at_least_24 hg)
  exact (height_strong hg shallow).le.trans
    (mul_le_mul_of_nonneg_right (by decide) (pow_nonneg sp.le 3))

#print axioms height_strong
#print axioms height

end OMA.SemiMagicCubes.WholeSquareShallowMixed
