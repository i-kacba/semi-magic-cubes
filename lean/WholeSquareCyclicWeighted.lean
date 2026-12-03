import WholeSquareCyclicContent
import WholeSquareFaceNormCofactor

/-! Exact integral equations after the six strip contents are extracted. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclicContent

open ResearchClaims PrimitiveRoots WholeSquareCanonicalFibres
open WholeSquareCubicSlopeDet (three_cases next prev next_zero next_one next_two prev_zero prev_one prev_two)
open WholeSquareFaceNormCofactor (vertical horizontal)

def axis (g : Grid ℤ) : ℤ := ∏ i, (strip g i : ℤ)

def scale (g : Grid ℤ) (i : I) : ℤ := (strip g (next i) : ℤ) * strip g (prev i)

theorem scale_pos {g : Grid ℤ} (pos : ∀ i j, 0 < g i j) (i : I) : 0 < scale g i :=
  mul_pos (by exact_mod_cast strip_pos pos (next i)) (by exact_mod_cast strip_pos pos (prev i))

theorem axis_scale (g : Grid ℤ) (i : I) : (strip g i : ℤ) * scale g i = axis g := by
  rw [axis,Fin.prod_univ_three]
  rcases three_cases i with rfl | rfl | rfl <;>
    simp only [scale,next_zero,next_one,next_two,prev_zero,prev_one,prev_two] <;> ring

private theorem next_ne (i : I) : next i ≠ i := by
  fin_cases i <;> decide

private theorem prev_ne (i : I) : prev i ≠ i := by
  fin_cases i <;> decide

private theorem next_prev_ne (i : I) : next i ≠ prev i := by
  fin_cases i <;> decide

theorem scale_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    scale g i * scale (flip g) j ∣ g i j := by
  have flip_prim : Primitive (flip g) := fun p hp h => prim p hp (fun i j => h j i)
  have ss (f : Grid ℤ) (pr : Primitive f) (i j : I) : scale f i ∣ f i j := by
    refine (same_axis_coprime pr (next_prev_ne i)).isCoprime.mul_dvd ?_ ?_
    · exact (strip_iff f (next i) _).mp dvd_rfl i j (next_ne i).symm
    · exact (strip_iff f (prev i) _).mp dvd_rfl i j (prev_ne i).symm
  have co (k l : I) := (transverse_coprime hg prim k l).isCoprime
  exact ((co (next i) (next j)).mul_right (co (next i) (prev j))).mul_left
    ((co (prev i) (next j)).mul_right (co (prev i) (prev j))) |>.mul_dvd
      (ss g prim i j) (ss (flip g) flip_prim j i)

theorem integral_factors {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    ∃ u : Grid ℤ, (∀ i j, 0 < u i j) ∧
      ∀ i j, g i j = (scale g i * scale (flip g) j)*u i j := by
  choose u hu using scale_dvd hg prim
  exact ⟨u,fun i j => pos_of_mul_pos_right ((hu i j) ▸ hg.2.1 i j)
    (mul_pos (scale_pos hg.2.1 i) (scale_pos (fun i j => hg.2.1 j i) j)).le,hu⟩

theorem transProd_factored {g u : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (fac : ∀ i j, g i j = (scale g i * scale (flip g) j)*u i j)
    (σ : Equiv.Perm I) :
    WholeSquareCanonicalPrimitive.transProd g σ =
      (content g : ℤ)^2 * WholeSquareCanonicalPrimitive.transProd u σ := by
  have prodScale (f : Grid ℤ) : (∏ i, scale f i) = (axis f)^2 := by
    rw [axis,Fin.prod_univ_three,Fin.prod_univ_three]
    simp only [scale,next_zero,next_one,next_two,prev_zero,prev_one,prev_two]
    ring
  have eq : axis g * axis (flip g) = (content g : ℤ) := by
    have e := congrArg (fun n : ℕ => (n : ℤ)) (product_eq_content hg prim)
    push_cast at e
    exact e
  have perm : scale (flip g) (σ 0) * scale (flip g) (σ 1) * scale (flip g) (σ 2) =
      (axis (flip g))^2 := by
    simpa only [Fin.prod_univ_three] using ((Equiv.prod_comp σ (scale (flip g))).trans (prodScale _))
  have raw : scale g 0*scale g 1*scale g 2=(axis g)^2 := by
    simpa only [Fin.prod_univ_three] using prodScale g
  unfold WholeSquareCanonicalPrimitive.transProd
  rw [fac 0 _,fac 1 _,fac 2 _,←eq]
  calc
    _ = (scale g 0*scale g 1*scale g 2) *
      (scale (flip g) (σ 0)*scale (flip g) (σ 1)*scale (flip g) (σ 2)) *
      (u 0 (σ 0)*u 1 (σ 1)*u 2 (σ 2)) := by ring
    _ = _ := by rw [raw,perm]; ring

private theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g (prev i) j^3 - g (next i) j^3 = vertical g i := by
  unfold vertical
  linarith only [AxialSearch.rectangle hg (prev i) (next i) j 0]

theorem gap_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i : I) :
    ((strip g i : ℤ) * axis (flip g))^3 ∣ vertical g i := by
  have row : (strip g i : ℤ)^3 ∣ vertical g i := by
    rw [←gap_at hg i 0]
    exact dvd_sub (pow_dvd_pow_of_dvd ((strip_iff g i _).mp dvd_rfl (prev i) 0 (prev_ne i)) 3)
      (pow_dvd_pow_of_dvd ((strip_iff g i _).mp dvd_rfl (next i) 0 (next_ne i)) 3)
  have vc (j : I) : (strip (flip g) j : ℤ)^3 ∣ vertical g i := by
    obtain ⟨l,lj⟩ := exists_ne j
    rw [←gap_at hg i l]
    exact dvd_sub (pow_dvd_pow_of_dvd ((strip_iff (flip g) j _).mp dvd_rfl l (prev i) lj) 3)
      (pow_dvd_pow_of_dvd ((strip_iff (flip g) j _).mp dvd_rfl l (next i) lj) 3)
  have axis_dvd : (axis (flip g))^3 ∣ vertical g i := by
    unfold axis
    rw [←Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro j _ l _ ne
      exact (same_axis_coprime (g:=flip g) (fun p hp h => prim p hp (fun i j => h j i)) ne).isCoprime.pow
    · exact fun j _ => vc j
  have co (j : I) := (transverse_coprime hg prim i j).isCoprime
  have all : IsCoprime (strip g i : ℤ) (axis (flip g)) := by
    rw [axis,Fin.prod_univ_three]
    exact ((co 0).mul_right (co 1)).mul_right (co 2)
  rw [mul_pow]
  exact all.pow.mul_dvd row axis_dvd

/-- Each column must realize the same reduced vertical gap, with the
cube of its omitted-column content as the exact coefficient. -/
theorem weighted_gap {g u : Grid ℤ} (hg : SortedRootGrid g) (i j : I)
    (fac : ∀ k l, g k l = (scale g k * scale (flip g) l)*u k l)
    {s : ℤ} (es : vertical g i = ((strip g i : ℤ)*axis (flip g))^3*s) :
    (strip (flip g) j : ℤ)^3*s =
      ((strip g (next i) : ℤ)*u (prev i) j)^3-((strip g (prev i) : ℤ)*u (next i) j)^3 := by
  have t1 : scale g (prev i) = (strip g i : ℤ)*strip g (next i) := by
    rcases three_cases i with rfl | rfl | rfl <;>
      simp only [scale,next_zero,next_one,next_two,prev_zero,prev_one,prev_two]
  have t2 : scale g (next i) = (strip g i : ℤ)*strip g (prev i) := by
    rcases three_cases i with rfl | rfl | rfl <;>
      simp only [scale,next_zero,next_one,next_two,prev_zero,prev_one,prev_two] <;> ring
  have e := gap_at hg i j
  rw [fac (prev i) j,fac (next i) j,t1,t2,es,←axis_scale (flip g) j] at e
  have nz : ((strip g i : ℤ)*scale (flip g) j)^3 ≠ 0 := by
    have sp : (0:ℤ) < strip g i := by exact_mod_cast strip_pos hg.2.1 i
    exact (pow_pos (mul_pos sp (scale_pos (fun i j => hg.2.1 j i) j)) 3).ne'
  apply mul_left_cancel₀ nz
  linear_combination -e

theorem factored_gapProduct {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (content g : ℤ)^12 ∣ SixGaps.gapProduct g := by
  have axis_gap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
      (axis g)^3*(axis (flip g))^9 ∣ ∏ i, SixGaps.gap g i := by
    have h := Finset.prod_dvd_prod_of_dvd (s:=Finset.univ)
      (fun i => ((strip g i : ℤ)*axis (flip g))^3) (vertical g)
      (fun i _ => gap_dvd hg prim i)
    rw [Fin.prod_univ_three,Fin.prod_univ_three] at h
    have ident : vertical g 0*vertical g 1*vertical g 2 =
        -(SixGaps.gap g 0*SixGaps.gap g 1*SixGaps.gap g 2) := by
      change (g 2 0^3-g 1 0^3)*(g 0 0^3-g 2 0^3)*(g 1 0^3-g 0 0^3) =
        -((g 1 0^3-g 0 0^3)*(g 2 0^3-g 0 0^3)*(g 2 0^3-g 1 0^3))
      ring
    rw [ident,dvd_neg] at h
    have row : axis g = (strip g 0 : ℤ)*strip g 1*strip g 2 := Fin.prod_univ_three _
    have expand : (axis g)^3*(axis (flip g))^9 =
        ((strip g 0 : ℤ)*axis (flip g))^3 * ((strip g 1 : ℤ)*axis (flip g))^3 *
          ((strip g 2 : ℤ)*axis (flip g))^3 := by
      rw [row]
      ring
    rw [expand,Fin.prod_univ_three]
    exact h
  have flip_prim : Primitive (flip g) := fun p hp h => prim p hp (fun i j => h j i)
  have dv := mul_dvd_mul (axis_gap hg prim) (axis_gap (AxialSearch.transpose_grid hg) flip_prim)
  change (axis g^3*axis (flip g)^9)*(axis (flip g)^3*axis g^9) ∣ SixGaps.gapProduct g at dv
  have eq : axis g * axis (flip g) = (content g : ℤ) := by
    have e := congrArg (fun n : ℕ => (n : ℤ)) (product_eq_content hg prim)
    push_cast at e
    exact e
  rw [←eq]
  have e : (axis g * axis (flip g))^12 =
      (axis g^3*axis (flip g)^9)*(axis (flip g)^3*axis g^9) := by ring
  simpa only [e] using dv

/-- The gap capacity available to the two axes. -/
theorem axis_capacity {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    axis g * (axis (flip g))^3 < (g 2 2)^3 := by
  let Z := g 2 2
  let C := axis (flip g)
  let r (i : I) := (strip g i : ℤ)
  have cp : 0 < C := Finset.prod_pos fun i _ => by exact_mod_cast strip_pos (fun i j => hg.2.1 j i) i
  have pos (i : I) : 0 < r i*C := mul_pos
    (show (0:ℤ) < (strip g i : ℤ) by exact_mod_cast strip_pos hg.2.1 i) cp
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have bound (i : I) : r i*C < Z := by
    have d := gap_dvd hg prim i
    have rootCap (k : I) : g k 0 ≤ Z :=
      ((hg.2.2.1 k).monotone (Fin.le_last 0)).trans
        ((hg.2.2.2.1 2).monotone (Fin.le_last k))
    have vn : vertical g i ≠ 0 := by
      unfold vertical
      exact sub_ne_zero.mpr (mono.injective.ne ((hg.2.2.2.1 0).injective.ne (next_prev_ne i).symm))
    have cap : |vertical g i| < Z^3 := by
      apply abs_lt.mpr
      unfold vertical
      constructor <;> linarith only [mono.monotone (rootCap (next i)),mono.monotone (rootCap (prev i)),
        pow_pos (hg.2.1 (next i) 0) 3,pow_pos (hg.2.1 (prev i) 0) 3]
    have da : (r i*C)^3 ∣ |vertical g i| := by
      by_cases h : 0 ≤ vertical g i
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg (lt_of_not_ge h),dvd_neg]
    exact mono.lt_iff_lt.mp ((Int.le_of_dvd (abs_pos.mpr vn) da).trans_lt cap)
  calc
    axis g * C^3 = (r 0*C)*(r 1*C)*(r 2*C) := by
      rw [axis,Fin.prod_univ_three]
      dsimp only [r]
      ring
    _ < Z*Z*Z := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (bound 0) (pos 1) |>.trans
      (mul_lt_mul_of_pos_left (bound 1) (hg.2.1 2 2))) (pos 2) |>.trans
        (mul_lt_mul_of_pos_left (bound 2) (mul_pos (hg.2.1 2 2) (hg.2.1 2 2)))
    _ = _ := by dsimp [Z]; ring

#print axioms integral_factors
#print axioms transProd_factored
#print axioms gap_dvd
#print axioms weighted_gap
#print axioms factored_gapProduct
#print axioms axis_capacity

end OMA.SemiMagicCubes.WholeSquareCyclicContent
