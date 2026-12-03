import SpreadHeight
import WholeSquarePrimitiveFiniteness
import WholeSquareMixedDistortion
import WholeSquareMixedMinor

/-! Bounds in terms of the mixed difference of the outer root rectangle. -/

namespace OMA.SemiMagicCubes.WholeSquareMixedHeight

open ResearchClaims

def outer (g : Grid ℤ) := g 0 2+g 2 0-g 0 0-g 2 2

/-- At the outer rectangle the product of the horizontal and vertical root
spans is bounded above as well as below by the mixed difference times a height. -/
theorem area_upper {a b c d : ℤ} (ha : 0 < a) (ab : a < b) (ac : a < c)
    (cd : c < d) (cube : a^3+d^3=b^3+c^3) :
    (b-a)*(c-a) < (b+c-a-d)*(b+c-a) := by
  let s := b+c-a
  let m := b+c-a-d
  have sm : 0 < m := mixed_difference_pos _ _ _ _ ha ab ac cube
  have ds : d < s := by dsimp [s,m] at *; omega
  have sp : 0 < s := (ha.trans ac).trans (cd.trans ds)
  have dp : 0 < d := (ha.trans ac).trans cd
  have ltq : s^2+s*d+d^2 < 3*s^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ds) sp,mul_pos (sub_pos.mpr ds) dp]
  have ident : m*(s^2+s*d+d^2) = 3*((b-a)*(c-a))*(b+c) := by
    dsimp [m,s]; linear_combination -cube
  have area : 0 < (b-a)*(c-a) := mul_pos (sub_pos.mpr ab) (sub_pos.mpr ac)
  have extra := mul_pos area ha
  have bound := mul_lt_mul_of_pos_left ltq sm
  apply lt_of_mul_lt_mul_right _ sp.le
  change ((b-a)*(c-a))*s < (m*s)*s
  have eq : b+c=s+a := by dsimp [s]; ring
  rw [eq] at ident
  linarith only [ident,bound,extra]

/-- Every bound on the least root relative to the shorter span gives a
polynomial height bound. Here the relative estimate is an explicit hypothesis. -/
private theorem short_span {a Z s t M : ℤ} (sp : 0<s) (st : s≤t)
    (mp : 1≤M) (mz : M<Z) (eq : a+s+t=Z+M)
    (area : s*t<M*(Z+M)) (edge : Z^2<(a+s)^3)
    (relative : a ≤ 31*M^2*s) : Z < 8192*M^5 := by
  have zp : 0 < Z := by omega
  have mup : M*(Z+M) ≤ 2*M*Z := by
    nlinarith only [mul_nonneg (by omega : 0≤M) (sub_nonneg.mpr mz.le)]
  by_cases shallow : Z ≤ 2*a
  · have ss : s^2 < 2*M*Z := by
      nlinarith only [area,mup,mul_nonneg sp.le (sub_nonneg.mpr st)]
    have low : Z ≤ 62*M^2*s := by linarith only [shallow,relative]
    have zz := pow_le_pow_left₀ zp.le low 2
    have rhs := mul_lt_mul_of_pos_left ss (by positivity : 0<3844*M^4)
    apply lt_of_mul_lt_mul_right _ zp.le
    nlinarith only [zz,rhs,mul_pos (pow_pos (by omega : 0<M) 5) zp]
  · have large : Z < 4*t := by omega
    have h := mul_lt_mul_of_pos_left large sp
    have sl : s < 8*M := by
      apply lt_of_mul_lt_mul_right _ zp.le
      linarith only [h,area,mup]
    have sBound : a+s ≤ 256*M^3 := by
      have z := mul_lt_mul_of_pos_left sl (by positivity : 0<31*M^2)
      have mm : M ≤ M^3 := by simpa using (pow_le_pow_right₀ mp (show 1≤3 by decide))
      linarith only [relative,sl,z,mm]
    have raised := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone sBound
    have more : M^9 ≤ M^10 := pow_le_pow_right₀ mp (by decide)
    have cap : Z^2 < (8192*M^5)^2 := by
      nlinarith only [edge,raised,mul_le_mul_of_nonneg_left more (by decide : (0:ℤ) ≤ 16777216),
        pow_pos (by omega : 0<M) 10]
    by_contra! h
    exact cap.not_ge (pow_le_pow_left₀ (by positivity) h 2)

theorem height_of_relative {g : Grid ℤ} (hg : SortedRootGrid g)
    (relative : g 0 0 ≤ 31*(outer g)^2*min (g 0 2-g 0 0) (g 2 0-g 0 0)) :
    g 2 2 < 8192*(outer g)^5 := by
  let a := g 0 0
  let b := g 0 2
  let c := g 2 0
  let Z := g 2 2
  let M := outer g
  have ap : 0<a := hg.2.1 0 0
  have ab : a<b := hg.2.2.1 0 (show (0:Fin 3)<2 by decide)
  have ac : a<c := hg.2.2.2.1 0 (show (0:Fin 3)<2 by decide)
  have bZ : b<Z := hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)
  have cZ : c<Z := hg.2.2.1 2 (show (0:Fin 3)<2 by decide)
  have cube : a^3+Z^3=b^3+c^3 := by linarith only [AxialSearch.rectangle hg 0 2 0 2]
  have mid : M=b+c-a-Z := rfl
  have mp : 1 ≤ M := le_trans (by decide : (1:ℤ)≤24) (SpreadHeight.outer_mixed_at_least_24 hg)
  have area : (b-a)*(c-a)<M*(Z+M) := by
    simpa only [mid,show Z+(b+c-a-Z)=b+c-a by ring] using area_upper ap ab ac cZ cube
  have smallB := AxialSearch.square_lt_cube_gap (ap.trans ac) cZ
  have smallC := AxialSearch.square_lt_cube_gap (ap.trans ab) bZ
  change a ≤ 31*M^2*min (b-a) (c-a) at relative
  rcases le_total (b-a) (c-a) with order | order
  · rw [min_eq_left order] at relative
    apply short_span (sub_pos.mpr ab) order mp (by omega) (by omega) area _ relative
    have : a+(b-a)=b := by ring
    rw [this]; linarith only [smallB,cube,pow_pos ap 3]
  · rw [min_eq_right order] at relative
    apply short_span (sub_pos.mpr ac) order mp (by omega) (by omega)
      (by simpa only [mul_comm (c-a) (b-a)] using area) _ relative
    have : a+(c-a)=c := by ring
    rw [this]; linarith only [smallC,cube,pow_pos ap 3]

/-- The four adjacent root differences together control the height of every grid. -/
theorem height {g : Grid ℤ} (hg : SortedRootGrid g) : g 2 2 < 8192*(outer g)^5 :=
  height_of_relative hg (WholeSquareMixedDistortion.min_of_pos_det hg
    (WholeSquareMixedMinor.minor_pos_int hg))

theorem finite_iff_bounded_outer :
    WholeSquarePrimitiveFiniteness.candidates.Finite ↔
    ∃ B : ℤ, ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates, outer g ≤ B := by
  constructor
  · intro finite
    obtain ⟨B,hB⟩ := (finite.image outer).bddAbove
    exact ⟨B,fun g hg => hB ⟨g,hg,rfl⟩⟩
  · rintro ⟨B,bound⟩
    have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) (8192*B^5)}.Finite :=
      Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
    apply box.subset
    intro g hg i j
    have h := hg.1
    have row := (h.2.2.1 i).monotone (show j≤2 by omega)
    have col := (h.2.2.2.1 2).monotone (show i≤2 by omega)
    have powBound := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 5)).monotone (bound g hg)
    exact ⟨h.2.1 i j,(row.trans col).trans ((height h).le.trans (by linarith only [powBound]))⟩

#print axioms area_upper
#print axioms height_of_relative
#print axioms height
#print axioms finite_iff_bounded_outer

end OMA.SemiMagicCubes.WholeSquareMixedHeight
