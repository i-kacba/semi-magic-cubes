import WholeSquareRectangleDefectBound
import WholeSquareRectangleDefectShape

/-! Height bounds using two distinct rectangles of a primitive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleDefectHeight

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareRectangleDefectShape
open WholeSquareMixedCubicBand (ratio)

def span (g : Grid ℤ) := g 2 2 ^ 3-g 0 0 ^ 3
def normalizedSpan (g : Grid ℤ) := span g/gapGcd g
def defect (g : Grid ℤ) (e : Box) : ℚ := 1-(ratio g e.1 e.2)^3

theorem span_eq {g : Grid ℤ} {e f : Box} (t : Shape g e f) :
    span g = t.G*t.M ∧ normalizedSpan g=t.M := by
  have h : span g=t.G*t.M := t.width.symm
  exact ⟨h,by rw [normalizedSpan,h,←t.G_eq,Int.mul_ediv_cancel_left _ t.G_pos.ne']⟩

theorem grid_bound {g : Grid ℤ} (hg : g∈candidates) {e f : Box} (ef : e ≠ f)
    {a b : ℤ} (ap : 0 < a) (bp : 0 < b) (h : (b:ℚ)*defect g e=(a:ℚ)*defect g f) :
    gapGcd g ≤ max a b*(normalizedSpan g)^2 ∧ g 2 2^3 ≤ 2*max a b*(normalizedSpan g)^3 := by
  obtain ⟨t⟩ := shape hg ef
  have pm : t.G*t.M < g 2 2^3 := by
    rw [t.width]
    exact sub_lt_self _ (pow_pos (hg.1.2.1 0 0) 3)
  rw [←t.G_eq,(span_eq t).2]
  exact WholeSquareRectangleDefectBound.height t.G_pos t.M_two pm t.coprime ap bp t.r_bounds
    t.s_bounds t.u_bounds t.v_bounds t.w_bounds t.x_bounds t.distinct (t.cross a b ap bp h)

theorem relative_floor {g : Grid ℤ} (hg : g∈candidates) {e f : Box} (ef : e ≠ f)
    {a b : ℤ} (ap : 0 < a) (bp : 0 < b) (h : (b:ℚ)*defect g e=(a:ℚ)*defect g f) :
    (gapGcd g)^3 ≤ max a b*(span g)^2 ∧
      g 2 2^3*(gapGcd g)^3 ≤ 2*max a b*(span g)^3 := by
  obtain ⟨t⟩ := shape hg ef
  obtain ⟨gb,zb⟩ := grid_bound hg ef ap bp h
  rw [←t.G_eq,(span_eq t).2] at gb
  rw [(span_eq t).2] at zb
  rw [←t.G_eq,(span_eq t).1]
  constructor
  · calc
      t.G^3 = t.G*t.G^2 := by ring
      _ ≤ (max a b*t.M^2)*t.G^2 := mul_le_mul_of_nonneg_right gb (sq_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ (2*max a b*t.M^3)*t.G^3 :=
        mul_le_mul_of_nonneg_right zb (pow_nonneg t.G_pos.le _)
      _ = _ := by ring

theorem repeat_bound {g : Grid ℤ} (hg : g∈candidates) {e f : Box} (ef : e ≠ f)
    (h : ratio g e.1 e.2=ratio g f.1 f.2) :
    gapGcd g < g 2 2^2 ∧ g 2 2^3 ≤ 2*(normalizedSpan g)^3 := by
  have d : (1:ℚ)*defect g e=(1:ℚ)*defect g f := by simp [defect,h]
  have gs := (relative_floor hg ef (a:=1) (b:=1) (by decide) (by decide) d).1
  have zs := (grid_bound hg ef (a:=1) (b:=1) (by decide) (by decide) d).2
  simp only [max_self,one_mul,mul_one] at gs zs
  obtain ⟨t⟩ := shape hg ef
  have sp : 0 ≤ span g := by rw [(span_eq t).1]; exact mul_nonneg t.G_pos.le t.M_pos.le
  have sz : span g < g 2 2 ^3 := sub_lt_self _ (pow_pos (hg.1.2.1 0 0) _)
  have strict := gs.trans_lt (pow_lt_pow_left₀ sz sp (by decide : (2:ℕ) ≠ 0))
  have target : (gapGcd g)^3 < (g 2 2^2)^3 := by
    simpa only [←pow_mul] using strict
  exact ⟨(Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp target,zs⟩

theorem injective_of_large_gcd {g : Grid ℤ} (hg : g∈candidates) (large : g 2 2^2 ≤ gapGcd g) :
    Function.Injective (fun e : Box => ratio g e.1 e.2) := by
  intro e f same
  by_contra distinct
  exact (not_lt_of_ge large) (repeat_bound hg distinct same).1

def proportionHeight (g : Grid ℤ) (e f : Box) : ℤ :=
  let k := defect g e / defect g f
  max k.num (k.den : ℤ)

theorem reduced_bound {g : Grid ℤ} (hg : g∈candidates) {e f : Box} (ef : e ≠ f) :
    gapGcd g ≤ proportionHeight g e f*(normalizedSpan g)^2 ∧
    g 2 2^3 ≤ 2*proportionHeight g e f*(normalizedSpan g)^3 := by
  have pos (i : Box) : 0 < defect g i := by
    obtain ⟨p,h⟩ := WholeSquareMixedCubicBand.ratio_range hg i.1 i.2
    exact sub_pos.mpr (pow_lt_one₀ p.le h (by decide))
  let k := defect g e / defect g f
  have kn : 0 < k.num := Rat.num_pos.mpr (div_pos (pos _) (pos _))
  have kd : 0 < (k.den : ℤ) := by exact_mod_cast k.den_pos
  apply grid_bound hg ef kn kd
  push_cast
  rw [←Rat.mul_den_eq_num k]
  have eq : k*defect g f=defect g e := div_mul_cancel₀ _ (pos f).ne'
  linear_combination -(k.den : ℚ)*eq

theorem height_cutoff {g : Grid ℤ} (hg : g∈candidates) {e f : Box} (ef : e ≠ f)
    {C : ℤ} (h : proportionHeight g e f*(normalizedSpan g)^3 ≤ C*g 2 2^2) :
    g 2 2 ≤ 2*C := by
  have bound := (reduced_bound hg ef).2
  have prod : g 2 2*(g 2 2)^2 ≤ (2*C)*(g 2 2)^2 := by
    nlinarith only [bound,h]
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (hg.1.2.1 2 2))).mp prod

#print axioms reduced_bound
#print axioms height_cutoff
#print axioms span_eq
#print axioms grid_bound
#print axioms relative_floor
#print axioms repeat_bound
#print axioms injective_of_large_gcd
end OMA.SemiMagicCubes.WholeSquareRectangleDefectHeight
