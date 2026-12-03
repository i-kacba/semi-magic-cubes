import WholeSquareCommonTwistProjection
import Mathlib

/-! Reconstruction in the fixed product of the six read curves and
the two curves for the physical gap ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareSixReadPole
open WholeSquareMatchedAxisOrbits (line line_data)
open WholeSquareProjectiveUniform (normalized tr tr_normalized)
open WholeSquareTwistCouplingBounds (gap)
open WholeSquareTwistCouplingProducts (axis)
open ResearchClaims (Grid)

def poleColumn (x y z t : ℚ) := (x-y)/(x-z)*(z-t)/(y-t)

theorem pole_fibre {x y z t a b c : ℚ} (xz : x≠z) (xt : x≠t) (yt : y≠t)
    (zt : z≠t) (tp : t≠0) (t₁ : 1-t≠0)
    (r₀ : a*(x-t)=t*(1-t)) (r₁ : b*(y-t)=t*(1-t))
    (r₂ : c*(z-t)=t*(1-t)) :
    (b-a)/(c-a)=poleColumn x y z t := by
  have aa : a=t*(1-t)/(x-t) := (eq_div_iff (sub_ne_zero.mpr xt)).mpr r₀
  have bb : b=t*(1-t)/(y-t) := (eq_div_iff (sub_ne_zero.mpr yt)).mpr r₁
  have cc : c=t*(1-t)/(z-t) := (eq_div_iff (sub_ne_zero.mpr zt)).mpr r₂
  rw [aa,bb,cc]
  have den : t*(1-t)/(z-t)-t*(1-t)/(x-t)≠0 := by
    intro e
    have e' := (div_eq_div_iff (sub_ne_zero.mpr zt) (sub_ne_zero.mpr xt)).mp (sub_eq_zero.mp e)
    exact xz (by linarith only [mul_left_cancel₀ (mul_ne_zero tp t₁) e'])
  apply (div_eq_iff den).mpr
  unfold poleColumn
  field_simp [sub_ne_zero.mpr xz,sub_ne_zero.mpr xt,sub_ne_zero.mpr yt,sub_ne_zero.mpr zt]
  ring

theorem physical_reconstruction {g : Grid ℚ} (hg : g∈normalized) (i : Fin 3) :
    let H := gap 0 2 g
    let t := axis g
    let r := line g i
    r≠t ∧ g i 0^3*(r-t)=H*t*(1-r) ∧
    g i 1^3*(r-t)=H*t*(1-t) ∧ g i 2^3*(r-t)=H*(1-t)*r := by
  dsimp only
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have dn := (sub_pos.mpr (mono (hg.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))).ne'
  have pos := (WholeSquareTwistCouplingProducts.axis_data hg).1
  have small := (WholeSquareTwistCouplingProducts.axis_data hg).2.1
  have H : 0<gap 0 2 g := sub_pos.mpr (mono (hg.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have eq : g i 1^3*(line g i-axis g)=gap 0 2 g*axis g*(1-axis g) := by
    rw [WholeSquareMatchedAxisOrbits.line_shift hg]
    unfold axis gap
    field_simp [dn,nz]; ring
  have ne : line g i≠axis g := by
    intro same; rw [same,sub_self,mul_zero] at eq
    exact (mul_pos (mul_pos H pos) (sub_pos.mpr small)).ne eq
  refine ⟨ne,?_,eq,?_⟩
  · rw [(line_data hg i).2.2]
    have w := congrArg (fun z : ℚ => z*(g i 0/g i 1)^3) eq
    field_simp [nz] at w ⊢
    linear_combination w
  · have w := congrArg (fun z : ℚ => z*(g i 2/g i 1)^3) eq
    change g i 2^3*(line g i-axis g) =
      gap 0 2 g*(1-axis g)*(axis g*(g i 2/g i 1)^3)
    field_simp [nz] at w ⊢
    linear_combination w

theorem branch_preimages {x y z t : ℚ} (xy : y<x) (yz : z<y) :
    let u := (x-y)/(x-z)
    (u*(z-t)=0 ↔ t=z) ∧ (u*(z-t)=y-t ↔ t=x) ∧ (y-t=0 ↔ t=y) := by
  dsimp only
  have xp := sub_pos.mpr xy
  have xz := sub_pos.mpr (yz.trans xy)
  have yn := (sub_pos.mpr yz).ne'
  have u := div_pos xp xz
  constructor
  · simp [u.ne',sub_eq_zero,eq_comm]
  constructor
  · have eq : (x-y)/(x-z)*(z-t)-(y-t)=(y-z)*(t-x)/(x-z) := by
      field_simp [xz.ne']; ring
    rw [←sub_eq_zero,eq]
    simp [yn,xz.ne',sub_eq_zero]
  · simp [sub_eq_zero,eq_comm]

/-- Uniform height budget after multiplying all nine coordinates by the
common denominator (x-t)(y-t)(z-t). Every expression is multihomogeneous
of degree at most (1,1,1,4) in the separate affine parameters. -/
theorem clear_profile {r : Fin 3 → ℚ} {t H : ℚ} {F : Grid ℚ}
    (h : ∀ i j, F i j*(r i-t)=H*(![t*(1-r i),t*(1-t),(1-t)*r i] j))
    (i j : Fin 3) :
    F i j * (∏ k, (r k-t)) =
      H*(![t*(1-r i),t*(1-t),(1-t)*r i] j)*(∏ k ∈ Finset.univ.erase i, (r k-t)) := by
  rw [←Finset.mul_prod_erase Finset.univ (fun k => r k-t) (Finset.mem_univ i),←mul_assoc,h]

/-- If the profile height is small compared with the height of the full
eight-tuple, the only possible large pair consists of the two pole marks. -/
theorem pole_pair {M h L c : ℝ} (lp : 0<L) (small : h<c*L)
    (large : c*L^2 ≤ M) (hadamard : M≤h*L) : False := by
  nlinarith only [mul_lt_mul_of_pos_right small lp,large,hadamard]

/-- Multiplying the two physical cubic classes gives one cyclic genus-four
curve on a fixed profile, defined over the rationals. -/
theorem quintic_pole {x y z t u d e h v : ℚ} (yt : y≠t) (dn : d≠0) (en : e≠0)
    (mid : y=(1-u)*x+u*z) (row : t*(1-t)=d*h^3)
    (col : (u*(z-t)/(y-t))*(1-u*(z-t)/(y-t))=e*v^3) :
    (h*v*(y-t))^3 = u*(1-u)/(d*e)*t*(1-t)*(x-t)*(y-t)*(z-t) := by
  have cmp : 1-u*(z-t)/(y-t)=(1-u)*(x-t)/(y-t) := by
    field_simp [sub_ne_zero.mpr yt]; linarith only [mid]
  rw [cmp] at col
  field_simp [sub_ne_zero.mpr yt] at col
  calc
    _ = ((d*h^3)*((y-t)^2*e*v^3)*(y-t))/(d*e) := by field_simp [dn,en]
    _ = _ := by rw [←row,←col]; ring

theorem pole_genera {g : ℕ} :
    (2*g+6=2+2*6 → g=4) ∧ (2*g+18=2+6*6 → g=10) := by omega

theorem axial_maximum {L t x y z B C : ℝ} (rec : 3*L≤x+y+z+4*t+C)
    (ht : t≤3*B+C) (hx : x≤3*B+C) (hy : y≤3*B+C) (hz : z≤3*B+C) :
    L/7-8*C/21≤B := by linarith

theorem two_blocks {a b h L V W : ℝ} (ap : 0≤a) (bp : 0≤b) (hp : 0≤h) (lp : 0≤L)
    (row : a*L≤V) (col : a*L≤W) : (a*L)^2*(b*h)≤V*W*(b*h) := by
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg bp hp)
  rw [sq]
  exact mul_le_mul row col (mul_nonneg ap lp) ((mul_nonneg ap lp).trans row)

#print axioms axial_maximum
#print axioms two_blocks
#print axioms quintic_pole
#print axioms pole_genera
#print axioms pole_fibre
#print axioms physical_reconstruction
#print axioms branch_preimages
#print axioms clear_profile
#print axioms pole_pair
end OMA.SemiMagicCubes.WholeSquareSixReadPole
