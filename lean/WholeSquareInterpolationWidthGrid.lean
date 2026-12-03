import WholeSquareInterpolationWidth

namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open ResearchClaims RootDeterminantUpper WholeSquareJointInterpolation WholeSquareDetRatio Set

def bias {K : Type} [Ring K] (s t : Fin 3 → K) : K :=
  (1-t 1)*s 0+t 1*s 2-s 1

def lowerH {K : Type} [Ring K] (g : Grid K) : K := g 0 1^3-g 0 0^3
def upperH {K : Type} [Ring K] (g : Grid K) : K := g 0 2^3-g 0 1^3
def lowerV {K : Type} [Ring K] (g : Grid K) : K := g 1 0^3-g 0 0^3
def upperV {K : Type} [Ring K] (g : Grid K) : K := g 2 0^3-g 1 0^3

private theorem chord {x y a : ℝ} (ap : 0<a) (ax : a≤x) (xy : x≤y) :
    (y-x)*a^2≤y^3-x^3 := by
  have xn := ap.le.trans ax
  have yn := xn.trans xy
  have mid : a^2 ≤ y^2+x*y+x^2 := by
    nlinarith only [pow_le_pow_left₀ ap.le ax 2,sq_nonneg y,mul_nonneg xn yn]
  have h := mul_le_mul_of_nonneg_left mid (sub_nonneg.mpr xy)
  nlinarith only [h]

theorem row_bias_upper {g : Grid ℝ} (hg : SortedRootGrid g) (sh : g 2 2≤2*g 0 0) :
    bias (rowWeight g) (colWeight g)*(g 0 0)^9 ≤
      256*min (lowerH g) (upperH g)*lowerV g*upperV g := by
  let a := g 0 0
  let A := lowerH g
  let B := upperH g
  let x := g 0 1
  let y := g 1 1
  let z := g 2 1
  let f := centerWeight A B
  have cp : StrictMono (fun u : ℝ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have ap : 0<a := hg.2.1 0 0
  have Apos : 0<A := sub_pos.mpr (cp (hg.2.2.1 0 (show (0:Fin 3)<1 by decide)))
  have Bpos : 0<B := sub_pos.mpr (cp (hg.2.2.1 0 (show (1:Fin 3)<2 by decide)))
  have xy : x<y := hg.2.2.2.1 1 (by decide)
  have yz : y<z := hg.2.2.2.1 1 (by decide)
  have xz := xy.trans yz
  have dx : x^3-A=a^3 := by dsimp [x,a,A,lowerH]; ring
  have dom (u : ℝ) (hu : x≤u) : 0<u^3-A := by
    linarith only [dx,cp.monotone hu,pow_pos ap 3]
  have high (u : ℝ) (hu : u∈Icc x z) : centerSecond A B u≤512*min A B/a^5 := by
    have d := dom u hu.1
    have dl : 0<u^3+(-A) := by linarith only [d]
    have dr : 0<u^3+B := by linarith only [d,Apos,Bpos]
    have l : (rootAt (-A) u)^3=u^3+(-A) := root_cube dl
    have r : (rootAt B u)^3=u^3+B := root_cube dr
    refine center_second_upper ap d dr (cp.le_iff_le.mp ?_) (cp.lt_iff_lt.mp ?_)
      (cp.lt_iff_lt.mp ?_) ?_
    · linarith only [l,dx,cp.monotone hu.1]
    · linarith only [l,Apos]
    · linarith only [r,Bpos]
    · exact hu.2.trans (((hg.2.2.1 2).monotone (show (1 : Fin 3)≤2 by decide)).trans sh)
  have dd := (dd2_bounds (lo := 0) (hi := 512*min A B/a^5) xy yz
    (fun u hu => center_deriv Apos Bpos (dom u hu.1))
    (fun u hu => center_first_deriv Apos Bpos (dom u hu.1))
    (fun u hu => ⟨(center_second_pos Apos Bpos (dom u hu.1)).le,high u hu⟩)).2
  have eval (i : Fin 3) : f (g i 1)=rowWeight g i := by
    have l : g i 1^3+(-A)=g i 0^3 := by
      unfold A lowerH
      linarith only [hg.2.2.2.2 i 1]
    have r : g i 1^3+B=g i 2^3 := by
      unfold B upperH
      linarith only [hg.2.2.2.2 i 1,hg.2.2.2.2 i 2]
    unfold f centerWeight rowWeight rootAt
    rw [l,r,cube_root_eq (hg.2.1 i 0),cube_root_eq (hg.2.1 i 2)]
  have id : bias (rowWeight g) (colWeight g) = (y-x)*(z-y)*dd2 f x y z := by
    have t : colWeight g 1=(y-x)/(z-x) := rfl
    unfold bias
    rw [← eval 0,← eval 1,← eval 2,t]
    change (1-(y-x)/(z-x))*f x+(y-x)/(z-x)*f z-f y=(y-x)*(z-y)*dd2 f x y z
    unfold dd2 dd1
    field_simp [(sub_pos.mpr xy).ne',(sub_pos.mpr yz).ne',(sub_pos.mpr xz).ne']
    ring
  have m : 0≤ min A B := le_min Apos.le Bpos.le
  have v0 : (y-x)*a^2≤lowerV g := by
    have h := chord ap ((hg.2.2.1 0).monotone (show (0:Fin 3)≤1 by decide)) xy.le
    change (y-x)*a^2≤y^3-x^3 at h
    change _ ≤ g 1 0^3-g 0 0^3
    dsimp only [x,y] at h
    linarith only [h,hg.2.2.2.2 1 1]
  have v1 : (z-y)*a^2≤upperV g := by
    have h := chord ap (((hg.2.2.1 0).monotone (show (0:Fin 3)≤1 by decide)).trans xy.le) yz.le
    change (z-y)*a^2≤z^3-y^3 at h
    change _ ≤ g 2 0^3-g 1 0^3
    dsimp only [y,z] at h
    linarith only [h,hg.2.2.2.2 1 1,hg.2.2.2.2 2 1]
  have v0p := mul_nonneg (sub_nonneg.mpr xy.le) (sq_nonneg a)
  have v1p := mul_nonneg (sub_nonneg.mpr yz.le) (sq_nonneg a)
  have vv := mul_le_mul v0 v1 v1p (v0p.trans v0)
  rw [id]
  change ((y-x)*(z-y)*dd2 f x y z)*a^9 ≤ _
  calc
    _ ≤ ((y-x)*(z-y)*(512*min A B/a^5/2))*a^9 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dd
        (mul_nonneg (sub_nonneg.mpr xy.le) (sub_nonneg.mpr yz.le))) (by positivity)
    _ = (256*min A B)*(((y-x)*a^2)*((z-y)*a^2)) := by field_simp [ap.ne']; ring
    _ ≤ (256*min A B)*(lowerV g*upperV g) := mul_le_mul_of_nonneg_left vv (by positivity)
    _ = _ := by dsimp only [A,B]; ring

#print axioms row_bias_upper

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
