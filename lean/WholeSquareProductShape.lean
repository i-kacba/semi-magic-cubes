import CubeProgressions

/-! Scale-free coordinates of the two axes of an additive grid of cube values. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape
open CubeProgressions

def Interior (k v w : ℚ) : Prop :=
  CubeValue (1-v) ∧ CubeValue (1-w) ∧ CubeValue (1-k*v) ∧ CubeValue (1-k*w)

def Boundary (k v w h : ℚ) : Prop :=
  CubeValue (1-1/h) ∧ CubeValue (1-k/h) ∧ CubeValue (1-h*v) ∧ CubeValue (1-h*w)

def Ordered (k v w : ℚ) : Prop := 0<k ∧ k<1 ∧ 0<v ∧ v<w ∧ w<1

def InRange (v w h : ℚ) : Prop := 1<h ∧ h < min (1/v) (1/w)

/-- The normalized boundary coordinate at a cell of value x with corner value b. -/
def axis (b x : ℚ) : ℚ := 1-b/x

theorem axis_lt {b x y : ℚ} (hb : 0<b) (hx : 0<x) (hxy : x<y) :
    axis b x<axis b y := by
  dsimp [axis]
  linarith [div_lt_div_of_pos_left hb hx hxy]

theorem axis_bounds {b x : ℚ} (hb : 0<b) (hx : b<x) : 0<axis b x ∧ axis b x<1 := by
  have xp := hb.trans hx
  dsimp [axis]
  constructor
  · linarith [(div_lt_one xp).mpr hx]
  · linarith [div_pos hb xp]

theorem axis_boundary {b x : ℚ} (hb : CubeValue b) (hx : CubeValue x) :
    CubeValue (1-axis b x) := by
  obtain ⟨r,rfl⟩ := hb
  obtain ⟨s,rfl⟩ := hx
  exact ⟨r/s,by rw [div_pow]; unfold axis; ring⟩

theorem axis_cross {b x y z : ℚ} (hx : x≠0) (hy : y≠0) (add : z+b=x+y)
    (cb : CubeValue b) (cx : CubeValue x) (cy : CubeValue y) (cz : CubeValue z) :
    CubeValue (1-axis b x*axis b y) := by
  obtain ⟨r,er⟩ := cb
  obtain ⟨s,es⟩ := cx
  obtain ⟨t,et⟩ := cy
  obtain ⟨u,eu⟩ := cz
  refine ⟨r*u/(s*t),?_⟩
  rw [div_pow,mul_pow,mul_pow,er,es,et,eu]
  dsimp [axis]
  field_simp [hx,hy]
  linear_combination b*add

/-- Two ordered positive axes (a,u) and (b,c) give the projective shape and its lift. -/
theorem normalize {a u b c : ℚ}
    (ha : 0<a) (hau : a<u) (hu : u<1) (hb : 0<b) (hbc : b<c) (hc : c<1)
    (aa : CubeValue (1-a)) (uu : CubeValue (1-u)) (bb : CubeValue (1-b)) (cc : CubeValue (1-c))
    (ab : CubeValue (1-a*b)) (ac : CubeValue (1-a*c))
    (ub : CubeValue (1-u*b)) (uc : CubeValue (1-u*c)) :
    Ordered (a/u) (u*b) (u*c) ∧ Interior (a/u) (u*b) (u*c) ∧
    InRange (u*b) (u*c) (1/u) ∧ Boundary (a/u) (u*b) (u*c) (1/u) := by
  have up := ha.trans hau
  have cp := hb.trans hbc
  have vb := mul_pos up hb
  have wc := mul_pos up cp
  have av : (a/u)*(u*b)=a*b := by field_simp
  have aw : (a/u)*(u*c)=a*c := by field_simp
  have inv : 1/(1/u)=u := by simp
  have other : (a/u)/(1/u)=a := by field_simp
  have bv : (1/u)*(u*b)=b := by field_simp
  have cw : (1/u)*(u*c)=c := by field_simp
  refine ⟨⟨div_pos ha up,(div_lt_one up).mpr hau,vb,mul_lt_mul_of_pos_left hbc up,?_⟩,
    ⟨ub,uc,av ▸ ab,aw ▸ ac⟩,⟨(one_lt_div up).mpr hu,lt_min ?_ ?_⟩,?_⟩
  · nlinarith [mul_pos (sub_pos.mpr hu) cp]
  · exact (lt_div_iff₀ vb).mpr (by rw [bv]; exact hbc.trans hc)
  · exact (lt_div_iff₀ wc).mpr (by rw [cw]; exact hc)
  · unfold Boundary
    rw [inv,other,bv,cw]
    exact ⟨uu,aa,bb,cc⟩

/-- The projective data are unchanged by reciprocal rescaling of the axes. -/
theorem axis_rescaling (a u b c s : ℚ) (hs : s≠0) :
    (s*a)/(s*u)=a/u ∧ (s*u)*(b/s)=u*b ∧ (s*u)*(c/s)=u*c := by
  constructor
  · rw [mul_div_mul_left _ _ hs]
  constructor <;> field_simp

#print axioms axis_lt
#print axioms axis_bounds
#print axioms axis_boundary
#print axioms axis_cross
#print axioms normalize
#print axioms axis_rescaling
end OMA.SemiMagicCubes.WholeSquareProductShape
