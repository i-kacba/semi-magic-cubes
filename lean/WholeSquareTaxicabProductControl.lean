import WholeSquareRectangleQuotients
import WholeSquareShapeQuotientTest

/-! Separate taxicab witnesses for the scale-independent rectangle tests. -/
namespace OMA.SemiMagicCubes.WholeSquareTaxicabProductControl

open WholeSquareProductShape WholeSquareRectangleQuotients

/-- A strict rectangle with diagonal product quotient q. Its two middle roots
may be assigned to either off-diagonal position. -/
def HasRectangle (q : ℚ) : Prop :=
  ∃ x y z t : ℚ, 0 < x ∧ x < y ∧ x < z ∧ y < t ∧ z < t ∧
    x^3+t^3=y^3+z^3 ∧ q=y*z/(x*t)

/-- Each explicit rectangle supplies both elliptic points at a common parameter
for its own test. No cross-rectangle identification is used. -/
theorem test_of_witness {q : ℚ} (h : HasRectangle q) : Test (q^3) := by
  obtain ⟨x,y,z,t,hx,hxy,hxz,hyt,_,he,rfl⟩ := h
  rw [div_pow,mul_pow,mul_pow]
  exact of_rectangle hx hxy hxz (hx.trans (hxy.trans hyt)) he

/-- A rational scale in the open interval exists for every ordered shape.
The separate cube condition on the boundary is still expressed by `Conditions`. -/
theorem midpoint_admissible {k v w : ℚ} (ord : Ordered k v w) :
    InRange v w ((1+1/w)/2) := by
  obtain ⟨_,_,vp,vw,wu⟩ := ord
  have wp := vp.trans vw
  have upper := (one_lt_div wp).2 wu
  have less := one_div_lt_one_div_of_lt vp vw
  exact ⟨by linarith,lt_min (by linarith) (by linarith)⟩

/-- The four corner root-quotients determine the shape constraints in the
catalog join. They are the labels a, ab, ac, abcd. -/
theorem shape_from_anchors {a x y t : ℚ} (ha : 1<a) (hax : a<x)
    (hay : a<y) (hxt : x<t) (hyt : y<t)
    (rel : (1-(1/a)^3)*(1-(1/t)^3) = (1-(1/x)^3)*(1-(1/y)^3)) :
    let v := 1-(1/y)^3
    let w := 1-(1/t)^3
    let k := (1-(1/a)^3)/v
    Ordered k v w ∧ Interior k v w ∧
      1-k*v=(1/a)^3 ∧ 1-k*w=(1/x)^3 := by
  let f (z : ℚ) := 1-(1/z)^3
  have mono {p q : ℚ} (hp : 0<p) (pq : p<q) : f p<f q := by
    have := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
      (one_div_lt_one_div_of_lt hp pq)
    dsimp [f]
    linarith
  have ap : 0<a := by linarith
  have fa : 0<f a := by
    have h := mono (p:=1) (by norm_num) ha
    norm_num [f] at h ⊢
    exact h
  have fy := fa.trans (mono ap hay)
  have fyt := mono (ap.trans hay) hyt
  have ft : f t<1 := by
    dsimp [f]
    have tp := ap.trans (hax.trans hxt)
    linarith [pow_pos (one_div_pos.mpr tp) 3]
  have ekv : f a/f y*f y=f a := div_mul_cancel₀ _ fy.ne'
  have ekw : f a/f y*f t=f x := by
    change f a*f t=f x*f y at rel
    field_simp [fy.ne']
    linear_combination rel
  change Ordered (f a/f y) (f y) (f t) ∧ Interior (f a/f y) (f y) (f t) ∧
    1-f a/f y*f y=(1/a)^3 ∧ 1-f a/f y*f t=(1/x)^3
  refine ⟨⟨div_pos fa fy,(div_lt_one fy).mpr (mono ap hay),fy,fyt,ft⟩,?_,?_,?_⟩
  · refine ⟨⟨1/y,?_⟩,⟨1/t,?_⟩,⟨1/a,?_⟩,⟨1/x,?_⟩⟩
    · dsimp [f]; ring
    · dsimp [f]; ring
    · rw [ekv]; dsimp [f]; ring
    · rw [ekw]; dsimp [f]; ring
  · rw [ekv]; dsimp [f]; ring
  · rw [ekw]; dsimp [f]; ring

#print axioms test_of_witness
#print axioms midpoint_admissible
#print axioms shape_from_anchors

end OMA.SemiMagicCubes.WholeSquareTaxicabProductControl
