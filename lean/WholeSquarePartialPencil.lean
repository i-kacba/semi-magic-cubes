import WholeSquareCollisionBudget
import WholeSquareInertNonunitControl
import RowPrimePatternControl

/-! Divided differences for three equally spaced cube values in each column. -/
namespace OMA.SemiMagicCubes.WholeSquarePartialPencil

open ResearchClaims WholeSquareMixedMinor Matrix

def detRows {R : Type*} [CommRing R] (x u w : Fin 3 → R) : R :=
  x 0*(u 1*w 2-u 2*w 1)-x 1*(u 0*w 2-u 2*w 0)+x 2*(u 0*w 1-u 1*w 0)

def quad {R : Type*} [CommRing R] (x y : R) := x^2+x*y+y^2

/-- Two successive secants of the cubic give an exact second difference. -/
theorem column {R : Type*} [CommRing R] {x y z q u v h : R}
    (first : y^3-x^3=q) (second : z^3-y^3=q)
    (iu : quad y x*u=1) (iv : quad z y*v=1) (ih : quad z x*h=1) :
    y=x+q*u ∧ z=x+2*q*u+2*q^2*(-(z+y+x)*u*v*h) := by
  have yx : y-x=q*u := by
    calc
      _ = (y-x)*(quad y x*u) := by rw [iu,mul_one]
      _ = (y^3-x^3)*u := by unfold quad; ring
      _ = _ := by rw [first]
  have zy : z-y=q*v := by
    calc
      _ = (z-y)*(quad z y*v) := by rw [iv,mul_one]
      _ = (z^3-y^3)*v := by unfold quad; ring
      _ = _ := by rw [second]
  have zx : z-x=(2*q)*h := by
    calc
      _ = (z-x)*(quad z x*h) := by rw [ih,mul_one]
      _ = (z^3-x^3)*h := by unfold quad; ring
      _ = _ := by rw [show z^3-x^3=2*q by linear_combination first+second]
  have diff : v-u = -((2*q)*h)*(z+y+x)*u*v := by
    calc
      _ = (quad y x-quad z y)*u*v := by linear_combination -v*iu + u*iv
      _ = -(z-x)*(z+y+x)*u*v := by unfold quad; ring
      _ = _ := by rw [zx]
  exact ⟨by linear_combination yx, by linear_combination yx+zy+q*diff⟩

theorem extract {R : Type} [CommRing R] {g : Grid R} (x u w : Fin 3 → R) (q : R)
    (a : ∀ j, g 0 j=x j) (b : ∀ j, g 1 j=x j+q*u j)
    (c : ∀ j, g 2 j=x j+2*q*u j+2*q^2*w j) :
    (Matrix.of g).det=2*q^3*detRows x u w ∧
    minor g=2*q^3*detRows (fun _ => 1) u w := by
  constructor
  · simp only [Matrix.det_fin_three,Matrix.of_apply,a,b,c,detRows]; ring
  · change (g 0 1+g 1 0-g 0 0-g 1 1)*(g 1 2+g 2 1-g 1 1-g 2 2)-
      (g 0 2+g 1 1-g 0 1-g 1 2)*(g 1 1+g 2 0-g 1 0-g 2 1)=_
    simp only [a,b,c,detRows]; ring

private theorem unit_mod {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ne : PadicInt.toZMod a ≠ 0) :
    IsUnit a := by
  by_contra hn
  have div := (PadicInt.norm_lt_one_iff_dvd a).mp (PadicInt.not_isUnit_iff.mp hn)
  apply ne
  rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

private theorem inverse_mod {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} {t : ZMod p}
    (ha : PadicInt.toZMod a=t) (ht : t≠0) :
    ∃ b : ℤ_[p], a*b=1 ∧ PadicInt.toZMod b=t⁻¹ := by
  obtain ⟨v,hv⟩ := unit_mod (ha ▸ ht)
  have one : a*(↑v⁻¹ : ℤ_[p])=1 := by rw [←hv]; simp
  refine ⟨_,one,?_⟩
  apply mul_left_cancel₀ ht
  rw [mul_inv_cancel₀ ht,←ha,←map_mul,one,map_one]

def unitFirst {p : ℕ} [Fact p.Prime] (b : ZMod p) := (3*b^2)⁻¹
def unitSecond {p : ℕ} [Fact p.Prime] (b : ZMod p) := -(3*b)*(unitFirst b)^3

theorem column_mod {p : ℕ} [Fact p.Prime] {x y z q : ℤ_[p]} {b : ZMod p}
    (hx : PadicInt.toZMod x=b) (hy : PadicInt.toZMod y=b) (hz : PadicInt.toZMod z=b)
    (ne : 3*b^2≠0) (first : y^3-x^3=q) (second : z^3-y^3=q) :
    ∃ u w, y=x+q*u ∧ z=x+2*q*u+2*q^2*w ∧
      PadicInt.toZMod u=unitFirst b ∧ PadicInt.toZMod w=unitSecond b := by
  have inv (s t : ℤ_[p]) (hs : PadicInt.toZMod s=b) (ht : PadicInt.toZMod t=b) :
      ∃ v, quad s t*v=1 ∧ PadicInt.toZMod v=unitFirst b := by
    apply inverse_mod _ ne
    simp [quad,hs,ht]; ring
  obtain ⟨u,iu,ru⟩ := inv y x hy hx
  obtain ⟨v,iv,rv⟩ := inv z y hz hy
  obtain ⟨h,ih,rh⟩ := inv z x hz hx
  obtain ⟨a,c⟩ := column first second iu iv ih
  refine ⟨u,-(z+y+x)*u*v*h,a,c,ru,?_⟩
  simp [unitSecond,ru,rv,rh,hx,hy,hz]; ring

#print axioms column
#print axioms extract
#print axioms column_mod

end OMA.SemiMagicCubes.WholeSquarePartialPencil
