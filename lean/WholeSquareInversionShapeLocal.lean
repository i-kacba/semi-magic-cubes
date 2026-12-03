import WholeSquareInversionShape
import RowPrimePatternControl

/-! Any nonzero local rectangle admits arbitrarily small cubical
perturbations of the repeated-corner section with integral ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareInversionShapeLocal

open WholeSquareInversionShape
open RowPrimePatternControl (hensel_cube_near)

private theorem cube_near_one {p : ℕ} [Fact p.Prime] {a : ℚ_[p]}
    (ha : ‖a‖<‖(3:ℚ_[p])‖^2) :
    ∃ z : ℚ_[p], z^3=1+a ∧ ‖z‖=1 := by
  have t3 : ‖(3:ℚ_[p])‖≤1 := PadicInt.norm_le_one (3:ℤ_[p])
  let b : ℤ_[p] := ⟨a,(ha.trans_le (pow_le_one₀ (norm_nonneg _) t3)).le⟩
  have hb : ‖b‖<‖(3:ℤ_[p])‖^2 := ha
  have approx : ‖(1:ℤ_[p])^3-(1+b)‖<‖3*(1:ℤ_[p])^2‖^2 := by
    simpa only [one_pow,mul_one,sub_add_cancel_left,norm_neg] using hb
  obtain ⟨z,zc,zp⟩ := hensel_cube_near approx
  have nz : ‖(z:ℚ_[p])‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one z)
    by_contra! zl
    have cl : ‖(z:ℚ_[p])-1‖<1 := by
      have hh : ‖(z:ℚ_[p])-1‖<‖(3:ℚ_[p])‖ := by
        change ‖z-1‖<‖(3:ℤ_[p])‖
        simpa only [one_pow,mul_one] using zp
      exact hh.trans_le t3
    have n := Padic.nonarchimedean (z:ℚ_[p]) (-((z:ℚ_[p])-1))
    have w : (z:ℚ_[p])+(-((z:ℚ_[p])-1))=1 := by ring
    rw [w,norm_one,norm_neg] at n
    exact (not_lt_of_ge n) (max_lt zl cl)
  refine ⟨z,?_,nz⟩
  exact congrArg (fun z : ℤ_[p] => (z:ℚ_[p])) zc

/-- Two small offsets complete the rectangle locally, with all four
actual transversal ratios in the valuation ring. -/
theorem local_four_products {p : ℕ} [Fact p.Prime] {r u v α β : ℚ_[p]}
    (hr : ‖r‖≤1) (hu : u≠0) (hv : v≠0)
    (a : ‖α‖<‖(3:ℚ_[p])‖^2) (b : ‖β‖<‖(3:ℚ_[p])‖^2)
    (au : ‖α/u^3‖<‖(3:ℚ_[p])‖^2) (bv : ‖β/v^3‖<‖(3:ℚ_[p])‖^2) :
    ∃ x y w z e : ℚ_[p],
      x^3=1+α ∧ y^3=u^3+α ∧ w^3=1+β ∧ z^3=v^3+β ∧ e^3=1+α+β ∧
      (let G := inversionGrid r u v x y w z e
       ‖relativeProduct G (Equiv.swap 0 2)‖≤1 ∧
       ‖relativeProduct G (Equiv.swap 0 1*Equiv.swap 0 2)‖=1 ∧
       ‖relativeProduct G (Equiv.swap 0 2*Equiv.swap 0 1)‖=1 ∧
       ‖relativeProduct G (Equiv.swap 1 2)‖=1) := by
  obtain ⟨x,xe,xn⟩ := cube_near_one a
  obtain ⟨y,ye,yn⟩ := cube_near_one au
  obtain ⟨w,we,wn⟩ := cube_near_one b
  obtain ⟨z,ze,zn⟩ := cube_near_one bv
  obtain ⟨e,ee,en⟩ := cube_near_one ((Padic.nonarchimedean α β).trans_lt (max_lt a b))
  have ee' : e^3=1+α+β := by simpa only [add_assoc] using ee
  have he : e≠0 := by intro h; simp [h] at en
  have uy : (u*y)^3=u^3+α := by
    rw [mul_pow,ye,mul_add,mul_one,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]
  have vz : (v*z)^3=v^3+β := by
    rw [mul_pow,ze,mul_add,mul_one,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hv)]
  refine ⟨x,u*y,w,v*z,e,xe,uy,we,vz,ee',?_⟩
  dsimp only
  obtain ⟨_,h1,h2,h3,h4⟩ := four_products r u v x (u*y) w (v*z) e hu hv he
  rw [h1,h2,h3,h4]
  have c2 : (u*y)*w/(u*e)=y*w/e := by field_simp [he,hu]
  have c3 : x*(v*z)/(v*e)=x*z/e := by field_simp [he,hv]
  have c4 : (u*y)*(v*z)/(u*v*e)=y*z/e := by field_simp [he,hu,hv]
  rw [c2,c3,c4]
  simp only [norm_div,norm_mul,xn,yn,wn,zn,en,mul_one,div_one, and_true,hr]

#print axioms local_four_products

end OMA.SemiMagicCubes.WholeSquareInversionShapeLocal
