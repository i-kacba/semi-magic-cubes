import SlopeQuarticEffectiveTriple

/-! Degree accounting and the two product-formula inequalities for a polar orbit. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffective

theorem sign_orbit_sizes :
    (∀ m : Fin 2, 3^(1-m.val) * (2*3^m.val) = 6) ∧
    (∀ m : Fin 3, 3^(2-m.val) * (2*3^m.val) = 18) := by decide +kernel

theorem rr_degree {R : Type*} [CommRing R] (d j t g : R) :
    (t*(d-j)+g)*j-(t*j-g)*(d-j)=g*d := by ring

/-- h is the mass at the selected subset, H the total. The two premises are
the lower bounds on the sum of finite valuations of the Runge functions. -/
theorem mass_balance {d j t g h H C : ℝ}
    (one : (t*j-g)*(H-h) ≤ (t*(d-j)+g)*h+C)
    (other : (t*(d-j)-g)*h ≤ (t*j+g)*(H-h)+C) :
    |t*d*h-t*j*H|≤g*H+C := by
  rw [abs_le]
  constructor <;> linarith only [one,other]

theorem missing_pair {D B b : ℝ} (bp : 0≤b) (bound : D≤576*B^24*b^3)
    (small : b≤12) : D≤995328*B^24 := by
  calc D ≤ 576*B^24 * 12^3 := bound.trans (by gcongr)
       _ = _ := by ring

theorem grid_exponent {Z H D A B : ℝ} (bp : 0≤B) (hp : 0≤H)
    (denom : D≤A*B^537) (window : H≤B^3*D) (height : Z≤64*H^3*B^12) :
    Z≤64*A^3*B^1632 := by
  have cap : H≤ B^3*(A*B^537) := window.trans (mul_le_mul_of_nonneg_left denom (by positivity))
  calc Z ≤ 64*(B^3*(A*B^537))^3*B^12 := height.trans (by gcongr)
       _ = _ := by ring

#print axioms sign_orbit_sizes
#print axioms rr_degree
#print axioms mass_balance
#print axioms missing_pair
#print axioms grid_exponent
end OMA.SemiMagicCubes.SlopeQuarticEffective

