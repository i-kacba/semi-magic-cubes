import WholeSquareUnitaryCubes
import CubeProgressions

/-! Fixed-completion conics and branch collisions for the two-packet cover. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPairConic

def score (x y z : ℚ) : ℚ := 2*(x^2+y^2+z^2)-(x+y+z)^2
def mixed (p q r : ℚ) : ℚ := p*q+p*r+q*r
def read (q r x y z : ℚ) : ℚ := (q+r)*(y-z)-(r-q)*x

theorem conic_equations {p q r x y z D : ℚ}
    (ha : score ((q+r+x)/2) ((p+r+y)/2) ((p+q+z)/2) = D)
    (hb : score ((q+r-x)/2) ((p+r-y)/2) ((p+q-z)/2) = D) :
    p*x+q*y+r*z = 0 ∧ score x y z = 4*(D+mixed p q r) := by
  unfold score mixed at *
  exact ⟨by linear_combination (hb-ha)/2, by linear_combination 2*ha+2*hb⟩

theorem diagonalize {p q r x y z : ℚ} (plane : p*x+q*y+r*z = 0) :
    (q+r)^2*score x y z = 4*mixed p q r*x^2+(read q r x y z)^2 := by
  unfold score mixed read
  linear_combination -4*(q+r)*x*plane

theorem level_positive {p q r x y z D : ℚ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hx : x ≠ 0) (plane : p*x+q*y+r*z = 0) (level : score x y z = 4*(D+mixed p q r)) :
    0 < D+mixed p q r := by
  have h := diagonalize plane
  rw [level] at h
  have term : 0 < 4*mixed p q r*x^2 := by
    unfold mixed
    exact mul_pos (by positivity) (sq_pos_of_ne_zero hx)
  by_contra! contra
  have hbad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q+r)) (show 4*(D+mixed p q r) ≤ 0 by linarith)
  linarith only [h, term, hbad, sq_nonneg (read q r x y z)]

theorem cubic_discriminant {p q r x y z D a b : ℚ}
    (plane : p*x+q*y+r*z = 0) (level : score x y z = 4*(D+mixed p q r))
    (sum : a^3+b^3 = q+r) (diff : a^3-b^3 = x) :
    (read q r x y z)^2 = 4*(q+r)^2*D+16*mixed p q r*(a*b)^3 := by
  have diag := diagonalize plane
  rw [level] at diag
  have sq : (q+r)^2-x^2 = 4*(a*b)^3 := by rw [← sum, ← diff]; ring
  linear_combination -diag+4*mixed p q r*sq

theorem endpoint_radius {p q r x y z D : ℚ}
    (plane : p*x+q*y+r*z = 0) (level : score x y z = 4*(D+mixed p q r))
    (atEnd : x^2 = (q+r)^2) :
    (read q r x y z)^2 = 4*(q+r)^2*D := by
  have diag := diagonalize plane
  rw [level, atEnd] at diag
  linear_combination -diag

theorem opposite_collision {p q r z D : ℚ} (hr : r ≠ 0) (hd : q+r ≠ 0)
    (plane : p*(q+r)+q*(-(p+r))+r*z = 0)
    (level : score (q+r) (-(p+r)) z = 4*(D+mixed p q r)) :
    D = r^2 := by
  have a : r*(p-q+z) = 0 := by linear_combination plane
  have b : p-q+z = 0 := (mul_eq_zero.mp a).resolve_left hr
  have h : read q r (q+r) (-(p+r)) z = -2*(q+r)*r := by
    unfold read
    linear_combination -(q+r)*b
  have endSq := endpoint_radius plane level rfl
  rw [h] at endSq
  have zero : (q+r)^2*(D-r^2) = 0 := by linear_combination -endSq/4
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ hd))

theorem same_collision {p q r z D : ℚ} (hd : q+r ≠ 0)
    (plane : p*(q+r)+q*(p+r)+r*z = 0)
    (level : score (q+r) (p+r) z = 4*(D+mixed p q r)) :
    r^2*D = (mixed p q r)^2 := by
  let w := read q r (q+r) (p+r) z
  have eq : r*w = 2*(q+r)*mixed p q r := by
    dsimp [w, read, mixed]
    linear_combination -(q+r)*plane
  have endSq : w^2 = 4*(q+r)^2*D := endpoint_radius plane level rfl
  have zero : (q+r)^2*(r^2*D-(mixed p q r)^2) = 0 := by
    linear_combination (-r^2*endSq+(r*w+2*(q+r)*mixed p q r)*eq)/4
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ hd))

theorem repeated_completion {a b c : ℚ} (hc : 0 < c) (h : a^3+b^3 = c^3+c^3) :
    a = b := by
  have eq : a^3+b^3 = 2*c^3 := by linarith
  rcases CubeProgressions.rational_cube_progression.mp eq with h | h
  · exact h.1.trans h.2
  · exact (hc.ne' h.1).elim

/-- In the physical chart every same-sign collision points to a single cell. -/
theorem same_collision_row_read {x y z D : ℚ} (hxy : x*y ≠ 0)
    (eq : (x*y)^2*D = (mixed (y*z) (x*z) (x*y))^2) :
    D = ((x+y+z)*z)^2 := by
  unfold mixed at eq
  have zero : (x*y)^2*(D-((x+y+z)*z)^2) = 0 := by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ hxy))

theorem same_collision_unique_cell {g : Fin 3 → Fin 3 → ℚ}
    (inj : Function.Injective (fun ij : Fin 3 × Fin 3 => g ij.1 ij.2))
    {S D : ℚ} (hs : 0 < S) (pos : ∀ i j, 0 < g i j) {i j k l : Fin 3}
    (h₁ : D = (S*g i j)^2) (h₂ : D = (S*g k l)^2) :
    (i,j) = (k,l) := by
  apply inj
  have h : (S*g i j-S*g k l)*(S*g i j+S*g k l) = 0 := by linear_combination h₂-h₁
  have sum := add_pos (mul_pos hs (pos i j)) (mul_pos hs (pos k l))
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right sum.ne')
  exact (mul_left_cancel₀ hs.ne' e)

theorem ratio_sextic {rho t v w e : ℚ}
    (curve : w^2 = e*(1+rho-v^2)) (ratio : v*(t^3+1) = t^3-1) :
    (w*(t^3+1))^2 = e*(rho*t^6+2*(rho+2)*t^3+rho) := by
  linear_combination (t^3+1)^2*curve-e*(v*(t^3+1)+(t^3-1))*ratio

#print axioms conic_equations
#print axioms diagonalize
#print axioms level_positive
#print axioms cubic_discriminant
#print axioms endpoint_radius
#print axioms opposite_collision
#print axioms same_collision
#print axioms repeated_completion
#print axioms same_collision_row_read
#print axioms same_collision_unique_cell
#print axioms ratio_sextic

end OMA.SemiMagicCubes.WholeSquareHeronPairConic
