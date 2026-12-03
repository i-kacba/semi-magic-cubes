import WholeSquareCanonicalPrimitive

/-! Tangent-vector identities for the projective rational quadratic
differential; the geometric extension and pole arguments are in the note. -/
namespace OMA.SemiMagicCubes.WholeSquareCanonicalBoundaryForms

def wr (a b c d da db dc dd : ℚ) :=
  b*c*(d*da+a*dd)-a*d*(c*db+b*dc)

theorem wr_radial (a b c d da db dc dd t : ℚ) :
    wr a b c d (da+t*a) (db+t*b) (dc+t*c) (dd+t*d)=wr a b c d da db dc dd := by
  unfold wr
  ring

theorem wr_scaling (a b c d da db dc dd t : ℚ) :
    wr (t*a) (t*b) (t*c) (t*d) (t*da) (t*db) (t*dc) (t*dd)=t^4*wr a b c d da db dc dd := by
  unfold wr
  ring

theorem quotient_tensor {u v w : ℚ} (nz : v≠0) (sep : v^3-u^3≠0) :
    (u/v)*(w/v^2)^2/(1-(u/v)^3)^2=u*v*w^2/(v^3-u^3)^2 := by
  have eq : 1-(u/v)^3=(v^3-u^3)/v^3 := by field_simp [nz]
  rw [eq]
  field_simp [nz,sep]

def tensor (a b c d da db dc dd : ℚ) :=
  a*b*c*d*(wr a b c d da db dc dd)^2/((b^3-a^3)*(c^3-a^3))^2

theorem rectangle_tensor {a b c d : ℚ} (da db dc dd : ℚ)
    (add : d^3+a^3=c^3+b^3) (nz : b*c≠0) (sep : (b^3-a^3)*(c^3-a^3)≠0) :
    (a*d/(b*c))*(wr a b c d da db dc dd/(b*c)^2)^2/(1-(a*d/(b*c))^3)^2=
      tensor a b c d da db dc dd := by
  have det : (b*c)^3-(a*d)^3=(b^3-a^3)*(c^3-a^3) := by
    linear_combination -a^3*add
  rw [quotient_tensor nz (by rwa [det]),det]
  unfold tensor
  ring

theorem tensor_zero {a b c d da db dc dd : ℚ} (units : a*b*c*d≠0)
    (sep : (b^3-a^3)*(c^3-a^3)≠0) :
    tensor a b c d da db dc dd=0 ↔ wr a b c d da db dc dd=0 := by
  simp [tensor,sep,units]

theorem boundary_cover (i j : Fin 3) :
    ((Finset.univ : Finset (Fin 3)).filter (fun k => i≠k ∧ j≠k)).card=
      (if i=j then 2 else 1) := by
  fin_cases i <;> fin_cases j <;> decide

theorem genus_four (g : ℤ) (rh : 2*g-2=3*(-2)+6*(3-1)) : g=4 := by omega

theorem transversal_fibre_genus (g : ℤ) (rh : 2*g-2=81*(-2)+6*27*(3-1)) :
    g=82 := by omega

/-- Fixing the rectangle ratio fixes the fourth quotient of root coordinates
from the pivot, row and column quotients. -/
theorem multiplicative_reconstruction {a b c d A B C D : ℚ}
    (units : a≠0 ∧ b≠0 ∧ c≠0 ∧ A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0)
    (same : a*d/(b*c)=A*D/(B*C)) :
    d/D=(b/B)*(c/C)/(a/A) := by
  obtain ⟨an,bn,cn,An,Bn,Cn,Dn⟩ := units
  have eq := (div_eq_div_iff (mul_ne_zero bn cn) (mul_ne_zero Bn Cn)).mp same
  field_simp [an,An,Bn,Cn,Dn]
  linear_combination eq

theorem mobius_row_column {z s t s₀ t₀ r c : ℚ} (sn : z-s≠0) (tn : z-t≠0)
    (row : r^3=(z-s₀)/(z-s)) (col : c^3=(z-t₀)/(z-t)) :
    (s-t)*(r*c)^3=(z-s₀)*(z-t₀)*(1/(z-s)-1/(z-t)) := by
  rw [mul_pow,row,col]
  field_simp [sn,tn]
  ring

#print axioms multiplicative_reconstruction
#print axioms mobius_row_column
#print axioms wr_radial
#print axioms wr_scaling
#print axioms quotient_tensor
#print axioms rectangle_tensor
#print axioms tensor_zero
#print axioms boundary_cover
#print axioms genus_four
#print axioms transversal_fibre_genus
end OMA.SemiMagicCubes.WholeSquareCanonicalBoundaryForms
