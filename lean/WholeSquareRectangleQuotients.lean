import WholeSquareShapeQuotients

/-! Scale-independent elliptic conditions on every rectangle of a product shape. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleQuotients

open WholeSquareShapeQuotients WholeSquareProductShape ResearchClaims CubeProgressions

def coeff (k v w : ℚ) (i j : Fin 3) : ℚ :=
  1 - (![0,k,1] : Fin 3 → ℚ) i * (![0,v,w] : Fin 3 → ℚ) j

def ratio (k v w : ℚ) (i j s l : Fin 3) : ℚ :=
  coeff k v w i l * coeff k v w j s / (coeff k v w i s * coeff k v w j l)

def Test (Q : ℚ) : Prop :=
  1 < Q ∧ CubeValue Q ∧ ∃ u Y₁ Y₂ : ℚ, 2<u ∧
    Minus (Q-1) (-4*(Q-1)/(u-2)) Y₁ ∧ Plus (Q-1) (-4*((Q-1)+1)/(u+2)) Y₂

/-- The diagonal root ratio gives the sextic point for any ordered
rectangle, including those meeting the first row or the first column. -/
theorem of_rectangle {a b c e : ℚ} (ha : 0<a) (hab : a<b) (hac : a<c)
    (he : 0<e) (add : a^3+e^3=b^3+c^3) :
    Test (b^3*c^3/(a^3*e^3)) := by
  let Q := b^3*c^3/(a^3*e^3)
  have an := (pow_pos ha 3).ne'
  have en := (pow_pos he 3).ne'
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have eq : e^3=b^3+c^3-a^3 := by linarith
  have large : 1<Q := by
    apply (lt_div_iff₀ (mul_pos (pow_pos ha 3) (pow_pos he 3))).2
    rw [eq]
    nlinarith only [mul_pos (sub_pos.mpr (mono hab)) (sub_pos.mpr (mono hac))]
  have sextic : Sextic (Q-1) (e/a) ((b^3-c^3)/a^3) := by
    dsimp [Q,Sextic]
    rw [div_pow e a 3]
    have algebra (A B C E : ℚ) (a0 : A ≠ 0) (e0 : E ≠ 0) (rel : E=B+C-A) :
        ((B-C)/A)^2=(E/A-1)^2-4*(B*C/(A*E)-1)*(E/A) := by
      subst E
      field_simp [a0,e0]
      ring
    exact algebra _ _ _ _ an en eq
  refine ⟨large,⟨b*c/(a*e),by rw [div_pow,mul_pow,mul_pow]⟩,?_⟩
  exact common_parameter (sub_pos.mpr large) (div_pos he ha) sextic

private theorem coeff_form {r : Grid ℚ} {k v w h : ℚ}
    (sorted : SortedRootGrid r) (coords : Coordinates r k v w h)
    (hp : 0<h) (i j : Fin 3) :
    coeff k v w i j = r 0 0^3*r i j^3/(r i 0^3*r 0 j^3) := by
  obtain ⟨_,pos,_,_,add⟩ := sorted
  have ub : rowAxis r 2 ≠ 0 := by
    intro z
    have := coords.2.2.2
    simp [z] at this
    linarith
  have r0 : rowAxis r 0=0 := by simp [rowAxis,axis,(pos 0 0).ne']
  have c0 : colAxis r 0=0 := by simp [colAxis,axis,(pos 0 0).ne']
  have row (m : Fin 3) :
      (![0,k,1] : Fin 3 → ℚ) m * rowAxis r 2 = rowAxis r m := by
    fin_cases m
    · simpa using r0.symm
    · exact coords.1 ▸ div_mul_cancel₀ _ ub
    · simp
  have col (n : Fin 3) :
      (![0,v,w] : Fin 3 → ℚ) n = rowAxis r 2 * colAxis r n := by
    fin_cases n
    · simp [c0]
    · exact coords.2.1
    · exact coords.2.2.1
  unfold coeff
  rw [col,← mul_assoc,row]
  unfold rowAxis colAxis axis
  field_simp [(pos i 0).ne',(pos 0 j).ne']
  linear_combination -(r 0 0)^3 * (add i j)

/-- Each of the nine rectangles requires rational points on both elliptic
quotients. Every coefficient in its parameter is independent of the scale h. -/
theorem all_rectangles {k v w h : ℚ} (cond : Conditions k v w h)
    {i j s l : Fin 3} (ij : i<j) (sl : s<l) : Test (ratio k v w i j s l) := by
  obtain ⟨r,hg,coords⟩ := reconstruct cond
  have hp : 0<h := lt_trans (by decide : (0:ℚ)<1) cond.2.2.1.1
  have form := coeff_form hg coords hp
  obtain ⟨_,pos,rows,cols,add⟩ := hg
  have cross : r i s^3 + r j l^3 = r i l^3 + r j s^3 := by
    linear_combination add i s + add j l - add i l - add j s
  have cancel : ratio k v w i j s l =
      r i l^3*r j s^3/(r i s^3*r j l^3) := by
    unfold ratio
    simp only [form]
    field_simp [fun a b => (pos a b).ne']
  rw [cancel]
  exact of_rectangle (pos i s) (rows i sl) (cols s ij) (pos j l) cross

#print axioms of_rectangle
#print axioms all_rectangles
#print axioms OMA.SemiMagicCubes.WholeSquareShapeQuotients.parameter_cube
#print axioms OMA.SemiMagicCubes.WholeSquareShapeQuotients.boundary_sextic
#print axioms OMA.SemiMagicCubes.WholeSquareShapeQuotients.common_parameter
#print axioms OMA.SemiMagicCubes.WholeSquareShapeQuotients.required_by_shape
end OMA.SemiMagicCubes.WholeSquareRectangleQuotients
