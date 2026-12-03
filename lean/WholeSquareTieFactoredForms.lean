import WholeSquareTieTranslationHeight

/-! Factored raw numerators in the two tied translation charts. -/
namespace OMA.SemiMagicCubes.WholeSquareTieFactoredForms

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareTieTranslation
abbrev I := Fin 3

def raw (s : Shape) (e : Tie) (i j : I) := constant s e+coefficient s e*offset s i j

def diagonalForms (s : Shape) : Grid ℤ :=
  let a := s.a
  let b := s.b
  let c := s.c
  let d := s.d
  let R := a+c
  let C := b+d
  ![![a*b*(R+C),b*R*(a+d),a*b*R+c*d*C],
    ![a*(b+c)*C,a*b*c+a*b*d+a*c*d+b*c*d,c*(a+d)*C],
    ![a*b*C+c*d*R,d*R*(b+c),c*d*(R+C)]]

def offDiagonalForms (s : Shape) : Grid ℤ :=
  let a := s.a
  let b := s.b
  let c := s.c
  let d := s.d
  let R := a+c
  let C := b+d
  ![![c*b*C-a*d*R,d*(b-a)*R,a*d*(C-R)],
    ![c*(b-a)*C,b*d*R-a*c*C,a*(d-c)*C],
    ![c*b*(C-R),b*(d-c)*R,a*d*C-c*b*R]]

theorem diagonal_factors (s : Shape) : raw s .diagonal = diagonalForms s := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [raw,constant,coefficient,span,offset,row,col,diagonalForms,Matrix.cons_val_two] <;>
    ring_nf
  all_goals simp

theorem off_diagonal_factors (s : Shape) : raw s .offDiagonal = offDiagonalForms s := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [raw,constant,coefficient,offset,row,col,offDiagonalForms,Matrix.cons_val_two] <;> ring

def reverseColumns (s : Shape) : Shape := ⟨s.a,-s.d,s.c,-s.b⟩

/-- Reversing the columns makes the other tie a signed instance of the first. -/
theorem reversed_forms (s : Shape) (i j : I) :
    raw (reverseColumns s) .diagonal i j = raw s .offDiagonal i (2-j) := by
  fin_cases i <;> fin_cases j <;>
    simp [raw,constant,coefficient,span,offset,row,col,reverseColumns,Matrix.cons_val_two] <;> ring

theorem reversed_coefficient (s : Shape) :
    coefficient (reverseColumns s) .diagonal = coefficient s .offDiagonal := by
  unfold coefficient reverseColumns
  ring

/-- All raw numerators are one signed integer multiple of the physical cubes.
    The same factor divides the unreduced translation denominator. -/
theorem raw_scale {s : Shape} (hs : Admissible s) {g : Grid ℤ} (hg : g ∈ candidates)
    {G : ℤ} (Gp : 0 < G) (m : Matches s G g) {e : Tie} (h : Holds e g) :
    ∃ k : ℤ, k ≠ 0 ∧ coefficient s e = G*k ∧ ∀ i j, raw s e i j = k*g i j^3 := by
  let t := translation s e
  obtain ⟨dn,tr⟩ := translation_eq hs hg.1 Gp m h
  have gv := (primitive_scale hg Gp m tr).1
  have td : (t.den:ℤ) ∣ coefficient s e := by
    have ee : Rat.divInt (constant s e) (coefficient s e) = t := Rat.divInt_eq_div _ _
    rw [←ee]
    exact Rat.den_dvd _ _
  rw [←gv] at td
  obtain ⟨k,hk⟩ := td
  have kn : k ≠ 0 := by
    intro z
    apply dn
    rw [hk,z,mul_zero]
  have eq := (linear_tie hg.1 Gp m e).mp h
  refine ⟨k,kn,hk,?_⟩
  intro i j
  apply mul_left_cancel₀ Gp.ne'
  unfold raw
  rw [m i j]
  linear_combination -eq+offset s i j*G*hk+g 0 0^3*hk

private theorem edge_relation {s : Shape} {e : Tie} {g : Grid ℤ} {k : ℤ} (kn : k ≠ 0)
    (raws : ∀ i j, raw s e i j = k*g i j^3)
    {i j u v : I} {A B : ℤ} (h : raw s e i j*B = raw s e u v*A) :
    g i j^3*B = g u v^3*A := by
  apply mul_left_cancel₀ kn
  rw [raws i j,raws u v] at h
  linear_combination h

/-- Two different ways to pair the four actual middle-edge roots on the
    diagonal tie. All four equations are retained to constrain both joins. -/
theorem diagonal_edges {s : Shape} (hs : Admissible s) {g : Grid ℤ} (hg : g∈candidates)
    {G : ℤ} (Gp : 0<G) (m : Matches s G g) (h : Holds .diagonal g) :
    g 1 0^3*(s.d*(s.a+s.c)) = g 2 1^3*(s.a*(s.b+s.d)) ∧
    g 0 1^3*(s.c*(s.b+s.d)) = g 1 2^3*(s.b*(s.a+s.c)) ∧
    g 1 0^3*(s.c*(s.a+s.d)) = g 1 2^3*(s.a*(s.b+s.c)) ∧
    g 0 1^3*(s.d*(s.b+s.c)) = g 2 1^3*(s.b*(s.a+s.d)) := by
  obtain ⟨k,kn,_,f⟩ := raw_scale hs hg Gp m h
  refine ⟨edge_relation kn f ?_,edge_relation kn f ?_,edge_relation kn f ?_,edge_relation kn f ?_⟩ <;>
    rw [diagonal_factors] <;> simp [diagonalForms,Matrix.cons_val_two] <;> ring

theorem off_diagonal_edges {s : Shape} (hs : Admissible s) {g : Grid ℤ} (hg : g∈candidates)
    {G : ℤ} (Gp : 0<G) (m : Matches s G g) (h : Holds .offDiagonal g) :
    g 1 0^3*(s.d*(s.a+s.c)) = g 0 1^3*(s.c*(s.b+s.d)) ∧
    g 1 2^3*(s.b*(s.a+s.c)) = g 2 1^3*(s.a*(s.b+s.d)) ∧
    g 1 2^3*(s.c*(s.b-s.a)) = g 1 0^3*(s.a*(s.d-s.c)) ∧
    g 2 1^3*(s.d*(s.b-s.a)) = g 0 1^3*(s.b*(s.d-s.c)) := by
  obtain ⟨k,kn,_,f⟩ := raw_scale hs hg Gp m h
  refine ⟨edge_relation kn f ?_,edge_relation kn f ?_,edge_relation kn f ?_,edge_relation kn f ?_⟩ <;>
    rw [off_diagonal_factors] <;> simp [offDiagonalForms,Matrix.cons_val_two] <;> ring

#print axioms diagonal_factors
#print axioms off_diagonal_factors
#print axioms reversed_forms
#print axioms reversed_coefficient
#print axioms raw_scale
#print axioms diagonal_edges
#print axioms off_diagonal_edges

end OMA.SemiMagicCubes.WholeSquareTieFactoredForms
