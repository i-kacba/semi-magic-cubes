import Mathlib

/-! Intersections of a diagonal ternary cubic with a rational projective line,
and uniqueness in the positive ordered chamber of the four row lines. -/

namespace OMA.SemiMagicCubes.RowThreeSplitFiniteness

open Polynomial

private noncomputable def binary (H K A B G : ℚ) : ℚ[X] :=
  C ((K-H)*G^3+H*A^3) + C (3*H*A^2*B)*X + C (3*H*A*B^2)*X^2 + C (H*B^3-K*G^3)*X^3

private theorem evaluated (H K A B G t : ℚ) :
    (binary H K A B G).eval t=(K-H)*G^3+H*(A+B*t)^3-K*(G*t)^3 := by
  simp [binary]
  ring

private theorem nonzero {H K G : ℚ} (h : 0<H) (k : H<K) (g : G≠0) (A B : ℚ) :
    binary H K A B G≠0 := by
  intro eq
  have coeff (i : ℕ) := congrArg (fun p : ℚ[X] => p.coeff i) eq
  simp only [binary, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_zero] at coeff
  by_cases a : A=0
  · have c := coeff 0
    norm_num [a] at c
    exact c.elim (fun e => (ne_of_gt (sub_pos.mpr k)) e) g
  by_cases b : B=0
  · have c := coeff 3
    norm_num [b] at c
    exact c.elim (fun e => (ne_of_gt (h.trans k)) e) g
  · have c := coeff 1
    norm_num [h.ne',a,b] at c

/-- On a line Gc=Aa+Bb with nonzero G, record b/a, using none for a=0. -/
def projectiveCode (a b : ℚ) : Option ℚ := if a=0 then none else some (b/a)

private theorem ab_nonzero {a b c A B G : ℚ} (g : G≠0) (line : G*c=A*a+B*b)
    (nz : a≠0 ∨ b≠0 ∨ c≠0) (z : a=0) : b≠0 := by
  intro e
  rw [z,e] at line
  simp [g] at line
  simp [z,e,line] at nz

/-- The code identifies precisely proportional nonzero triples on that line. -/
theorem projectiveCode_eq_iff {a b c d e f A B G : ℚ} (g : G≠0)
    (l : G*c=A*a+B*b) (m : G*f=A*d+B*e) (nz : a≠0 ∨ b≠0 ∨ c≠0) (nz' : d≠0 ∨ e≠0 ∨ f≠0) :
    projectiveCode a b=projectiveCode d e ↔ ∃ z : ℚ, z≠0 ∧ d=z*a ∧ e=z*b ∧ f=z*c := by
  have lift (z : ℚ) (ha : d=z*a) (hb : e=z*b) : f=z*c := by
    apply mul_left_cancel₀ g
    rw [m,ha,hb]
    linear_combination -z*l
  constructor
  · intro eq
    by_cases aa : a=0
    · have dd : d=0 := by by_contra hd; simp [projectiveCode,aa,hd] at eq
      have bb := ab_nonzero g l nz aa
      have ee := ab_nonzero g m nz' dd
      have ha : d=(e/b)*a := by rw [aa,dd]; ring
      have hb : e=(e/b)*b := by field_simp
      exact ⟨e/b,div_ne_zero ee bb,ha,hb,lift _ ha hb⟩
    · have dd : d≠0 := by rintro rfl; simp [projectiveCode,aa] at eq
      have r : b/a=e/d := by simpa [projectiveCode,aa,dd] using eq
      have ha : d=(d/a)*a := by field_simp
      have hb : e=(d/a)*b := by field_simp [aa,dd] at r ⊢; linarith
      exact ⟨d/a,div_ne_zero dd aa,ha,hb,lift _ ha hb⟩
  · rintro ⟨z,hz,rfl,rfl,_⟩
    by_cases ha : a=0 <;> simp [projectiveCode,ha,hz]
    field_simp

/-- All rational projective intersections, including the point at infinity. -/
noncomputable def intersections (H K A B G : ℚ) : Finset (Option ℚ) := by
  classical
  let affine := (binary H K A B G).roots.toFinset.image some
  exact if H*B^3=K*G^3 then insert none affine else affine

theorem intersections_card (H K A B G : ℚ) : (intersections H K A B G).card≤3 := by
  classical
  have affine : ((binary H K A B G).roots.toFinset.image some).card≤(binary H K A B G).natDegree :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  unfold intersections
  split_ifs with h
  · have deg : (binary H K A B G).natDegree≤2 := by
      unfold binary
      rw [sub_eq_zero.mpr h,C_0,zero_mul,add_zero]
      compute_degree
    exact (Finset.card_insert_le ..).trans (by omega)
  · apply affine.trans
    unfold binary
    compute_degree

theorem intersection_iff {H K G a b c A B : ℚ} (h : 0<H) (k : H<K) (g : G≠0)
    (line : G*c=A*a+B*b) (nz : a≠0 ∨ b≠0 ∨ c≠0) :
    projectiveCode a b∈intersections H K A B G ↔ (K-H)*a^3-K*b^3+H*c^3=0 := by
  classical
  have poly := nonzero h k g A B
  by_cases aa : a=0
  · have bb := ab_nonzero g line nz aa
    have test : projectiveCode a b∈intersections H K A B G ↔ H*B^3=K*G^3 := by
      by_cases e : H*B^3=K*G^3 <;> simp [projectiveCode,intersections,aa,e]
    rw [test]
    subst a
    simp at line ⊢
    constructor
    · intro e
      apply mul_left_cancel₀ (pow_ne_zero 3 g)
      linear_combination b^3*e + H*(G^2*c^2+G*c*(B*b)+(B*b)^2)*line
    · intro e
      apply mul_right_cancel₀ (pow_ne_zero 3 bb)
      linear_combination G^3*e - H*(G^2*c^2+G*c*(B*b)+(B*b)^2)*line
  · have test : projectiveCode a b∈intersections H K A B G ↔
        (binary H K A B G).eval (b/a)=0 := by
      by_cases e : H*B^3=K*G^3 <;> simp [projectiveCode,aa,intersections,e,Polynomial.mem_roots poly,IsRoot]
    rw [test,evaluated]
    have eq : ((K-H)*G^3+H*(A+B*(b/a))^3-K*(G*(b/a))^3)*a^3 =
        ((K-H)*a^3-K*b^3+H*c^3)*G^3 := by
      field_simp [aa]
      linear_combination -H*(G^2*c^2+G*c*(A*a+B*b)+(A*a+B*b)^2)*line
    constructor
    · intro e
      rw [e,zero_mul] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_right (pow_ne_zero _ g)
    · intro e
      rw [e,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ aa)

def D (x : ℚ) := (x+1)^3-x^3
def N (x u : ℚ) := (x+u)^3-x^3
private def ratio (x u : ℚ) := N x u/D x

theorem dpos (x : ℚ) : 0<D x := sub_pos.mpr
  ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (by linarith : x<x+1))

private theorem ratio_mono (x : ℚ) : StrictMono (ratio x) := by
  intro u v uv
  apply div_lt_div_of_pos_right _ (dpos x)
  apply sub_lt_sub_right
  exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (by linarith : x+u<x+v)

private theorem ratio_anti {x y u : ℚ} (xp : 0≤x) (xy : x<y) (up : 1<u) : ratio y u<ratio x u := by
  apply (div_lt_div_iff₀ (dpos y) (dpos x)).mpr
  have eq : N x u*D y-N y u*D x =
    u*(u-1)*(y-x)*(9*x*y+3*(u+1)*(x+y)+3*u) := by unfold N D; ring
  have yp : 0<y := xp.trans_lt xy
  have h : 0<u*(u-1)*(y-x)*(9*x*y+3*(u+1)*(x+y)+3*u) := by
    have : 0<u-1 := by linarith
    have : 0<y-x := by linarith
    have : 0<u := by linarith
    positivity
  linarith only [eq,h]

/-- The four linear forms after division by b-a, in terms of x=a/(b-a)
and u=(c-a)/(b-a). -/
def normalForm (i : Fin 4) (x u : ℚ) : ℚ := ![1,u-1,u,3*x+1+u] i

private theorem line_lt {x y u v n H : ℚ} (i : Fin 4) (xy : x≤y) (uv : u<v)
    (hn : 0<n) (hH : 0<H) : n*normalForm i x u+3*H*u<n*normalForm i y v+3*H*v := by
  have le : normalForm i x u ≤ normalForm i y v := by
    fin_cases i <;> simp [normalForm] <;> linarith
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left le hn.le) (mul_lt_mul_of_pos_left uv (by positivity))

/-- Each row line contains at most one normalized positive ordered triple. -/
theorem positive_unique {x y u v H K n : ℚ} (i : Fin 4) (h : 0<H) (hn : 0<n)
    (xp : 0<x) (yp : 0<y) (up : 1<u) (vp : 1<v)
    (cx : H*N x u=K*D x) (cy : H*N y v=K*D y)
    (lx : n*normalForm i x u+3*H*u=3*K) (ly : n*normalForm i y v+3*H*v=3*K) :
    x=y ∧ u=v := by
  have eq : ratio x u=ratio y v := by
    apply (div_eq_div_iff (dpos x).ne' (dpos y).ne').mpr
    apply mul_left_cancel₀ h.ne'
    linear_combination D y*cx-D x*cy
  have no {a b c d : ℚ} (ap : 0<a) (cp : 1<c) (ab : a<b) (r : ratio a c=ratio b d)
      (l : n*normalForm i a c+3*H*c=n*normalForm i b d+3*H*d) : False := by
    have cd : c<d := by
      by_contra! dc
      have contra := ((ratio_mono b).monotone dc).trans_lt (ratio_anti ap.le ab cp)
      exact contra.ne r.symm
    exact (line_lt i ab.le cd hn h).ne l
  have xy : x=y := le_antisymm (le_of_not_gt (fun lt => no yp vp lt eq.symm (ly.trans lx.symm)))
    (le_of_not_gt (fun lt => no xp up lt eq (lx.trans ly.symm)))
  exact ⟨xy,(ratio_mono y).injective (xy ▸ eq)⟩

#print axioms projectiveCode_eq_iff
#print axioms intersections_card
#print axioms intersection_iff
#print axioms positive_unique

end OMA.SemiMagicCubes.RowThreeSplitFiniteness

