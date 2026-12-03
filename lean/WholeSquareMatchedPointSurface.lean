import WholeSquareMatchedClassFibre

/-! Four rooted marks on the matched two-point family. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedPointSurface

open WholeSquareRectangleTorus (Ordered determinant)
open WholeSquareMatchedClassFibre (fourLevel branch)

theorem absolute_mark {A L t s : ℚ} (n : t*s-L≠0)
    (e : (1-A)*(t*s-L)=t*(s-t)) : A=(t^2-L)/(t*s-L) := by
  apply (eq_div_iff n).2
  linear_combination -e

theorem elimination {a k m n : ℚ} (anz : a≠0) :
    determinant (a^3) ((a*m)^3) ((a*n)^3) ((a*k)^3) ↔
      1+k^3+(a*m*n)^3=m^3+n^3+(a*k)^3 := by
  unfold determinant
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 3 anz)
    linear_combination -h
  · intro h
    linear_combination -(a^3)*h

theorem recovered_coordinates {t s L K M N : ℚ}
    (ek : s=t*K) (em : 1-s=(1-t)*M) (en : L-s=(L-t)*N)
    (km : K-M≠0) (nn : 1-N≠0) :
    t=(1-M)/(K-M) ∧ L=t*(K-N)/(1-N) := by
  exact ⟨(eq_div_iff km).2 (by linear_combination -em-ek),
    (eq_div_iff nn).2 (by linear_combination en+ek)⟩

/-- All four rational cube roots occur in this determinant. -/
theorem fermat_triple {X Y x y u v h : ℚ} (xn : X≠0) (yn : Y≠0)
    (e0 : X^3-Y^3=h) (e1 : x^3-y^3=h) (e2 : u^3-v^3=h) :
    determinant ((x/X)^3) ((y/Y)^3) ((u/X)^3) ((v/Y)^3) := by
  unfold determinant
  field_simp [xn,yn]
  linear_combination (Y^3-v^3)*(e0-e1)-(Y^3-y^3)*(e0-e2)

theorem fermat_reconstruction {a b c d X Y h : ℚ}
    (det : determinant (a^3) (b^3) (c^3) (d^3))
    (bn : 1-b^3≠0) (e0 : X^3-Y^3=h)
    (scale : X^3*(1-a^3)=Y^3*(1-b^3)) :
    (a*X)^3-(b*Y)^3=h ∧ (c*X)^3-(d*Y)^3=h := by
  unfold determinant at det
  constructor
  · linear_combination e0-scale
  · apply mul_right_cancel₀ bn
    linear_combination (1-b^3)*e0+X^3*det-(1-d^3)*scale

theorem level_tie {A B C D : ℚ} (db : D-B≠0) (ac : A-C≠0) :
    fourLevel A B C D-1 = (A-D)*(B-C)/((D-B)*(A-C)) := by
  unfold fourLevel
  field_simp [db,ac]
  ring

theorem branch_at_one {y : ℚ} (yn : 1-y≠0) : branch 1 y=y := by
  unfold branch
  exact mul_div_cancel_right₀ _ yn

/-- Horizontal residues at 0, infinity, 1, L. The graph exchanges adjacent indices. -/
private def negDigit (x : Fin 3) : Nat := (3-x.val)%3

def characterNumerics (a b c e d : Fin 3) : Prop :=
  let H := a.val+b.val+c.val+e.val
  let V := negDigit a+negDigit b+negDigit c+negDigit e+2*d.val
  let gh := negDigit d
  let defect (i j : Fin 3) := (negDigit i+j.val+gh)/6
  let count := defect a b+defect b a+defect c e+defect e c
  H%3=d.val →
    (H+gh)%3=0 ∧ (V+gh)%3=0 ∧
    ((H=0 ∧ d.val=0) ∨ (3≤H+gh ∧ 3≤V+gh)) ∧ count≤1 ∧
    (count=1 → d.val=1 ∧ 6≤H+gh ∧ 6≤V+gh)

theorem character_degrees : ∀ a b c e d : Fin 3, characterNumerics a b c e d := by
  unfold characterNumerics
  decide +kernel

/-- No common homogeneous zero for the degree-two map in the moving third mark. -/
theorem degree_two_pair {p q U V : ℚ} (p0 : p≠0) (p1 : p+1≠0) (pq : q-p≠0)
    (pair : U≠0 ∨ V≠0) :
    (q-p)*(U-p*V)*V ≠ 0 ∨ p*(p+1)*(U-q*V)^2 ≠ 0 := by
  by_contra! h
  obtain ⟨eq,h2⟩ := h
  have z : U-q*V=0 := (pow_eq_zero_iff (by decide : 2≠0)).1
    ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero p0 p1))
  have vn : V≠0 := by
    intro w
    rcases pair with un|v
    · exact un (by simpa [w] using z)
    · exact v w
  have y := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right vn)).resolve_left pq
  have eqv : (q-p)*V=0 := by linear_combination y-z
  exact mul_ne_zero pq vn eqv

def zLevel (p q z : ℚ) := (q-p)*(z-p)/(p*(p+1)*(z-q)^2)
def firstMark (p q z : ℚ) := (q-p)/((p+1)*(q-z))
def secondMark (p q z : ℚ) := z*(q-p)/(p*(q+1)*(q-z))

theorem diagonal_coordinates {p q z : ℚ} (pn : p≠0) (po : p+1≠0)
    (qn : q+1≠0) (qz : q-z≠0) :
    let A := (q+1)/(p+1)
    let B := q/p
    let C := (z+1)/(p+1)
    let D := z/p
    (A-B)/(D-B)=firstMark p q z ∧ firstMark p q z*D/A=secondMark p q z ∧
      fourLevel A B C D=zLevel p q z := by
  dsimp only
  have db : z/p-q/p=(z-q)/p := by ring
  have ac : (q+1)/(p+1)-(z+1)/(p+1)=(q-z)/(p+1) := by ring
  have zq : z-q≠0 := by intro w; exact qz (by linear_combination -w)
  constructor
  · rw [db]
    dsimp [firstMark]
    field_simp [pn,po,zq,qz]
    ring
  constructor
  · dsimp [firstMark,secondMark]
    field_simp [pn,po,qn,qz]
  · unfold fourLevel zLevel
    rw [db,ac]
    field_simp [pn,po,qz,zq]
    ring

theorem pencil_coordinate {p q z : ℚ} (pn : p≠0) (po : p+1≠0)
    (qo : q+1≠0) (qz : q-z≠0) :
    let e := (z-p)/(z-q)
    e*(e-1)=zLevel p q z*p*(p+1) ∧ firstMark p q z=(1-e)/(p+1) ∧
      secondMark p q z=(p-q*e)/(p*(q+1)) := by
  have zq : z-q≠0 := by intro w; exact qz (by linear_combination -w)
  dsimp [zLevel,firstMark,secondMark]
  constructor
  · field_simp [pn,po,zq]; ring
  constructor <;> field_simp [pn,po,qo,qz,zq] <;> ring

theorem matched_twist_ratio {u v t L : ℚ} (vn : v≠0)
    (vo : v-1≠0) (et : t=(v-1)/(u-1)) (eL : L=u*(v-1)^2/(v*(u-1)^2)) :
    u*(1-u)/(v*(1-v))=L/t^3 := by
  have vv : 1-v≠0 := by intro h; exact vo (by linear_combination -h)
  rw [et,eL]
  field_simp [vn,vo,vv]
  ring

open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)
open WholeSquareFourBranchParameter (values values_finite relation)

/-- Fixing the two negative marked points leaves a four-branch level
cover. One of the four physical cubes already suffices. -/
theorem finite_marked_levels (F : SmoothSexticFiniteness) {t s : ℚ}
    (ts : t<s) (sn : s<0) :
    {L : ℚ | ∃ w : ℚ, w^3<1 ∧ (L-t^2)*(L-s)=w^3*((L-t*s)*(L-t))}.Finite := by
  let k := t^2-s
  let a := (t-s)/k
  let b := (t*s-s)/k
  have tn := ts.trans sn
  have kp : 0<k := by dsimp [k]; nlinarith [sq_nonneg t]
  have aa : a<0 := div_neg_of_neg_of_pos (sub_neg.mpr ts) kp
  have bb : 0<b := div_pos (by nlinarith [mul_pos_of_neg_of_neg tn sn]) kp
  have bb1 : b<1 := (div_lt_one kp).2 (by dsimp [k]; nlinarith [mul_pos_of_neg_of_neg tn (sub_neg.mpr ts)])
  have sm : (-2* (-(a+b))-4*(a*b))^2≠4*(a-b)^2 := by
    intro z
    have e : a*b*(1-a)*(1-b)=0 := by linear_combination z/16
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero aa.ne bb.ne') (by linarith)) (by linarith) e
  have ff := values_finite F (a:=a*b) (b:= -(a+b)) (c:=1) (k:=a-b) (d:= -1)
    (sub_ne_zero.mpr (aa.trans bb).ne) (by norm_num) (by ring) sm
  apply (ff.image (fun q => s+k*q)).subset
  rintro L ⟨w,small,eq⟩
  let q := (L-s)/k
  have eqQ : q*k=L-s := div_mul_cancel₀ _ kp.ne'
  have eqA : a*k=t-s := div_mul_cancel₀ _ kp.ne'
  have eqB : b*k=t*s-s := div_mul_cancel₀ _ kp.ne'
  have x : (q-1)*k=L-t^2 := by dsimp [k] at eqQ ⊢; linear_combination eqQ
  have y : (q-a)*k=L-t := by linear_combination eqQ-eqA
  have z : (q-b)*k=L-t*s := by linear_combination eqQ-eqB
  rw [←x,←eqQ,←y,←z] at eq
  have form : relation (a*b) (-(a+b)) 1 q (-1*w^3) := by
    unfold relation
    apply mul_right_cancel₀ (pow_ne_zero 2 kp.ne')
    linear_combination -eq
  exact ⟨q,⟨w,form,by linarith⟩,by linear_combination eqQ⟩

#print axioms finite_marked_levels

theorem common_branch_budget {n₁ n₂ : ℕ} (principal : (n₁+2*n₂)%3=0)
    (twoForms : 9≤2*n₁+n₂) : 5≤n₁+n₂ ∧ (n₁+n₂=5 → n₁=4 ∧ n₂=1) := by omega

#print axioms common_branch_budget

#print axioms pencil_coordinate
#print axioms matched_twist_ratio

#print axioms character_degrees
#print axioms degree_two_pair
#print axioms diagonal_coordinates

#print axioms absolute_mark
#print axioms elimination
#print axioms recovered_coordinates
#print axioms fermat_triple
#print axioms fermat_reconstruction
#print axioms level_tie
#print axioms branch_at_one
end OMA.SemiMagicCubes.WholeSquareMatchedPointSurface
