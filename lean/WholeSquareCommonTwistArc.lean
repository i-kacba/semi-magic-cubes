import WholeSquareMatchedPointSurface
import WholeSquareMatchedCommonArc

/-! On s=k t, a finite square-class menu for L suffices even as both axial
twists vary. The two external finite sets are smooth fixed genus-two curves. -/
namespace OMA.SemiMagicCubes.WholeSquareCommonTwistArc

open WholeSquareMatchedCommonArc (row₁ row₂ col₁ col₂)

def lambda (k a : ℚ) := (1-a^3)/(1-k*a^3)

def sextic (k q : ℚ) : Set ℚ :=
  {a | ∃ y : ℚ, y^2=q*(1-a^3)*(1-k*a^3)}

def roots (k u : ℚ) : Set ℚ :=
  {t | ∃ y : ℚ, (1-k*t)*(t-k*u)=y^3*((1-t)*(t-u))}

def arc (k q : ℚ) : Set (ℚ × ℚ) := {p | let t := p.1; let L := p.2
  t<0 ∧ ∃ a b c v : ℚ, 0<a^3 ∧ a^3<1 ∧ v≠0 ∧ L=q*v^2 ∧
    t^2-L=a^3*(k*t^2-L) ∧ 1-k*t=b^3*(1-t) ∧ L-k*t=c^3*(L-t)}

theorem parameter_range {k a : ℚ} (_kp : 0<k) (ko : k<1) (ap : 0<a^3) (ao : a^3<1) :
    0<lambda k a ∧ lambda k a<1 := by
  have prod := mul_lt_of_lt_one_left ap ko
  have den := sub_pos.mpr (prod.trans ao)
  exact ⟨div_pos (sub_pos.mpr ao) den,(div_lt_one den).2 (by linarith)⟩

theorem two_covers {k q t L a b c v : ℚ} (kp : 0<k) (ko : k<1) (_qp : 0<q)
    (tn : t<0) (ap : 0<a^3) (ao : a^3<1) (vn : v≠0) (level : L=q*v^2)
    (j : t^2-L=a^3*(k*t^2-L)) (left : 1-k*t=b^3*(1-t)) (right : L-k*t=c^3*(L-t)) :
    a∈sextic k q ∧ t∈roots k (lambda k a) ∧ L=t^2/lambda k a := by
  have small := mul_lt_of_lt_one_left ap ko
  have dn := (sub_pos.mpr (small.trans ao)).ne'
  have u := (parameter_range kp ko ap ao).1.ne'
  have base : (1-a^3)*L=t^2*(1-k*a^3) := by linear_combination -j
  have prod : lambda k a*L=t^2 := by
    unfold lambda
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff dn).2 base
  have sq : (t/v*(1-k*a^3))^2=q*(1-a^3)*(1-k*a^3) := by
    rw [div_mul_eq_mul_div,div_pow]
    apply (div_eq_iff (pow_ne_zero _ vn)).2
    rw [level] at base
    linear_combination -(1-k*a^3)*base
  have r : t-k*lambda k a=c^3*(t-lambda k a) := by
    apply mul_left_cancel₀ tn.ne
    linear_combination (1-c^3)*(-prod)+(lambda k a)*right
  exact ⟨⟨_,sq⟩,⟨b*c,by rw [left,r,mul_pow]; ring⟩,(eq_div_iff u).2 (by simpa [mul_comm] using prod)⟩

theorem distinct_branch {k u : ℚ} (kp : 0<k) (ko : k<1) (up : 0<u) (uo : u<1) :
    0<k*u ∧ k*u<u ∧ u<1 ∧ 1<1/k :=
  ⟨mul_pos kp up,mul_lt_of_lt_one_left up ko,uo,(one_lt_div kp).2 ko⟩

/-- Faltings only on the sextic at k,q and on the two-zero, two-pole
cubic covers for the finitely many eligible values of u. -/
theorem square_class_slice {k q : ℚ} (kp : 0<k) (ko : k<1) (qp : 0<q)
    (F₁ : (sextic k q).Finite) (F₂ : ∀ u, 0<u → u<1 → (roots k u).Finite) :
    (arc k q).Finite := by
  let D := {a∈sextic k q | 0<a^3 ∧ a^3<1}
  have fD : D.Finite := F₁.subset (fun _ h => h.1)
  have f (a : ℚ) (ha : a∈D) := F₂ _ (parameter_range kp ko ha.2.1 ha.2.2).1
    (parameter_range kp ko ha.2.1 ha.2.2).2
  let T (a : ℚ) := (fun t : ℚ => (t,t^2/lambda k a)) '' roots k (lambda k a)
  have union : (⋃ a∈D, T a).Finite := fD.biUnion (fun a ha => (f a ha).image _)
  apply union.subset
  rintro ⟨t,L⟩ ⟨tn,a,b,c,v,ap,ao,vn,e,j,l,r⟩
  obtain ⟨aIn,tIn,recover⟩ := two_covers kp ko qp tn ap ao vn e j l r
  exact Set.mem_iUnion₂.mpr ⟨a,⟨aIn,ap,ao⟩,t,tIn,Prod.ext rfl recover.symm⟩

/-- All four global cube tests on the bounded-gcd value arc. -/
theorem q2_marks {a b k t : ℚ} (ek : k=1-a*b) (u : 2-t≠0) (v : 1-t≠0) (n : 2-k*t^2≠0) :
    let A := (2-t^2)/(2-k*t^2)
    1-row₁ a t*col₁ b k t=A ∧ 1-row₁ a t*col₂ b k t=A*((1-k*t)/(1-t)) ∧
    1-row₂ a t*col₁ b k t=A*((2-k*t)/(2-t)) ∧ 1-row₂ a t*col₂ b k t=k*A := by
  dsimp [row₁,row₂,col₁,col₂]
  generalize hw : 2-k*t^2=w at n ⊢
  generalize hx : 1-t=x at v ⊢
  generalize hy : 2-t=y at u ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [u,v,n] <;> simp only [←hw,←hx,←hy,ek] <;> ring

#print axioms parameter_range
#print axioms two_covers
#print axioms distinct_branch
#print axioms square_class_slice
#print axioms q2_marks
end OMA.SemiMagicCubes.WholeSquareCommonTwistArc
