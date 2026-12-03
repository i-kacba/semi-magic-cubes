import WholeSquareCanonicalFibres
import WholeSquareNineCornerCharts

/-! Any affine line through an eligible fixed-corner completion has three
distinct simple zeros among its five remaining cube-value functions. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerRatioLine

open ResearchClaims

abbrev I := Fin 3
abbrev Cell := I × I

def values (A H V X U : ℚ) : Fin 5 → ℚ := ![X,X+H,U,U+V,X+U-A]

structure Eligible (A H V X U : ℚ) : Prop where
  xp : 0 < X
  up : 0 < U
  xbase : X ≠ A
  xother : X ≠ A+V
  ubase : U ≠ A
  uother : U ≠ A+H

def Cubes (f : Fin 5 → ℚ) : Prop := ∀ k, ∃ z : ℚ, z^3=f k

/-- Each selected affine function contributes one distinct finite place. -/
def ThreeZeros (f : ℚ → Fin 5 → ℚ) : Prop :=
  ∃ (i j k : Fin 5) (m n p a b c : ℚ), m≠0 ∧ n≠0 ∧ p≠0 ∧ a≠b ∧ a≠c ∧ b≠c ∧
    (∀ x, f x i=m*(x-a)) ∧ (∀ x, f x j=n*(x-b)) ∧ ∀ x, f x k=p*(x-c)

theorem vertical_three {A H V X U : ℚ} (vp : 0<V) (h : Eligible A H V X U) :
    ThreeZeros (fun u => values A H V X u) := by
  refine ⟨2,3,4,1,1,1,0,-V,A-X,one_ne_zero,one_ne_zero,one_ne_zero,
    by linarith,?_,?_,?_,?_,?_⟩
  · intro e; exact h.xbase (by linarith)
  · intro e; exact h.xother (by linarith)
  all_goals intro u; simp [values] <;> ring

/-- The only two-place collapse compatible with positive side values is
aligned. In that case the ninth entry provides the third zero. -/
theorem graph_three {A H V s t x : ℚ} (ap : 0<A) (hp : 0<H) (vp : 0<V)
    (openPt : Eligible A H V x (s*x+t)) :
    ThreeZeros (fun u => values A H V u (s*u+t)) := by
  have main (k : Fin 5) (m z : ℚ) (m0 : m≠0) (z0 : 0≠z) (zh : -H≠z)
      (fac : ∀ u, values A H V u (s*u+t) k=m*(u-z)) :
      ThreeZeros (fun u => values A H V u (s*u+t)) := by
    refine ⟨0,1,k,1,1,m,0,-H,z,one_ne_zero,one_ne_zero,m0,by linarith,z0,zh,?_,?_,fac⟩
    all_goals intro u; simp [values]
  by_cases sz : s=0
  · subst s
    have nonbase : t≠A := by simpa using openPt.ubase
    have nonother : t≠A+H := by simpa using openPt.uother
    apply main 4 1 (A-t) one_ne_zero
    · intro e; exact nonbase (by linarith)
    · intro e; exact nonother (by linarith)
    · intro u; simp [values]; ring
  let z := -t/s
  let w := -(t+V)/s
  have zf : s*z = -t := by
    dsimp [z]
    rw [mul_comm,div_mul_cancel₀ _ sz]
  have wf : s*w = -(t+V) := by
    dsimp [w]
    rw [mul_comm,div_mul_cancel₀ _ sz]
  by_cases newZ : 0≠z ∧ -H≠z
  · apply main 2 s z sz newZ.1 newZ.2
    intro u
    change s*u+t=s*(u-z)
    linear_combination zf
  by_cases newW : 0≠w ∧ -H≠w
  · apply main 3 s w sz newW.1 newW.2
    intro u
    change s*u+t+V=s*(u-w)
    linear_combination wf
  have casesZ : z=0 ∨ z=-H := by
    by_cases h : z=0
    · exact Or.inl h
    · exact Or.inr (by by_contra e; exact newZ ⟨Ne.symm h,Ne.symm e⟩)
  have casesW : w=0 ∨ w=-H := by
    by_cases h : w=0
    · exact Or.inl h
    · exact Or.inr (by by_contra e; exact newW ⟨Ne.symm h,Ne.symm e⟩)
  have zw : z≠w := by
    intro e
    rw [e] at zf
    linarith
  have t0 : t=0 := by
    rcases casesZ with hz|hz
    · rw [hz,mul_zero] at zf
      linarith
    rcases casesW with hw|hw
    · rw [hw,mul_zero] at wf
      have tv : t=-V := by linarith
      have e : s*H=-V := by
        rw [hz] at zf
        linear_combination -zf+tv
      have sn : s<0 := neg_of_mul_neg_left (e ▸ (neg_lt_zero.mpr vp)) hp.le
      exact False.elim ((not_lt_of_ge openPt.up.le) (add_neg (mul_neg_of_neg_of_pos sn openPt.xp)
        (tv ▸ (neg_lt_zero.mpr vp))))
    · exact (zw (hz.trans hw.symm)).elim
  have sp : 0<s := by
    have u := openPt.up
    rw [t0,add_zero] at u
    exact pos_of_mul_pos_left u openPt.xp.le
  let z' := A/(1+s)
  have ss : 0<1+s := by positivity
  have zp : 0<z' := div_pos ap ss
  apply main 4 (1+s) z' ss.ne' zp.ne (by linarith)
  intro u
  have e : (1+s)*z'=A := by dsimp [z']; rw [mul_comm,div_mul_cancel₀ _ ss.ne']
  simp [values,t0]
  linear_combination e

/-- External curve input. For distinct a,b,c and nonzero k the indicated
curve has genus two. -/
def GenusTwoFinite : Prop :=
  ∀ (k a b c : ℚ), k≠0 → a≠b → a≠c → b≠c →
    {t : ℚ | ∃ z : ℚ, z^3=k*(t-a)*(t-b)*(t-c)^2}.Finite

theorem finite_parameters (fg : GenusTwoFinite) {f : ℚ → Fin 5 → ℚ} (hz : ThreeZeros f) :
    {x : ℚ | Cubes (f x)}.Finite := by
  obtain ⟨i,j,k,p,q,r,a,b,c,p0,q0,r0,ab,ac,bc,fi,fj,fk⟩ := hz
  apply (fg (p*q*r^2) a b c (mul_ne_zero (mul_ne_zero p0 q0) (pow_ne_zero _ r0)) ab ac bc).subset
  intro t ht
  change Cubes (f t) at ht
  obtain ⟨u,eu⟩ := ht i
  obtain ⟨v,ev⟩ := ht j
  obtain ⟨w,ew⟩ := ht k
  refine ⟨u*v*w^2,?_⟩
  simp only [mul_pow, pow_right_comm w 2 3,eu,ev,ew,fi,fj,fk]
  ring

def completions (A H V : ℚ) : Set (ℚ × ℚ) :=
  {p | Eligible A H V p.1 p.2 ∧ Cubes (values A H V p.1 p.2)}

def slice (A H V a b c : ℚ) : Set (ℚ × ℚ) :=
  {p ∈ completions A H V | a*p.1+b*p.2=c}

/-- All nontrivial lines, including vertical, horizontal and coincident
branch cases, have a finite eligible completion set. -/
theorem line_finite (fg : GenusTwoFinite) {A H V a b c : ℚ}
    (ap : 0<A) (hp : 0<H) (vp : 0<V) (nontrivial : a≠0 ∨ b≠0) :
    (slice A H V a b c).Finite := by
  by_cases extant : (slice A H V a b c).Nonempty
  · obtain ⟨p,hp_⟩ := extant
    by_cases b0 : b=0
    · have a0 := nontrivial.resolve_right (fun h => h b0)
      have vertical (q : ℚ × ℚ) (hq : q ∈ slice A H V a b c) : q.1=c/a := by
        apply (eq_div_iff a0).2
        have e := hq.2
        simp only [b0,zero_mul,add_zero,mul_comm a] at e
        exact e
      have h := hp_.1.1
      rw [vertical p hp_] at h
      have ff := finite_parameters fg (vertical_three vp h)
      apply Set.Finite.of_injOn (f:=Prod.snd) (ht:=ff)
      · intro q hq
        have eq := hq.1.2
        rw [vertical q hq] at eq
        exact eq
      · intro q hq q' hq' e
        exact Prod.ext ((vertical q hq).trans (vertical q' hq').symm) e
    · let s := -a/b
      let t := c/b
      have graph (q : ℚ × ℚ) (hq : q ∈ slice A H V a b c) : q.2=s*q.1+t := by
        dsimp [s,t]
        field_simp [b0]
        linear_combination hq.2
      have h := hp_.1.1
      rw [graph p hp_] at h
      have ff := finite_parameters fg (graph_three ap hp vp h)
      apply Set.Finite.of_injOn (f:=Prod.fst) (ht:=ff)
      · intro q hq
        have eq := hq.1.2
        rw [graph q hq] at eq
        exact eq
      · intro q hq q' hq' e
        exact Prod.ext e (by rw [graph q hq,graph q' hq',e])
  · rw [Set.not_nonempty_iff_eq_empty] at extant
    rw [extant]
    exact Set.finite_empty

#print axioms vertical_three
#print axioms graph_three
#print axioms finite_parameters
#print axioms line_finite

end OMA.SemiMagicCubes.WholeSquareCornerRatioLine
