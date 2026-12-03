import WholeSquareEulerCubicSurface

/-! Ruling tests, contact budgets and canonical degree bounds on the Euler surface. -/
namespace OMA.SemiMagicCubes.WholeSquareEulerExceptionalCurves

open WholeSquareEulerCubicSurface (A B C D F G H J Q cubicDisc)

theorem physical_GH {t : ℝ} (ht : 0<t) : 0<G t ∧ 0<H t := by
  constructor
  · unfold G
    positivity
  · have eq : H t =
        64*t^6+624*t^5+1644*t^4+403*t^3+195*(t-1/26)^2+37/52 := by
      unfold H
      ring
    rw [eq]
    positivity

theorem physical_J {z : ℝ} (hz : z≤1) : 0<J z := by
  have eq : J z=3*z^4+2*z^2*(3-z)+1 := by unfold J; ring
  have pos : 0<3-z := by linarith
  rw [eq]
  positivity

theorem minus_third_fibre (t : ℚ) :
    F t (-1/3)=(-8/27)*(t+2)^2*(10*t-7) := by
  simp only [F,A,B,C,D]
  ring

theorem physical_m_fibre (t : ℝ) (ht : 0<t) (ht1 : t≠1) :
    cubicDisc (A t) (B t) (C t) (D t) ≠ 0 ∧ (t-1)^3*H t ≠ 0 := by
  have p : 0<2*t+1 := by positivity
  have h := sub_ne_zero.mpr ht1
  obtain ⟨gp,hp⟩ := physical_GH ht
  rw [WholeSquareEulerCubicSurface.first_ruling]
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h))
    (pow_ne_zero _ p.ne')) gp.ne', mul_ne_zero (pow_ne_zero _ h) hp.ne'⟩

/-- In a cyclic degree-six cover of a rational curve, nontrivial double
and triple characters have at least two branch places each. -/
theorem mixed_signatures {n₂ n₃ n₆ : ℕ} (htwo : 2≤n₂+n₆) (hthree : 2≤n₃+n₆)
    (budget : 3*n₂+4*n₃+5*n₆≤12) :
    (n₂=0 ∧ n₃=0 ∧ n₆=2) ∨ (n₂=1 ∧ n₃=1 ∧ n₆=1) := by omega

theorem all_signatures_contact_credit {n₂ n₃ : ℕ}
    (h : (n₂≤4 ∧ n₃=0) ∨ (n₂=0 ∧ n₃≤3) ∨ (n₂=2 ∧ n₃=2)) :
    3*n₂+4*n₃≤14 := by omega

/-- A contact has to hide its multiplicity in residue-zero places. -/
theorem contact_loss (n j : ℕ) (hn : 0<n) (hj : 0<j) :
    (j-1)*n ≤ j*(n-1)+(j-1)*(if n%j=0 then 0 else 1) := by
  have one : j*(n-1)+j=j*n := calc
    _ = j*((n-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤n)]
  have two : (j-1)*n+n=j*n := calc
    _ = ((j-1)+1)*n := by rw [Nat.add_mul,Nat.one_mul]
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤j)]
  by_cases h : n%j=0
  · have base : j≤n := Nat.le_of_dvd hn (Nat.dvd_iff_mod_eq_zero.mpr h)
    simp only [if_pos h,mul_zero,add_zero]
    omega
  · simp only [if_neg h,mul_one]
    omega

/-- Every low-genus lift must have this much total excess contact on
the double and triple branch divisors. -/
theorem necessary_loss {dm dz E₂ E₃ n₂ n₃ : ℕ}
    (loss₂ : 4*dm+2*dz≤2*E₂+n₂) (loss₃ : 2*(9*dm+3*dz)≤3*E₃+2*n₃)
    (credit : 3*n₂+4*n₃≤14) :
    8*dm+3*dz≤E₂+E₃+2 := by omega

def infinityCubic (z : ℝ) := 17*z^3-3*z^2+3*z-1

theorem infinity_strictMono : StrictMono infinityCubic := by
  intro l r lr
  have fact : infinityCubic r-infinityCubic l =
      (r-l)*(51/4*(r+l-2/17)^2+17/4*(r-l)^2+48/17) := by
    unfold infinityCubic
    ring
  have p : 0 < infinityCubic r-infinityCubic l := by
    rw [fact]
    exact mul_pos (sub_pos.mpr lr) (by positivity)
  linarith only [p]

theorem infinity_root_bounds {s : ℝ} (hs : infinityCubic s=0) :
    7/25<s ∧ s<1/3 := by
  constructor
  · by_contra! h
    have le := infinity_strictMono.monotone h
    rw [hs] at le
    norm_num [infinityCubic] at le
  · by_contra! h
    have le := infinity_strictMono.monotone h
    rw [hs] at le
    norm_num [infinityCubic] at le

/-- The two possible parameter systems for a mixed graph through the finite centre. -/
theorem mobius_square_parameters {h k a b c : ℝ}
    (a2 : a^2=1+h) (ab : 2*a*b=2*k+1-h)
    (mid : b^2+2*a*c=(k+1)^2) (bc : 2*b*c=k^2+2*k) (c2 : c^2=k^2) :
    (k=0 ∧ h^2-6*h-3=0) ∨ (11*k^2=8*k+16 ∧ h=(3/8)*k*(2-k)) := by
  by_cases hk : k=0
  · have hc : c=0 := by simpa [hk] using c2
    have bb : b^2=1 := by simpa [hk,hc] using mid
    have eq : (1-h)^2=4*(1+h) := calc
      _ = (2*a*b)^2 := by rw [ab,hk]; ring
      _ = 4*a^2*b^2 := by ring
      _ = _ := by rw [a2,bb,mul_one]
    exact Or.inl ⟨hk, by linear_combination eq⟩
  · have solve (u v : ℝ) (u2 : u^2=1+h) (uv : 2*u*v=2*k+1-h)
        (vm : v^2+2*u*k=(k+1)^2) (vk : 2*v*k=k^2+2*k) :
        11*k^2=8*k+16 ∧ h=(3/8)*k*(2-k) := by
      have vv : v=(k+2)/2 := by
        have fac : k*(2*v-k-2)=0 := by linear_combination vk
        have zz := (mul_eq_zero.mp fac).resolve_left hk
        linarith only [zz]
      have uu : u=(3*k+4)/8 := by
        rw [vv] at vm
        have fac : k*(8*u-3*k-4)=0 := by linear_combination 4*vm
        have zz := (mul_eq_zero.mp fac).resolve_left hk
        linarith only [zz]
      rw [uu,vv] at uv
      rw [uu] at u2
      exact ⟨by linear_combination (64/3)*u2+(64/3)*uv, by linear_combination uv⟩
    have fac : (c-k)*(c+k)=0 := by linear_combination c2
    apply Or.inr
    rcases mul_eq_zero.mp fac with hc | hc
    · have eq : c=k := sub_eq_zero.mp hc
      subst c
      exact solve a b a2 ab mid bc
    · have eq : c=-k := by linarith only [hc]
      exact solve (-a) (-b) (by simpa using a2) (by simpa using ab)
        (by rw [eq] at mid; nlinarith only [mid]) (by rw [eq] at bc; nlinarith only [bc])

/-- The two real branch centres would force this quartic to be a square
on a rational mixed Möbius graph. Its coefficients exclude that possibility. -/
theorem no_mobius_quartic_square {h k a b c : ℝ}
    (hl : 147/625<h) (hu : h<1/3)
    (a2 : a^2=1+h) (ab : 2*a*b=2*k+1-h)
    (mid : b^2+2*a*c=(k+1)^2) (bc : 2*b*c=k^2+2*k) (c2 : c^2=k^2) : False := by
  rcases mobius_square_parameters a2 ab mid bc c2 with ⟨_,eq⟩ | ⟨kk,hh⟩
  · have hp : 0<h := by linarith only [hl]
    have hn := mul_pos hp (show 0<6-h by linarith only [hu])
    nlinarith only [eq,hn]
  · have kp : 0<k := by
      by_contra! nh
      have le := mul_nonpos_of_nonpos_of_nonneg nh (show 0≤2-k by linarith)
      rw [hh] at hl
      linarith only [hl,le]
    have large : 81/50<k := by
      by_contra! small
      have ineq := mul_le_mul_of_nonneg_right small kp.le
      nlinarith only [ineq,kk,small]
    have high := mul_pos (sub_pos.mpr large) (show 0<k+81/50-2 by linarith)
    rw [hh] at hl
    nlinarith only [hl,high]

theorem affine_node_no_square {h a b c : ℝ} (hp : 0<h)
    (ab : 2*a*b= -h) (mid : b^2+2*a*c=1) (bc : 2*b*c=1) (c2 : c^2=1) : False := by
  have b2 : 4*b^2=1 := calc
    _ = (2*b*c)^2 := by rw [mul_pow,mul_pow,c2,mul_one]; ring
    _ = _ := by rw [bc,one_pow]
  have ac : a*c=3/8 := by linarith only [mid,b2]
  have impossible : -h=3/8 := calc
    _ = 2*a*b := ab.symm
    _ = (2*b*c)*(a*c) := by
      calc
        _ = (2*a*b)*c^2 := by rw [c2,mul_one]
        _ = _ := by ring
    _ = _ := by rw [bc,ac,one_mul]
  linarith only [impossible,hp]

theorem pointed_mobius_no_square {s k a b c : ℝ} (hs : infinityCubic s=0)
    (a2 : a^2=1+3*s^2) (ab : 2*a*b=2*k+1-3*s^2)
    (mid : b^2+2*a*c=(k+1)^2) (bc : 2*b*c=k^2+2*k) (c2 : c^2=k^2) : False := by
  obtain ⟨hl,hu⟩ := infinity_root_bounds hs
  have pos : 0<s := by linarith
  have lo : 147/625<3*s^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hl) (show 0<s+7/25 by positivity)]
  have hi : 3*s^2<1/3 := by
    nlinarith only [mul_pos (sub_pos.mpr hu) (show 0<1/3+s by positivity)]
  exact no_mobius_quartic_square lo hi a2 ab mid bc c2

theorem mobius_branch_factor (m k s : ℝ) :
    m^3*((m+k)^2+3*s^2*(m-1)^2)-(m+k)^2=(m-1)*
      ((1+3*s^2)*m^4+(2*k+1-3*s^2)*m^3+(k+1)^2*m^2+(k^2+2*k)*m+k^2) := by ring

private def eval37 (w : ZMod 37) (s : List (ZMod 37)) : ZMod 37 :=
  s.foldr (fun c acc => c+w*acc) 0

private def diff37 (s : List (ZMod 37)) : List (ZMod 37) :=
  (List.range (s.length-1)).map fun i => (i+1 : ℕ)*s.getD (i+1) 0

private def graphPoly (m k s : ZMod 37) : ZMod 37 :=
  WholeSquareEulerCubicSurface.bihom (m^3) 1 (s*(m-1)) (m+k)

private def goodNode (k s : ZMod 37) (q u v : List (ZMod 37)) : Prop :=
  q.length=11 ∧ u.length≤9 ∧ v.length≤10 ∧ q.getD 10 0≠0 ∧ eval37 1 q≠0 ∧
  (∀ i : Fin 13, let m : ZMod 37 := i.val
    (m-1)^2*eval37 m q=graphPoly m k s) ∧
  (∀ i : Fin 19, let m : ZMod 37 := i.val
    eval37 m u*eval37 m q+eval37 m v*eval37 m (diff37 q)=1)

private instance (k s : ZMod 37) (q u v : List (ZMod 37)) : Decidable (goodNode k s q u v) := by
  unfold goodNode
  infer_instance

/-- The two parameter systems split completely at the audit prime 37. -/
theorem node_candidate_residues :
    (∀ s : ZMod 37, 3*s^4-6*s^2-1=0 ↔ s=14 ∨ s=18 ∨ s=19 ∨ s=23) ∧
    (∀ k s : ZMod 37, (11*k^2=8*k+16 ∧ 8*s^2=k*(2-k)) ↔
      (k=13 ∧ (s=12 ∨ s=25)) ∨ (k=18 ∧ (s=1 ∨ s=36))) := by decide +kernel

/-- Values at 13 and 19 residues certify, respectively, the factorization
and the polynomial Bézout identity in each of the eight cases. -/
theorem node_good_reduction :
    goodNode 0 14 [31,2,35,29,19,16,17,34,2,12,36]
      [-9,7,-2,13,13,14,18,6,-5] [-8,14,-16,8,-10,-2,-16,10,-16,-18] ∧
    goodNode 0 18 [14,33,8,13,13,25,16,21,14,31,27]
      [-3,6,0,18,-6,14,-14,7] [17,18,13,5,4,1,-11,-11,3] ∧
    goodNode 0 19 [23,24,29,26,5,18,23,0,17,2,25]
      [-3,5,16,-3,-5,-12,4,-11,6] [6,13,11,12,12,7,4,6,0,-8] ∧
    goodNode 0 23 [6,27,2,10,9,27,22,14,29,21,7]
      [-7,16,13,4,18,16,2,-14,-1] [-8,6,-9,-14,0,-13,4,-16,-13,-11] ∧
    goodNode 13 12 [18,35,19,0,4,12,35,6,30,16,8]
      [18,15,3,6,-1,6,14,1,-11] [-5,-15,9,10,-12,7,9,8,9,-10] ∧
    goodNode 13 25 [31,12,25,20,34,10,36,35,15,29,14]
      [-16,-4,-5,13,-4,-10,-3,-14,-4] [-11,-8,6,-5,-1,-3,-18,4,-13,-7] ∧
    goodNode 18 1 [35,35,28,31,6,4,25,6,0,21,16]
      [14,-9,15,-5,-13,2,10,-9,7] [4,-4,5,9,15,1,6,9,8,3] ∧
    goodNode 18 36 [8,9,36,6,19,26,4,7,17,18,13]
      [-10,5,18,-1,-8,11,-16,8,-2] [9,-13,-6,-16,12,11,-3,-8,-1,15] := by
  decide +kernel

theorem infinity_square_jet (x w : ℝ) :
    let a := (4+3*w)/8
    let b := (2+w)/2
    (x-1)*(a*x^2+b*x+w)^2+(x+w)^2 =
      x^3*(a^2*x^2+a*(2*b-a)*x+(b^2+2*a*w-2*a*b)) := by
  dsimp only
  ring

/-- Eliminate the scale and the other zero of the Möbius numerator
from the three coefficient equations at the infinity centre. -/
theorem infinity_contact_equation {a b h w beta scale : ℝ} (an : a≠0)
    (lead : a^2=(1+h)*scale)
    (mid : a*(2*b-a)=2*scale*(w+h*beta))
    (constant : b^2+2*a*w-2*a*b=scale*(w^2+h*beta^2)) :
    4*h*((1+h)*(b^2+2*a*w-2*a*b)-a^2*w^2)=
      ((1+h)*(2*b-a)-2*a*w)^2 := by
  have equ : a*((1+h)*(2*b-a)-2*a*w)=a*(2*a*h*beta) := by
    linear_combination (1+h)*mid-2*(w+h*beta)*lead
  rw [mul_left_cancel₀ an equ,constant]
  linear_combination -4*h*(w^2+h*beta^2)*lead

theorem m_fibre_genus_four {g : ℤ} (rh : 2*g-2=6*(-2)+2*3+3*4) : g=4 := by omega

/-- Numerical invariants of the smooth plane cover. -/
theorem plane_invariants :
    (27-1)*(27-2)/2-2*(66+66+3)-3*(3+3)=(37:ℤ) ∧
    3*(3+12)-2*(2-2*37)=(189:ℤ) ∧ (63:ℤ)-189=-126 := by decide +kernel

/-- The smooth and nodal bounds use the degree of the canonical divisor
and the multiplicity two of each finite second exceptional fibre. -/
theorem canonical_degree_budget {dm dz exc k : ℕ} (cover : k+exc=6*dm+dz)
    (zcap : exc≤dz) (mcap : 2*exc≤3*dm) :
    6*dm≤k ∧ 9*dm+2*dz≤2*k := by omega

theorem smooth_degree_budget {dm dz k : ℕ} (lo : 6*dm≤k) (mix : 9*dm+2*dz≤2*k) :
    (k≤500 → dm≤83 ∧ 9*dm+2*dz≤1000) ∧
    (k≤504 → dm≤84 ∧ 9*dm+2*dz≤1008) := by omega

#print axioms physical_GH
#print axioms physical_J
#print axioms minus_third_fibre
#print axioms physical_m_fibre
#print axioms mixed_signatures
#print axioms all_signatures_contact_credit
#print axioms contact_loss
#print axioms necessary_loss
#print axioms infinity_root_bounds
#print axioms mobius_square_parameters
#print axioms no_mobius_quartic_square
#print axioms affine_node_no_square
#print axioms pointed_mobius_no_square
#print axioms mobius_branch_factor
#print axioms node_candidate_residues
#print axioms node_good_reduction
#print axioms infinity_square_jet
#print axioms infinity_contact_equation
#print axioms m_fibre_genus_four
#print axioms plane_invariants
#print axioms canonical_degree_budget
#print axioms smooth_degree_budget

end OMA.SemiMagicCubes.WholeSquareEulerExceptionalCurves
