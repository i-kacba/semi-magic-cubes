import Mathlib.FieldTheory.KummerPolynomial
import WholeSquareSixReadPole
import WholeSquareSixReadTies
import WholeSquareSixReadQuotient
import WholeSquareSixReadSplit
import WholeSquareTieDemjanenko
import WholeSquareSixReadEllipse
import WholeSquarePerpendicularLabelOverlapControl

/-! Cross identities on additive value tables and rational lifting of a physical pole. -/
namespace OMA.SemiMagicCubes.WholeSquareQuinticDescent

open Polynomial

/-- A rational missing value has extension cost one or exactly three. -/
theorem one_missing_degree (v : ℚ) (nc : ∀ a : ℚ, a^3≠v) :
    Irreducible (X^3-C v) ∧ (X^3-C v).natDegree=3 ∧
    AdjoinRoot.root (X^3-C v)^3=AdjoinRoot.of (X^3-C v) v := by
  refine ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) nc,?_,?_⟩
  · rw [natDegree_X_pow_sub_C]
  · have e := AdjoinRoot.mk_self (f:=X^3-C v)
    simpa only [map_sub,map_pow,AdjoinRoot.mk_C,sub_eq_zero,AdjoinRoot.root] using e

def quintic (x y z t : ℚ) : ℚ := t*(1-t)*(x-t)*(y-t)*(z-t)/(y*(1-y))

/-- The gap identities involve value entries only; the denominator of the
middle read is the middle entry. They work for a nonsorted re-pivot. -/
theorem value_read {m D t : ℚ} (hm : m≠0) :
    let r := t*(m+D*(1-t))/m
    r-t=D*t*(1-t)/m ∧ 1-r=(1-t)*(m-D*t)/m := by
  dsimp only
  constructor <;> field_simp [hm] <;> ring

theorem quintic_cross {x y z t D top mid bot left right : ℚ}
    (tt : t≠0) (to1 : 1-t≠0) (u : top≠0) (v : mid≠0) (w : bot≠0)
    (l : left≠0) (r : right≠0)
    (h₀ : x-t=D*t*(1-t)/top) (h₁ : y-t=D*t*(1-t)/mid)
    (h₂ : z-t=D*t*(1-t)/bot) (hc : y=t*right/mid)
    (hd : 1-y=(1-t)*left/mid) :
    quintic x y z t=(D*t*(1-t))^3*mid/(top*bot*left*right) := by
  unfold quintic
  rw [h₀,h₁,h₂,hd,hc]
  field_simp [tt,to1,u,v,w,l,r]

def arms (x y z t : ℚ) : Fin 4 → ℚ :=
  ![(y-t)/(x-t),(y-t)/(z-t),(1-y)/(1-t),y/t]

def cube (x : ℚ) : Prop := ∃ w : ℚ, w^3=x

theorem product_descent {x y z t Y : ℚ} (H : Y^3=quintic x y z t)
    (yn : y≠0) (yo : 1-y≠0) (xn : x-t≠0) (zn : z-t≠0)
    (tn : t≠0) (t₁ : 1-t≠0) :
    ∏ j, arms x y z t j=((y-t)/Y)^3 := by
  simp [arms,Fin.prod_univ_succ,div_pow,H,quintic]
  field_simp [yn,yo,xn,zn,tn,t₁]

theorem fourth_cube {a b c d w : ℚ} (an : a≠0) (bn : b≠0) (cn : c≠0)
    (pa : cube a) (pb : cube b) (pc : cube c) (prod : a*b*c*d=w^3) :
    cube d := by
  rcases pa with ⟨A,rfl⟩
  rcases pb with ⟨B,rfl⟩
  rcases pc with ⟨C,rfl⟩
  refine ⟨w/(A*B*C),?_⟩
  rw [div_pow,←prod,mul_pow,mul_pow]
  exact (div_eq_iff (mul_ne_zero (mul_ne_zero an bn) cn)).mpr (by ring)

/-- Rooted marks give the four corner factors a_i c_j times cubes. -/
theorem corner_factors {r y t : ℚ} (rn : r-t≠0) (tn : 1-t≠0)
    (tz : t≠0) (yn : y≠0) (yo : 1-y≠0) :
    ((y-t)/(r-t))*((1-y)/(1-t))*((1-r)/(1-y))=
      (y-t)/(r-t)*((1-r)/(1-t)) ∧
    ((y-t)/(r-t))*(y/t)*(r/y)=(y-t)/(r-t)*(r/t) := by
  constructor <;> field_simp [rn,tn,tz,yn,yo]

theorem cube_corner {a b r : ℚ} (ha : cube a) (hb : cube b) (hr : cube r) :
    cube (a*b*r) := by
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨R,rfl⟩ := hr
  exact ⟨A*B*R,by ring⟩

/-- Exact rational full-cell criterion on a normalized rooted profile
above a quintic pole. The three tests here are top, bottom and left. -/
theorem rooted_full_iff (F : Fin 3 → Fin 3 → ℚ) (w : ℚ)
    (center : cube (F 1 1)) (nn : ∀ i j, F i j≠0)
    (marks : ∀ i j, ∃ u : ℚ, F i j=F i 1*F 1 j*u^3)
    (product : F 0 1*F 2 1*F 1 0*F 1 2=w^3) :
    (∀ i j, cube (F i j)) ↔ cube (F 0 1) ∧ cube (F 2 1) ∧ cube (F 1 0) := by
  constructor
  · intro h; exact ⟨h 0 1,h 2 1,h 1 0⟩
  · rintro ⟨top,bot,left⟩ i j
    have right := fourth_cube (nn 0 1) (nn 2 1) (nn 1 0) top bot left product
    have row : ∀ k, cube (F k 1) := by intro k; fin_cases k <;> assumption
    have col : ∀ k, cube (F 1 k) := by intro k; fin_cases k <;> assumption
    obtain ⟨u,hu⟩ := marks i j
    rw [hu]
    exact cube_corner (row _) (col _) ⟨u,rfl⟩

/-- A positive, pairwise distinct additive value table with a rational
central pole and three independent residual classes (at 3, 5 and 7). -/
def starExample (p : Fin 3 × Fin 3) : ℚ :=
  (![2/3,1,5/4] : Fin 3 → ℚ) p.1 + (![7/8,1,48/35] : Fin 3 → ℚ) p.2 - 1

theorem example_values :
    Function.Injective starExample ∧ (∀ p, 0<starExample p) ∧
    starExample (0,1)*starExample (2,1)*starExample (1,0)*starExample (1,2)=1 ∧
    starExample (0,0)/(starExample (0,1)*starExample (1,0))=13/14 := by
  unfold Function.Injective
  decide +kernel

theorem example_private (a b c : ZMod 3) (atThree : -a=0) (atFive : b=0) (atSeven : c=0) :
    a=0 ∧ b=0 ∧ c=0 := ⟨neg_eq_zero.mp atThree,atFive,atSeven⟩

/-- Rational rechart on both tie involutions. The two tie equations give
b=k*y, 1+b-a=k in either order (a,b)=(z,x) or (x,z). -/
theorem tied_quotient {a b y k t Y : ℚ} (yt : t-y≠0) (kn : k≠0)
    (hk : k=1+b-a) (hb : b=k*y) (hY : Y^3=quintic a y b t)
    (yn : y≠0) (yo : 1-y≠0) :
    let Q := t*(t-a)/(t-y)
    (t-1)*(t-b)/(t-y)=Q-k ∧
    (Q/k)*(1-Q/k)= -y*(1-y)/k^2*(Y/(t-y))^3 := by
  dsimp only
  have e : (t-1)*(t-b)/(t-y)=t*(t-a)/(t-y)-k := by
    field_simp [yt]
    linear_combination t*hk+hb
  refine ⟨e,?_⟩
  have g : 1-t*(t-a)/(t-y)/k = -((t-1)*(t-b)/(t-y))/k := by
    rw [e]; field_simp [kn,yt]; ring
  rw [g,div_pow,hY]
  unfold quintic
  field_simp [yt,kn,yn,yo]
  ring

theorem tied_read_ratios {a b k y t : ℚ} (yt : t-y≠0) (kn : k≠0)
    (tn : t≠0) (to1 : t≠1) (hk : k=1+b-a) (hb : b=k*y) (ab : a≠b) :
    let s := t*(t-a)/(t-y)/k
    s/t=(a-t)/(k*(y-t)) ∧ (1-s)/(1-t)=(b-t)/(k*(y-t)) ∧ s≠t := by
  dsimp only
  have neg : y-t≠0 := by grind
  have one : 1-t≠0 := by grind
  refine ⟨?_,?_,?_⟩
  · field_simp [tn,yt,kn,neg]; ring
  · have eq : (t-1)*(t-b)/(t-y)=t*(t-a)/(t-y)-k := by
      field_simp [yt]; linear_combination t*hk+hb
    have g : 1-t*(t-a)/(t-y)/k = -((t-1)*(t-b)/(t-y))/k := by
      rw [eq]; field_simp [kn,yt]; ring
    rw [g]; field_simp [yt,kn,neg,one]; ring
  · intro h
    have f : t-a=(t-y)*k := by
      field_simp [tn,yt,kn] at h
      exact h
    have eq : (a-b)*(t-1)=0 := by
      linear_combination f+hb+t*hk
    exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr to1)) eq

theorem read_nontorsion_gate {s t a b : ℚ} (st : s≠t)
    (left : a^3*s=t) (right : b^3*(1-s)=1-t) :
    s≠1/2 := WholeSquareSixReadTies.exclude_half st left right

theorem branch_class_exclusion {r : ℚ} (p : 0<r) (q : r<1) :
    ¬(cube r ∧ cube (1-r)) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  apply fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree a b 1
  · intro h; rw [h] at ha; norm_num at ha; linarith
  · intro h; rw [h] at hb; norm_num at hb; linarith
  · norm_num
  · linarith only [ha,hb]

theorem branch_criteria_exclusive {V : Type*} [Zero V] (a b : V) (ne : ¬(a=0 ∧ b=0)) :
    ¬(a=0 ∧ a=b) ∧ ¬(b=0 ∧ a=b) := by
  constructor <;> rintro ⟨h,e⟩ <;> apply ne <;> grind

/-- Rational isogeny factors have additive Mordell--Weil ranks. The
elliptic quotient of the tied quintic carries the entire marked row rank. -/
theorem tied_rank_threshold {r m p g h : ℕ} (reads : r ≤ m)
    (quinticRank : g = m+p) (tenRank : 2*m+g ≤ h) :
    r ≤ g ∧ 3*r ≤ h ∧ (3 ≤ r → 1 < g ∧ 7 < h) := by omega

theorem residual_genus {g : ℕ} (rh : 2*g+27*2=2+27*(2*4)) : g=82 := by omega

theorem fixed_curve_budget {n : ℕ} (uniform : 6+n≤84*4^2-98*4+28) :
    n≤974 := by omega

/-- Distinct cosets furnished by a nonbranch rational point with gaps
1,2,3. The gap input says jD is not in the branch group for 1≤j≤3. -/
theorem gap_cosets {A : Type*} [AddCommGroup A] (T : AddSubgroup A) (D : A)
    (gaps : ∀ j : ℤ, 0<j → j≤3 → j • D∉T) :
    Function.Injective (fun p : Fin 4 × T => ((p.1.val:ℤ) • D)+(p.2:A)) := by
  intro ⟨i,u⟩ ⟨j,v⟩ eq
  dsimp at eq
  have diff : ((i.val:ℤ)-j.val) • D ∈ T := by
    rw [sub_zsmul,←sub_eq_add_neg]
    have h : (i.val:ℤ) • D-(j.val:ℤ) • D=(v:A)-u := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa only [add_comm] using eq
    rw [h]; exact T.sub_mem v.property u.property
  have same : i.val=j.val := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have h' := T.neg_mem diff
      rw [←neg_zsmul,neg_sub] at h'
      exact gaps _ (by omega) (by omega) h'
    · exact gaps _ (by omega) (by omega) diff
  have ij := Fin.ext same
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))

#print axioms one_missing_degree
#print axioms value_read
#print axioms quintic_cross
#print axioms product_descent
#print axioms fourth_cube
#print axioms corner_factors
#print axioms cube_corner
#print axioms example_values
#print axioms example_private
#print axioms rooted_full_iff
#print axioms tied_quotient
#print axioms tied_read_ratios
#print axioms read_nontorsion_gate
#print axioms branch_class_exclusion
#print axioms branch_criteria_exclusive
#print axioms tied_rank_threshold
#print axioms residual_genus
#print axioms fixed_curve_budget
#print axioms gap_cosets

-- Earlier inputs actually used by the comparison and height statements.
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadQuotient.high_rank_finite
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadQuotient.quotient_floor
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadSplit.split_rank_bound
#print axioms OMA.SemiMagicCubes.WholeSquareTieDemjanenko.dependence_cutoff
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadPole.quintic_pole
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadPole.physical_reconstruction
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadTies.signed_tie_iff
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadTies.signed_relations
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadCone.discriminant_cutoff
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadCone.all_rank_finite
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadEllipse.root_spec
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadEllipse.differential_witness
#print axioms OMA.SemiMagicCubes.WholeSquarePerpendicularLabelOverlapControl.ninth_degree
#print axioms OMA.SemiMagicCubes.WholeSquarePerpendicularLabelOverlapControl.ninth_coprime_derivative
#print axioms OMA.SemiMagicCubes.WholeSquarePerpendicularLabelOverlapControl.progression_no_ninth
end OMA.SemiMagicCubes.WholeSquareQuinticDescent
