import WholeSquareAxialHeightBridge
import WholeSquareAxialSecantLattice
import WholeSquareIntegralTwist

/-! Effective integral relation budgets for all denominators on a marked twist. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialRelationBudget

open WholeSquareAxialHeightBridge
open ThreeRationalTranslates (CubeFree)
open WholeSquareAxialSecantLattice (form det reduced_area_floor gram_det cramer_relation)

noncomputable def lower (d : ℝ) : ℝ :=
  max (Real.log (4/3)/3) ((Real.log d-Real.log 12)/3)

noncomputable def upper (D : ℝ) : ℝ := Real.log D/2+Real.log 3/3

noncomputable def rhoBound (rho : ℝ) : ℝ :=
  ((3/2)*rho*Real.log 16+Real.log 3)/Real.log (4/3)

theorem lower_pos (d : ℝ) : 0 < lower d :=
  (div_pos (Real.log_pos (by norm_num)) (by norm_num)).trans_le (le_max_left _ _)

private theorem H_nat {D : ℚ} (P : Point D) :
    H P = (max (primitive P).1.natAbs (primitive P).2.natAbs : ℕ) := by
  unfold H WholeSquareAxialSecantHeight.height
  rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs]
  norm_cast

/-- Crossing the primitive height-one boundary already gives a uniform
positive lower gap for the normalized doubling height. -/
theorem H_ge_two {D : ℚ} {d m : ℕ} (d3 : 3 ≤ d) (mp : 0 < m) (df : CubeFree d)
    (scale : D=(d:ℚ)*(m:ℚ)^3) {P : Point D} (nonzero : P ≠ 0) : 2 ≤ H P := by
  let k := max (primitive P).1.natAbs (primitive P).2.natAbs
  have hk : H P=(k:ℝ) := H_nat P
  have k1 : 1 ≤ k := by exact_mod_cast (show (1:ℝ)≤k by rw [←hk]; exact H_ge_one P)
  have size := cube_free_H (by omega : 0 < d) mp df scale nonzero
  by_contra! h
  have k2 : k < 2 := by exact_mod_cast (show (k:ℝ)<2 by rwa [←hk])
  have e : k=1 := by omega
  rw [hk,e] at size
  have d3' : (3:ℝ) ≤ d := by exact_mod_cast d3
  norm_num at size
  linarith

private theorem log12_eq : Real.log 12 = 2*Real.log 2+Real.log 3 := by
  rw [show (12:ℝ)=2^2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  norm_num

private theorem log16_eq : Real.log 16 = Real.log 12+Real.log (4/3) := by
  rw [←Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem canonical_ge_lower {D : ℚ} {d m : ℕ} (d3 : 3 ≤ d) (mp : 0 < m) (df : CubeFree d)
    (scale : D=(d:ℚ)*(m:ℚ)^3) (dn : D≠0) {P : Point D} (nonzero : P ≠ 0) :
    lower d ≤ ratioCanonical dn P := by
  have h := H_ge_two d3 mp df scale nonzero
  have l := Real.log_le_log (by norm_num : (0:ℝ)<2) h
  have lo := (ratioCanonical_comparison dn P).1
  unfold logH at lo
  have log43 : Real.log (4/3) = 3*Real.log 2-Real.log 6 := by
    rw [show (4/3:ℝ)=2^3/6 by norm_num,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have other := ratioCanonical_lower (by omega : 0 < d) mp df scale dn nonzero
  unfold lower
  rw [log12_eq]
  exact max_le (by linarith only [l,lo,log43]) other

theorem no_torsion {D : ℚ} {d m : ℕ} (d3 : 3 ≤ d) (mp : 0 < m) (df : CubeFree d)
    (scale : D=(d:ℚ)*(m:ℚ)^3) (dn : D≠0) {P : Point D} (nonzero : P ≠ 0) :
    ¬ IsOfFinAddOrder P := by
  intro hp
  have qpos := (lower_pos (d:ℝ)).trans_le (canonical_ge_lower d3 mp df scale dn nonzero)
  have powq (n : ℕ) : ratioCanonical dn (orbit P n) = (4:ℝ)^n*ratioCanonical dn P := by
    induction n with
    | zero => simp [orbit]
    | succ n ih => rw [orbit_succ,ratioCanonical_double,ih,pow_succ]; ring
  let f (n : ℕ) : Fin (addOrderOf P) := ⟨2^n % addOrderOf P,Nat.mod_lt _ hp.addOrderOf_pos⟩
  obtain ⟨i,j,hij,same⟩ := Finite.exists_ne_map_eq_of_infinite f
  have val := congrArg Fin.val same
  have eq : orbit P i = orbit P j := by
    change 2^i % addOrderOf P = 2^j % addOrderOf P at val
    calc
      orbit P i = (2^i % addOrderOf P) • P := (mod_addOrderOf_nsmul P (2^i)).symm
      _ = (2^j % addOrderOf P) • P := by rw [val]
      _ = orbit P j := mod_addOrderOf_nsmul P (2^j)
  have val := congrArg (ratioCanonical dn) eq
  rw [powq,powq] at val
  have pow_eq := mul_right_cancel₀ qpos.ne' val
  exact hij ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<4)).injective pow_eq)

/-- Uniform conversion from the logarithmic gap ratio to the height ratio.
The breakpoint is d=16, including all smaller cube-free classes. -/
theorem uniform_ratio {d D rho : ℝ} (rho0 : 0 ≤ rho)
    (bound : Real.log D ≤ rho*Real.log d) :
    upper D ≤ rhoBound rho * lower d := by
  let a := Real.log (4/3)
  let b := Real.log 12
  let L := Real.log d
  let ell := lower d
  have ap : 0<a := Real.log_pos (by norm_num)
  have bp : 0≤b := Real.log_nonneg (by norm_num)
  have e₁ : a/3 ≤ ell := le_max_left _ _
  have e₂ : (L-b)/3 ≤ ell := le_max_right _ _
  have big : a*L ≤ 3*ell*(a+b) := by
    rcases le_or_gt L (a+b) with lo|hi
    · have h₁ := mul_le_mul_of_nonneg_left lo ap.le
      have h₂ := mul_le_mul_of_nonneg_right e₁ (add_nonneg ap.le bp)
      nlinarith only [h₁,h₂]
    · have h₁ := mul_nonneg bp (sub_nonneg.mpr hi.le)
      have h₂ := mul_le_mul_of_nonneg_right e₂ (add_nonneg ap.le bp)
      nlinarith only [h₁,h₂]
  have uu : a*(Real.log D/2) ≤ (3/2)*rho*(a+b)*ell := by
    have e := mul_le_mul_of_nonneg_left bound ap.le
    have t := mul_le_mul_of_nonneg_left big rho0
    change a*Real.log D ≤ a*(rho*L) at e
    nlinarith only [e,t]
  have v := mul_le_mul_of_nonneg_right e₁ (Real.log_nonneg (by norm_num : (1:ℝ)≤3))
  change Real.log D/2+Real.log 3/3 ≤ (((3/2)*rho*Real.log 16+Real.log 3)/a)*ell
  rw [div_mul_eq_mul_div,le_div_iff₀ ap, log16_eq]
  change (Real.log D/2+Real.log 3/3)*a ≤ (((3/2)*rho*(b+a))+Real.log 3)*ell
  nlinarith only [uu,v]

abbrev Coeffs := ℤ × ℤ × ℤ

def combine (r : Coeffs) (u v w : ℤ × ℤ) := r.1 • u+r.2.1 • v+r.2.2 • w

def cofactors (u v w : ℤ × ℤ) : Coeffs := (det v w,det w u,det u v)

def Primitive (r : Coeffs) : Prop :=
  ∃ x y z : ℤ, x*r.1+y*r.2.1+z*r.2.2=1

/-- Since the chosen basis is a basis of the generated subgroup, both
coordinate vectors are integral combinations of the marks. -/
theorem cofactors_primitive {u v w : ℤ × ℤ}
    (span₁ : ∃ r : Coeffs, combine r u v w = (1,0))
    (span₂ : ∃ r : Coeffs, combine r u v w = (0,1)) :
    Primitive (cofactors u v w) := by
  obtain ⟨⟨a,b,c⟩,h₁⟩ := span₁
  obtain ⟨⟨a',b',c'⟩,h₂⟩ := span₂
  refine ⟨b*c'-c*b',c*a'-a*c',a*b'-b*a',?_⟩
  have e : det (combine (a,b,c) u v w) (combine (a',b',c') u v w) = 1 := by
    rw [h₁,h₂]; norm_num [det]
  rw [←e]
  simp [cofactors,combine,det,zsmul_eq_mul]
  ring

/-- The cofactor vector generates the entire integral kernel. An independent
pair can always be placed first by permuting the marks. -/
theorem rank_two_kernel {u v w : ℤ × ℤ} (pair : det u v ≠ 0)
    (prim : Primitive (cofactors u v w)) (r : Coeffs) :
    combine r u v w=0 ↔ ∃ k : ℤ, r=k • cofactors u v w := by
  constructor
  · intro rel
    have e₁ : r.1*u.1+r.2.1*v.1+r.2.2*w.1=0 := by
      simpa [combine,zsmul_eq_mul] using congrArg Prod.fst rel
    have e₂ : r.1*u.2+r.2.1*v.2+r.2.2*w.2=0 := by
      simpa [combine,zsmul_eq_mul] using congrArg Prod.snd rel
    have a : r.1*det u v=r.2.2*det v w := by
      unfold det
      linear_combination v.2*e₁-v.1*e₂
    have b : r.2.1*det u v=r.2.2*det w u := by
      unfold det
      linear_combination u.1*e₂-u.2*e₁
    obtain ⟨s,t,z,e⟩ := prim
    change s*det v w+t*det w u+z*det u v=1 at e
    let k := s*r.1+t*r.2.1+z*r.2.2
    have h : k*det u v = r.2.2 := by
      dsimp [k]
      linear_combination s*a+t*b+r.2.2*e
    refine ⟨k,?_⟩
    have ha : r.1=k*det v w := by
      apply mul_right_cancel₀ pair
      rw [a,mul_right_comm,h]
    have hb : r.2.1=k*det w u := by
      apply mul_right_cancel₀ pair
      rw [b,mul_right_comm,h]
    exact Prod.ext ha (Prod.ext hb h.symm)
  · rintro ⟨k,rfl⟩
    change (k*det v w) • u+(k*det w u) • v+(k*det u v) • w=0
    simp only [mul_zsmul,←zsmul_add,cramer_relation,zsmul_zero]

theorem squared_det_bound {ell A B C M : ℝ} (p : 0 < ell) (a : ell≤A) (b : A≤B)
    (c : -A≤2*C ∧ 2*C≤A) (M0 : 0≤M)
    {u v : ℤ × ℤ} (uc : form A B C u≤M) (vc : form A B C v≤M) :
    3*ell^2*(det u v : ℝ)^2 ≤ 4*M^2 := by
  have area := reduced_area_floor p a b c
  have cov : 0≤A*B-C^2 := by nlinarith only [area,sq_nonneg ell]
  have wn : 0≤form A B C v := by
    apply (mul_le_mul_iff_right₀ (p.trans_le a)).mp
    rw [mul_zero]
    calc
      0 ≤ (A*(v.1 : ℝ)+C*(v.2 : ℝ))^2+(A*B-C^2)*(v.2 : ℝ)^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg cov (sq_nonneg _))
      _ = A * form A B C v := by unfold form; ring
  have big := mul_le_mul uc vc wn M0
  have small := mul_le_mul_of_nonneg_right area (sq_nonneg (det u v:ℝ))
  have g := gram_det A B C u v
  have pos := sq_nonneg (A*(u.1 : ℝ)*(v.1 : ℝ) +
    C*((u.1 : ℝ)*(v.2 : ℝ)+(u.2 : ℝ)*(v.1 : ℝ))+B*(u.2 : ℝ)*(v.2 : ℝ))
  nlinarith only [big,small,g,pos]

theorem normalized_det_bound {ell A B C M L : ℝ} (p : 0 < ell) (a : ell≤A) (b : A≤B)
    (c : -A≤2*C ∧ 2*C≤A) (M0 : 0≤M) (cap : M≤L*ell)
    {u v : ℤ × ℤ} (uc : form A B C u≤M) (vc : form A B C v≤M) :
    3*(det u v : ℝ)^2 ≤ 4*L^2 := by
  have H := squared_det_bound p a b c M0 uc vc
  have S := pow_le_pow_left₀ M0 cap 2
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos p)).mp
  nlinarith only [H,S]

/-- Divide a two-coordinate relation by its actual content. -/
theorem primitive_pair {a b : ℤ} (ha : a ≠ 0) :
    ∃ r s : ℤ, s≠0 ∧ IsCoprime r s ∧ r*a+s*b=0 ∧ |r|≤|b| ∧ |s|≤|a| := by
  let g := Int.gcd a b
  obtain ⟨x,ex⟩ := Int.gcd_dvd_left a b
  obtain ⟨y,ey⟩ := Int.gcd_dvd_right a b
  change a=(g:ℤ)*x at ex
  change b=(g:ℤ)*y at ey
  have gn : (g:ℤ) ≠ 0 := by
    intro e
    exact ha (by simpa [e] using ex)
  have xn : x≠0 := by intro h; exact ha (by simpa [h] using ex)
  have g1 : (1:ℤ)≤g := by omega
  have cop : IsCoprime y (-x) := by
    refine ⟨Int.gcdB a b,-Int.gcdA a b,?_⟩
    have h := Int.gcd_eq_gcd_ab a b
    change (g:ℤ) = a*Int.gcdA a b+b*Int.gcdB a b at h
    apply mul_left_cancel₀ gn
    linear_combination -h - Int.gcdA a b * ex - Int.gcdB a b * ey
  have cap (u v : ℤ) (e : u=(g:ℤ)*v) : |v|≤|u| := by
    rw [e,abs_mul,abs_of_nonneg (by positivity : 0≤(g:ℤ))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right g1 (abs_nonneg v)
  refine ⟨y,-x,neg_ne_zero.mpr xn,cop,?_,cap b y ey,?_⟩
  · rw [ex,ey]; ring
  · simpa only [abs_neg] using cap a x ex

theorem rank_one_short {ell V M : ℝ} (e : 0<ell) (hV : ell≤V)
    {a b c : ℤ} (ha : a ≠ 0)
    (A : V*(a:ℝ)^2≤M) (B : V*(b:ℝ)^2≤M) (C : V*(c:ℝ)^2≤M) :
    ∃ r s t u : ℤ, s≠0 ∧ u≠0 ∧ IsCoprime r s ∧ IsCoprime t u ∧ r*a+s*b=0 ∧ t*a+u*c=0 ∧
      ell*(r:ℝ)^2≤M ∧ ell*(s:ℝ)^2≤M ∧ ell*(t:ℝ)^2≤M ∧ ell*(u:ℝ)^2≤M := by
  obtain ⟨r,s,sn,rs,rel,rb,sa⟩ := primitive_pair (b:=b) ha
  obtain ⟨t,u,un,tu,rel',tc,ua⟩ := primitive_pair (b:=c) ha
  have trans {x y : ℤ} (le : |x|≤|y|) (h : V*(y:ℝ)^2≤M) : ell*(x:ℝ)^2≤M := by
    have le' : |(x:ℝ)|≤|(y:ℝ)| := by exact_mod_cast le
    have sq := pow_le_pow_left₀ (abs_nonneg (x:ℝ)) le' 2
    rw [sq_abs,sq_abs] at sq
    exact ((mul_le_mul_of_nonneg_right hV (sq_nonneg (x:ℝ))).trans
      (mul_le_mul_of_nonneg_left sq (e.le.trans hV))).trans h
  exact ⟨r,s,t,u,sn,un,rs,tu,rel,rel',trans rb B,trans sa A,trans tc C,trans ua A⟩

theorem independent_pair {s u : ℤ} (sn : s ≠ 0) (un : u ≠ 0) {a b : ℚ}
    (h₁ : a*s=0) (h₂ : b*u=0) : a=0 ∧ b=0 :=
  ⟨(mul_eq_zero.mp h₁).resolve_right (by exact_mod_cast sn),
    (mul_eq_zero.mp h₂).resolve_right (by exact_mod_cast un)⟩

/-- Three distinct marks up to sign on a line force a coefficient of
absolute value at least three. -/
theorem three_line_lower {a b c : ℤ} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0)
    (ab : |a|≠|b|) (ac : |a|≠|c|) (bc : |b|≠|c|) :
    3≤|a| ∨ 3≤|b| ∨ 3≤|c| := by
  have a0 := abs_pos.mpr an
  have b0 := abs_pos.mpr bn
  have c0 := abs_pos.mpr cn
  omega

end OMA.SemiMagicCubes.WholeSquareAxialRelationBudget

open OMA.SemiMagicCubes.WholeSquareAxialRelationBudget
#print axioms H_ge_two
#print axioms canonical_ge_lower
#print axioms no_torsion
#print axioms uniform_ratio
#print axioms cofactors_primitive
#print axioms rank_two_kernel
#print axioms squared_det_bound
#print axioms normalized_det_bound
#print axioms primitive_pair
#print axioms rank_one_short
#print axioms independent_pair
#print axioms three_line_lower
