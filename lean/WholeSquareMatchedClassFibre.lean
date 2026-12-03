import WholeSquareGlobalCyclotomic
import WholeSquareFourBranchParameter
import WholeSquareRectangleTorus

/-! A single additional cubic class at a fixed matched quotient. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedClassFibre

open ResearchClaims (Grid)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareCornerComplementProduct (parameter finite_menu)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)
open WholeSquareFourBranchParameter (values values_finite relation)

def branch (L y : ℚ) := y*(1-y)/(L-y)

theorem branch_finite (F : SmoothSexticFiniteness) {L d : ℚ}
    (L0 : L≠0) (L1 : L≠1) (dn : d≠0) :
    {y : ℚ | L-y≠0 ∧ ∃ z : ℚ, branch L y=d*z^3}.Finite := by
  have sm : (-2*(-1)-4*L)^2≠4*(1:ℚ)^2 := by
    intro e
    apply (mul_ne_zero L0 (sub_ne_zero.mpr L1))
    linear_combination e/16
  apply (values_finite F (a:=L) (b:= -1) (c:=0) (k:=1) (d:=d)
    one_ne_zero dn (by ring) sm).subset
  rintro y ⟨yn,z,h⟩
  refine ⟨z,?_,by norm_num⟩
  have eq := (div_eq_iff yn).mp h
  unfold relation
  linear_combination eq

theorem same_branch {L s t z a b c d : ℚ}
    (lt : L-t≠0) (ls : L-s≠0) (cn : c≠0)
    (ht : branch L t=d*z^3)
    (h0 : s=t*a^3) (h1 : 1-s=(1-t)*b^3) (hL : L-s=(L-t)*c^3) :
    branch L s=d*(z*a*b/c)^3 := by
  unfold branch at ht ⊢
  have h := (div_eq_iff lt).mp ht
  apply (div_eq_iff ls).2
  calc
    s*(1-s) = (t*(1-t))*(a^3*b^3) := by
      conv_lhs => lhs; rw [h0]
      conv_lhs => rhs; rw [h1]
      ring
    _ = d*(z*a*b/c)^3*(L-s) := by rw [h,hL]; field_simp [cn]

theorem horizontal_class {L t v : ℚ} (lt : L-t≠0) (eq : v*(L-t)=t*(t-1)) :
    branch L t= -v := by
  apply (div_eq_iff lt).2
  linear_combination eq

theorem diagonal_level {L t s x u v : ℚ} (ts : t*s-L≠0) (t0 : t≠0) (v0 : v≠0)
    (ex : x*(t*s-L)=t*(s-t)) (ev : v*L=u*t^2) :
    x*(u*x/v)=L*((s-t)/(t*s-L))^2 := by
  have xx := (eq_div_iff ts).2 ex
  have uu : u=v*L/t^2 := (eq_div_iff (pow_ne_zero _ t0)).2 ev.symm
  rw [xx,uu]
  field_simp [ts,t0,v0]

/-- At fixed matched quotient L and a fixed class d, three equalities
on the genuine anchored cubes put t and s on the same fixed sextic.
The parameter in the conclusion reads the two physical diagonal rectangles. -/
def incidence (L d : ℚ) (g : Grid ℤ) := ∃ t s z a b c : ℚ,
  L-t≠0 ∧ L-s≠0 ∧ c≠0 ∧ branch L t=d*z^3 ∧ s=t*a^3 ∧
  1-s=(1-t)*b^3 ∧ L-s=(L-t)*c^3 ∧ parameter g=L*((s-t)/(t*s-L))^2

theorem finite_matched_class (F : SmoothSexticFiniteness) {L d : ℚ}
    (L0 : L≠0) (L1 : L≠1) (dn : d≠0) :
    {g∈candidates | incidence L d g}.Finite := by
  let Q := {y : ℚ | L-y≠0 ∧ ∃ z : ℚ, branch L y=d*z^3}
  have ff : Q.Finite := branch_finite F L0 L1 dn
  let level (p : ℚ × ℚ) := L*((p.2-p.1)/(p.1*p.2-L))^2
  apply (finite_menu F ((ff.prod ff).image level)).subset
  rintro g ⟨hg,t,s,z,a,b,c,tn,sn,cn,ht,h0,h1,hL,ep⟩
  exact ⟨hg,⟨(t,s),⟨⟨tn,z,ht⟩,⟨sn,_,same_branch tn sn cn ht h0 h1 hL⟩⟩,ep.symm⟩⟩

/-- Private simple divisors split the exponent map even after quotienting
by every class on which all the residues vanish. -/
theorem private_independence {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module (ZMod 3) V] (f : I → V) (old : Submodule (ZMod 3) V)
    (nu : I → V →ₗ[ZMod 3] ZMod 3)
    (privateVal : ∀ i j, nu i (f j)=if i=j then 1 else 0)
    (neutral : ∀ i w, w∈old → nu i w=0) {e : I → ZMod 3}
    (rel : (∑ j, e j • f j)∈old) : ∀ i, e i=0 := by
  intro i
  have h := neutral i _ rel
  simpa [map_sum,map_smul,privateVal,smul_eq_mul,mul_ite] using h

def anchored (g : Grid ℤ) (i j : Fin 3) : ℚ :=
  (g 0 0:ℚ)*g i j/((g 0 j:ℚ)*g i 0)

/-- Three equations from the matched chart on the actual root ratios.
The marked diagonal parameter reads two different physical rectangles. -/
theorem physical_incidence {g : Grid ℤ} {L t s d z : ℚ}
    (lt : L-t≠0) (ls : L-s≠0) (t0 : t≠0) (t1 : 1-t≠0)
    (an : anchored g 1 1≠0) (cn : anchored g 2 1≠0)
    (ht : branch L t=d*z^3)
    (hb : (anchored g 1 2/anchored g 1 1)^3=(1-s)/(1-t))
    (hc : (anchored g 2 1/anchored g 1 1)^3=(L-s)/(L-t))
    (hd : (anchored g 2 2/anchored g 1 1)^3=s/t)
    (diag : (1-anchored g 1 1^3)*(1-anchored g 2 2^3)=L*((s-t)/(t*s-L))^2) :
    incidence L d g := by
  refine ⟨t,s,z,anchored g 2 2/anchored g 1 1,anchored g 1 2/anchored g 1 1,
    anchored g 2 1/anchored g 1 1,lt,ls,div_ne_zero cn an,ht,?_,?_,?_,diag⟩
  · exact (eq_div_iff t0).mp hd |>.symm.trans (mul_comm _ _)
  · exact (eq_div_iff t1).mp hb |>.symm.trans (mul_comm _ _)
  · exact (eq_div_iff lt).mp hc |>.symm.trans (mul_comm _ _)

open WholeSquareRectangleTorus (Ordered determinant)

def fourLevel (a b c d : ℚ) := (a-b)/(d-b)*(d-c)/(a-c)
def physicalL (g : Grid ℤ) := fourLevel (anchored g 1 1^3) (anchored g 1 2^3)
  (anchored g 2 1^3) (anchored g 2 2^3)
def physicalV (g : Grid ℤ) := (1-anchored g 1 1^3)/(1-anchored g 1 2^3)

private theorem actual_shape {g : Grid ℤ} (hg : g∈candidates) :
    Ordered (anchored g 1 1^3) (anchored g 1 2^3) (anchored g 2 1^3) (anchored g 2 2^3) ∧
    determinant (anchored g 1 1^3) (anchored g 1 2^3) (anchored g 2 1^3) (anchored g 2 2^3) := by
  have nz (i j : Fin 3) : (g i j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have root (i j : Fin 3) : WholeSquareRectangleTorus.quotient
      (WholeSquareProjectiveUniform.normalize g) i j=anchored g i j := by
    unfold WholeSquareRectangleTorus.quotient WholeSquareProjectiveUniform.normalize anchored
    field_simp [nz]
  simpa only [root] using
    WholeSquareRectangleTorus.grid_shape (WholeSquareProjectiveUniform.normalize_mem hg)

private theorem flags_quotient {a b c d : ℚ} (an : a≠0) (bn : b≠0) (cn : c≠0)
    (db : d^3-b^3≠0) (ac : a^3-c^3≠0) :
    fourLevel (a^3) (b^3) (c^3) (d^3)=
      ((1-(d/c)^3)*(1-(b/a)^3))/((1-(d/b)^3)*(1-(c/a)^3))*(c/b)^3 := by
  have sub (x y : ℚ) (yn : y≠0) : 1-(x/y)^3=(y^3-x^3)/y^3 := by
    field_simp [yn]
  have bd : b^3-d^3≠0 := by intro h; exact db (by linear_combination -h)
  rw [sub d c cn,sub b a an,sub d b bn,sub c a an]
  unfold fourLevel
  field_simp [an,bn,cn,db,bd,ac]; ring

/-- The actual matched cross-ratio is the sorted-star quotient
multiplied by an explicit cube from the two off-diagonal root ratios. -/
theorem matched_stars {g : Grid ℤ} (hg : g∈candidates) :
    physicalL g=(WholeSquareGlobalCyclotomic.qv g/WholeSquareGlobalCyclotomic.qh g)*
      (anchored g 2 1/anchored g 1 2)^3 := by
  have nz (i j : Fin 3) : (g i j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have an (i j : Fin 3) : anchored g i j≠0 := div_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))
  have h10 : WholeSquareMixedCubicBand.ratio g 1 0=anchored g 2 2/anchored g 2 1 := by
    change (g 0 1:ℚ)*g 2 2/((g 0 2:ℚ)*g 2 1)=_
    unfold anchored; field_simp [nz]
  have h20 : WholeSquareMixedCubicBand.ratio g 2 0=anchored g 1 2/anchored g 1 1 := by
    change (g 0 1:ℚ)*g 1 2/((g 0 2:ℚ)*g 1 1)=_
    unfold anchored; field_simp [nz]
  have h01 : WholeSquareMixedCubicBand.ratio g 0 1=anchored g 2 2/anchored g 1 2 := by
    change (g 1 0:ℚ)*g 2 2/((g 1 2:ℚ)*g 2 0)=_
    unfold anchored; field_simp [nz]
  have h02 : WholeSquareMixedCubicBand.ratio g 0 2=anchored g 2 1/anchored g 1 1 := by
    change (g 1 0:ℚ)*g 2 1/((g 1 1:ℚ)*g 2 0)=_
    unfold anchored; field_simp [nz]
  obtain ⟨_,db,_,_,ca,_⟩ := (actual_shape hg).1
  unfold WholeSquareGlobalCyclotomic.qv WholeSquareGlobalCyclotomic.qh WholeSquareCornerComplementProduct.level
  rw [h10,h20,h01,h02]
  exact flags_quotient (an 1 1) (an 1 2) (an 2 1) (sub_ne_zero.mpr db.ne) (sub_ne_zero.mpr ca.ne')

theorem matched_axial_class {g : Grid ℤ} (hg : g∈candidates) :
    ∃ k : ℚ,k≠0 ∧ physicalL g=WholeSquareScalarBoundaryArc.axialQuotient g*k^3 := by
  obtain ⟨c,cn,h⟩ := WholeSquareGlobalCyclotomic.physical_transfer hg
  have nz (i j : Fin 3) : (g i j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have an (i j : Fin 3) : anchored g i j≠0 := div_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))
  exact ⟨c*(anchored g 2 1/anchored g 1 2),mul_ne_zero cn (div_ne_zero (an 2 1) (an 1 2)),by
    rw [matched_stars hg,h,mul_pow,mul_assoc]⟩

#print axioms matched_stars
#print axioms matched_axial_class

theorem fourLevel_in_chart {x u v : ℚ} (xn : x≠0) (vn : v≠0) (un : u-1≠0) :
    fourLevel (1-x) (1-x/v) (1-u*x) (1-u*x/v)=u*(v-1)^2/(v*(u-1)^2) := by
  have E1 : (1-x)-(1-x/v)= -x*(v-1)/v := by field_simp [vn]; ring
  have E2 : (1-u*x/v)-(1-x/v)= -x*(u-1)/v := by ring
  have E3 : (1-u*x/v)-(1-u*x)=u*x*(v-1)/v := by field_simp [vn]; ring
  have E4 : (1-x)-(1-u*x)=x*(u-1) := by ring
  unfold fourLevel
  rw [E1,E2,E3,E4]
  field_simp [xn,vn,un]

theorem physical_horizontal {g : Grid ℤ} (hg : g∈candidates) :
    ∃ k : ℚ,k≠0 ∧ physicalV g=
      (WholeSquareMixedCubicBand.horizontalGap g 2/WholeSquareMixedCubicBand.horizontalGap g 1)*k^3 := by
  obtain ⟨a,an,ha⟩ := WholeSquareGlobalCyclotomic.complement hg 2 2
  obtain ⟨b,bn,hb⟩ := WholeSquareGlobalCyclotomic.complement hg 2 1
  have nr := mul_ne_zero_iff.mp (WholeSquareMixedCubicBand.mixed_pos hg 2 1).ne'
  refine ⟨a/b,div_ne_zero an bn,?_⟩
  change (1-WholeSquareMixedCubicBand.ratio g 2 2^3)/(1-WholeSquareMixedCubicBand.ratio g 2 1^3)=_
  rw [ha,hb]
  unfold WholeSquareMixedCubicBand.mixed
  field_simp [nr.1,nr.2,bn]

#print axioms fourLevel_in_chart
#print axioms physical_horizontal

/-- Coordinates constructed from the four physical cubed ratios. -/
theorem ordered_coordinates {a b c d L : ℚ} (ord : Ordered a b c d)
    (det : determinant a b c d) (lev : fourLevel a b c d=L) :
    ∃ t s : ℚ,L-t≠0 ∧ L-s≠0 ∧ t≠0 ∧ 1-t≠0 ∧
    branch L t= -(1-a)/(1-b) ∧ b/a=(1-s)/(1-t) ∧ c/a=(L-s)/(L-t) ∧
    d/a=s/t ∧ (1-a)*(1-d)=L*((s-t)/(t*s-L))^2 := by
  obtain ⟨dp,db,dc,ba,ca,a1⟩ := ord
  have ap := dp.trans (db.trans ba)
  have dn := sub_ne_zero.mpr db.ne
  have ac := sub_ne_zero.mpr ca.ne'
  have bn := sub_ne_zero.mpr (ba.trans a1).ne'
  let t := (a-b)/(d-b)
  let s := t*d/a
  have ht : t*(d-b)=a-b := div_mul_cancel₀ _ dn
  have hs : s*a=t*d := div_mul_cancel₀ _ ap.ne'
  have hl : L*(a-c)=t*(d-c) := by
    rw [←lev]; exact div_mul_cancel₀ _ ac
  have tn : t<0 := div_neg_of_pos_of_neg (sub_pos.mpr ba) (sub_neg.mpr db)
  have sn : s<0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos tn dp) ap
  have lp : 0<L := by
    rw [←lev]
    exact div_pos (mul_pos_of_neg_of_neg tn (sub_neg.mpr dc)) (sub_pos.mpr ca)
  have lt0 := (sub_pos.mpr (tn.trans lp)).ne'
  have ls0 := (sub_pos.mpr (sn.trans lp)).ne'
  have t1 : 1-t≠0 := by linarith
  have st : s-t≠0 := by
    intro z
    have sa := sub_eq_zero.mp z
    rw [sa] at hs
    have da := mul_left_cancel₀ tn.ne hs
    linarith
  unfold WholeSquareRectangleTorus.determinant at det
  have E0 : (1-a)*(d-c)*(d-b)-(1-d)*(a-b)*(a-c)=0 := by
    linear_combination (a-d)*det
  have E1 : (1-a)*(d-c)=t*(1-d)*(a-c) := by
    apply mul_right_cancel₀ dn
    linear_combination E0-(1-d)*(a-c)*ht
  have E2 : (1-a)*L=t^2*(1-d) := by
    apply mul_right_cancel₀ ac
    linear_combination (1-a)*hl+t*E1
  have mx : (1-a)*(t*s-L)=t*(s-t) := by linear_combination -t*hs-E2
  have den : t*s-L≠0 := by intro z; rw [z,mul_zero] at mx; exact mul_ne_zero tn.ne st mx.symm
  have rat : (s-t)/(t*s-L)=(1-a)/t := by
    apply (div_eq_div_iff den tn.ne).2
    linear_combination -mx
  have b1 : t*(1-t)*(d-b)=(L-t)*(a-c) := by linear_combination -t*ht-hl
  have b2 : (a-c)*(1-b)= -(1-a)*(d-b) := by linear_combination -det
  refine ⟨t,s,lt0,ls0,tn.ne,t1,?_,?_,?_,?_,?_⟩
  · calc
      branch L t = (a-c)/(d-b) := (div_eq_div_iff lt0 dn).2 (by linear_combination b1)
      _ = -(1-a)/(1-b) := (div_eq_div_iff dn bn).2 b2
  · apply (div_eq_div_iff ap.ne' t1).2
    linear_combination ht+hs
  · apply (div_eq_div_iff ap.ne' lt0).2
    linear_combination hs-hl
  · apply (div_eq_div_iff ap.ne' tn.ne).2
    linear_combination -hs
  · rw [rat]
    field_simp [tn.ne]
    linear_combination -(1-a)*E2

/-- Fixed rational matched quotient and one physical direction class,
on actual primitive grids. The smooth-sextic rational-point theorem is
the only finiteness input. -/
theorem finite_physical_level (F : SmoothSexticFiniteness) {L d : ℚ}
    (L0 : L≠0) (L1 : L≠1) (dn : d≠0) :
    {g∈candidates | physicalL g=L ∧ ∃ z : ℚ,-physicalV g=d*z^3}.Finite := by
  apply (finite_matched_class F L0 L1 dn).subset
  rintro g ⟨hg,lev,z,hz⟩
  have nz (i j : Fin 3) : (g i j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have shape := actual_shape hg
  obtain ⟨t,s,lt,ls,t0,t1,bt,b,c,e,diag⟩ := ordered_coordinates shape.1 shape.2 lev
  have an (i j : Fin 3) : anchored g i j≠0 := div_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))
  refine ⟨hg,physical_incidence (z:=z) lt ls t0 t1 (an 1 1) (an 2 1) (bt.trans ?_) ?_ ?_ ?_ diag⟩
  · simpa only [physicalV,neg_div] using hz
  · simpa only [div_pow] using b
  · simpa only [div_pow] using c
  · simpa only [div_pow] using e

#print axioms ordered_coordinates
#print axioms finite_physical_level

open WholeSquareGlobalCyclotomic (eV oV)

/-- Coefficients in x=t²X,w=tW,z=tZ, after canceling the common fourth power. -/
def evenUnit {K : Type*} [CommRing K] (t X W Z : K) :=
  let a := (t^2*X-1)*(W-Z)
  (a-(Z-t*X))*(a+Z*(t*W-1))*(Z*W-X)

def oddUnit {K : Type*} [CommRing K] (t X W Z : K) :=
  let a := (t*X-Z)*(t*W-1)
  (a-(Z-W))*(t*X*W-X-Z*W+t*Z*X)*(Z-W+Z*(t^2*X-1))

theorem score_units {K : Type*} [CommRing K] (t X W Z : K) :
    eV (t^2*X) (t*Z) (t*W)=t^4*evenUnit t X W Z ∧
    oV (t^2*X) (t*Z) (t*W)=t^4*oddUnit t X W Z := by
  dsimp [eV,oV,evenUnit,oddUnit,WholeSquareVandermondeDirection.alt]
  constructor <;> ring

theorem scalar_limit {K : Type*} [Field K] {L X : K}
    (Ln : L≠0) (one : 1-L≠0) (Xn : X≠0) :
    evenUnit 0 X (-X) (-1/L)≠0 ∧
    oddUnit 0 X (-X) (-1/L)/evenUnit 0 X (-X) (-1/L)=(1+L)/(1-L) := by
  have E : evenUnit 0 X (-X) (-1/L)=X^3*(1-L)/L := by
    dsimp [evenUnit]; field_simp [Ln]; ring
  have O : oddUnit 0 X (-X) (-1/L)=X^3*(1+L)/L := by
    dsimp [oddUnit]; field_simp [Ln]; ring
  rw [E,O]
  exact ⟨div_ne_zero (mul_ne_zero (pow_ne_zero _ Xn) one) Ln,by field_simp [Ln,one,Xn]⟩

/-- On s=κt these regular expressions give x/t²,w/t,z/t. The
four pole-axis coefficients are a₁=-at,a₂=w a₁/x,b₁=x/a₁,
b₂=x/(z a₁); their limits are 0,a,0,(1-κ)/a. -/
theorem boundary_units {K : Type*} [Field K] {L a k : K} (Ln : L≠0) (an : a≠0) :
    (k-1)/(k*0^2-L)=(1-k)/L ∧ L*(0-1)/(L-0)=-1 ∧
    (0-1)/(L-0)=-1/L ∧
    ((k-1)/(k*0^2-L))/((-1/L)*(-a))=(1-k)/a := by
  constructor
  · field_simp [Ln]; ring
  constructor
  · field_simp [Ln]; ring
  constructor
  · simp
  · field_simp [Ln,an]; ring

theorem rational_boundary_rectangle :
    let a := 1-1/(9:ℚ)^3
    let b := 1-1/(10:ℚ)^3
    1-a*b=(12/(9*10):ℚ)^3 ∧ a≠b ∧ 0<a ∧ a<1 ∧ 0<b ∧ b<1 := by
  norm_num

#print axioms physical_incidence
#print axioms score_units
#print axioms scalar_limit
#print axioms boundary_units
#print axioms rational_boundary_rectangle

#print axioms branch_finite
#print axioms same_branch
#print axioms horizontal_class
#print axioms diagonal_level
#print axioms finite_matched_class
#print axioms private_independence
end OMA.SemiMagicCubes.WholeSquareMatchedClassFibre
