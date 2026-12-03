import WholeSquareSpectralModuli
import WholeSquareSpectralDenominator
import CubeProgressions

/-! Relations between distinct spectral cards and a common reduction-support criterion. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralCorrespondence

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareSpectralModuli (parameter moduli same_moduli)
open WholeSquareSpectralNorm (e₂ invariant normParameter SpectralFiniteness finite_from_norm_menu)
open WholeSquareSpectralDenominator (first second physical_charts)
open WholeSquareProjectiveUniform (ShiftFiniteness)

section Algebra

variable {K : Type*} [Field K]

def gapNorm (x y : K) : K := x^2+x*y+y^2

theorem shifted_gaps [CharZero K] {a b c x y z D : K} (hs : a+b+c=x+y+z)
    (hn : D≠0) (hD : D^2=4*(a*b+a*c+b*c-(x*y+x*z+y*z))) :
    gapNorm ((y-x)/D) ((z-y)/D)-gapNorm ((b-a)/D) ((c-b)/D)=3/4 := by
  unfold gapNorm
  field_simp [hn]
  linear_combination -3*hD-4*(a+b+c+x+y+z)*hs

/-- The two homogeneous relations on the three squares in each parity. -/
theorem parity_conic (x y : K) :
    (x^2+y^2+(x+y)^2)^2=2*(x^4+y^4+(x+y)^4) := by ring

theorem reciprocal_sum [CharZero K] {a b c d : K} (hs : gapNorm c d-gapNorm a b=3/4) :
    a^2+b^2+(a+b)^2-c^2-d^2-(c+d)^2= -3/2 := by
  unfold gapNorm at hs
  linear_combination -2*hs

/-- Any mixed triple with two adjacent forms from one parity and one
from the other is attained on the normalized gap quadric. Relabeling
the score triples gives every other mixed selection. -/
theorem mixed_triple_surjective [CharZero K] [IsAlgClosed K] (a b c : K) :
    ∃ x y z w : K, gapNorm z w-gapNorm x y=3/4 ∧ x^2=a ∧ y^2=b ∧ -z^2=c := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a (n:=2) (by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq b (n:=2) (by decide)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-c) (n:=2) (by decide)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (4*gapNorm x y+3-3*z^2) (n:=2) (by decide)
  refine ⟨x,y,z,(q-z)/2,?_,hx,hy,by rw [hz,neg_neg]⟩
  unfold gapNorm at hq ⊢
  linear_combination hq/4

/-- In a same-parity comparison the shared opposite score is a root
of the same cubic. The coordinate substitution cuts out the marked
points of that cubic. -/
theorem marked_residual {A B C I T : K} (tn : T≠0) (dn : B-C≠0) :
    (1-A/T)*(((2*T-B-C)/(B-C))^2-1)-4*I/(B-C)^2 =
      4*((T-A)*(T-B)*(T-C)-I*T)/(T*(B-C)^2) := by
  field_simp [tn,dn]
  ring

/-- Opposite marks share the reciprocal abscissa. Multiplying their
two double-cover equations cancels the shared branch factor. -/
theorem reciprocal_fibre_factor (b c x : K) (xn : x≠0) :
    ((1-x^3)*(b-x^3))*((1-(x⁻¹)^3)*(c-(x⁻¹)^3))*(x^3)^2 =
      (x^3-1)^2*(x^3-b)*(c*x^3-1) := by
  field_simp [xn]
  ring

/-- The derivative at a branch root is nonzero whenever the two cubic
branch factors are nonzero and distinct modulo the residue prime. -/
theorem simple_sextic_branch {b x : K} (h3 : (3:K)≠0) (bn : b≠0) (bo : b≠1)
    (h : (x^3-1)*(x^3-b)=0) : 3*x^2*(2*x^3-(1+b))≠0 := by
  have xn : x≠0 := by
    intro e
    simp [e,bn] at h
  apply mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ xn))
  rcases mul_eq_zero.mp h with e|e
  · rw [sub_eq_zero.mp e]
    intro q
    apply bo
    linear_combination -q
  · rw [sub_eq_zero.mp e]
    intro q
    apply bo
    linear_combination q

end Algebra

theorem same_q_reciprocal {r s : ℚ} (rn : r≠0) (sn : s≠0) :
    parameter r=parameter s ↔ r⁻¹=s⁻¹ ∨ r⁻¹+s⁻¹= -1 := by
  rw [WholeSquareSpectralModuli.same_parameter rn sn]
  apply or_congr
  · exact inv_injective.eq_iff.symm
  · constructor <;> intro h
    · field_simp [rn,sn]
      linear_combination h
    · field_simp [rn,sn] at h
      linear_combination h

/-- With one safe negative card, the involution branch cannot identify
it with another negative card. -/
theorem safe_negative_repeat {r s : ℚ} (hr : -1<r) (rn : r<0) (sn : s<0)
    (h : parameter r=parameter s) : r=s := by
  rcases (WholeSquareSpectralModuli.same_parameter rn.ne sn.ne).1 h with e|e
  · exact e
  · have mul : s*(1+r)<0 := mul_neg_of_neg_of_pos sn (by linarith)
    linarith

theorem positive_repeat {r s : ℚ} (rp : 0<r) (sp : 0<s) (h : parameter r=parameter s) : r=s := by
  rcases (WholeSquareSpectralModuli.same_parameter rp.ne' sp.ne').1 h with e|e
  · exact e
  · nlinarith only [e,mul_pos rp sp,rp,sp]

theorem strict_cube_gaps {a b c : ℚ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    ((b^3-a^3)^2≠(c^3-b^3)^2) ∧
    ((b^3-a^3)^2≠(c^3-a^3)^2) ∧ ((c^3-b^3)^2≠(c^3-a^3)^2) := by
  have inc := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have h₁ := sub_pos.mpr (inc hab)
  have h₂ := sub_pos.mpr (inc hbc)
  have l := CubeProgressions.no_positive_rational_cube_progression ha hab hbc
  refine ⟨?_,?_,?_⟩
  · intro e
    apply l
    have zero : ((b^3-a^3)-(c^3-b^3))*((b^3-a^3)+(c^3-b^3))=0 := by linear_combination e
    have second : (b^3-a^3)+(c^3-b^3)≠0 := (add_pos h₁ h₂).ne'
    have main := (mul_eq_zero.mp zero).resolve_right second
    linear_combination -main
  · intro e
    have pos : 0<(c^3-a^3)^2-(b^3-a^3)^2 := by
      have h := mul_pos h₂ (show 0<(c^3-a^3)+(b^3-a^3) by linarith)
      nlinarith only [h]
    linarith
  · intro e
    have pos : 0<(c^3-a^3)^2-(c^3-b^3)^2 := by
      have h := mul_pos h₁ (show 0<(c^3-a^3)+(c^3-b^3) by linarith)
      nlinarith only [h]
    linarith

/-- Equality of moduli across parities reflects the complementary pivot
about the common mean. The two parities have disjoint cubed scores. -/
theorem opposite_repeat_reflection {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (disjoint : a≠x) (hi : 0 < invariant a b c x y z) (hn : b-c≠0) (hm : y-z≠0) :
    parameter (normParameter (invariant a b c x y z) b c) =
        parameter (normParameter (-invariant a b c x y z) y z) ↔
      3*(a+x)=2*(a+b+c) := by
  let I := invariant a b c x y z
  let r := normParameter I b c
  let s := normParameter (-I) y z
  have ip : 0<I := hi
  have rp : 0<r := div_pos (by positivity) (sq_pos_of_ne_zero hn)
  have sn : s<0 := div_neg_of_neg_of_pos (by change 4*(-I)<0; linarith) (sq_pos_of_ne_zero hm)
  change parameter r=parameter s ↔ _
  rw [same_q_reciprocal rp.ne' sn.ne]
  have ne : r⁻¹≠s⁻¹ := by
    intro e
    have h := inv_injective e
    linarith
  rw [or_iff_right ne]
  have sum : r⁻¹+s⁻¹= -1 ↔ (y-z)^2-(b-c)^2=4*I := by
    dsimp [r,s,normParameter]
    rw [inv_div,inv_div]
    constructor <;> intro e <;> field_simp [ip.ne'] at e ⊢ <;> linarith
  rw [sum]
  have eq : (3*a-(a+b+c))^2-(3*x-(a+b+c))^2 =
      3*((y-z)^2-(b-c)^2-4*I) := by
    unfold I invariant e₂
    linear_combination (3*(a+b+c+x+y+z)+6*x)*hs
  have diff : (3*a-(a+b+c))^2-(3*x-(a+b+c))^2 =
      3*(a-x)*(3*(a+x)-2*(a+b+c)) := by ring
  rw [diff] at eq
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr disjoint)))
  · intro e
    rw [e,sub_self,mul_zero] at eq
    linarith

/-- Two distinct opposite reflections force the third and then an
intersection of the two score triples. -/
theorem two_reflections {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (hp : a*b*c=x*y*z) (p : 3*(a+x)=2*(a+b+c)) (q : 3*(b+y)=2*(a+b+c)) :
    a=x ∨ b=y ∨ c=z := by
  let L := (a+b+c)/3
  have ea : x=2*L-a := by dsimp [L]; linarith
  have eb : y=2*L-b := by dsimp [L]; linarith
  have ec : z=2*L-c := by dsimp [L]; linarith
  rw [ea,eb,ec] at hp
  have e : (a-L)*(b-L)*(c-L)=0 := by
    dsimp [L] at hp ⊢
    linear_combination hp/2
  rcases mul_eq_zero.mp e with w|w
  · rcases mul_eq_zero.mp w with h|h
    · left; linarith
    · right; left; linarith
  · right; right; linarith

/-- In a cross-parity repetition the isomorphism on the first
spectral equation is reciprocal in the abscissa. -/
theorem reciprocal_point {x z R d e : ℚ} (xn : x≠0) (dn : d≠0) (en : e≠0)
    (hn : 1+R=(e/d)^2) (h : (1-x^3)*(z^2-1)=R) :
    (1-(x⁻¹)^3)*((z*d/e)^2-1)= -R/(1+R) := by
  have unit : 1+R≠0 := hn.symm ▸ pow_ne_zero _ (div_ne_zero en dn)
  have eq : (z*d/e)^2=z^2/(1+R) := by
    rw [hn]
    field_simp [dn,en]
  rw [eq]
  field_simp [xn,unit]
  linear_combination -h

#print axioms shifted_gaps
#print axioms parity_conic
#print axioms reciprocal_sum
#print axioms mixed_triple_surjective
#print axioms marked_residual
#print axioms reciprocal_fibre_factor
#print axioms safe_negative_repeat
#print axioms positive_repeat
#print axioms strict_cube_gaps
#print axioms opposite_repeat_reflection
#print axioms two_reflections
#print axioms reciprocal_point


theorem reflected_parameter_split {I d e : ℚ} (dn : d≠0) (h : e^2-d^2=4*I) :
    1+normParameter I d 0=(e/d)^2 := by
  unfold normParameter
  rw [sub_zero]
  field_simp [dn]
  linear_combination -h

theorem reflected_ordinates {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (reflected : 3*(a+x)=2*(a+b+c)) :
    2*a-y-z = -(2*x-b-c) := by
  linear_combination reflected+hs

theorem shifted_fraction (r : ℚ) :
    (1+r).num = r.num+r.den ∧ ((1+r).den:ℤ)=r.den := by
  have dp : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have cp : IsCoprime r.num (r.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
  have cp' : IsCoprime (r.num+r.den) (r.den:ℤ) := by
    obtain ⟨a,b,e⟩ := cp
    exact ⟨a,b-a,by linear_combination e⟩
  have eq : 1+r = ((r.num+(r.den:ℤ):ℤ):ℚ)/(r.den:ℚ) := by
    conv_lhs => rw [← r.num_div_den]
    push_cast
    field_simp
    ring
  rw [eq]
  exact ⟨Rat.num_div_eq_of_coprime dp (Int.isCoprime_iff_nat_coprime.mp cp'),
    Rat.den_div_eq_of_coprime dp (Int.isCoprime_iff_nat_coprime.mp cp')⟩

def supportProduct (r : ℚ) : ℕ := r.num.natAbs*r.den*(r.num+(r.den:ℤ)).natAbs

def Supported (S : Finset ℕ) (r : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ supportProduct r → p ∈ S

def RationalUnit (S : Finset ℕ) (r : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ r.num.natAbs*r.den → p ∈ S

theorem unit_neg (S : Finset ℕ) (r : ℚ) : RationalUnit S (-r) ↔ RationalUnit S r := by
  simp only [RationalUnit,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg]

theorem support_iff_units (S : Finset ℕ) (r : ℚ) :
    Supported S r ↔ RationalUnit S r ∧ RationalUnit S (1+r) := by
  obtain ⟨num,den⟩ := shifted_fraction r
  have de : (1+r).den=r.den := by exact_mod_cast den
  unfold Supported RationalUnit supportProduct
  rw [num,de]
  constructor
  · intro h
    refine ⟨fun p hp d => h p hp (dvd_mul_of_dvd_left d _),fun p hp d => h p hp ?_⟩
    rw [mul_comm] at d
    exact (by simpa only [mul_assoc,mul_left_comm,mul_comm] using dvd_mul_of_dvd_right d r.num.natAbs)
  · rintro ⟨l,r'⟩ p hp d
    rcases hp.dvd_mul.mp d with h|h
    · exact l p hp h
    · exact r' p hp (dvd_mul_of_dvd_left h _)

/-- External effective `S`-unit theorem specialized to positive rational solutions. -/
def UnitEquationFinite : Prop := ∀ S : Finset ℕ,
  {u : ℚ | 0<u ∧ u<1 ∧ RationalUnit S u ∧ RationalUnit S (1-u)}.Finite

private def supportedMenu (S : Finset ℕ) : Set ℚ := {r | -1<r ∧ r<0 ∧ Supported S r}

private theorem supportedMenu_finite (unit : UnitEquationFinite) (S : Finset ℕ) :
    (supportedMenu S).Finite := by
  apply ((unit S).image (fun u : ℚ => -u)).subset
  intro r hr
  obtain ⟨lb,ub,s⟩ := hr
  obtain ⟨a,b⟩ := (support_iff_units S r).mp s
  refine ⟨-r,⟨by linarith,by linarith,(unit_neg S r).2 a,?_⟩,neg_neg r⟩
  simpa only [sub_neg_eq_add] using b

/-- The two safe cards are available on every grid, including every tie
and every coincidence of spectral moduli. -/
theorem finite_from_common_support (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (unit : UnitEquationFinite) (S : Finset ℕ) :
    {g ∈ candidates | Supported S (first g) ∨ Supported S (second g)}.Finite := by
  apply (finite_from_norm_menu G RF SF (supportedMenu_finite unit S)
    (fun _ m => ⟨m.2.1.ne,m.1.ne'⟩)).subset
  rintro g ⟨hg,s⟩
  obtain ⟨⟨l,u,b₁,c₁⟩,⟨m,v,b₂,c₂⟩⟩ := physical_charts hg
  rcases s with h|h
  · exact ⟨hg,first g,⟨l,u,h⟩,1,0,0,1,by decide,b₁,c₁⟩
  · exact ⟨hg,second g,⟨m,v,h⟩,2,1,1,2,by decide,b₂,c₂⟩

/-- The existence of one common set of bad places for one safe card per
grid is equivalent to primitive finiteness under the named inputs. -/
theorem finite_iff_common_support (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (unit : UnitEquationFinite) :
    candidates.Finite ↔ ∃ S : Finset ℕ, ∀ g ∈ candidates,
      Supported S (first g) ∨ Supported S (second g) := by
  classical
  constructor
  · intro finite
    let f := fun g => supportProduct (first g)
    refine ⟨Finset.range (finite.toFinset.sup f + 1),?_⟩
    intro g hg
    have n : first g≠0 := (physical_charts hg).1.2.1.ne
    have n1 : 1+first g≠0 := by linarith [(physical_charts hg).1.1]
    have prod : 0 < f g := by
      unfold f supportProduct
      rw [← (shifted_fraction (first g)).1]
      exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.2 n)) (first g).den_pos)
        (Int.natAbs_pos.mpr (Rat.num_ne_zero.2 n1))
    left
    intro p _ hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd prod hp).trans
      (Finset.le_sup (f:=f) (finite.mem_toFinset.mpr hg))))
  · rintro ⟨S,h⟩
    exact (finite_from_common_support G RF SF unit S).subset fun g hg => ⟨hg,h g hg⟩

#print axioms reflected_parameter_split
#print axioms reflected_ordinates
#print axioms simple_sextic_branch
#print axioms shifted_fraction
#print axioms support_iff_units
#print axioms finite_from_common_support
#print axioms finite_iff_common_support



open WholeSquareCyclicGrowth (x y z comparisons) in
/-- The two safe cards agree in moduli exactly on the odd tie. -/
theorem safe_moduli_iff_tie {g : Grid ℤ} (hg : g∈candidates) :
    moduli (first g)=moduli (second g) ↔ WholeSquareCyclicGrowth.x g=WholeSquareCyclicGrowth.y g := by
  constructor
  · intro hm
    obtain ⟨f,s⟩ := physical_charts hg
    have eq := safe_negative_repeat f.1 f.2.1 s.2.1
      (WholeSquareSpectralModuli.invariants_injective hm)
    have nz : (SixGaps.gapProduct g:ℚ)≠0 := by
      exact_mod_cast (ResidualGapProduct.gapProduct_pos hg.1).ne'
    obtain ⟨_,_,_,xb,yb,_,_,bz,_⟩ := comparisons hg.1
    let A : ℚ := (z g:ℚ)^3-(y g:ℚ)^3
    let B : ℚ := (z g:ℚ)^3-(x g:ℚ)^3
    have inc := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    have Ap : 0 < A := sub_pos.mpr (inc (by exact_mod_cast yb.trans bz))
    have Bp : 0 < B := sub_pos.mpr (inc (by exact_mod_cast xb.trans bz))
    unfold first second WholeSquareSpectralDenominator.parameter at eq
    push_cast at eq
    change -4*(SixGaps.gapProduct g:ℚ)/A^2 = -4*(SixGaps.gapProduct g:ℚ)/B^2 at eq
    have cross := (div_eq_div_iff (pow_ne_zero _ Ap.ne') (pow_ne_zero _ Bp.ne')).mp eq
    have same := mul_left_cancel₀ (mul_ne_zero (by norm_num : (-4:ℚ)≠0) nz) cross
    have zero : (A-B)*(A+B)=0 := by linear_combination -same
    have e := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (add_pos Ap Bp).ne')
    have cubes : (x g:ℚ)^3=(y g:ℚ)^3 := by dsimp [A,B] at e; linarith
    exact_mod_cast inc.injective cubes
  · intro h
    unfold first second
    rw [h]

open WholeSquareSpectralModuli (jSum jProduct invariants)

/-- The equation for a single quotient invariant in the marked pair. -/
def HasQuotientJ (j : ℂ) (rho : ℚ) : Prop :=
  j^2-(jSum (parameter rho):ℚ)*j+(jProduct (parameter rho):ℚ)=0

theorem shared_nonrational_j {j : ℂ} {r s : ℚ} (nr : ∀ a : ℚ, (a:ℂ)≠j)
    (hr : HasQuotientJ j r) (hs : HasQuotientJ j s) : moduli r=moduli s := by
  let U := jSum (parameter r)
  let V := jSum (parameter s)
  let A := jProduct (parameter r)
  let B := jProduct (parameter s)
  change j^2-(U:ℂ)*j+(A:ℂ)=0 at hr
  change j^2-(V:ℂ)*j+(B:ℂ)=0 at hs
  have e : U=V := by
    by_contra n
    have dn : ((U-V:ℚ):ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr n
    apply nr ((A-B)/(U-V))
    push_cast at dn ⊢
    apply (div_eq_iff dn).2
    linear_combination hr-hs
  have p : A=B := by
    rw [e] at hr
    exact_mod_cast (show (A:ℂ)=(B:ℂ) by linear_combination hr-hs)
  exact Prod.ext e p

open Polynomial in
private noncomputable def jEquation (j : ℂ) : Polynomial ℂ :=
  C (6912^2*729)*X^4+C (13824*j*5832-6912^2*972)*X^3+
    C (13824*j*1701+6912^2*432)*X^2+C (13824*j*92-6912^2*64)*X+C (j^2)

open Polynomial in
theorem fixed_quotient_j_finite (j : ℂ) :
    {r : ℚ | r≠0 ∧ r≠-1 ∧ HasQuotientJ j r}.Finite := by
  have nz : jEquation j ≠ 0 := by
    intro e
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 4) e
    simp only [jEquation,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h
  let Q : Set ℚ := {q | Polynomial.IsRoot (jEquation j) (q:ℂ)}
  have fq : Q.Finite := (Polynomial.finite_setOfPred_isRoot nz).preimage Rat.cast_injective.injOn
  have fm := fq.image (invariants : ℚ → ℚ × ℚ)
  apply (WholeSquareSpectralModuli.finite_parameters_of_moduli fm).subset
  rintro r ⟨rn,hn,h⟩
  refine ⟨rn,hn,parameter r,?_,rfl⟩
  change (jEquation j).eval ((parameter r:ℚ):ℂ)=0
  simp [jEquation]
  unfold HasQuotientJ jSum jProduct at h
  push_cast at h
  linear_combination h

theorem finite_from_quotient_j_menu (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {T : Set ℂ} (ft : T.Finite) :
    {g ∈ candidates | ∃ j ∈ T, HasQuotientJ j (first g) ∨ HasQuotientJ j (second g)}.Finite := by
  let M := ⋃ j ∈ T, {r : ℚ | r≠0 ∧ r≠-1 ∧ HasQuotientJ j r}
  have fm : M.Finite := ft.biUnion fun j _ => fixed_quotient_j_finite j
  have nondeg : ∀ r ∈ M, r≠0 ∧ r≠-1 := by
    intro r hr
    obtain ⟨j,_,rn,hn,_⟩ := Set.mem_iUnion₂.mp hr
    exact ⟨rn,hn⟩
  apply (finite_from_norm_menu G RF SF fm nondeg).subset
  rintro g ⟨hg,j,jt,h⟩
  obtain ⟨⟨l,u,b₁,c₁⟩,⟨m,v,b₂,c₂⟩⟩ := physical_charts hg
  rcases h with p|p
  · exact ⟨hg,first g,Set.mem_iUnion₂.mpr ⟨j,jt,u.ne,l.ne',p⟩,1,0,0,1,by decide,b₁,c₁⟩
  · exact ⟨hg,second g,Set.mem_iUnion₂.mpr ⟨j,jt,v.ne,m.ne',p⟩,2,1,1,2,by decide,b₂,c₂⟩

#print axioms safe_moduli_iff_tie
#print axioms shared_nonrational_j
#print axioms fixed_quotient_j_finite
#print axioms finite_from_quotient_j_menu


end OMA.SemiMagicCubes.WholeSquareSpectralCorrespondence
