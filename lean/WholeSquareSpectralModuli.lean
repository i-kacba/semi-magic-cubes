import Mathlib
import WholeSquareSpectralNorm

/-! Elliptic quotient invariants of the off-tie spectral sextic. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralModuli

open WeierstrassCurve
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareSpectralNorm
open WholeSquareProjectiveUniform (ShiftFiniteness)

section Field

variable {K : Type*} [Field K]

def parameter (rho : K) : K := (1+rho)/rho^2

theorem normalize_sextic {rho c u : K} (hc : c^6=1+rho) (cn : c≠0) :
    (1-(c*u)^3)*(1+rho-(c*u)^3) =
      c^6*(u^6-(c^3+(c^3)⁻¹)*u^3+1) := by
  rw [← hc]
  field_simp [cn]
  ring

theorem reciprocal_quotients {s u v : K} (un : u≠0) (h : v^2=u^6+s*u^3+1) :
    (v*(u+1)/u^2)^2=(u+u⁻¹+2)*((u+u⁻¹)^3-3*(u+u⁻¹)+s) ∧
    (v*(u-1)/u^2)^2=(u+u⁻¹-2)*((u+u⁻¹)^3-3*(u+u⁻¹)+s) := by
  constructor <;> rw [div_pow,mul_pow,h] <;> field_simp [un] <;> ring

theorem reciprocal_cubic (s t : K) (tn : t≠0) :
    t^4*((-2+t⁻¹+2)*((-2+t⁻¹)^3-3*(-2+t⁻¹)+s)) =
      (s-2)*t^3+9*t^2-6*t+1 := by
  field_simp [tn]
  ring

/-- The second quotient uses `s ↦ -s` after negating the reciprocal coordinate. -/
theorem reciprocal_minus (s u : K) :
    (u-2)*(u^3-3*u+s) = (-u+2)*((-u)^3-3*(-u)-s) := by ring

def quotientCurve (s : K) : WeierstrassCurve K := ⟨0,9,0,-6*(s-2),(s-2)^2⟩

theorem monic_cubic (s t : K) :
    (s-2)^2*((s-2)*t^3+9*t^2-6*t+1) =
      ((s-2)*t)^3+9*((s-2)*t)^2-6*(s-2)*((s-2)*t)+(s-2)^2 := by ring

theorem quotient_discriminant (s : K) : (quotientCurve s).Δ = -432*(s-2)^3*(s+2) := by
  simp [quotientCurve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  ring

theorem quotient_c4 (s : K) : (quotientCurve s).c₄ = 144*(2*s+5) := by
  simp [quotientCurve,WeierstrassCurve.c₄,b₂,b₄]
  ring

theorem quotient_elliptic [CharZero K] (s : K) (h₁ : s-2≠0) (h₂ : s+2≠0) :
    (quotientCurve s).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [quotient_discriminant]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h₁)) h₂

def quotientJ (s : K) : K := -6912*(2*s+5)^3/((s-2)^3*(s+2))

theorem quotient_j [CharZero K] (s : K) [(quotientCurve s).IsElliptic] (h₁ : s-2≠0) (h₂ : s+2≠0) :
    (quotientCurve s).j = quotientJ s := by
  rw [WeierstrassCurve.j,Units.val_inv_eq_inv_val,coe_Δ',quotient_discriminant,quotient_c4,quotientJ]
  field_simp [h₁,h₂]
  ring

def jSum (q : K) : K := -13824*(92*q+1701*q^2+5832*q^3)
def jProduct (q : K) : K := 6912^2*q*(9*q-4)^3

def invariants (q : K) : K × K := (jSum q,jProduct q)

theorem descent_parameter {rho b : K} (h : b^2=1+rho) (bn : b≠0) (rn : rho≠0) :
    parameter rho*((-(2+rho)/b)^2-4)=1 := by
  unfold parameter
  rw [← h,div_pow,h]
  field_simp [rn,bn,show 1+rho≠0 from h ▸ pow_ne_zero 2 bn]
  ring

theorem j_pair [CharZero K] {s q : K} (hq : q*(s^2-4)=1) :
    (quotientJ s + quotientJ (-s),quotientJ s * quotientJ (-s)) = invariants q := by
  have nz : s^2-4≠0 := by intro e; simp [e] at hq
  have h₁ : s-2≠0 := by intro e; apply nz; linear_combination (s+2)*e
  have h₂ : s+2≠0 := by intro e; apply nz; linear_combination (s-2)*e
  have h₃ : -s-2≠0 := by intro e; apply h₂; linear_combination -e
  have h₄ : -s+2≠0 := by intro e; apply h₁; linear_combination -e
  have eq : q=1/(s^2-4) := (eq_div_iff nz).2 hq
  rw [eq]
  apply Prod.ext
  · change quotientJ s + quotientJ (-s) = jSum (1/(s^2-4))
    unfold quotientJ jSum
    field_simp [nz,h₁,h₂,h₃,h₄]
    ring
  · change quotientJ s * quotientJ (-s) = jProduct (1/(s^2-4))
    unfold quotientJ jProduct
    field_simp [nz,h₁,h₂,h₃,h₄]
    ring

theorem pair_discriminant (q : K) :
    (jSum q)^2-4*jProduct q = 27648^2*q*(4*q+1)*(27*q+4)^2*(54*q+1)^2 := by
  unfold jSum jProduct
  ring

/-- The visible parameter symmetry consists exactly of inversion of `1+rho`. -/
theorem same_parameter {r s : K} (rn : r≠0) (sn : s≠0) :
    parameter r=parameter s ↔ r=s ∨ r+s+r*s=0 := by
  have he : (1+r)*s^2-(1+s)*r^2 = (s-r)*(r+s+r*s) := by ring
  rw [parameter,parameter,div_eq_div_iff (pow_ne_zero 2 rn) (pow_ne_zero 2 sn),
    ← sub_eq_zero,he,mul_eq_zero,sub_eq_zero,eq_comm (a:=s)]

end Field

/-- The unordered `j` pair has no further collisions on the real parameter line. -/
theorem invariants_injective {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Function.Injective (invariants : K → K × K) := by
  intro q r h
  by_contra ne
  let a := q+r
  let b := q*r
  have hs := congrArg Prod.fst h
  change jSum q=jSum r at hs
  unfold jSum at hs
  have hp := congrArg Prod.snd h
  change jProduct q=jProduct r at hp
  unfold jProduct at hp
  have hn := sub_ne_zero.mpr ne
  have S : 92+1701*a+5832*(a^2-b)=0 := (mul_eq_zero.mp (show
      (q-r)*(92+1701*a+5832*(a^2-b))=0 by
    dsimp [a,b]; linear_combination -hs/13824)).resolve_left hn
  have P : 729*(a^3-2*a*b)-972*(a^2-b)+432*a-64=0 := (mul_eq_zero.mp (show
      (q-r)*(729*(a^3-2*a*b)-972*(a^2-b)+432*a-64)=0 by
    dsimp [a,b]; linear_combination hp/(6912^2))).resolve_left hn
  have cubic : (27*a-2)*(3*a+4)*(108*a-73)=0 := by
    linear_combination (3*a-2)*S-12*P
  have disc : 0≤a^2-4*b := by dsimp [a,b]; nlinarith only [sq_nonneg (q-r)]
  rcases mul_eq_zero.mp cubic with zero|zero
  · rcases mul_eq_zero.mp zero with z|z
    · have value : a=2/27 := by linarith
      rw [value] at S disc
      norm_num at S disc
      linarith
    · have value : a= -4/3 := by linarith
      rw [value] at S disc
      norm_num at S disc
      linarith
  · have value : a=73/108 := by linarith
    rw [value] at S disc
    norm_num at S disc
    linarith

def moduli (rho : ℚ) : ℚ × ℚ := invariants (parameter rho)

theorem same_moduli {r s : ℚ} (rn : r≠0) (sn : s≠0) (hn : r≠-1) :
    moduli r=moduli s ↔ r=s ∨ s= -r/(1+r) := by
  have n : 1+r≠0 := by intro e; apply hn; linear_combination e
  rw [moduli,moduli,invariants_injective.eq_iff,same_parameter rn sn]
  apply or_congr_right
  rw [eq_div_iff n]
  constructor <;> intro e <;> linear_combination e

private def sixCoordinate (i d : ℚ) : ℚ := (d^2/(4*i))^2+d^2/(4*i)

theorem six_coordinate_eq {i d : ℚ} (in0 : i≠0) (dn : d≠0) :
    sixCoordinate i d=parameter (normParameter i d 0) := by
  unfold sixCoordinate parameter normParameter
  rw [sub_zero]
  field_simp [in0,dn]

def variance (a b c : ℚ) : ℚ := (a+b+c)^2-3*e₂ a b c

def aggregate (i a b c x y z : ℚ) : ℚ :=
  sixCoordinate i (a-b)+sixCoordinate i (a-c)+sixCoordinate i (b-c)+
    sixCoordinate (-i) (x-y)+sixCoordinate (-i) (x-z)+sixCoordinate (-i) (y-z)

theorem aggregate_eq {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (hi : invariant a b c x y z≠0) :
    aggregate (invariant a b c x y z) a b c x y z =
      (((variance a b c+variance x y z)/invariant a b c x y z)^2-15)/16 := by
  let i := invariant a b c x y z
  let U := variance a b c
  let V := variance x y z
  change aggregate i a b c x y z = (((U+V)/i)^2-15)/16
  have eq : V=U+3*i := by
    dsimp [U,V]
    unfold variance i invariant
    rw [hs]
    ring
  have iz : i≠0 := hi
  calc
    _ = (U^2+V^2)/(8*i^2)+(U-V)/(2*i) := by
      dsimp [U,V]
      unfold aggregate sixCoordinate variance e₂
      field_simp [iz]
      ring
    _ = _ := by
      rw [eq]
      field_simp [iz]
      ring

def rotation (t u v : ℚ) : ℚ × ℚ :=
  (((1-3*t^2)*u-6*t*v)/(1+3*t^2),(2*t*u+(1-3*t^2)*v)/(1+3*t^2))

theorem rotation_preserves (t u v : ℚ) :
    (rotation t u v).1^2+3*(rotation t u v).2^2=u^2+3*v^2 := by
  have n : 1+3*t^2≠0 := by positivity
  unfold rotation
  dsimp
  field_simp [n]
  ring

theorem curved_seed :
    (140:ℚ)+600+468=180+300+728 ∧ (140:ℚ)*600*468=180*300*728 ∧
    variance 140 600 468≠variance 180 300 728 := by
  norm_num [variance,e₂]

#print axioms normalize_sextic
#print axioms reciprocal_quotients
#print axioms quotient_j
#print axioms descent_parameter
#print axioms j_pair
#print axioms pair_discriminant
#print axioms invariants_injective
#print axioms same_moduli
#print axioms six_coordinate_eq
#print axioms aggregate_eq
#print axioms rotation_preserves
#print axioms curved_seed


def height (r : ℚ) : ℚ := max |(r.num:ℚ)| (r.den:ℚ)

/-- The two homogeneous coordinates of `(1+rho)/rho^2` are already reduced. -/
theorem reduced_parameter {rho : ℚ} (rn : rho≠0) :
    (parameter rho).num = (rho.den:ℤ)*(rho.num+rho.den) ∧
    ((parameter rho).den:ℤ) = rho.num^2 := by
  let m := rho.num
  let n : ℤ := rho.den
  have r : rho=(m:ℚ)/(n:ℚ) := by simpa [m,n,Rat.divInt_eq_div] using rho.num_divInt_den.symm
  have np : 0 < n := by
    change 0 < (rho.den:ℤ)
    exact_mod_cast rho.den_pos
  have mn : m≠0 := by intro e; apply rn; rw [r,e,Int.cast_zero,zero_div]
  have cp : IsCoprime m n := Int.isCoprime_iff_nat_coprime.mpr (by simpa [m,n] using rho.reduced)
  have addcp : IsCoprime (m+n) m := by
    obtain ⟨a,b,e⟩ := cp
    exact ⟨b,a-b,by linear_combination e⟩
  have mulcp : Nat.Coprime (n*(m+n)).natAbs (m^2).natAbs :=
    Int.isCoprime_iff_nat_coprime.mp (cp.symm.mul_left addcp).pow_right
  have sq : 0 < m^2 := lt_of_le_of_ne (sq_nonneg m) (pow_ne_zero _ mn).symm
  have eq : parameter rho = ((n*(m+n):ℤ):ℚ)/((m^2:ℤ):ℚ) := by
    rw [parameter,r]
    push_cast
    field_simp [show (m:ℚ)≠0 by exact_mod_cast mn,show (n:ℚ)≠0 by exact_mod_cast np.ne']
    ring
  rw [eq]
  exact ⟨Rat.num_div_eq_of_coprime sq mulcp,Rat.den_div_eq_of_coprime sq mulcp⟩

theorem height_parameter {rho : ℚ} (rn : rho≠0) :
    height rho^2 ≤ 4*height (parameter rho) ∧ height (parameter rho) ≤ 2*height rho^2 := by
  let a : ℚ := rho.num
  let b : ℚ := rho.den
  have bn : 0≤b := by positivity
  have rheight : height rho=max |a| b := rfl
  obtain ⟨num,den⟩ := reduced_parameter rn
  have qheight : height (parameter rho) = max (b*|a+b|) (a^2) := by
    unfold height
    rw [num]
    have denq := congrArg (fun x : ℤ => (x:ℚ)) den
    push_cast at denq ⊢
    rw [denq,abs_mul]
    change max (|b| * |a+b|) (a^2)=_
    rw [abs_of_nonneg bn]
  rw [rheight,qheight]
  let H := max |a| b
  let Q := max (b*|a+b|) (a^2)
  have am : |a|≤H := le_max_left _ _
  have bm : b≤H := le_max_right _ _
  have hp : 0≤H := (abs_nonneg _).trans am
  have aq : a^2≤Q := le_max_right _ _
  have bq : b*|a+b|≤Q := le_max_left _ _
  have qp : 0≤Q := (sq_nonneg _).trans aq
  constructor
  · change H^2≤4*Q
    by_cases h : b≤|a|
    · rw [show H=|a| from max_eq_left h,sq_abs]
      linarith
    rw [show H=b from max_eq_right (le_of_not_ge h)]
    by_cases h' : b≤2*|a|
    · have hsq := pow_le_pow_left₀ bn h' 2
      rw [mul_pow,sq_abs] at hsq
      linarith
    · have lower : b/2≤a+b := by linarith [neg_abs_le a]
      have mul := mul_le_mul_of_nonneg_left lower bn
      rw [abs_of_nonneg (by linarith : 0≤a+b)] at bq
      linarith
  · change Q≤2*H^2
    apply max_le
    · have st : |a+b|≤2*H := by
        have h := abs_add_le a b
        rw [abs_of_nonneg bn] at h
        linarith
      have ml := mul_le_mul bm st (abs_nonneg _) hp
      nlinarith only [ml]
    · have hsq := pow_le_pow_left₀ (abs_nonneg a) am 2
      rw [sq_abs] at hsq
      nlinarith only [hsq,sq_nonneg H]

theorem finite_parameters_of_moduli {T : Set (ℚ × ℚ)} (ft : T.Finite) :
    {r : ℚ | r≠0 ∧ r≠-1 ∧ moduli r ∈ T}.Finite := by
  let slice (m : ℚ × ℚ) := {r : ℚ | r≠0 ∧ r≠-1 ∧ moduli r=m}
  have finite (m : ℚ × ℚ) : (slice m).Finite := by
    by_cases h : (slice m).Nonempty
    · obtain ⟨r,rn,hn,hr⟩ := h
      apply ((Set.finite_singleton (-r/(1+r))).insert r).subset
      intro s hs
      obtain ⟨sn,_,sm⟩ := hs
      have case := (same_moduli rn sn hn).1 (hr.trans sm.symm)
      exact Set.mem_insert_iff.mpr (case.imp Eq.symm id)
    · exact Set.finite_empty.subset (fun r hr => (h ⟨r,hr⟩).elim)
  exact (ft.biUnion (fun m _ => finite m)).subset fun r h =>
    Set.mem_iUnion₂.mpr ⟨moduli r,h.2.2,h.1,h.2.1,rfl⟩

theorem finite_from_moduli_menu (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {T : Set (ℚ × ℚ)} (ft : T.Finite) :
    {g ∈ candidates | ∃ R : ℚ, R≠0 ∧ R≠-1 ∧ moduli R∈T ∧
      ∃ i j p q : Fin 3, (i,j)≠(p,q) ∧ branchCard R g i j ∧ branchCard R g p q}.Finite := by
  apply (finite_from_norm_menu G RF SF (finite_parameters_of_moduli ft) (fun _ h => ⟨h.1,h.2.1⟩)).subset
  rintro g ⟨hg,R,rn,hm,rt,rest⟩
  exact ⟨hg,R,⟨rn,hm,rt⟩,rest⟩

/-- Centered triples of unequal variance have a unique common translate
that matches their products. -/
theorem centered_translate {a b c x y z : ℚ} (h₁ : a+b+c=0) (h₂ : x+y+z=0)
    (ne : e₂ a b c-e₂ x y z≠0) :
    let m := (x*y*z-a*b*c)/(e₂ a b c-e₂ x y z)
    (m+a)*(m+b)*(m+c)=(m+x)*(m+y)*(m+z) := by
  dsimp
  field_simp [ne]
  unfold e₂ at *
  linear_combination (norm := ring)
    (x*y*z-a*b*c)^2*((a*b+a*c+b*c)-(x*y+x*z+y*z))*(h₁-h₂)

/-- The four cube ratios of a spectral sextuple satisfy the exact
anchored determinant equation used for real reconstruction. -/
theorem reconstruction_determinant {a b c p q r : ℚ} (pn : p≠0) (qn : q≠0)
    (hs : a+b+c=p+q+r) (hp : a*b*c=p*q*r) :
    (1-a/p)*(1-a/q)=(1-a*b/(p*q))*(1-a*c/(p*q)) := by
  field_simp [pn,qn]
  linear_combination a*p*q*hs-a*hp

theorem rotated_square_variation (d e t : ℚ) :
    ((1-3*t^2)*d+2*t*e)^2 - d^2*(1+3*t^2)^2 =
      4*t*(e-3*d*t)*(d+e*t) := by ring

#print axioms reduced_parameter
#print axioms height_parameter
#print axioms finite_from_moduli_menu
#print axioms centered_translate
#print axioms reconstruction_determinant
#print axioms rotated_square_variation



theorem repeated_j {rho : ℚ} (rn : rho≠0) (hn : rho≠-1) :
    (jSum (parameter rho))^2-4*jProduct (parameter rho)=0 ↔ rho=-2 := by
  rw [pair_discriminant]
  constructor
  · intro h
    by_contra ht
    let q := parameter rho
    have square : 4*q+1=((rho+2)/rho)^2 := by
      change 4*parameter rho+1=((rho+2)/rho)^2
      unfold parameter
      field_simp [rn]
      ring
    have sq : IsSquare (4*q+1) := ⟨(rho+2)/rho,by rw [square,pow_two]⟩
    have qn : q≠0 := div_ne_zero (by intro e; apply hn; linear_combination e) (pow_ne_zero _ rn)
    have ns : 4*q+1≠0 := by
      rw [square]
      exact pow_ne_zero _ (div_ne_zero (by intro e; apply ht; linear_combination e) rn)
    have a : 27*q+4≠0 := by
      intro e
      have r : 4*q+1=(11/27:ℚ) := by linarith
      exact (by norm_num : ¬IsSquare (11/27:ℚ)) (r ▸ sq)
    have b : 54*q+1≠0 := by
      intro e
      have r : 4*q+1=(25/27:ℚ) := by linarith
      exact (by norm_num : ¬IsSquare (25/27:ℚ)) (r ▸ sq)
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) qn) ns)
      (pow_ne_zero _ a)) (pow_ne_zero _ b)) h
  · rintro rfl
    norm_num [parameter]

theorem j_product_zero {rho : ℚ} (rn : rho≠0) (hn : rho≠-1) :
    jProduct (parameter rho)=0 ↔ rho=3 ∨ rho= -3/4 := by
  have qn : parameter rho≠0 := div_ne_zero
    (by intro e; apply hn; linear_combination e) (pow_ne_zero _ rn)
  constructor
  · intro h
    unfold jProduct at h
    have z := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) qn)
    have s : 9*parameter rho-4=0 := by
      by_contra e
      exact (pow_ne_zero 3 e) z
    have qeq : parameter rho=parameter (3:ℚ) := by
      rw [show parameter (3:ℚ) = 4/9 by norm_num [parameter]]
      linarith
    rcases (same_parameter rn (by norm_num : (3:ℚ)≠0)).1 qeq with r|r
    · exact Or.inl r
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num [jProduct,parameter]

/-- On the parity of larger variance its long-pair parameter has
uniform real size, with no bound assumed on the sextuple. -/
theorem long_pair_real_bound {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (hi : 0 < invariant a b c x y z) (hxy : x≤y) (hyz : y≤z) :
    -4/3 ≤ normParameter (-invariant a b c x y z) z x ∧
    normParameter (-invariant a b c x y z) z x < 0 := by
  let i := invariant a b c x y z
  have ip : 0 < i := hi
  have eq : variance x y z-variance a b c=3*i := by
    unfold variance i invariant
    rw [hs]
    ring
  have u : 0≤variance a b c := by
    unfold variance e₂
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have d : variance x y z ≤ (z-x)^2 := by
    unfold variance e₂
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)]
  have lower : 3*i ≤ (z-x)^2 := by linarith
  have nz : 0 < (z-x)^2 := by linarith
  change (-4:ℚ)/3 ≤ 4*(-i)/(z-x)^2 ∧ 4*(-i)/(z-x)^2 < 0
  exact ⟨(le_div_iff₀ nz).2 (by linarith),div_neg_of_neg_of_pos (by linarith) nz⟩

#print axioms repeated_j
#print axioms j_product_zero
#print axioms long_pair_real_bound


end OMA.SemiMagicCubes.WholeSquareSpectralModuli
