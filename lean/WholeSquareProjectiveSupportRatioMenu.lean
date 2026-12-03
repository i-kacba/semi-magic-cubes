import WholeSquareProjectiveSupportFiniteness
import OneGapSiegel

/-! Two ways to supply the finite inversion-ratio menu. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveSupportRatioMenu

open WholeSquareProjectiveSupportFiniteness
open WholeSquareCanonicalFibres (FibreFinite)
open OneGapSiegel (IntegralOutside)

def mordellPoints (S : Finset ℕ) (c : ℤ) : Set (ℚ × ℚ) := {p |
  IntegralOutside S p.1 ∧ IntegralOutside S p.2 ∧ p.2^2=p.1^3+(c:ℚ)^3}

/-- External Siegel input for a fixed nonsingular Mordell model, or
an effective superelliptic bound with these coefficients and places. -/
def MordellIntegralFiniteness : Prop :=
  ∀ (S : Finset ℕ) (c : ℤ), 0<c → (mordellPoints S c).Finite

def squareClass (C : Set ℤ) (r : ℚ) : Prop :=
  ∃ c ∈ C, 0<c ∧ ∃ y : ℚ, y^2=(c:ℚ)*(1-r^3)

theorem square_class_twist {c : ℤ} {r z : ℚ} (e : 1-r^3=(c:ℚ)*z^2) :
    ((c:ℚ)*z)^2=(c:ℚ)*(1-r^3) := by
  rw [e]
  ring

private theorem integer_mul_integral {S : Finset ℕ} {r : ℚ}
    (hr : IntegralOutside S r) (c : ℤ) : IntegralOutside S ((c:ℚ)*r) := by
  intro p hp pd
  apply hr p hp
  exact pd.trans (by simpa using Rat.mul_den_dvd (c:ℚ) r)

private theorem monic_y_integral {S : Finset ℕ} {x y : ℚ} (c : ℤ)
    (hx : IntegralOutside S x) (eq : y^2=x^3+(c:ℚ)^3) : IntegralOutside S y := by
  have d := congrArg Rat.den eq
  have cp : ((c^3:ℤ):ℚ)=(c:ℚ)^3 := Int.cast_pow _ _
  rw [←cp,Rat.add_intCast_den,Rat.den_pow,Rat.den_pow] at d
  intro p hp pd
  apply hx p hp
  have xx : p ∣ x.den^3 := by
    rw [←d]
    exact dvd_pow pd (by decide : (2:ℕ) ≠ 0)
  exact hp.dvd_of_dvd_pow xx

/-- Only the ratio initially needs to be S-integral. The monic equation
makes its second coordinate S-integral automatically. -/
theorem twist_to_mordell {S : Finset ℕ} {c : ℤ} {r y : ℚ}
    (hr : IntegralOutside S r) (e : y^2=(c:ℚ)*(1-r^3)) :
    (((-c:ℤ):ℚ)*r,(c:ℚ)*y) ∈ mordellPoints S c := by
  have q : ((c:ℚ)*y)^2=(((-c:ℤ):ℚ)*r)^3+(c:ℚ)^3 := by
    push_cast
    linear_combination (c:ℚ)^2*e
  have ri := integer_mul_integral hr (-c)
  exact ⟨ri,monic_y_integral c ri q,q⟩

def squareRatioMenu (S : Finset ℕ) (C : Set ℤ) : Set ℚ := {r |
  IntegralOutside S r ∧ squareClass C r}

theorem finite_square_ratio_menu (siegel : MordellIntegralFiniteness)
    (S : Finset ℕ) {C : Set ℤ} (hc : C.Finite) : (squareRatioMenu S C).Finite := by
  let M := ⋃ c ∈ C ∩ Set.Ioi (0:ℤ),
    (fun p : ℚ × ℚ => -p.1/(c:ℚ)) '' mordellPoints S c
  have hm : M.Finite :=
    (hc.inter_of_left _).biUnion fun c hp => (siegel S c hp.2).image _
  apply hm.subset
  rintro r ⟨hr,c,hc,cp,y,hy⟩
  have nz : (c:ℚ)≠0 := by exact_mod_cast cp.ne'
  refine Set.mem_iUnion₂.mpr ⟨c,⟨hc,cp⟩,_,twist_to_mordell hr hy,?_⟩
  change -(((-c:ℤ):ℚ)*r)/(c:ℚ)=r
  push_cast
  rw [neg_mul,neg_neg,mul_div_cancel_left₀ _ nz]

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveTransversalFiniteness in
theorem finite_supported_squareclasses (curves : FibreFinite)
    (abelian : FixedPrimeAbelianFiniteness) (siegel : MordellIntegralFiniteness)
    (S : Finset ℕ) {C : Set ℤ} (hc : C.Finite) :
    {g ∈ candidates | ∃ σ ρ κ, Inversion σ ρ κ ∧ Supported S (projectiveCoordinate g σ) ∧
      squareClass C (straightRatio g ρ κ)}.Finite := by
  apply (finite_supported_nonidentity curves abelian S (finite_square_ratio_menu siegel S hc)).subset
  rintro g ⟨hg,σ,ρ,κ,inv,ks,sc⟩
  exact ⟨hg,σ,ρ,κ,inv,ks,ratio_den_support hg inv ks,sc⟩

def eisensteinNorm (r : ℚ) : ℤ :=
  r.num^2+r.num*(r.den:ℤ)+(r.den:ℤ)^2

theorem norm_identity (r : ℚ) :
    (r^2+r+1)*(r.den:ℚ)^2=(eisensteinNorm r:ℚ) := by
  have eq := Rat.mul_den_eq_num r
  unfold eisensteinNorm
  push_cast
  rw [←eq]
  ring

/-- The two normalized differences are the two entries of a unit
equation, and either recovers the original ratio. -/
theorem phase_unit_identity {K : Type*} [Field K] {z r : K}
    (hz : z^2+z+1=0) (hd : z^2-z≠0) :
    let u := (r-z)/(z^2-z)
    let v := -(r-z^2)/(z^2-z)
    u+v=1 ∧ u*v= -(r^2+r+1)/(z^2-z)^2 ∧ r=u*(z^2-z)+z := by
  have product : (r-z)*(r-z^2)=r^2+r+1 := by
    have z3 : z^3=1 := by linear_combination (z-1)*hz
    calc
      _ = r^2-(z^2+z)*r+z^3 := by ring
      _ = _ := by rw [show z^2+z = -1 by linear_combination hz,z3]; ring
  dsimp only
  constructor
  · rw [neg_div,←sub_eq_add_neg,←sub_div]
    rw [show (r-z)-(r-z^2)=z^2-z by ring,div_self hd]
  constructor
  · calc
      _ = -((r-z)*(r-z^2))/(z^2-z)^2 := by field_simp [hd]
      _ = _ := by rw [product]
  · rw [div_mul_cancel₀ _ hd,sub_add_cancel]

def normRatioMenu (S : Finset ℕ) : Set ℚ := {r |
  IntegralOutside S r ∧ Supported S (eisensteinNorm r)}

def unitCoordinates {K : Type*} [Field K] [CharZero K] (ζ : K) (r : ℚ) : K × K :=
  (((r:K)-ζ)/(ζ^2-ζ),-((r:K)-ζ^2)/(ζ^2-ζ))

def unitSolutions {K : Type*} [Field K] (Γ : Set K) : Set (K × K) :=
  {p | p.1 ∈ Γ ∧ p.2 ∈ Γ ∧ p.1+p.2=1}

/-- In the Eisenstein field, the membership premise follows by taking
the norm outside S and adjoining the primes over three. -/
theorem finite_norm_ratio_menu {K : Type*} [Field K] [CharZero K]
    {S : Finset ℕ} {ζ : K} (hz : ζ^2+ζ+1=0) (hd : ζ^2-ζ≠0)
    {Γ : Set K} (units : (unitSolutions Γ).Finite)
    (integral : ∀ r ∈ normRatioMenu S,
      (unitCoordinates ζ r).1 ∈ Γ ∧ (unitCoordinates ζ r).2 ∈ Γ) :
    (normRatioMenu S).Finite := by
  have recover (r : ℚ) : (r:K)=(unitCoordinates ζ r).1*(ζ^2-ζ)+ζ :=
    (phase_unit_identity (r:=(r:K)) hz hd).2.2
  apply Set.Finite.of_injOn (f:=unitCoordinates ζ) (ht:=units)
  · intro r hr
    exact ⟨(integral r hr).1,(integral r hr).2,(phase_unit_identity (r:=(r:K)) hz hd).1⟩
  · intro r _ t _ eq
    apply Rat.cast_injective (α:=K)
    rw [recover r,recover t,eq]

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveTransversalFiniteness in
theorem finite_supported_norms (curves : FibreFinite)
    (abelian : FixedPrimeAbelianFiniteness) (S : Finset ℕ)
    {K : Type*} [Field K] [CharZero K] {ζ : K} (hz : ζ^2+ζ+1=0) (hd : ζ^2-ζ≠0)
    {Γ : Set K} (units : (unitSolutions Γ).Finite)
    (integral : ∀ r ∈ normRatioMenu S,
      (unitCoordinates ζ r).1 ∈ Γ ∧ (unitCoordinates ζ r).2 ∈ Γ) :
    {g ∈ candidates | ∃ σ ρ κ, Inversion σ ρ κ ∧ Supported S (projectiveCoordinate g σ) ∧
      Supported S (eisensteinNorm (straightRatio g ρ κ))}.Finite := by
  apply (finite_supported_nonidentity curves abelian S
    (finite_norm_ratio_menu hz hd units integral)).subset
  rintro g ⟨hg,σ,ρ,κ,inv,ks,ns⟩
  exact ⟨hg,σ,ρ,κ,inv,ks,ratio_den_support hg inv ks,ns⟩

#print axioms square_class_twist
#print axioms twist_to_mordell
#print axioms finite_square_ratio_menu
#print axioms finite_supported_squareclasses
#print axioms norm_identity
#print axioms phase_unit_identity
#print axioms finite_norm_ratio_menu
#print axioms finite_supported_norms

end OMA.SemiMagicCubes.WholeSquareProjectiveSupportRatioMenu
