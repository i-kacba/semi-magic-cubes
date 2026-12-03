import WholeSquareQuinticDescent
import WholeSquareQuinticJacobian
import WholeSquareTieFibreTrace
import WholeSquareInversionShape
import WholeSquareComplementSexticMarks

/-! Relative character pencils of the full genus-82 cover, its mixed
elliptic quotients and the obstruction to torsion of the physical marks. -/
namespace OMA.SemiMagicCubes.WholeSquareQuinticPrym
open WholeSquareTieFibreTrace (Character characters support)
set_option maxHeartbeats 900000

def signed (a : Character) : Character := (-a.1,-a.2.1,-a.2.2.1,-a.2.2.2)
def restrictChar (a : Character) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (a.1-a.2.2.2,a.2.1-a.2.2.2,a.2.2.1-a.2.2.2)
def relatives : List (ZMod 3 × ZMod 3 × ZMod 3) :=
  let v : List (ZMod 3) := [0,1,2]
  (v.flatMap fun i => v.map fun j => (1,i,j)) ++ (v.map fun i => (0,1,i)) ++ [(0,0,1)]
def pencil (e : ZMod 3 × ZMod 3 × ZMod 3) :=
  characters.filter (fun a => restrictChar a=e ∨ restrictChar (signed a)=e)
def signature (e : ZMod 3 × ZMod 3 × ZMod 3) :=
  ([0,1,2,3,4] : List ℕ).map fun g => ((pencil e).filter (fun a => support a-2=g)).length

theorem relative_census :
    relatives.Nodup ∧ relatives.length=13 ∧
    relatives.all (fun e => (pencil e).length==3) ∧
    ([([0,2,0,0,1]:List ℕ),[1,0,0,2,0],[0,0,3,0,0]].map fun s =>
      (relatives.filter (fun e => signature e=s)).length)=[1,6,6] := by decide +kernel

theorem product_character : characters.filter (fun a => restrictChar a=0)=[(1,1,1,1)] := by
  decide +kernel

open Polynomial

/-- At an unramified private pole the integer order excludes a cube
in the current intermediate field. The next extension has degree three. -/
theorem private_cubic_layer {F : Type*} [Field F] (v : F → ℤ) (f : F)
    (fn : f≠0) (order : v f= -1) (vcube : ∀ b : F, b≠0 → v (b^3)=3*v b) :
    Irreducible (X^3-C f) ∧ Module.finrank F (AdjoinRoot (X^3-C f))=3 := by
  have irr : Irreducible (X^3-C f) := by
    apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3)
    intro b eq
    have bn : b≠0 := by rintro rfl; simp_all
    have h := vcube b bn
    rw [eq,order] at h
    omega
  refine ⟨irr,?_⟩
  rw [(AdjoinRoot.powerBasis irr.ne_zero).finrank,AdjoinRoot.powerBasis_dim,natDegree_X_pow_sub_C]

abbrev ProductDeck := {z : Character // z.1+z.2.1+z.2.2.1+z.2.2.2=0}
def deckPair (e : ZMod 3 × ZMod 3 × ZMod 3) (z : ProductDeck) : ZMod 3 :=
  e.1*z.val.1+e.2.1*z.val.2.1+e.2.2*z.val.2.2.1

/-- The inertia generators at 0,1,x,y,z,∞ in the order (a,b,c,d).
The product character is faithful on each line, so the relative
product-character kernel has trivial inertia at every branch. -/
def inertia (k : ZMod 3) : Fin 6 → Character :=
  ![(0,0,0,-k),(0,0,-k,0),(-k,0,0,0),(k,k,0,0),(0,-k,0,0),(0,0,k,k)]

theorem no_relative_inertia : ∀ (i : Fin 6) (k : ZMod 3),
    let z := inertia k i
    z.1+z.2.1+z.2.2.1+z.2.2.2=0 ↔ k=0 := by decide +kernel

theorem deck_card : Fintype.card ProductDeck=27 := by decide +kernel

theorem pencil_degrees :
    relatives.all (fun e => (Finset.univ.filter (fun z : ProductDeck => deckPair e z=0)).card==9) :=
  by decide +kernel

/-- The extension degree over the product-character fixed field. -/
theorem relative_fixed_degree {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (H : Subgroup (L ≃ₐ[F] L)) (coordinates : H ≃ ProductDeck) :
    Module.finrank (IntermediateField.fixedField H) L=27 := by
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_congr coordinates,
    Nat.card_eq_fintype_card,deck_card]

theorem precise_degrees {g y b : ℕ} (rankFour : g=3^4) (productDeg : g=3*y)
    (relativePencil : y=3*b) : g=81 ∧ y=27 ∧ b=9 := by omega

theorem genera_from_ramification {x c d : ℤ} (projective : 2*c-2=3*(-2)+6*2)
    (relative : 2*x-2=27*(2*c-2)) (pencilRH : 2*d-2=3*(2*c-2)) :
    c=4 ∧ d=10 ∧ x=82 ∧ x-c=78 ∧ d-c=6 := by omega

/-- In a mixed character one can use A(t)/A(h_zero) as coordinate T.
All three constants U,V,λ are cubes on a rooted profile. -/
theorem normalized_mixed {u U V L w : ℚ} (u0 : U≠0) (v0 : u-V≠0) (l0 : L≠0)
    (eq : w^3=L*u*(u-U)/(u-V)) :
    (w^3/(L*U))*(u/U-V/U)=(u/U)*(u/U-1) := by
  rw [eq]; field_simp [u0,v0,l0]

theorem reciprocal {T k W : ℚ} (eq : W^3*(T-k)=T*(T-1)) :
    (2*T-1-W^3)^2=W^6+(2-4*k)*W^3+1 := by
  linear_combination -4*eq

/-- The two genus-two coordinates are actual opposite-corner ratios
of the positive rectangle (1,u;v,ruv). -/
theorem rectangle_cubes {r u v : ℚ} (vp : 0<v)
    (add : 1+(r*u*v)^3=u^3+v^3) :
    1+(r*u*v)^3=u^3+v^3 ∧ 1+(u/v)^3=(r*u)^3+(1/v)^3 := by
  refine ⟨add,?_⟩
  field_simp [vp.ne']
  linear_combination -add

def ex (s x y : ℚ) : Prop := y^2=x^3+(3*x+4*s)^2

theorem plus_minus_models {k w v : ℚ} (wp : w+1≠0) (wm : w-1≠0)
    (curve : v^2=w^6+(2-4*k)*w^3+1) :
    ex k (-4*k*w/(w+1)^2) (4*k*v/(w+1)^3) ∧
    ex (1-k) (4*(1-k)*w/(w-1)^2) (4*(1-k)*v/(w-1)^3) := by
  unfold ex
  constructor
  · field_simp [wp]; linear_combination k^2*curve
  · field_simp [wm]; linear_combination (1-k)^2*curve

/-- The physical plus mark has a rational lift to the Hesse cubic.
The two cube summands a³ and b³ are the actual opposite values. -/
theorem hesse_lift {k κ w a b : ℚ} (kp : k=κ^3) (wp : w+1≠0)
    (prod : a*b=κ*w) (add : 1+w^3=a^3+b^3) :
    let l := 2*κ*a/(w+1)
    let m := -2*κ*b/(w+1)
    l*m= -4*k*w/(w+1)^2 ∧
    (l^3+m^3)/2=4*k*(a^3-b^3)/(w+1)^3 ∧ l^3-m^3-6*l*m=8*k := by
  dsimp only
  constructor
  · field_simp [wp]; rw [kp]; linear_combination -4*κ^2*prod
  constructor
  · rw [kp]; field_simp [wp]; ring
  · rw [kp]; field_simp [wp]
    linear_combination -8*κ^3*add+24*κ^2*(w+1)*prod

theorem hesse_flexes {K : Type*} [Field K] (ζ κ : K) (z : ζ^3=1) :
    let H := fun x y t : K => κ*(x^3+y^3+t^3)-3*x*y*t
    H 1 (-ζ) 0=0 ∧ H 1 0 (-ζ)=0 ∧ H 0 1 (-ζ)=0 := by
  have e : (-ζ)^3 = -1 := by calc
    _ = -(ζ^3) := by ring
    _ = -1 := by rw [z]
  dsimp only; simp [e]

/-- At each coordinate-zero point the tangent cuts the Hesse cubic
with multiplicity three. The other six follow by permutation. -/
theorem hesse_tangent {K : Type*} [Field K] (z κ x t : K) (hz : z^3=1) :
    let y := -z*x-z^2*t/κ
    κ^3*(κ*(x^3+y^3+t^3)-3*x*y*t)=κ*(κ^3-1)*t^3 := by
  by_cases hk : κ=0
  · subst κ; simp
  dsimp only
  field_simp [hk]
  linear_combination (-κ^3*x^3-3*κ^2*z*x^2*t-3*κ*z^2*x*t^2-(z^3+1)*t^3)*hz

theorem tangent_coefficients {s x m : ℚ} (xn : x≠0)
    (tangent : 2*x=m^2-9) (constant : x^2=8*s*(3-m)) :
    let h := -(m+3)/2
    x=2*h*(h+3) ∧ 4*s=h^2*(h+3) ∧ 2*(m*x+4*s)= -3*(h+2)*x := by
  dsimp only
  have exx : x=(m^2-9)/2 := by linarith
  have mn : m≠3 := by intro e; subst m; norm_num at exx; contradiction
  have ss : s= -((m-3)*(m+3)^2)/32 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr mn)
    rw [exx] at constant
    linear_combination constant/8
  rw [exx,ss]
  exact ⟨by ring, by ring, by ring⟩

/-- The two roots of the intersection polynomial at the flex tangent. -/
theorem tangent_polynomial (s m X : ℚ) :
    X^3+(3*X+4*s)^2-(m*X+4*s)^2=X*(X^2+(9-m^2)*X+8*s*(3-m)) := by ring

/-- For the plus mark x<0 and its explicit denominator exclude a tangent
through a flex even when the real cubic has more than one component. -/
theorem plus_not_six {w s h : ℚ} (wp : 0<w) (sp : 0<s)
    (ax : -4*s*w/(w+1)^2=2*h*(h+3)) (scale : 4*s=h^2*(h+3)) : False := by
  have wh : w+1≠0 := by linarith
  have hn : h≠0 := by rintro rfl; norm_num at scale; linarith
  have hp : 0<h+3 := pos_of_mul_pos_right (show 0<h^2*(h+3) by linarith) (sq_nonneg h)
  have hc : -w*h=2*(w+1)^2 := by
    field_simp [wh] at ax
    apply mul_right_cancel₀ (mul_ne_zero hn hp.ne')
    linear_combination ax+w*scale
  have le : h≤ -8 := by
    apply le_of_mul_le_mul_right (a:=w) _ wp
    nlinarith only [hc,sq_nonneg (w-1)]
  linarith

theorem minus_tangent_height {w s h v : ℚ} (wm : w≠1) (sn : s≠0)
    (ax : 4*s*w/(w-1)^2=2*h*(h+3)) (scale : 4*s=h^2*(h+3))
    (ord : 2*v= -3*(h+2)*w*(w-1)) :
    v= -3*(w^2-w+1)*(w-1) := by
  have hn : h≠0 := by rintro rfl; norm_num at scale; grind
  have h3 : h+3≠0 := by intro e; rw [e,mul_zero] at scale; grind
  have hc : w*h=2*(w-1)^2 := by
    field_simp [sub_ne_zero.mpr wm] at ax
    apply mul_right_cancel₀ (mul_ne_zero hn h3)
    linear_combination ax-w*scale
  linear_combination ord/2-3*(w-1)*hc/2

theorem minus_not_six {a b w v : ℚ} (an : a≠0) (bn : b≠0) (wm : w≠1)
    (add : 1+w^3=a^3+b^3) (diff : v=a^3-b^3)
    (tang : v= -3*(w^2-w+1)*(w-1) ∨ -v= -3*(w^2-w+1)*(w-1)) : False := by
  have flt := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  rcases tang with h|h
  · apply flt a (w-1) 1 an (sub_ne_zero.mpr wm) one_ne_zero
    linear_combination -add/2-diff/2+h/2
  · apply flt b (w-1) 1 bn (sub_ne_zero.mpr wm) one_ne_zero
    linear_combination -add/2+diff/2+h/2

/-- Explicit external input: the quadratic torsion classification bounds
the rational torsion orders of the Hesse lift and the opposite twist. -/
theorem physical_nontorsion {G : Type*} [AddCommGroup G] (P : G)
    (possible : IsOfFinAddOrder P → addOrderOf P ∣ 6)
    (nz : P≠0) (two : (2:ℕ) • P≠0) (three : (3:ℕ) • P≠0)
    (six : addOrderOf P≠6) : ¬ IsOfFinAddOrder P := by
  intro t
  have h := Nat.le_of_dvd (by decide : 0<6) (possible t)
  have q := possible t
  have h2 : addOrderOf P≠2 := fun e => two (e ▸ addOrderOf_nsmul_eq_zero P)
  have h3 : addOrderOf P≠3 := fun e => three (e ▸ addOrderOf_nsmul_eq_zero P)
  interval_cases a : addOrderOf P <;> simp_all

/-- Any sign of the physical minus ordinate that has a tangent through
the rational flex would give a nonzero Fermat triple over ℚ. -/
theorem minus_physical_tangent {a b w v s h : ℚ} (an : a≠0) (bn : b≠0)
    (wm : w≠1) (sn : s≠0) (add : 1+w^3=a^3+b^3) (diff : v=a^3-b^3)
    (ax : 4*s*w/(w-1)^2=2*h*(h+3)) (scale : 4*s=h^2*(h+3))
    (ord : ∃ t : ℚ, (t=v ∨ t= -v) ∧
      2*(4*s*t/(w-1)^3)= -3*(h+2)*(4*s*w/(w-1)^2)) : False := by
  obtain ⟨t, sign, eq⟩ := ord
  have E : 2*t= -3*(h+2)*w*(w-1) := by
    field_simp [sub_ne_zero.mpr wm] at eq
    linear_combination eq
  have height := minus_tangent_height wm sn ax scale E
  apply minus_not_six an bn wm add diff
  rcases sign with rfl|rfl
  · exact Or.inl height
  · exact Or.inr height

/-- Coordinate projections of a physical point whose individual marks have
infinite order generate a free group after the coordinate projectors act. -/
theorem independent_axes {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (p : ∀ i, A i) (free : ∀ i (z : ℤ), z • p i=0 → z=0) :
    Function.Injective (fun (v : ι → ℤ) i => v i • p i) := by
  intro u v eq
  funext i
  apply sub_eq_zero.mp
  apply free i
  have hi : u i • p i = v i • p i := congrFun eq i
  simp [sub_zsmul, hi]

theorem conjugate_independence {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : V →ₗ[ℚ] V) {p q : V} (pn : p≠0) (qn : q≠0)
    (cp : c p=p) (cq : c q= -q) (a b : ℚ) (rel : a • p+b • q=0) :
    a=0 ∧ b=0 := by
  have cr := congrArg c rel
  simp only [map_add,map_smul,cp,cq,smul_neg,map_zero] at cr
  have pz : (2*a) • p=0 := by
    rw [two_mul,add_smul]
    linear_combination (norm := abel) rel + cr
  have qz : (2*b) • q=0 := by
    rw [two_mul,add_smul]
    linear_combination (norm := abel) rel - cr
  simpa [pn,qn] using And.intro (smul_eq_zero.mp pz) (smul_eq_zero.mp qz)

/-- If a subgroup contains a nonzero scalar multiple of every group
element, integer linear independence survives the finite descent. -/
theorem multiple_independent {ι A : Type*} [AddCommGroup A] 
    (L : (ι → ℤ) →+ A) (inj : Function.Injective L) (m : ℤ) (mn : m≠0) :
    Function.Injective (fun v : ι → ℤ => L (m • v)) := by
  intro u v h
  have eq := inj h
  funext i
  exact mul_left_cancel₀ mn (show m*u i=m*v i from congrFun eq i)

/-- The extra divisor (y)-(∞) is independent of every axial character. -/
theorem fifth_weight_independent : ∀ a b c d k : ZMod 3,
    WholeSquareQuinticJacobian.branch a b c d=![0,0,0,k,0,-k] →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ k=0 := by decide +kernel

/-- Two lifts kill both horizontal coordinate differences and the two
vertical relative differences in any cube-class group. -/
theorem full_lift_diagonal {V : Type*} [AddCommGroup V] (d : Fin 6 → V)
    (inf : d 5=0) (h0 : d 5-d 0=0) (h1 : d 5-d 1=0)
    (vx : d 3-d 2=0) (vz : d 3-d 4=0) :
    d=![0,0,d 3,d 3,d 3,0] := by
  have x := sub_eq_zero.mp vx
  have z := sub_eq_zero.mp vz
  have a := sub_eq_zero.mp h0
  have b := sub_eq_zero.mp h1
  funext i
  fin_cases i <;> simp_all

/-- Two primitive triples each have at least two unit coordinates at a
prime, hence any common difference of their three valuation classes is zero. -/
theorem primitive_triple_class {V : Type*} [AddCommGroup V] (a b : Fin 3 → V) (c : V)
    (eq : ∀ i, a i-b i=c)
    (aa : (a 0=0 ∧ a 1=0) ∨ (a 0=0 ∧ a 2=0) ∨ (a 1=0 ∧ a 2=0))
    (bb : (b 0=0 ∧ b 1=0) ∨ (b 0=0 ∧ b 2=0) ∨ (b 1=0 ∧ b 2=0)) : c=0 := by
  rcases aa with ⟨h,i⟩|⟨h,i⟩|⟨h,i⟩ <;>
    rcases bb with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
    first | simpa [h,i,j,k] using (eq 0).symm | simpa [h,i,j,k] using (eq 1).symm |
      simpa [h,i,j,k] using (eq 2).symm

theorem content_dvd_determinant (A B C D m n g : ℤ) (prim : IsCoprime m n)
    (p : g ∣ A*m+B*n) (q : g ∣ C*m+D*n) : g ∣ A*D-B*C := by
  obtain ⟨u,v,bez⟩ := prim
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  refine ⟨u*(D*p-B*q)+v*(A*q-C*p),?_⟩
  calc
    _ = (u*m+v*n)*(A*D-B*C) := by rw [bez,one_mul]
    _ = u*(D*(A*m+B*n)-B*(C*m+D*n))+v*(A*(C*m+D*n)-C*(A*m+B*n)) := by ring
    _ = _ := by rw [hp,hq]; ring

theorem surviving_content {V : Type*} [AddCommGroup V]
    (den den' phi phi' t t' g g' c : V)
    (d : phi=c+den+t-g) (d' : phi'=c+den'+t'-g')
    (horizontal : den=den') (vertical : phi=phi') : t-t'=g-g' := by
  linear_combination (norm := abel) -d + d' -horizontal +vertical

theorem diagonal_evaluation {V : Type*} [AddCommGroup V] (D : V)
    (u v w a b c : ℤ) :
    u • (0:V)+v • (0:V)+w • (0:V)+a • D+b • D+c • D=(a+b+c) • D := by
  simp [add_zsmul,add_assoc]

/-- Exact dual-isogeny membership on actual differences once reciprocity
gives the single diagonal parameter. One mixed coordinate detects it. -/
theorem physical_difference_group {J J' V : Type*} [AddCommGroup J]
    [AddCommGroup J'] [AddCommGroup V] {ι : Type*}
    (ψ : J' →+ J) (ev : J →+ (ι → V)) (exactness : ψ.range=ev.ker)
    (D : J) (delta : V) (ell : ι → ℤ) (i : ι) (pivot : ell i=1)
    (coordinates : ∀ j, ev D j=ell j • delta) :
    (∃ Q, ψ Q=D) ↔ delta=0 := by
  change D ∈ ψ.range ↔ _
  rw [exactness,AddMonoidHom.mem_ker]
  constructor
  · intro h
    simpa [coordinates i,pivot] using congrFun h i
  · intro h
    ext j
    simp [coordinates j,h]

/-- First-isomorphism count for the diagonal descent on the subgroup
generated by all physical differences from a fixed lift. -/
theorem difference_group_index {Γ V : Type*} [AddCommGroup Γ] [AddCommGroup V]
    (Δ : Γ →+ V) (d : ℕ) (coordinates : Δ.range ≃ (Fin d → ZMod 3)) :
    Nat.card (Γ ⧸ Δ.ker)=3^d := by
  rw [Nat.card_congr ((QuotientAddGroup.quotientKerEquivRange Δ).toEquiv.trans coordinates),
    Nat.card_eq_fintype_card]
  simp

theorem last_character_genus {g : ℤ} (rh : 2*g-2=3*(2*82-2)) : g=244 := by omega

theorem subcritical_height {Z M c b : ℝ} (low : Z≤4*M) (high : M≤b*Z+c)
    (small : b<1/4) : Z≤4*c/(1-4*b) := by
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith only [low,high]

/-- A strict classical rank deficit in the 72 new dimensions must
already occur in one of the six genus-three pairs. -/
theorem new_prym_deficit (ell pic : Fin 6 → ℕ) (physical : ∀ i, 6≤ell i)
    (deficit : (∑ i, ell i)+(∑ i, pic i)<72) : ∃ i, pic i<6 := by
  by_contra! h
  have E := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 6) _ => physical i)
  have P := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 6) _ => h i)
  simp at E P
  omega

theorem rank_budget {g r s : ℕ} (torsion : s≥g+r) (strict : s<2*g) : r<g := by omega

theorem relative_thresholds {a b c r : ℕ} (axes : 2≤a) (rect : 36≤b)
    (ranks : r=a+b+c) : 38≤r := by omega

#print axioms relative_census
#print axioms product_character
#print axioms private_cubic_layer
#print axioms no_relative_inertia
#print axioms deck_card
#print axioms pencil_degrees
#print axioms relative_fixed_degree
#print axioms precise_degrees
#print axioms genera_from_ramification
#print axioms normalized_mixed
#print axioms reciprocal
#print axioms rectangle_cubes
#print axioms plus_minus_models
#print axioms hesse_lift
#print axioms hesse_flexes
#print axioms hesse_tangent
#print axioms tangent_coefficients
#print axioms tangent_polynomial
#print axioms plus_not_six
#print axioms minus_tangent_height
#print axioms minus_not_six
#print axioms physical_nontorsion
#print axioms minus_physical_tangent
#print axioms independent_axes
#print axioms conjugate_independence
#print axioms multiple_independent
#print axioms fifth_weight_independent
#print axioms full_lift_diagonal
#print axioms primitive_triple_class
#print axioms content_dvd_determinant
#print axioms surviving_content
#print axioms diagonal_evaluation
#print axioms physical_difference_group
#print axioms difference_group_index
#print axioms last_character_genus
#print axioms subcritical_height
#print axioms OMA.SemiMagicCubes.WholeSquareQuinticJacobian.private_orders
#print axioms OMA.SemiMagicCubes.WholeSquareQuinticJacobian.residual_orders
#print axioms OMA.SemiMagicCubes.WholeSquareTieFibreTrace.character_counts
#print axioms OMA.SemiMagicCubes.WholeSquareQuinticDescent.rooted_full_iff
#print axioms OMA.SemiMagicCubes.WholeSquareInversionShape.reciprocal_sextics
#print axioms OMA.SemiMagicCubes.WholeSquareComplementSexticMarks.velu_twist
#print axioms new_prym_deficit
#print axioms rank_budget
#print axioms relative_thresholds
end OMA.SemiMagicCubes.WholeSquareQuinticPrym
