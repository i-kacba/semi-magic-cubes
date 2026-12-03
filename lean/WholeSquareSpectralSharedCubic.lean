import WholeSquareSpectralCorrespondence
import WholeSquareSpectralResultant
import WholeSquareSpectralCubicBudget
import WholeSquareVandermondeCover
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Shared cubic classes and two safe spectral cards on the full grid. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralSharedCubic

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSpectralDenominator (first second physical_charts parameter)
open WholeSquareSpectralNorm (SpectralFiniteness finite_from_norm_menu)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

theorem axial_product {U V α β : ℚ} :
    (U*α)*U*(U-U*α)*(V*β)*V*(V-V*β) =
      (α*(1-α)*β*(1-β))*(U*V)^3 := by ring

theorem parameter_pair {D a b : ℚ} (an : a≠0) (bn : b≠0) :
    (4*D/b^2)=(4*D/a^2)*(a/b)^2 := by
  field_simp [an,bn]

theorem physical_pair {g : Grid ℤ} (hg : g∈candidates) :
    ∃ r : ℚ, 0<r ∧ -first g=(-second g)*r^2 := by
  let dx := (WholeSquareCyclicGrowth.z g : ℚ)^3-(WholeSquareCyclicGrowth.x g : ℚ)^3
  let dy := (WholeSquareCyclicGrowth.z g : ℚ)^3-(WholeSquareCyclicGrowth.y g : ℚ)^3
  obtain ⟨_,_,_,xb,yb,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  let mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have dxp : 0<dx := sub_pos.mpr (mono (by exact_mod_cast xb.trans bz))
  have dyp : 0<dy := sub_pos.mpr (mono (by exact_mod_cast yb.trans bz))
  refine ⟨dx/dy,div_pos dxp dyp,?_⟩
  unfold first second parameter
  push_cast
  change -(-4*(SixGaps.gapProduct g:ℚ)/dy^2)=
    -(-4*(SixGaps.gapProduct g:ℚ)/dx^2)*(dx/dy)^2
  calc
    _ = 4*(SixGaps.gapProduct g:ℚ)/dy^2 := by ring
    _ = (4*(SixGaps.gapProduct g:ℚ)/dx^2)*(dx/dy)^2 :=
      parameter_pair dxp.ne' dyp.ne'
    _ = _ := by ring

theorem parameter_cubic {D h d e u v : ℚ} (en : e≠0) (vn : v≠0)
    (cl : D=d*u^3) (gap : h=e*v^3) :
    4*D/h^2=(4*d/e^2)*(u/v^2)^3 := by
  rw [cl,gap]
  field_simp [en,vn]

/-- The two pivots use the same normalized elliptic twist after a
Möbius change, whose coefficient includes the branch Vandermonde. -/
theorem mobius_twist {a b c s D w : ℚ} (ab : b-a≠0) (sc : s-c≠0)
    (eq : (s-a)*(s-b)*(s-c)=D*w^3) :
    let t := (b-c)/(b-a)*(s-a)/(s-c)
    t*(t-1)=D*((b-a)*(c-a)*(c-b))*(w/((b-a)*(s-c)))^3 := by
  dsimp only
  have sub : (b-c)/(b-a)*(s-a)/(s-c)-1=(a-c)/(b-a)*(s-b)/(s-c) := by
    field_simp [ab,sc]
    ring
  rw [sub]
  have e : (s-a)*(s-b)=D*w^3/(s-c) := (eq_div_iff sc).mpr eq
  calc
    _ = ((b-c)*(a-c))*((s-a)*(s-b))/((b-a)^2*(s-c)^2) := by
      field_simp [ab,sc]
    _ = _ := by
      rw [e]
      field_simp [ab,sc]
      ring

theorem branch_class_factor {dx dy R : ℚ} (e : dx=R*dy) :
    (dx-dy)*dx*dy=R*(R-1)*dy^3 := by rw [e]; ring

/-- A relation on two parity matchings can only use a constant coefficient
on each matching. The common value on every gap divisor allows one axial
product character. -/
theorem two_matching_relations {a b c x y z k : ZMod 3}
    (r₀ : a+x=k) (r₁ : b+y=k) (r₂ : c+z=k)
    (c₁ : b+x=k) (c₂ : c+y=k) :
    a=b ∧ b=c ∧ x=y ∧ y=z := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination r₀-c₁
  · linear_combination r₁-c₂
  · linear_combination c₁-r₁
  · linear_combination c₂-r₂

/-- Both monochromatic groups have an active character. No central full
twist is needed to eliminate the degree-one cocycle. -/
theorem two_color_cocycle {G : Type*} [Group G] (q : G →* ℂ) (c : G → ℂ)
    (law : ∀ g h,c (g*h)=c g+q g*c h)
    (A B M : Set G) {a b : G} (ha : a∈A) (hb : b∈B)
    (activeA : q a≠1) (activeB : q b≠1)
    (commute : ∀ x∈A, ∀ y∈B, Commute x y)
    (mixed : ∀ x∈M,∃ z∈B,q z≠1 ∧ Commute x z)
    (gen : Subgroup.closure (B∪(A∪M))=⊤) :
    ∃ t : ℂ, ∀ g,c g=(1-q g)*t := by
  apply WholeSquareVandermondeCover.sign_cocycle q c law B (A∪M) a activeA
    (fun x hx => (commute a ha x hx).symm) _ gen
  rintro x (hx|hx)
  · exact ⟨b,Subgroup.subset_closure hb,activeB,commute x hx b hb⟩
  · obtain ⟨z,hz,hq,co⟩ := mixed x hx
    exact ⟨z,Subgroup.subset_closure hz,hq,co⟩

open WholeSquareSpectralResultant (axis formX formY offsetX offsetY slopeX slopeY)

theorem moving_cards (p T : ℚ) :
    axis p (3*p)*axis 4 9=1080*p^3 ∧
    formX p (3*p) 4 9 T=p*(23*T+72+15*p) ∧
    formY p (3*p) 4 9 T=p*(17*T+108+27*p) := by
  simp only [axis,formX,formY,offsetX,offsetY,slopeX,slopeY]
  exact ⟨by ring,by ring,by ring⟩

theorem independent_cards {p T r : ℚ} (h : 23*T+72+15*p=r*(17*T+108+27*p)) :
    (23-17*r)*(17*T+108+27*p)=366*p+1260 := by
  linear_combination 17*h

theorem private_prime_control (p : ℚ) :
    formX p (3*p) 4 9 ((p-108)/17)=p*(278*p-1260)/17 ∧
    formY p (3*p) 4 9 ((p-108)/17)=28*p^2 := by
  obtain ⟨_,x,y⟩ := moving_cards p ((p-108)/17)
  rw [x,y]
  exact ⟨by ring,by ring⟩

theorem split_control {p L w : ℚ} (ln : L≠0) (h : p=(1-w^6)*L^2/4320) :
    1-4320*p/L^2=w^6 := by
  rw [h]
  field_simp [ln]
  ring

/-- A shifted sixth-power class controls the parity of the valuation
where the card has a denominator. -/
theorem split_negative_even {p : ℕ} [Fact p.Prime] {u e w : ℚ}
    (un : u≠0) (shift : 1-u=e*w^6) (en : e≠0) (wn : w≠0)
    (he : Even (padicValRat p e)) (neg : padicValRat p u<0) :
    Even (padicValRat p u) := by
  have v : padicValRat p (1-u)=padicValRat p u := by
    rw [sub_eq_add_neg,add_comm]
    have cmp : padicValRat p (-u)<padicValRat p (1:ℚ) := by
      simpa only [padicValRat.neg,padicValRat.one] using neg
    have sum : -u+1≠0 := by
      rw [add_comm,←sub_eq_add_neg,shift]
      exact mul_ne_zero en (pow_ne_zero _ wn)
    rw [padicValRat.add_eq_of_lt sum (neg_ne_zero.mpr un) one_ne_zero cmp, padicValRat.neg]
  rw [←v,shift,padicValRat.mul en (pow_ne_zero 6 wn),padicValRat.pow]
  obtain ⟨k,eq⟩ := he
  use k+3*padicValRat p w
  omega

theorem even_of_joint_control {a b : ℤ} (agree : ∃ k, b=a+2*k)
    (good : a≤0 ∨ b≤0) (ea : a<0 → Even a) (eb : b<0 → Even b) : Even a := by
  have B : Even b → Even a := by
    rintro ⟨m,hm⟩
    obtain ⟨k,hk⟩ := agree
    use m-k
    omega
  rcases good with h|h
  · rcases lt_or_eq_of_le h with hn|hz
    · exact ea hn
    · exact ⟨0,by omega⟩
  · rcases lt_or_eq_of_le h with hn|hz
    · exact B (eb hn)
    · exact B ⟨0,by omega⟩

theorem even_of_equal_denominator_depth {a b : ℤ} (agree : ∃ k, b=a+2*k)
    (good : a≤0 ∨ b≤0) (ea : a<0 → Even a)
    (same : max (-a) 0=max (-b) 0) : Even a := by
  apply even_of_joint_control agree good ea
  intro hn
  have ab : a=b := by omega
  rw [←ab]
  exact ea (ab ▸ hn)

theorem shared_card_parity {p : ℕ} [Fact p.Prime] {u v r : ℚ} (un : u≠0)
    (rn : r≠0) (eq : v=u*r^2) : ∃ k : ℤ, padicValRat p v=padicValRat p u+2*k := by
  refine ⟨padicValRat p r,?_⟩
  rw [eq,padicValRat.mul un (pow_ne_zero 2 rn),padicValRat.pow]
  ring

theorem equal_card_depths {p : ℕ} [Fact p.Prime] {u v : ℚ} (same : u.den=v.den) :
    max (-padicValRat p u) 0=max (-padicValRat p v) 0 := by
  rw [←(WholeSquareSpectralCubicBudget.reduced_depths (p:=p) u).2,
    ←(WholeSquareSpectralCubicBudget.reduced_depths (p:=p) v).2, same]

/-- At a common reduced safe denominator, equality of the two moduli
heights already identifies the reduced numerators. -/
theorem equal_moduli_height {m k n : ℕ} (hm : 0 < m) (hk : 0 < k)
    (mn : m < n) (kn : k < n) (cm : m.Coprime n) (ck : k.Coprime n)
    (same : max (n*(n-m)) (m^2)=max (n*(n-k)) (k^2)) : m=k := by
  have strict {a b : ℕ} (ap : 0 < a) (ab : a < b) (bn : b < n) (co : b.Coprime n)
      (eq : max (n*(n-a)) (a^2)=max (n*(n-b)) (b^2)) : False := by
    have left := Nat.mul_lt_mul_of_pos_left (show n-b < n-a by omega) (by omega : 0 < n)
    have right := Nat.pow_lt_pow_left ab (by decide : (2:ℕ)≠0)
    have cross : n*(n-a)=b^2 := by omega
    have div : n ∣ b^2 := ⟨n-a,cross.symm⟩
    have cop : n.Coprime (b^2) := Nat.Coprime.pow_right 2 co.symm
    have dd := Nat.dvd_gcd (dvd_refl n) div
    rw [cop.gcd_eq_one] at dd
    have one := Nat.dvd_one.mp dd
    omega
  rcases lt_trichotomy m k with h|h|h
  · exact (strict hm h kn ck same).elim
  · exact h
  · exact (strict hk h mn cm same.symm).elim

def powerClass (n : ℕ) (T : Set ℚ) (u : ℚ) : Prop :=
  ∃ d∈T, ∃ v : ℚ, u=d*v^n

def evenOutside (S : Finset ℕ) (u : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p∉S → Even (padicValRat p u)

def jointPotential (S : Finset ℕ) (u v : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p∉S → padicValRat p u≤0 ∨ padicValRat p v≤0

theorem paired_even_outside {S : Finset ℕ} {E : Set ℚ} {u v r : ℚ}
    (up : 0<u) (ul : u<1) (vl : v<1) (rn : r≠0) (eq : v=u*r^2)
    (good : jointPotential S u v)
    (pe : ∀ e∈E,0<e) (evenE : ∀ e∈E,evenOutside S e)
    (split : powerClass 6 E (1-u))
    (other : powerClass 6 E (1-v) ∨ u.den=v.den) : evenOutside S u := by
  intro p hp ps
  let _ : Fact p.Prime := ⟨hp⟩
  have localEven {a : ℚ} (an : a≠0) (al : a<1) (h : powerClass 6 E (1-a))
      (neg : padicValRat p a<0) : Even (padicValRat p a) := by
    obtain ⟨e,he,w,hw⟩ := h
    have wn : w≠0 := by
      intro ew
      simp [ew] at hw
      linarith
    exact split_negative_even an hw (pe e he).ne' wn (evenE e he p hp ps) neg
  have agree := shared_card_parity (p:=p) up.ne' rn eq
  have ea := localEven up.ne' ul split
  rcases other with bv|same
  · have vn : v≠0 := eq ▸ mul_ne_zero up.ne' (pow_ne_zero 2 rn)
    exact even_of_joint_control agree (good p hp ps) ea (localEven vn vl bv)
  · exact even_of_equal_denominator_depth agree (good p hp ps) ea (equal_card_depths same)

/-- Elementary prime factorization provides a square-class menu from a
finite support for the odd valuations. -/
def SquareMenusFromSupport : Prop :=
  ∀ S : Finset ℕ, ∃ D : Set ℚ, D.Finite ∧ (∀ d∈D,0<d) ∧
    ∀ q : ℚ, 0<q → evenOutside S q → powerClass 2 D q

def parameterValues (n : ℕ) (d e : ℚ) : Set ℚ :=
  {r | -1<r ∧ r<0 ∧ (∃ x : ℚ,-r=d*x^n) ∧ (∃ y : ℚ,1+r=e*y^6)}

/-- Faltings for the fixed plane (2,6) or (3,6) equation and its parameter
image. Both arguments require positive class representatives. -/
def PowerParameterFinite (n : ℕ) : Prop :=
  ∀ d e : ℚ, 0<d → 0<e → (parameterValues n d e).Finite

theorem finite_from_class_menus {n : ℕ} (P : PowerParameterFinite n)
    (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {D E : Set ℚ} (fD : D.Finite) (fE : E.Finite)
    (pD : ∀ d∈D,0<d) (pE : ∀ e∈E,0<e) :
    {g∈candidates |
      (powerClass n D (-first g) ∧ powerClass 6 E (1+first g)) ∨
      (powerClass n D (-second g) ∧ powerClass 6 E (1+second g))}.Finite := by
  let T := ⋃ d∈D, ⋃ e∈E, parameterValues n d e
  have hT : T.Finite := fD.biUnion fun d hd => fE.biUnion fun e he => P d e (pD d hd) (pE e he)
  have inside {r : ℚ} (hr : r∈T) : -1<r ∧ r<0 := by
    obtain ⟨d,hd,rest⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨e,he,b⟩ := Set.mem_iUnion₂.mp rest
    exact ⟨b.1,b.2.1⟩
  have tag {r : ℚ} (l : -1<r) (u : r<0) (a : powerClass n D (-r))
      (b : powerClass 6 E (1+r)) : r∈T := by
    obtain ⟨d,hd,x,hx⟩ := a
    obtain ⟨e,he,y,hy⟩ := b
    exact Set.mem_iUnion₂.mpr ⟨d,hd,Set.mem_iUnion₂.mpr ⟨e,he,l,u,⟨x,hx⟩,⟨y,hy⟩⟩⟩
  apply (finite_from_norm_menu G RF SF hT (fun r h => ⟨(inside h).2.ne,(inside h).1.ne'⟩)).subset
  rintro g ⟨hg,cl⟩
  obtain ⟨⟨l,u,b₁,c₁⟩,⟨m,v,b₂,c₂⟩⟩ := physical_charts hg
  rcases cl with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨hg,first g,tag l u a b,1,0,0,1,by decide,b₁,c₁⟩
  · exact ⟨hg,second g,tag m v a b,2,1,1,2,by decide,b₂,c₂⟩

/-- One potentially good card at every place outside S suffices when both
shifted classes are controlled, or when the split card has the same
denominator as the other card. The pivot chart may vary with the grid. -/
theorem finite_from_paired_potential (P : PowerParameterFinite 2) (M : SquareMenusFromSupport)
    (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (S : Finset ℕ) {E : Set ℚ} (fE : E.Finite) (pE : ∀ e∈E,0<e)
    (hE : ∀ e∈E,evenOutside S e) :
    {g∈candidates |
      let u := -second g; let v := -first g
      jointPotential S u v ∧
        ((powerClass 6 E (1-u) ∧ (powerClass 6 E (1-v) ∨ u.den=v.den)) ∨
         (powerClass 6 E (1-v) ∧ v.den=u.den))}.Finite := by
  obtain ⟨D,fD,pD,menu⟩ := M S
  apply (finite_from_class_menus P G RF SF fD fE pD pE).subset
  rintro g ⟨hg,h⟩
  let u := -second g
  let v := -first g
  change jointPotential S u v ∧
    ((powerClass 6 E (1-u) ∧ (powerClass 6 E (1-v) ∨ u.den=v.den)) ∨
     (powerClass 6 E (1-v) ∧ v.den=u.den)) at h
  obtain ⟨r,rp,eq⟩ := physical_pair hg
  change v=u*r^2 at eq
  have A := (physical_charts hg).2
  have B := (physical_charts hg).1
  have up : 0<u := neg_pos.mpr A.2.1
  have vp : 0<v := neg_pos.mpr B.2.1
  have ul : u<1 := by dsimp [u]; linarith only [A.1]
  have vl : v<1 := by dsimp [v]; linarith only [B.1]
  rcases h.2 with ⟨a,b⟩|⟨a,b⟩
  · have even := paired_even_outside up ul vl rp.ne' eq h.1 pE hE a b
    exact ⟨hg,Or.inr ⟨menu u up even,by simpa [u] using a⟩⟩
  · have inverse : u=v*(r⁻¹)^2 := by rw [eq]; field_simp [rp.ne']
    have sym : jointPotential S v u := fun p hp np => (h.1 p hp np).symm
    have even := paired_even_outside vp vl ul (inv_ne_zero rp.ne') inverse sym pE hE a (Or.inr b)
    exact ⟨hg,Or.inl ⟨menu v vp even,by simpa [v] using a⟩⟩

#print axioms axial_product
#print axioms parameter_pair
#print axioms physical_pair
#print axioms parameter_cubic
#print axioms mobius_twist
#print axioms branch_class_factor
#print axioms two_matching_relations
#print axioms two_color_cocycle
#print axioms moving_cards
#print axioms independent_cards
#print axioms private_prime_control
#print axioms split_control
#print axioms split_negative_even
#print axioms even_of_joint_control
#print axioms even_of_equal_denominator_depth
#print axioms shared_card_parity
#print axioms equal_card_depths
#print axioms equal_moduli_height
#print axioms paired_even_outside
#print axioms finite_from_class_menus
#print axioms finite_from_paired_potential
end OMA.SemiMagicCubes.WholeSquareSpectralSharedCubic
