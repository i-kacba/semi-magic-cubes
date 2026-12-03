import WholeSquareCornerComplementProduct

/-! A cubic class of a quadratic function of the corner parameter.
The two-pole choice is a unit at every prime in the reduced denominator. -/
namespace OMA.SemiMagicCubes.WholeSquareFourBranchParameter

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareShiftFinitenessBridge (points SmoothSexticFiniteness no_multiple_root)
open WholeSquareCornerComplementProduct (parameter physical_range finite_menu)

/-- The class parameter t is cut out by a quadratic in q. -/
def relation (a b c q t : ℚ) := q*(1-q)=t*(a+b*q+c*q^2)

theorem discriminant {a b c q t : ℚ} (e : relation a b c q t) :
    (2*(1+c*t)*q+b*t-1)^2=1+(-2*b-4*a)*t+(b^2-4*a*c)*t^2 := by
  unfold relation at e
  linear_combination -4*(1+c*t)*e

def values (a b c d : ℚ) : Set ℚ :=
  {q | ∃ x : ℚ, relation a b c q (d*x^3) ∧ 1+c*(d*x^3)≠0}

/-- Four distinct branch values give a genus-two sextic in a rational chart. -/
theorem values_finite (F : SmoothSexticFiniteness) {a b c k d : ℚ}
    (kn : k≠0) (dn : d≠0) (lead : b^2-4*a*c=k^2)
    (smooth : (-2*b-4*a)^2≠4*k^2) : (values a b c d).Finite := by
  let m := -2*b-4*a
  let A := m/(k^2*d)
  let B := 1/(k*d)^2
  have Bn : B≠0 := div_ne_zero one_ne_zero (pow_ne_zero _ (mul_ne_zero kn dn))
  have delta : A^2≠4*B := by
    intro e
    apply smooth
    have kd : k^2*d≠0 := mul_ne_zero (pow_ne_zero _ kn) dn
    calc
      m^2 = A^2*(k^2*d)^2 := by rw [←mul_pow]; simp [A,kd]
      _ = (4*B)*(k^2*d)^2 := congrArg (fun z : ℚ => z*(k^2*d)^2) e
      _ = 4*k^2 := by dsimp [B]; field_simp [kn,dn]
  have finite := F A B (no_multiple_root (by exact_mod_cast Bn) (by exact_mod_cast delta))
  let recover (p : ℚ × ℚ) :=
    ((k*d)*p.2-b*(d*p.1^3)+1)/(2*(1+c*(d*p.1^3)))
  apply (finite.image recover).subset
  rintro q ⟨x,eq,nz⟩
  let t := d*x^3
  let y := 2*(1+c*t)*q+b*t-1
  have h : y^2=1+m*t+k^2*t^2 := by
    simpa only [y,m,lead] using discriminant eq
  refine ⟨(x,y/(k*d)),?_,?_⟩
  · change (y/(k*d))^2=x^6+A*x^3+B
    dsimp [A,B]
    rw [div_pow,h]
    dsimp [t]
    field_simp [kn,dn]
    ring
  · change ((k*d)*(y/(k*d))-b*t+1)/(2*(1+c*t))=q
    have kd := mul_ne_zero kn dn
    rw [mul_comm (k*d) (y/(k*d)),div_mul_cancel₀ _ kd]
    apply (div_eq_iff (mul_ne_zero (by norm_num) nz)).mpr
    dsimp [y]
    ring

def single (q : ℚ) := q*(1-q)/(1+q)
def balanced (q : ℚ) := q*(1-q)/((1+q)*(2-q))

theorem single_values (F : SmoothSexticFiniteness) {d : ℚ} (dn : d≠0) :
    {q : ℚ | 0<q ∧ q<1 ∧ ∃ x : ℚ, single q=d*x^3}.Finite := by
  apply (values_finite F (a:=1) (b:=1) (c:=0) (k:=1) (d:=d)
    (by norm_num) dn (by norm_num) (by norm_num)).subset
  rintro q ⟨qp,_,x,eq⟩
  have h := (div_eq_iff (by linarith : 1+q≠0)).mp eq
  exact ⟨x,by simpa [relation] using h,by simp⟩

theorem balanced_values (F : SmoothSexticFiniteness) {d : ℚ} (dn : d≠0) :
    {q : ℚ | 0<q ∧ q<1 ∧ ∃ x : ℚ, balanced q=d*x^3}.Finite := by
  apply (values_finite F (a:=2) (b:=1) (c:=-1) (k:=3) (d:=d)
    (by norm_num) dn (by norm_num) (by norm_num)).subset
  rintro q ⟨qp,q1,x,eq⟩
  have den : (1+q)*(2-q)≠0 := mul_ne_zero (by linarith) (by linarith)
  have h := (div_eq_iff den).mp eq
  refine ⟨x,?_,?_⟩
  · unfold relation
    linear_combination h
  · intro z
    have one : d*x^3=1 := by linarith only [z]
    rw [one,one_mul] at h
    linarith only [h]

theorem finite_iff_classes (F : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ D : Set ℚ, D.Finite ∧ ∀ g∈candidates,
      ∃ d∈D, d≠0 ∧ ∃ x : ℚ, single (parameter g)=d*x^3 ∨ balanced (parameter g)=d*x^3 := by
  constructor
  · intro finite
    refine ⟨(balanced ∘ parameter) '' candidates,finite.image _,?_⟩
    intro g hg
    obtain ⟨p,h⟩ := physical_range hg
    have n : balanced (parameter g)≠0 :=
      div_ne_zero (mul_ne_zero p.ne' (sub_ne_zero.mpr h.ne.symm))
        (mul_ne_zero (by linarith) (by linarith))
    exact ⟨_,⟨g,hg,rfl⟩,n,1,Or.inr (by simp)⟩
  · rintro ⟨D,finite,menu⟩
    let V (d : ℚ) := {q : ℚ | 0<q ∧ q<1 ∧ ∃ x : ℚ, single q=d*x^3} ∪
      {q : ℚ | 0<q ∧ q<1 ∧ ∃ x : ℚ, balanced q=d*x^3}
    have fs : (D ∩ {d : ℚ | d≠0}).Finite := finite.subset Set.inter_subset_left
    have fV : (⋃ d∈D ∩ {d : ℚ | d≠0}, V d).Finite :=
      fs.biUnion fun d hd => (single_values F hd.2).union (balanced_values F hd.2)
    apply (finite_menu F fV).subset
    intro g hg
    obtain ⟨p,h⟩ := physical_range hg
    obtain ⟨d,hd,dn,x,e|e⟩ := menu g hg
    · exact ⟨hg,Set.mem_iUnion₂.mpr ⟨d,⟨hd,dn⟩,Or.inl ⟨p,h,x,e⟩⟩⟩
    · exact ⟨hg,Set.mem_iUnion₂.mpr ⟨d,⟨hd,dn⟩,Or.inr ⟨p,h,x,e⟩⟩⟩

/-- Move the four branch points away from 0, 1 and infinity. -/
def shifted (q : ℚ) := balanced ((1+q)/3)

theorem shifted_values (F : SmoothSexticFiniteness) {d : ℚ} (dn : d≠0) :
    {q : ℚ | 0<q ∧ q<1 ∧ ∃ x : ℚ, shifted q=d*x^3}.Finite := by
  apply ((balanced_values F dn).image (fun r : ℚ => 3*r-1)).subset
  rintro q ⟨p,h,x,eq⟩
  exact ⟨(1+q)/3,⟨by linarith,by linarith,x,eq⟩,by ring⟩

theorem finite_iff_shifted_classes (F : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ D : Set ℚ, D.Finite ∧ ∀ g∈candidates,
      ∃ d∈D, d≠0 ∧ ∃ x : ℚ, shifted (parameter g)=d*x^3 := by
  constructor
  · intro finite
    refine ⟨(shifted ∘ parameter) '' candidates,finite.image _,?_⟩
    intro g hg
    obtain ⟨p,h⟩ := physical_range hg
    let r := (1+parameter g)/3
    have rp : 0<r := by dsimp [r]; linarith
    have rs : r<1 := by dsimp [r]; linarith
    have sn : shifted (parameter g)≠0 := by
      change r*(1-r)/((1+r)*(2-r))≠0
      exact div_ne_zero (mul_ne_zero rp.ne' (by linarith)) (mul_ne_zero (by linarith) (by linarith))
    exact ⟨_,⟨g,hg,rfl⟩,sn,1,by simp⟩
  · rintro ⟨D,finite,menu⟩
    let V (d : ℚ) := {q : ℚ | 0<q ∧ q<1 ∧ ∃ x : ℚ, shifted q=d*x^3}
    have fs : (D ∩ {d : ℚ | d≠0}).Finite := finite.subset Set.inter_subset_left
    have fV : (⋃ d∈D ∩ {d : ℚ | d≠0}, V d).Finite :=
      fs.biUnion fun d hd => shifted_values F hd.2
    apply (finite_menu F fV).subset
    intro g hg
    obtain ⟨p,h⟩ := physical_range hg
    obtain ⟨d,hd,dn,x,e⟩ := menu g hg
    exact ⟨hg,Set.mem_iUnion₂.mpr ⟨d,⟨hd,dn⟩,p,h,x,e⟩⟩

theorem homogeneous {a b : ℚ} (bn : b≠0) (s : a+b≠0) (t : 2*b-a≠0) :
    balanced (a/b)=a*(b-a)/((a+b)*(2*b-a)) := by
  have u : 1+a/b=(a+b)/b := by field_simp [bn]; ring
  have v : 2-a/b=(2*b-a)/b := by field_simp [bn]
  unfold balanced
  rw [u,v]
  field_simp [s,t,bn]

theorem denominator_identity (a b : ℤ) :
    (a+b)*(2*b-a)-a*(b-a)=2*b^2 := by ring

/-- At every prime of the reduced denominator the two factors are equal units.
In particular the depth of the contact with 1 is twice the denominator depth,
with the extra factor 2 visible in denominator_identity. -/
theorem denominator_residues {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (na : a≠0) (zb : b=0) :
    a*(b-a)=(a+b)*(2*b-a) ∧ (a+b)*(2*b-a)≠0 := by
  subst b
  simp [na]

theorem shifted_homogeneous {a b : ℚ} (bn : b≠0) (s : a+4*b≠0) (t : 5*b-a≠0) :
    shifted (a/b)=((a+b)*(2*b-a))/((a+4*b)*(5*b-a)) := by
  have e : (1+a/b)/3=(a+b)/(3*b) := by field_simp [bn]; ring
  unfold shifted
  have s' : a+b+3*b≠0 := by intro h; apply s; linarith only [h]
  have t' : 2*(3*b)-(a+b)≠0 := by intro h; apply t; linarith only [h]
  rw [e,homogeneous (mul_ne_zero (by norm_num) bn) s' t']
  ring_nf

theorem shifted_difference (a b : ℤ) :
    (a+4*b)*(5*b-a)-(a+b)*(2*b-a)=18*b^2 := by ring

theorem shifted_pole {p : ℕ} [Fact p.Prime] {a b : ZMod p} (na : a≠0) (zb : b=0) :
    (a+b)*(2*b-a)=(a+4*b)*(5*b-a) ∧ (a+4*b)*(5*b-a)≠0 := by
  subst b
  simp [na]

theorem shifted_zero_one {F : Type*} [Field F] {a b : F} (z : a=0 ∨ a=b) :
    (a+b)*(2*b-a)=2*b^2 ∧ (a+4*b)*(5*b-a)=20*b^2 := by
  rcases z with z|z <;> rw [z] <;> constructor <;> ring

#print axioms discriminant
#print axioms values_finite
#print axioms single_values
#print axioms balanced_values
#print axioms finite_iff_classes
#print axioms homogeneous
#print axioms denominator_identity
#print axioms denominator_residues
#print axioms shifted_values
#print axioms finite_iff_shifted_classes
#print axioms shifted_homogeneous
#print axioms shifted_difference
#print axioms shifted_pole
#print axioms shifted_zero_one

end OMA.SemiMagicCubes.WholeSquareFourBranchParameter
