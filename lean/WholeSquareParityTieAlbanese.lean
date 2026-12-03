import WholeSquareParityMordell

/-! The nine-line arrangement for rational tied scores at fixed surviving twist.
The eigensheaf calculation uses the seven multiple points and evaluation of conics. -/
namespace OMA.SemiMagicCubes.WholeSquareParityTieAlbanese

def value (x y z : ℚ) := -(y+z)/x
def vand (x y z : ℚ) := (x-y)*(y-z)*(z-x)

theorem barycentric {P Q R : ℚ} (p : 1-P≠0) (q : 1-Q≠0) (r : 1-R≠0)
    (eq : P+Q+R=2+P*Q*R) : 1/(1-P)+1/(1-Q)+1/(1-R)=1 := by
  field_simp [p,q,r]; linear_combination -eq

theorem score_equation {x y z : ℚ} (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    let P := value x y z; let Q := value y z x; let R := value z x y
    P+Q+R=2+P*Q*R ∧ (Q-P)*(y-z)=(2-P-P*Q)*(y-x) := by
  dsimp [value]; constructor <;> field_simp [hx,hy,hz] <;> ring

theorem aligned_delta {P Q R T : ℚ} (p : P≠1)
    (rr : (1-P*Q)*R=2-P-Q) (tt : (P-1)*T=1-Q) :
    (4*T*(T-1))*((1-P)*(1-Q)*(1-R))= -4*R*(1-Q)^3 := by
  have t0 : T*(1-P)= -(1-Q) := by linear_combination -tt
  have tr : (T-1)*(1-R)=R*(1-Q) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr p)
    linear_combination (1-R)*tt-rr
  calc
    _ = 4*(T*(1-P))*(1-Q)*((T-1)*(1-R)) := by ring
    _ = _ := by rw [t0,tr]; ring

/-- The gap product in the integer chart is the normalized value of J
multiplied by the sixth power of the repeated transversal root. -/
theorem raw_scale {u P Q R D : ℚ} (un : u≠0)
    (eq : (u^3-u^3*P)*(u^3-u^3*Q)*(u^3-u^3*R)=D*u^3) :
    D=((1-P)*(1-Q)*(1-R))*(u^2)^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 3 un)
  linear_combination -eq

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection in
theorem grid_scale {g : Grid ℤ} (hg : g∈candidates) (e : Bool) (i : I)
    (un : roots g (!e) i≠0) :
    let u := roots g (!e) i; let t := roots g e
    oriented g e=((1-(t 0/u)^3)*(1-(t 1/u)^3)*(1-(t 2/u)^3))*(u^2)^3 := by
  dsimp only
  apply raw_scale un
  simp only [div_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 un)]
  exact WholeSquareParityMordell.evaluation hg e i

def inClass (t k : ℚ) := ∃ v : ℚ, v≠0 ∧ t=k*v^3

theorem aligned_class {C D J r Q u : ℚ} (dn : D≠0) (un : u≠0) (rn : r≠0) (qn : 1-Q≠0)
    (scale : D=J*(u^2)^3) (eq : C*J= -4*r^3*(1-Q)^3) : inClass C (4*D^2) := by
  let w := -r*(1-Q)*u^2
  have wn : w≠0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr rn) qn) (pow_ne_zero 2 un)
  have mult : C*D=4*w^3 := by rw [scale]; dsimp [w]; linear_combination (u^2)^3*eq
  refine ⟨w/D,div_ne_zero wn dn,?_⟩
  field_simp [dn]; linear_combination mult

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection in
/-- The order of the three opponent scores can be any physical alignment.
The normalized tie equation and the aligned slope are explicit hypotheses. -/
theorem aligned_grid_class {g : Grid ℤ} (hg : g∈candidates) (e : Bool) (i : I)
    (un : roots g (!e) i≠0) (t : I → ℚ) (order : Equiv.Perm I)
    (normed : ∀ j,t j=roots g e (order j)/roots g (!e) i) (T : ℚ)
    (rp : t 2≠0) (pn : (t 0)^3≠1) (qn : 1-(t 1)^3≠0)
    (balance : (t 0)^3+(t 1)^3+(t 2)^3=2+(t 0)^3*(t 1)^3*(t 2)^3)
    (slope : ((t 0)^3-1)*T=1-(t 1)^3) : inClass (4*T*(T-1)) (4*(SixGaps.gapProduct g:ℚ)^2) := by
  let u := roots g (!e) i
  let h := fun j : I => 1-(roots g e j/u)^3
  have perm : (1-(t 0)^3)*(1-(t 1)^3)*(1-(t 2)^3)=h 0*h 1*h 2 := by
    simp only [normed]
    simpa only [Fin.prod_univ_three] using (Equiv.prod_comp order h)
  have dn : (SixGaps.gapProduct g:ℚ)≠0 := by
    exact_mod_cast (ResidualGapProduct.gapProduct_pos hg.1).ne'
  have sgn : (oriented g e)^2=(SixGaps.gapProduct g:ℚ)^2 := by cases e <;> simp [oriented]
  rw [← sgn]
  apply aligned_class (J:=(1-(t 0)^3)*(1-(t 1)^3)*(1-(t 2)^3)) (r:=t 2) (Q:=(t 1)^3) (u:=u)
    (show oriented g e≠0 by cases e <;> simp [oriented,dn]) un rp qn
  · rw [perm]; exact grid_scale hg e i un
  · apply aligned_delta pn _ slope
    linear_combination balance

/-- Apply finite aligned-twist fibres to a finite menu of physical gap classes. -/
theorem finite_gap_menu {I : Type*} (P : Set I) (C D : I → ℚ) (menu : Set ℚ) (fm : menu.Finite)
    (scale : ∀ i∈P,inClass (C i) (4*(D i)^2))
    (fibres : ∀ k∈menu,{i∈P | inClass (C i) (4*k^2)}.Finite) :
    {i∈P | ∃ k∈menu,inClass (D i) k}.Finite := by
  apply (fm.biUnion fibres).subset
  rintro i ⟨hi,k,hk,v,vn,hv⟩
  obtain ⟨w,wn,hw⟩ := scale i hi
  refine Set.mem_iUnion₂.mpr ⟨k,hk,hi,w*v^2,mul_ne_zero wn (pow_ne_zero _ vn),?_⟩
  rw [hw,hv]; ring

theorem frame_marks {x y z : ℚ} (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    let P := value x y z; let Q := value y z x; let R := value z x y
    (Q-R)*(P-1)*(y-x)=(P-Q)*(1-R)*(y-z) ∧
    (Q-R)*(P-P*Q*R)*(z^2*(y^2-x^2))=(P-Q)*(P*Q*R-R)*(x^2*(y^2-z^2)) := by
  dsimp [value]; constructor <;> field_simp [hx,hy,hz] <;> ring

theorem twist_forms {x y z : ℚ} (hy : y≠0) (hz : z≠0) (dn : y-z≠0) :
    let l := (y-x)/(y-z); let T := -x/y
    4*l*(1-l)*(y-z)^3=4*vand x y z ∧
    4*T*(T-1)*y^3= -(value z x y)*(4*x*y*z) := by
  dsimp [vand,value]; constructor <;> field_simp [hy,hz,dn] <;> ring

theorem pencil_products {x y z : ℚ} (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    let P := value x y z; let Q := value y z x; let R := value z x y
    x^2*(y^2-z^2)+y^2*(z^2-x^2)+z^2*(x^2-y^2)=0 ∧
    (y^2-z^2)*(z^2-x^2)*(x^2-y^2)= -(x*y*z)*P*Q*R*vand x y z ∧
    (x^2*(y^2-z^2))*(y^2*(z^2-x^2))*(z^2*(x^2-y^2))=
      -(x*y*z)^3*P*Q*R*vand x y z := by
  dsimp [value,vand]; refine ⟨by ring,?_,?_⟩ <;> field_simp [hx,hy,hz] <;> ring

theorem pencils_independent (u t : ℚ) :
    let x := t; let y := t+1; let z := t+1-u
    y-z=u*(y-x) ∧ x^2*(y^2-z^2)=u*t^2*(2*t+2-u) ∧
      z^2*(y^2-x^2)=(t+1-u)^2*(2*t+1) := by
  dsimp; exact ⟨by ring,by ring,by ring⟩

theorem pencil_no_base {F : Type*} [Field F] [CharZero F] {u t : F} (u0 : u≠0) (u1 : u≠1)
    (num : t^2*(2*t+2-u)=0) : (t+1-u)^2*(2*t+1)≠0 := by
  intro den
  rcases mul_eq_zero.mp num with a|a <;> rcases mul_eq_zero.mp den with b|b
  · have t0 : t=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp a
    have b0 := (pow_eq_zero_iff (by decide : 2≠0)).mp b
    apply u1; linear_combination t0-b0
  · have t0 : t=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp a
    have bad : (1:F)=0 := by linear_combination b-2*t0
    exact one_ne_zero bad
  · have b0 := (pow_eq_zero_iff (by decide : 2≠0)).mp b
    apply u0; linear_combination a-2*b0
  · apply u1; linear_combination b-a

/-- The order is the three coordinate points, followed by (1,±1,±1). -/
def point (i : Fin 7) : ℤ × ℤ × ℤ :=
  ![(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)] i

def line (j : Fin 9) (i : Fin 7) : ℤ :=
  let (x,y,z) := point i
  ![x,y,z,y+z,z+x,x+y,y-z,z-x,x-y] j

def normal (i : Fin 9) : ℤ × ℤ × ℤ :=
  ![(1,0,0),(0,1,0),(0,0,1),(0,1,1),(1,0,1),(1,1,0),(0,1,-1),(-1,0,1),(1,-1,0)] i

def det (a b c : ℤ × ℤ × ℤ) :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)

/-- Every concurrent triple of arrangement lines is accounted for at one
of the seven centres. The intersections are computed over the integers. -/
theorem triple_centres : ∀ i j k : Fin 9, i<j → j<k →
    (det (normal i) (normal j) (normal k)=0 ↔
      ∃ s : Fin 7, line i s=0 ∧ line j s=0 ∧ line k s=0) := by decide

def negWeight (a : Fin 3) : ℕ := (3-a.val)%3
def weight (a b c d : Fin 3) (j : Fin 9) : ℕ :=
  ![negWeight a,negWeight b,negWeight c,a.val,b.val,c.val,d.val,d.val,d.val] j
def bundle (a b c d : Fin 3) : ℕ :=
  (if a=0 then 0 else 1)+(if b=0 then 0 else 1)+(if c=0 then 0 else 1)+d.val
def mass (a b c d : Fin 3) (i : Fin 7) : ℕ :=
  ![negWeight b+negWeight c+a.val+d.val,negWeight a+negWeight c+b.val+d.val,
    negWeight a+negWeight b+c.val+d.val,3*d.val,a.val+b.val+d.val,
    a.val+c.val+d.val,b.val+c.val+d.val] i

theorem weight_degree : ∀ a b c d : Fin 3,
    ∑ j : Fin 9, weight a b c d j = 3*bundle a b c d := by decide

set_option maxHeartbeats 1500000 in
theorem point_masses : ∀ (a b c d : Fin 3) (i : Fin 7),
    ∑ j : Fin 9,(if line j i=0 then weight a b c d j else 0) = mass a b c d i := by decide

def mark (a b c d : Fin 3) (i : Fin 7) : Bool := decide (6 ≤ mass a b c d i)
def low (a b c d : Fin 3) : Bool := a==0 && b==0 && c==0 && d==2
def high (a b c d : Fin 3) : Bool := a==2 && b==2 && c==2 && d==2
def retained (a b c d : Fin 3) (i : Fin 7) : Bool :=
  mark a b c d i && !(low a b c d && i==3) && !(high a b c d && i==6)

/-- Sections of degrees zero, one and two. Smaller degrees have no sections. -/
def sectionValue (n : ℕ) (j k : Fin 9) (i : Fin 7) : ℤ :=
  if n=3 then 1 else if n=4 then line j i else if n=5 then line j i*line k i else 0

set_option maxHeartbeats 3000000 in
theorem separators : ∀ (a b c d : Fin 3) (i : Fin 7), retained a b c d i=true →
    ∃ j k : Fin 9, sectionValue (bundle a b c d) j k i≠0 ∧
      ∀ h : Fin 7, retained a b c d h=true → h≠i → sectionValue (bundle a b c d) j k h=0 := by
  decide

theorem exceptional_rows : bundle 0 0 0 2=2 ∧ bundle 2 2 2 2=5 ∧
    (∀ i : Fin 7,mark 0 0 0 2 i=true ↔ i=3) ∧ (∀ i : Fin 7,mark 2 2 2 2 i=true) ∧
    (∀ a b c d : Fin 3, low a b c d = true ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=2) ∧
    (∀ a b c d : Fin 3, high a b c d = true ↔ a=2 ∧ b=2 ∧ c=2 ∧ d=2) := by decide

def counted (s : Fin 7 → Bool) := (Finset.univ.filter fun i => s i=true).card

def expected (a b c d : Fin 3) : ℕ := if low a b c d || high a b c d then 1 else 0

def ambientDim (n : ℕ) : ℕ := if n<3 then 0 else (n-1).choose 2

theorem row_budgets : ∀ a b c d : Fin 3,
    counted (retained a b c d)+expected a b c d=counted (mark a b c d) ∧
    (expected a b c d=0 ∨ ambientDim (bundle a b c d)=counted (retained a b c d)) := by decide

/-- The geometric input is the character-eigensheaf formula after blowup.
The linear algebra inputs are the usual source/target dimension bounds and
interpolation of retained evaluation rows from their explicit separators. -/
theorem irregularity_two (q : ℕ) (rank : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ)
    (eigensheaf : q=∑ a,∑ b,∑ c,∑ d,(counted (mark a b c d)-rank a b c d))
    (dimension : ∀ a b c d, rank a b c d ≤ counted (mark a b c d) ∧
      rank a b c d ≤ ambientDim (bundle a b c d))
    (separate : ∀ a b c d, (∀ i,retained a b c d i=true →
      ∃ j k : Fin 9, sectionValue (bundle a b c d) j k i≠0 ∧
        ∀ h : Fin 7, retained a b c d h=true → h≠i → sectionValue (bundle a b c d) j k h=0) →
      counted (retained a b c d) ≤ rank a b c d) : q=2 := by
  have row (a b c d : Fin 3) : counted (mark a b c d)-rank a b c d=expected a b c d := by
    obtain ⟨eq,h⟩ := row_budgets a b c d
    obtain ⟨upper,ambient⟩ := dimension a b c d
    have lower := separate a b c d (separators a b c d)
    rcases h with z|z <;> omega
  calc
    q = ∑ a,∑ b,∑ c,∑ d,expected a b c d := by
      rw [eigensheaf]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      exact row a b c d
    _ = 2 := by decide

theorem interpolation {I : Type*} [Fintype I] (v : I → I → ℚ) (nz : ∀ i,v i i≠0)
    (zeros : ∀ j i,j≠i → v j i=0) (b : I → ℚ) (i : I) :
    ∑ j, (b j/v j j)*v j i=b i := by
  classical
  rw [Finset.sum_eq_single i]
  · exact div_mul_cancel₀ _ (nz i)
  · intro j _ ne; rw [zeros j i ne,mul_zero]
  · simp

/-- Over the cube-splitting field, the residual order-three scalar fixes no
nonzero homomorphism to a constant target if its minimal polynomial is Φ₃.
This also works on the three conjugate constant factors simultaneously. -/
theorem no_fixed_hom {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (sigma : V →+ V) (x : V) (cyclo : sigma (sigma x)+sigma x+x=0) (fixed : sigma x=x) : x=0 := by
  rw [fixed,fixed] at cyclo
  have h : (3:ℤ) • x=0 := by convert cyclo using 1; module
  exact (smul_eq_zero.mp h).resolve_left (by decide)

#print axioms barycentric
#print axioms score_equation
#print axioms aligned_delta
#print axioms raw_scale
#print axioms grid_scale
#print axioms aligned_class
#print axioms aligned_grid_class
#print axioms finite_gap_menu
#print axioms frame_marks
#print axioms twist_forms
#print axioms pencil_products
#print axioms pencils_independent
#print axioms pencil_no_base
#print axioms weight_degree
#print axioms triple_centres
#print axioms point_masses
#print axioms separators
#print axioms exceptional_rows
#print axioms row_budgets
#print axioms irregularity_two
#print axioms interpolation
#print axioms no_fixed_hom
end OMA.SemiMagicCubes.WholeSquareParityTieAlbanese
