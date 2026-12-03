import WholeSquareScoreDoubleBranch
import WholeSquareTwistMenuDescent

/-! The sign character of the two Vandermondes on the full nine-root cover. -/
namespace OMA.SemiMagicCubes.WholeSquareVandermondeCover

def vand {K : Type*} [CommRing K] (a b c : K) := (b-a)*(c-a)*(c-b)
def shape (x : ℚ) := x*(1-x)

theorem span_factor (a s x : ℚ) :
    vand a (a+s*x) (a+s)=s^3*shape x := by unfold vand shape; ring

theorem product_chart (a b s t x y : ℚ) :
    vand a (a+s*x) (a+s)*vand b (b+t*y) (b+t) =
      (s*t)^2*(s*t*shape x*shape y) := by rw [span_factor,span_factor]; ring

/-- After setting one span to one, the relative span is a rational function
of the signed square root and the two normalized shapes. -/
theorem relative_span {t x y D w : ℚ} (tn : t≠0) (xn : shape x≠0) (yn : shape y≠0)
    (eq : t^3*shape x*shape y=D*w^2) :
    t=D*(w/t)^2/(shape x*shape y) := by
  field_simp [tn,xn,yn]
  linear_combination eq

theorem split_twist {p q D h : ℚ} (pn : p≠0) (eq : p*q=D*h^2) :
    q=D*p*(h/p)^2 := by field_simp [pn]; linear_combination eq

theorem local_axes (x y t D : ℚ) :
    let a := t*shape y
    let b := D*t*shape x
    (a^3*shape x)*(b^3*shape y)=D*(D*t^3*(shape x*shape y)^2)^2 := by
  dsimp only; ring

open WholeSquareScoreDoubleBranch (invariant invariant_at_pivot odd_pivot)

def orient (x : ℚ) := x*(1-x^3)
def numerator (k s : ℤ) := k*(s^3-k^3)

theorem even_product {k u v p q r : ℤ} (pr : k*u*v=p*q*r)
    (cu : k^3+u^3+v^3=p^3+q^3+r^3) :
    numerator k p*numerator k q*numerator k r=k^6*invariant k u v p q r := by
  unfold numerator
  linear_combination -k^3*invariant_at_pivot pr cu

theorem odd_product {k u v p q r : ℤ} (pr : k*u*v=p*q*r)
    (cu : k^3+u^3+v^3=p^3+q^3+r^3) :
    numerator r k*numerator r u*numerator r v= -r^6*invariant k u v p q r := by
  unfold numerator
  linear_combination r^3*odd_pivot pr cu

theorem orientation (e o : ℚ) (on' : o≠0) :
    orient (e/o)*o^4=e*(o^3-e^3) := by
  unfold orient; field_simp [on']

theorem cell_support (e x m h v : ℚ) (ee : e=x*m) :
    e*(x^3*h*v)=x^4*(m*h*v) := by rw [ee]; ring

theorem reciprocal {x : ℚ} (xn : x≠0) : orient x= -x^5*orient (1/x) := by
  unfold orient; field_simp [xn]; ring

theorem two_marks {x a b u v : ℚ} (xn : x≠0) (bn : b≠0) (vn : v≠0)
    (p : orient x=a*u^2) (q : orient (1/x)=b*v^2) :
    x= (-a/b)*(u/(v*x^2))^2 := by
  have E := reciprocal xn
  rw [p,q] at E
  field_simp [bn,vn,xn]
  linear_combination E

theorem sextic_mark {x c t a u : ℚ} (tn : t≠0) (xx : x=c*t^2) (p : orient x=a*u^2) :
    a*(u/t)^2=c*(1-c^3*t^6) := by
  dsimp [orient] at p
  subst x
  field_simp [tn]
  linear_combination -p

/-- The nonpivot cell valuations already force the three exponents on an
even matching to agree. Applied on each disjoint matching this leaves only
the three copies of the Vandermonde character. -/
theorem matching_parity (a b c : ZMod 2) (h : a+c=0) (j : a+b=0) :
    a=b ∧ b=c := by
  revert a b c
  decide

/-- A rank-one cocycle is a coboundary if it is killed on generators by
commuting subgroups and their meridians. The geometric generators and
commutations of the two colored triangles are supplied by the braid group. -/
theorem sign_cocycle {G : Type*} [Group G] (q : G →* ℂ) (c : G → ℂ)
    (law : ∀ g h,c (g*h)=c g+q g*c h)
    (A M : Set G) (anchor : G) (active : q anchor≠1)
    (central : ∀ x∈A,Commute x anchor)
    (witness : ∀ x∈M,∃ z∈Subgroup.closure A,q z≠1 ∧ Commute x z)
    (gen : Subgroup.closure (A∪M)=⊤) :
    ∃ t : ℂ, ∀ g,c g=(1-q g)*t := by
  let t := c anchor/(1-q anchor)
  let n := fun g => c g-(1-q g)*t
  have coc (g h : G) : n (g*h)=n g+q g*n h := by dsimp [n]; rw [law,map_mul]; ring
  have one : n 1=0 := by
    have e := coc 1 1
    simp only [one_mul,map_one] at e
    linear_combination -e
  have nz (g : G) : q g≠0 := by
    intro e
    have v := q.map_mul g g⁻¹
    simp [e] at v
  let Z : Subgroup G := {
    carrier := {g | n g=0}
    one_mem' := one
    mul_mem' := by intro g h eg eh; change n (g*h)=0; rw [coc,eg,eh]; ring
    inv_mem' := by
      intro g eg; change n g⁻¹=0
      have e := coc g g⁻¹
      rw [mul_inv_cancel,one,show n g=0 from eg,zero_add] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (nz g) }
  have pass {g h : G} (co : Commute g h) (hh : n h=0) (qh : q h≠1) : n g=0 := by
    have e := congrArg n co.eq
    rw [coc g h,coc h g,hh] at e
    have z : (1-q h)*n g=0 := by linear_combination e
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr qh.symm)
  have nr : n anchor=0 := by
    dsimp [n,t]; field_simp [sub_ne_zero.mpr active.symm]; ring
  have az : A⊆Z := fun x hx => pass (central x hx) nr active
  have ac : Subgroup.closure A≤Z := (Subgroup.closure_le Z).mpr az
  have union : A∪M⊆Z := by
    rintro x (ha|hm)
    · exact az ha
    · obtain ⟨z,hz,qs,co⟩ := witness x hm
      exact pass co (ac hz) qs
  have top_le : Subgroup.closure (A∪M)≤Z := (Subgroup.closure_le Z).mpr union
  rw [gen] at top_le
  refine ⟨t, fun g => ?_⟩
  have good : n g=0 := top_le (Subgroup.mem_top g)
  exact sub_eq_zero.mp good

/-- Reconstruct the projective profile from three marks in the first
row and a single mark in the second row. -/
theorem recover_two_pivots {k u v p q r : ℚ} (kn : k≠0) (un : u≠0) (pn : p≠0)
    (prod : k*u*v=p*q*r) :
    (u/p)/(k/p)=u/k ∧ 1/((u/p)*(k/q)*(k/r))=v/k := by
  constructor
  · field_simp
  · field_simp
    linear_combination -prod

def orderSet (n : ℤ) := n = -1 ∨ n = 0 ∨ n = 2

theorem unique_difference {a b c d : ℤ} (ab : a≠b)
    (ac : orderSet (a-c)) (ad : orderSet (a-d)) (bc : orderSet (b-c)) (bd : orderSet (b-d)) :
    c=d := by unfold orderSet at *; omega

def noSinglePole (a b c : ℤ) :=
  ¬ (a<0 ∧ a<b ∧ a<c) ∧ ¬ (b<0 ∧ b<a ∧ b<c) ∧ ¬ (c<0 ∧ c<a ∧ c<b)

theorem row_contacts {a b c : ℤ} (ab : a≠b) (sum : a+b+c=0)
    (oa : orderSet a) (ob : orderSet b) (balance : noSinglePole a b c) :
    (a=2 ∧ b= -1 ∧ c= -1) ∨ (a= -1 ∧ b=2 ∧ c= -1) := by
  unfold orderSet at oa ob
  unfold noSinglePole at balance
  omega

/-- Equal leading coefficients at a zero and a pole, with their two
possible signs, force equal sixth powers of the analytic multipliers. -/
theorem matched_slopes {a b c d : ℂ} (an : a≠0) (bn : b≠0)
    (zero : (a^2*b)^2=(c^2*d)^2) (pole : (b^2*a)^2=(d^2*c)^2) :
    a^6=c^6 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 bn) an))
  linear_combination ((a^2*b)^2+(c^2*d)^2)*zero-c^6*pole

theorem split_axes (s t d D h j : ℚ) :
    let a := d*shape s*h^2
    let b := D*d*shape t*j^2
    a^3*shape s=d*(d*(shape s)^2*h^3)^2 ∧
    b^3*shape t=D*d*(D*d*(shape t)^2*j^3)^2 := by dsimp only; constructor <;> ring

/-- The extra square root after normalizing the pivot difference under
a Möbius map of pole w. The ratio has two places of odd order. -/
theorem mobius_row {a b c t w : ℚ} (an : a≠w) (bn : b≠w) (cn : c≠w) :
    let l := (a-w)*(t-w)
    let change := fun z : ℚ => -l/(z-w)
    vand (change a) (change b) (change c) =
      vand a b c*((a-w)*(t-w))*(l/((a-w)*(b-w)*(c-w)))^2 := by
  dsimp only [vand]
  field_simp [sub_ne_zero.mpr an,sub_ne_zero.mpr bn,sub_ne_zero.mpr cn]
  ring

theorem split_genus : 2*190-2=2*(2*82-2)+2*27 := by norm_num

theorem height_cost {I D J N B : ℤ} (sign : I=D*J^2) (lower : 27*N^3<4*I)
    (cap : I<N^6) (cmp : B≤2*N) : 27*B^3<32*D*J^2 ∧ D*J^2<N^6 := by
  have pow := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone cmp
  constructor
  · nlinarith only [sign,lower,pow]
  · simpa only [←sign] using cap

/-- With one projective rectangle fixed, the transverse rectangle
complement has simple zeros along either free consecutive gap. -/
theorem corner_gap (a b c d h : ℚ) :
    (c+d-a)*(b+h-a)-(b+d-a)*(c+h-a)=(c-b)*(h-d) := by ring

/-- All four fixed rational root-function heights collapse if a constant
ratio between the two marked pivots pins each elliptic coordinate. -/
theorem same_ratio_curve {c x y u v : ℚ} (h : x=c*y)
    (fx : u^2=orient x) (fy : v^2=orient y) :
    u^2=c*y*(1-c^3*y^3) ∧ v^2=y*(1-y^3) := by
  constructor
  · rw [fx,h,orient]; ring
  · exact fy

theorem sixth_rotation {a c : ℂ} (cn : c≠0) (h : a^6=c^6) :
    (a/c)^6=1 := by rw [div_pow,h,div_self (pow_ne_zero 6 cn)]

theorem signed_j0 {x y d : ℚ} (xn : x≠0) (eq : d*y^2=orient x) :
    d*(y/x^2)^2=(1/x)^3-1 := by
  field_simp [xn]
  dsimp [orient] at eq
  linear_combination eq

theorem genus_values : 2*4-2=4*(-2:ℤ)+7*2 ∧ 2*2-2=2*(-2:ℤ)+6 := by norm_num

def twistAt (d x : ℚ) := ∃ y : ℚ, orient x=d*y^2
abbrev Rows := Fin 2 → Fin 3 → ℚ
abbrev Four := Fin 2 → Fin 2 → ℚ
def addThird (D : ℚ) (c : Four) : Rows := fun i =>
  ![c i 0,c i 1,D/(c i 0*c i 1)]

theorem finish_row {a b c d j k : ℚ} (an : orient a≠0) (bn : orient b≠0)
    (pa : twistAt j a) (pb : twistAt k b)
    (pr : ∃ h : ℚ, orient a*orient b*orient c=d*h^2) :
    twistAt (d/(j*k)) c := by
  obtain ⟨y,ey⟩ := pa
  obtain ⟨z,ez⟩ := pb
  obtain ⟨h,hh⟩ := pr
  rw [ey] at an hh
  rw [ez] at bn hh
  have jn : j≠0 := (mul_ne_zero_iff.mp an).1
  have kn : k≠0 := (mul_ne_zero_iff.mp bn).1
  have yn : y≠0 := by intro e; simp [e] at an
  have zn : z≠0 := by intro e; simp [e] at bn
  refine ⟨h/(y*z),?_⟩
  field_simp [jn,kn,yn,zn]
  linear_combination hh

/-- Fixed-six Mordell–Lang input and fixed-profile fibre input are explicit.
The four coefficient choices may be correlated. -/
theorem finite_four {G : Type*} (P : Set G) (marks : G → Rows) (D : ℚ)
    (menu : Set Four) (fm : menu.Finite)
    (profile : ∀ q : Rows, {g∈P | marks g=q}.Finite)
    (full : ∀ c∈menu, {q∈marks '' P | ∀ i j,twistAt (addThird D c i j) (q i j)}.Finite)
    (non : ∀ g∈P,∀ i j,orient (marks g i j)≠0)
    (cover : ∀ g∈P, ∃ c∈menu,∀ i, twistAt (c i 0) (marks g i 0) ∧
        twistAt (c i 1) (marks g i 1))
    (product : ∀ g∈P,∀ i, ∃ h : ℚ,
        orient (marks g i 0)*orient (marks g i 1)*orient (marks g i 2)=D*h^2) :
    P.Finite := by
  let sets := fun c : Four => {q∈marks '' P | ∀ i j,twistAt (addThird D c i j) (q i j)}
  have middle : (marks '' P).Finite := by
    have finiteSets : (⋃ c∈menu, sets c).Finite := fm.biUnion (fun c hc => full c hc)
    apply finiteSets.subset
    rintro q ⟨g,hg,rfl⟩
    obtain ⟨c,hc,cc⟩ := cover g hg
    refine Set.mem_iUnion₂.mpr ⟨c,hc,⟨g,hg,rfl⟩,fun i j => ?_⟩
    fin_cases j
    · exact (cc i).1
    · exact (cc i).2
    · exact finish_row (non g hg i 0) (non g hg i 1) (cc i).1 (cc i).2 (product g hg i)
  apply (middle.biUnion (fun q _ => profile q)).subset
  intro g hg
  exact Set.mem_iUnion₂.mpr ⟨marks g,⟨g,hg,rfl⟩,hg,rfl⟩

#print axioms finish_row
#print axioms finite_four
#print axioms corner_gap
#print axioms same_ratio_curve
#print axioms sixth_rotation
#print axioms signed_j0
#print axioms genus_values
#print axioms recover_two_pivots
#print axioms unique_difference
#print axioms row_contacts
#print axioms matched_slopes
#print axioms split_axes
#print axioms mobius_row
#print axioms split_genus
#print axioms height_cost
#print axioms span_factor
#print axioms product_chart
#print axioms relative_span
#print axioms split_twist
#print axioms local_axes
#print axioms even_product
#print axioms odd_product
#print axioms orientation
#print axioms cell_support
#print axioms reciprocal
#print axioms two_marks
#print axioms sextic_mark
#print axioms matching_parity
#print axioms sign_cocycle
end OMA.SemiMagicCubes.WholeSquareVandermondeCover
