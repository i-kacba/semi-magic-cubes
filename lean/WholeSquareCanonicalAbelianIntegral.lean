import WholeSquareCanonicalPrimitive

/-! Divisibility and the exact ample-section budget for a fixed rectangle.
Geometric application of integral Faltings is in the accompanying note. -/
namespace OMA.SemiMagicCubes.WholeSquareCanonicalAbelianIntegral

open ResearchClaims PrimitiveRoots WholeSquareCanonicalPrimitive

theorem corner_multiple {g : Grid ℤ} (pos : ∀ i j, 0<g i j) (pr : Primitive g)
    {G M S : ℤ} (gp : 0<G) (bd : Budget g G M)
    (corner : ∀ i j : Fin 3, i≠2 → j≠2 → g i j∣S) : G∣S := by
  apply primitive_cancel pr pos gp
  intro i j
  have pair : ∀ i j : Fin 3, ∃ k l : Fin 3, k≠2 ∧ l≠2 ∧ i≠k ∧ j≠l := by decide
  obtain ⟨k,l,kr,lc,ik,jl⟩ := pair i j
  obtain ⟨z,ez⟩ := corner k l kr lc
  apply ((bd i j k l ik jl).1).trans
  exact ⟨z,by rw [ez]; ring⟩

def gcd3 (s x y : ℤ) : ℤ := Int.gcd (Int.gcd s x : ℤ) y

private theorem combination (s x y : ℤ) : ∃ a b c : ℤ, gcd3 s x y=a*s+b*x+c*y := by
  let h : ℤ := Int.gcd s x
  refine ⟨Int.gcdA h y*Int.gcdA s x,Int.gcdA h y*Int.gcdB s x,Int.gcdB h y,?_⟩
  have e : h=s*Int.gcdA s x+x*Int.gcdB s x := Int.gcd_eq_gcd_ab s x
  calc gcd3 s x y=h*Int.gcdA h y+y*Int.gcdB h y := Int.gcd_eq_gcd_ab h y
       _ = _ := by linear_combination Int.gcdA h y*e

private theorem scaled_gcd {G L s x y : ℤ} (s0 : G∣L*s) (x0 : G∣L*x) (y0 : G∣L*y) :
    G∣L*gcd3 s x y := by
  obtain ⟨a,b,c,eq⟩ := combination s x y
  obtain ⟨u,eu⟩ := s0
  obtain ⟨v,ev⟩ := x0
  obtain ⟨w,ew⟩ := y0
  refine ⟨a*u+b*v+c*w,?_⟩
  rw [eq]
  linear_combination a*eu + b*ev + c*ew

private theorem multiply {G x y : ℤ} (t : ℤ) (dv : G∣x*y) : G∣t*(x*y) := by
  obtain ⟨k,e⟩ := dv
  exact ⟨t*k,by linear_combination t*e⟩

theorem exterior_gcd {g : Grid ℤ} {s L G M : ℤ} (bd : Budget g G M) (ds : G∣s*L) :
    G∣L*gcd3 s (g 2 0) (g 2 1)*gcd3 s (g 0 2) (g 1 2) := by
  have axis (i : Fin 3) (hi : i≠2) : G∣L*gcd3 s (g 2 0) (g 2 1)*g i 2 := by
    have v := scaled_gcd (G:=G) (L:=L*g i 2) (s:=s) (x:=g 2 0) (y:=g 2 1)
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using multiply (g i 2) ds)
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using multiply L (bd 2 0 i 2 hi.symm (by decide)).1)
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using multiply L (bd 2 1 i 2 hi.symm (by decide)).1)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using v
  exact scaled_gcd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using multiply (gcd3 s (g 2 0) (g 2 1)) ds)
    (axis 0 (by decide)) (axis 1 (by decide))

/-- The section of O(3,3) on two projective Fermat curves. -/
def branchValue (a X U H J : ℤ) := X^3*J^3+U^3*H^3-a^3*H^3*J^3

theorem branch_identity {a s e x u h j X U H J : ℤ}
    (add : e^3+(a*s)^3=x^3+u^3) (xx : h*X=x) (uu : j*U=u)
    (hh : h*H=s) (jj : j*J=s) :
    branchValue a X U H J*(h*j)^3=(e*s)^3 := by
  unfold branchValue
  calc _ = (h*X)^3*(j*J)^3+(j*U)^3*(h*H)^3-a^3*(h*H)^3*(j*J)^3 := by ring
       _ = _ := by rw [xx,uu,hh,jj]; linear_combination -s^3*add

/-- G | sL and G | Lhj turn the bound on s²bce/G² into an absolute
bound for the cube root of the primitive integral ample section. -/
theorem integral_section_budget {F h j s e G L b c B : ℤ} (hp : 0<h) (jp : 0<j)
    (sp : 0<s) (ep : 0<e) (gp : 0<G) (lp : 0<L) (bp : 0<b) (cp : 0<c)
    (dK : G∣s*L) (dJ : G∣L*h*j) (eq : F*(h*j)^3=(e*s)^3)
    (bound : s^2*b*c*e≤B*G^2) : ∃ n : ℤ, 0<n ∧ F=n^3 ∧ n*b*c≤B*L^2 := by
  obtain ⟨K,k⟩ := dK
  obtain ⟨J,t⟩ := dJ
  have kp : 0<K := pos_of_mul_pos_right (k ▸ mul_pos sp lp) gp.le
  have tp : 0<J := pos_of_mul_pos_right (t ▸ mul_pos (mul_pos lp hp) jp) gp.le
  have hj := mul_pos hp jp
  obtain ⟨n,en⟩ := (Int.pow_dvd_pow_iff (show (3:ℕ)≠0 by decide)).mp
    (show (h*j)^3 ∣ (e*s)^3 from ⟨F,eq.symm.trans (mul_comm _ _)⟩)
  have np := pos_of_mul_pos_right (en ▸ mul_pos ep sp) hj.le
  have fe : F=n^3 := by
    apply mul_right_cancel₀ (pow_pos hj 3).ne'
    calc F*(h*j)^3=(e*s)^3 := eq
         _ = n^3*(h*j)^3 := by rw [en]; ring
  have crossEq : n*J=e*K := by
    apply mul_left_cancel₀ gp.ne'
    calc G*(n*J) = n*(G*J) := by ring
         _ = n*(L*h*j) := by rw [t]
         _ = (h*j*n)*L := by ring
         _ = e*(s*L) := by rw [←en]; ring
         _ = G*(e*K) := by rw [k]; ring
  have lim : e*K^2*b*c ≤ B*L^2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos gp)).mp
    calc G^2*(e*K^2*b*c) = e*(G*K)^2*b*c := by ring
         _ = L^2*(s^2*b*c*e) := by rw [←k]; ring
         _ ≤ L^2*(B*G^2) := mul_le_mul_of_nonneg_left bound (sq_nonneg L)
         _ = _ := by ring
  have n_le : n≤e*K := by
    rw [←crossEq]
    nlinarith only [mul_nonneg np.le (show 0≤J-1 by omega)]
  have ke : K≤K^2 := by nlinarith only [kp,sq_nonneg (K-1)]
  refine ⟨n,np,fe,?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (n_le.trans (mul_le_mul_of_nonneg_left ke ep.le)) bp.le) cp.le).trans lim

private theorem triple_dvds (s x y : ℤ) :
    gcd3 s x y∣s ∧ gcd3 s x y∣x ∧ gcd3 s x y∣y := by
  have dz : gcd3 s x y∣(Int.gcd s x:ℤ) := Int.gcd_dvd_left _ _
  exact ⟨dz.trans (Int.gcd_dvd_left _ _),dz.trans (Int.gcd_dvd_right _ _),Int.gcd_dvd_right _ _⟩

private theorem triple_pos {s : ℤ} (x y : ℤ) (sp : 0<s) : 0<gcd3 s x y := by
  have p := Int.gcd_pos_of_ne_zero_left x sp.ne'
  unfold gcd3
  exact_mod_cast Int.gcd_pos_of_ne_zero_left y (show (Int.gcd s x:ℤ)≠0 by exact_mod_cast p.ne')

/-- The projective heights here use the actual primitive triples on the two
elliptic curves. Any reordered positive chart with this chosen inversion is
allowed. The common multiple of its four corner roots can be their lcm. -/
theorem grid_section {g : Grid ℤ} (pos : ∀ i j, 0<g i j) (pr : Primitive g)
    {G M a b c s L B : ℤ} (gp : 0<G) (bd : Budget g G M)
    (sp : 0<s) (lp : 0<L) (bp : 0<b) (cp : 0<c)
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c)
    (corners : ∀ i j : Fin 3, i≠2 → j≠2 → g i j∣s*L)
    (last : (g 2 2)^3+(g 0 0)^3=(g 2 0)^3+(g 0 2)^3)
    (cap : g 0 1*g 1 0*g 2 2≤B*G^2) :
    let h := gcd3 s (g 2 0) (g 2 1)
    let j := gcd3 s (g 0 2) (g 1 2)
    ∃ n : ℤ, 0<n ∧ branchValue a (g 2 0/h) (g 0 2/j) (s/h) (s/j)=n^3 ∧ n*b*c≤B*L^2 := by
  dsimp only
  let h := gcd3 s (g 2 0) (g 2 1)
  let j := gcd3 s (g 0 2) (g 1 2)
  have hp := triple_pos (g 2 0) (g 2 1) sp
  have jp := triple_pos (g 0 2) (g 1 2) sp
  obtain ⟨hs,hx,_⟩ := triple_dvds s (g 2 0) (g 2 1)
  obtain ⟨js,ju,_⟩ := triple_dvds s (g 0 2) (g 1 2)
  have canc {v z : ℤ} (d : v∣z) : v*(z/v)=z := by rw [mul_comm,Int.ediv_mul_cancel d]
  have e := branch_identity (a:=a) (s:=s) (e:=g 2 2) (x:=g 2 0) (u:=g 0 2)
    (h:=h) (j:=j) (by simpa only [sa,mul_comm s a] using last)
    (canc hx) (canc ju) (canc hs) (canc js)
  have dK := corner_multiple pos pr gp bd corners
  exact integral_section_budget hp jp sp (pos 2 2) gp lp bp cp dK (exterior_gcd bd dK) e
    (by rw [sb,sc] at cap; linear_combination cap)

/-- If one diagonal rectangle avoids scale separation, a bound for the
identity product transfers to its adjacent transposition with factor C. -/
theorem balanced_identity {a b c d e C B G : ℤ} (ap : 0≤a) (bp : 0≤b) (cp : 0≤c)
    (ep : 0≤e) (boundC : 0≤C) (bd : b≤d) (cd : c≤d) (balance : min b c≤C*a)
    (cap : a*d*e≤B*G^2) : b*c*e≤(C*B)*G^2 := by
  have cmp : b*c≤(C*a)*d := by
    rcases le_total b c with bc|cb
    · rw [min_eq_left bc] at balance
      exact mul_le_mul balance cd cp (mul_nonneg boundC ap)
    · rw [min_eq_right cb] at balance
      rw [mul_comm b c]
      exact mul_le_mul balance bd bp (mul_nonneg boundC ap)
  calc b*c*e ≤ ((C*a)*d)*e := mul_le_mul_of_nonneg_right cmp ep
       _ = C*(a*d*e) := by ring
       _ ≤ C*(B*G^2) := mul_le_mul_of_nonneg_left cap boundC
       _ = _ := by ring

abbrev PairCoordinates := (ℚ×ℚ)×(ℚ×ℚ)

def ellipticPairs (a b c Hmax : ℤ) : Set PairCoordinates := {p |
  ∃ X Y U V H J : ℤ, 0<H ∧ 0<J ∧
    Y^3-X^3=(b^3-a^3)*H^3 ∧ V^3-U^3=(c^3-a^3)*J^3 ∧
    0<branchValue a X U H J ∧ branchValue a X U H J≤Hmax ∧
    p=(((X:ℚ)/H,(Y:ℚ)/H),((U:ℚ)/J,(V:ℚ)/J))}

/-- External theorem on integral points of the complement of an ample
divisor in an abelian variety. Bounded positive section values select a
fixed S. Nonprimitive integral triples only enlarge the section value. -/
def AbelianIntegralFiniteness : Prop := ∀ a b c Hmax : ℤ, 0<a → a<b → a<c →
  (ellipticPairs a b c Hmax).Finite

def exterior (q : Grid ℚ) : PairCoordinates := ((q 2 0,q 2 1),(q 0 2,q 1 2))

def fixedChart (a b c d Hmax : ℤ) : Set (Grid ℚ) := {q | q 0 0=a ∧ q 0 1=b ∧
  q 1 0=c ∧ q 1 1=d ∧ (q 2 2)^3+(q 0 0)^3=(q 2 0)^3+(q 0 2)^3 ∧
  exterior q ∈ ellipticPairs a b c Hmax}

theorem finite_fixed_chart (faltings : AbelianIntegralFiniteness)
    {a b c : ℤ} (d Hmax : ℤ) (ap : 0<a) (ab : a<b) (ac : a<c) :
    (fixedChart a b c d Hmax).Finite := by
  apply Set.Finite.of_injOn (f:=exterior) (ht:=faltings a b c Hmax ap ab ac)
  · intro q hq
    exact hq.2.2.2.2.2
  · rintro q ⟨qa,qb,qc,qd,qe,_⟩ t ⟨ta,tb,tc,td,te,_⟩ eq
    have e20 : q 2 0=t 2 0 := congrArg (fun z => z.1.1) eq
    have e21 : q 2 1=t 2 1 := congrArg (fun z => z.1.2) eq
    have e02 : q 0 2=t 0 2 := congrArg (fun z => z.2.1) eq
    have e12 : q 1 2=t 1 2 := congrArg (fun z => z.2.2) eq
    have e22 : q 2 2=t 2 2 := by
      apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      rw [e20,e02,qa] at qe
      rw [ta] at te
      linarith only [qe,te]
    funext i j
    fin_cases i <;> fin_cases j <;> first
      | exact qa.trans ta.symm | exact qb.trans tb.symm | exact qc.trans tc.symm
      | exact qd.trans td.symm | exact e20 | exact e21 | exact e02 | exact e12 | exact e22

/-- A bounded inversion score places the normalized *given grid* in the
fixed chart to which the external integral-points theorem applies. -/
theorem grid_to_fixed_chart {g : Grid ℤ} (pos : ∀ i j, 0<g i j) (pr : Primitive g)
    {G M a b c d s L B : ℤ} (gp : 0<G) (bd : Budget g G M)
    (sp : 0<s) (lp : 0<L) (bp : 0<b) (cp : 0<c)
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (corners : ∀ i j : Fin 3, i≠2 → j≠2 → g i j∣s*L)
    (row : (g 2 1)^3-(g 2 0)^3=(b^3-a^3)*s^3)
    (col : (g 1 2)^3-(g 0 2)^3=(c^3-a^3)*s^3)
    (last : (g 2 2)^3+(g 0 0)^3=(g 2 0)^3+(g 0 2)^3)
    (cap : g 0 1*g 1 0*g 2 2≤B*G^2) :
    (fun i j => (g i j:ℚ)/s) ∈ fixedChart a b c d ((B*L^2)^3) := by
  let h := gcd3 s (g 2 0) (g 2 1)
  let j := gcd3 s (g 0 2) (g 1 2)
  have hp := triple_pos (g 2 0) (g 2 1) sp
  have jp := triple_pos (g 0 2) (g 1 2) sp
  obtain ⟨hs,hx,hy⟩ := triple_dvds s (g 2 0) (g 2 1)
  obtain ⟨js,ju,jv⟩ := triple_dvds s (g 0 2) (g 1 2)
  obtain ⟨n,np,fe,lim⟩ := grid_section pos pr gp bd sp lp bp cp sa sb sc corners last cap
  have sn : (s:ℚ)≠0 := by exact_mod_cast sp.ne'
  have axial {t v : ℤ} (eq : v=s*t) : (v:ℚ)/s=t := by
    apply (div_eq_iff sn).mpr
    exact_mod_cast eq.trans (mul_comm s t)
  refine ⟨axial sa,axial sb,axial sc,axial sd,?_,?_⟩
  · simp only [div_pow,←add_div]
    exact congrArg (fun z : ℚ => z/(s:ℚ)^3) (by exact_mod_cast last)
  have clear {u x : ℤ} (dx : u∣x) : u*(x/u)=x := by rw [mul_comm,Int.ediv_mul_cancel dx]
  have part {u x : ℤ} (up : 0<u) (ds : u∣s) (dx : u∣x) :
      (x:ℚ)/s=((x/u:ℤ):ℚ)/(s/u:ℤ) := by
    have sn' := Int.ediv_pos_of_pos_of_dvd sp up.le ds
    apply (div_eq_div_iff sn (by exact_mod_cast sn'.ne')).mpr
    have eq : x*(s/u)=(x/u)*s := by linear_combination (x/u)*(clear ds) - (s/u)*(clear dx)
    exact_mod_cast eq
  have diff {u x y z : ℤ} (up : 0<u) (ds : u∣s) (dx : u∣x) (dy : u∣y)
      (e : y^3-x^3=(z^3-a^3)*s^3) :
      (y/u)^3-(x/u)^3=(z^3-a^3)*(s/u)^3 := by
    apply mul_left_cancel₀ (pow_pos up 3).ne'
    calc u^3*((y/u)^3-(x/u)^3)=(u*(y/u))^3-(u*(x/u))^3 := by ring
         _ = (z^3-a^3)*(u*(s/u))^3 := by rw [clear dy,clear dx,clear ds,e]
         _ = _ := by ring
  have small : n≤B*L^2 := by
    have nb := mul_nonneg np.le (show 0≤b-1 by omega)
    have nc := mul_nonneg (mul_pos np bp).le (show 0≤c-1 by omega)
    nlinarith only [nb,nc,lim]
  exact ⟨g 2 0/h,g 2 1/h,g 0 2/j,g 1 2/j,s/h,s/j,
    Int.ediv_pos_of_pos_of_dvd sp hp.le hs,Int.ediv_pos_of_pos_of_dvd sp jp.le js,
    diff hp hs hx hy row,diff jp js ju jv col,(by rw [fe]; exact pow_pos np 3),
    (by rw [fe]; exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone small),
    Prod.ext (Prod.ext (part hp hs hx) (part hp hs hy)) (Prod.ext (part jp js ju) (part jp js jv))⟩

#print axioms grid_to_fixed_chart
#print axioms finite_fixed_chart
#print axioms balanced_identity
#print axioms grid_section
#print axioms corner_multiple
#print axioms exterior_gcd
#print axioms branch_identity
#print axioms integral_section_budget
end OMA.SemiMagicCubes.WholeSquareCanonicalAbelianIntegral
