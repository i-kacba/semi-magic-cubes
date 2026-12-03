import WholeSquareSpectralResultant
import WholeSquareBalancedTrace

/-! Primitive affine directions of the two parity triples. -/
namespace OMA.SemiMagicCubes.WholeSquareParityDirectionHeight

open ResearchClaims WholeSquareCyclicGrowth

variable {R : Type*} [CommRing R]

def ea (p u r v : R) := p*r+(p+u)*v
def ec (p u r v : R) := p*r+(r+v)*u
def eb (p u r v : R) := p*r*(p+u+r+v)+p*(p+u)*v
def ed (p u r v : R) := p*r*(p+u+r+v)+r*(r+v)*u

def oa (p u r v : R) := (p+u)*v+u*r
def oc (p u r v : R) := p*(r+v)+u*r
def ob (p u r v : R) := p*(p+u)*v+(r+v)*u*r
def od (p u r v : R) := (p+u+r)*p*(r+v)+(r+v)*u*r

def leftTerm (p u r v : R) := r*v*(r+v)*(p^2+p*u+u^2)
def rightTerm (p u r v : R) := p*u*(p+u)*(r^2+r*v+v^2)

def evenRes (p u r v : R) := leftTerm p u r v-rightTerm p u r v
def oddRes (p u r v : R) := leftTerm p u r v+rightTerm p u r v

theorem parity_resultants (p u r v : R) :
    ea p u r v*ed p u r v-ec p u r v*eb p u r v=evenRes p u r v ∧
    oa p u r v*od p u r v-oc p u r v*ob p u r v=oddRes p u r v := by
  constructor <;> simp only [ea,eb,ec,ed,oa,ob,oc,od,evenRes,oddRes,leftTerm,rightTerm] <;> ring

def base (g : Grid ℤ) := (g 0 0)^3
def leftGap (g : Grid ℤ) := (g 0 1)^3-(g 0 0)^3
def rightGap (g : Grid ℤ) := (g 0 2)^3-(g 0 1)^3
def downGap (g : Grid ℤ) := (g 1 0)^3-(g 0 0)^3
def upGap (g : Grid ℤ) := (g 2 0)^3-(g 1 0)^3

def evenFirst (g : Grid ℤ) := (c g)^3-(a g)^3
def evenSecond (g : Grid ℤ) := (b g)^3-(a g)^3
def oddFirst (g : Grid ℤ) := (z g)^3-(x g)^3
def oddSecond (g : Grid ℤ) := (z g)^3-(y g)^3

theorem physical_directions {g : Grid ℤ} (hg : SortedRootGrid g) :
    let T := base g
    let p := leftGap g
    let u := rightGap g
    let r := downGap g
    let v := upGap g
    evenFirst g=ea p u r v*T+eb p u r v ∧ evenSecond g=ec p u r v*T+ed p u r v ∧
      oddFirst g=oa p u r v*T+ob p u r v ∧ oddSecond g=oc p u r v*T+od p u r v := by
  have cell (i j : Fin 3) : (g i j)^3=(g i 0)^3+(g 0 j)^3-(g 0 0)^3 := by
    linarith only [hg.2.2.2.2 i j]
  dsimp [base,leftGap,rightGap,downGap,upGap,evenFirst,evenSecond,oddFirst,oddSecond,
    a,b,c,x,y,z,ea,eb,ec,ed,oa,ob,oc,od,WholeSquareCanonicalCyclic.cycle,
    WholeSquareCanonicalCyclic.trGrid]
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [mul_pow] <;> rw [cell 1 1]
  · rw [cell 1 2,cell 2 2]
    ring
  · rw [cell 2 1,cell 2 2]
    ring
  · rw [cell 2 2]
    ring
  · rw [cell 1 2,cell 2 1]
    ring

private theorem cube : StrictMono (fun t : ℤ => t^3) :=
  Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)

theorem gap_positivity {g : Grid ℤ} (hg : SortedRootGrid g) :
    0<base g ∧ 0<leftGap g ∧ 0<rightGap g ∧ 0<downGap g ∧ 0<upGap g := by
  refine ⟨pow_pos (hg.2.1 0 0) 3,?_,?_,?_,?_⟩
  · exact sub_pos.mpr (cube (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  · exact sub_pos.mpr (cube (hg.2.2.1 0 (by decide : (1:Fin 3)<2)))
  · exact sub_pos.mpr (cube (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))
  · exact sub_pos.mpr (cube (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2)))

/-- Either the even triple or the odd triple can serve as the distinct reference. -/
theorem one_distinct {g : Grid ℤ} (hg : SortedRootGrid g) :
    evenFirst g≠evenSecond g ∨ oddFirst g≠oddSecond g := by
  by_contra hn
  push Not at hn
  have ex : b g=c g := cube.injective (by unfold evenFirst evenSecond at hn; omega)
  have ox : x g=y g := cube.injective (by unfold oddFirst oddSecond at hn; omega)
  obtain ⟨ap,ax,_,xb,_,_,_,bz,_⟩ := comparisons hg
  have tr := cube_balance hg
  rw [←ex,←ox] at tr
  apply WholeSquareBalancedTrace.no_double_tie
    (k:=a g) (u:=b g) (p:=x g) (r:=z g)
  refine ⟨ap,ax,le_rfl,xb,le_rfl,bz,?_,tr⟩
  calc
    _ = a g*b g*c g := by rw [←ex]
    _ = x g*y g*z g := by
      unfold a b c x y z WholeSquareCanonicalCyclic.cycle WholeSquareCanonicalCyclic.trGrid
      ring
    _ = _ := by rw [←ox]

def directionHeight (x y : ℤ) : ℤ := max x y/(Int.gcd x y:ℤ)

def evenHeight (g : Grid ℤ) := directionHeight (evenFirst g) (evenSecond g)
def oddHeight (g : Grid ℤ) := directionHeight (oddFirst g) (oddSecond g)

private theorem max_eq_content_mul (x y : ℤ) :
    max x y=(Int.gcd x y:ℤ)*directionHeight x y := by
  have d : (Int.gcd x y:ℤ) ∣ max x y := by
    rcases max_choice x y with h|h
    · rw [h]; exact Int.gcd_dvd_left _ _
    · rw [h]; exact Int.gcd_dvd_right _ _
  exact (Int.mul_ediv_cancel' d).symm

private theorem height_pos {x y : ℤ} (xp : 0<x) : 0<directionHeight x y := by
  have gp : 0<(Int.gcd x y:ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left y xp.ne'
  have mp : 0 < max x y := xp.trans_le (le_max_left _ _)
  rw [max_eq_content_mul] at mp
  exact pos_of_mul_pos_right mp gp.le

/-- After removing axial content the direction gcd divides the affine resultant. -/
theorem resultant_credit {x y A C G r : ℤ} (ga : G∣A) (gc : G∣C)
    (rr : A*y-C*x=r) : G*(Int.gcd x y:ℤ) ∣ r := by
  rw [←rr]
  exact dvd_sub (mul_dvd_mul ga (Int.gcd_dvd_right _ _))
    (mul_dvd_mul gc (Int.gcd_dvd_left _ _))

theorem direction_lower {x y A C G r N : ℤ} (xp : 0<x) (gp : 0<G) (rn : r≠0)
    (ga : G∣A) (gc : G∣C) (rr : A*y-C*x=r) (size : N≤x+y) :
    N*G≤2*abs r*directionHeight x y := by
  have h := resultant_credit ga gc rr
  have h' : G*(Int.gcd x y:ℤ) ∣ |r| := by
    rcases le_total 0 r with l|l
    · rwa [abs_of_nonneg l]
    · rw [abs_of_nonpos l]; exact dvd_neg.mpr h
  have top := Int.le_of_dvd (abs_pos.mpr rn) h'
  have m : x+y≤2*max x y := by omega
  have hpos := height_pos (y:=y) xp
  have low := mul_le_mul_of_nonneg_right (size.trans m) gp.le
  rw [max_eq_content_mul] at low
  have high := mul_le_mul_of_nonneg_right top hpos.le
  linear_combination (norm := (ring_nf; omega)) low+2*high

/-- The neutral even resultant fixes the direction on that side. -/
theorem zero_even {p u r v T : ℤ} (pp : 0<p) (up : 0<u) (rp : 0<r) (vp : 0<v)
    (tp : 0<T) (pr : p≠r) (hr : evenRes p u r v=0) :
    let x := ea p u r v*T+eb p u r v
    let y := ec p u r v*T+ed p u r v
    x≠y ∧ ea p u r v*y=ec p u r v*x := by
  let x := ea p u r v*T+eb p u r v
  let y := ec p u r v*T+ed p u r v
  have eq : ea p u r v*y=ec p u r v*x := by
    unfold x y
    linear_combination (parity_resultants p u r v).1.trans hr
  refine ⟨?_,eq⟩
  intro tie
  change x=y at tie
  have xp : 0<x := by unfold x ea eb; positivity
  have ee : ea p u r v=ec p u r v := by
    rw [←tie] at eq
    exact mul_right_cancel₀ xp.ne' eq
  have chord : (p+u)*v=(r+v)*u := by unfold ea ec at ee; linarith only [ee]
  have ban : (p-r)*((p+u)*v)=0 := by
    unfold x y eb ed at tie
    rw [ee] at tie
    linear_combination tie-r*chord
  exact pr (sub_eq_zero.mp ((mul_eq_zero.mp ban).resolve_right (by positivity)))

private theorem slope_dv {p u r v G H : ℤ}
    (gp : G∣p) (gu : G∣u) (hr : H∣r) (hv : H∣v) :
    G*H∣ea p u r v ∧ G*H∣ec p u r v ∧
      G*H∣oa p u r v ∧ G*H∣oc p u r v := by
  have x := mul_dvd_mul gp hr
  have y := mul_dvd_mul (dvd_add gp gu) hv
  have j := mul_dvd_mul gu (dvd_add hr hv)
  have k := mul_dvd_mul gu hr
  have l := mul_dvd_mul gp (dvd_add hr hv)
  exact ⟨dvd_add x y,dvd_add x (by simpa only [mul_comm] using j),dvd_add y k,dvd_add l k⟩

private theorem width_bounds {p u r v T : ℤ} (pp : 0<p) (up : 0<u) (rp : 0<r) (vp : 0<v) (tp : 0<T) :
    (p+u)*(r+v)*T ≤ (ea p u r v*T+eb p u r v)+(ec p u r v*T+ed p u r v) ∧
    (p+u)*(r+v)*T ≤ (oa p u r v*T+ob p u r v)+(oc p u r v*T+od p u r v) := by
  constructor
  · have off : 0≤eb p u r v+ed p u r v := by unfold eb ed; positivity
    have m : 0≤(p*r+u*v)*T := by positivity
    unfold ea ec
    nlinarith only [off,m]
  · have off : 0≤ob p u r v+od p u r v := by unfold ob od; positivity
    have m : 0≤(p*v+u*r)*T := by positivity
    unfold oa oc
    nlinarith only [off,m]

theorem determinant_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    let T := base g
    let p := leftGap g
    let u := rightGap g
    let r := downGap g
    let v := upGap g
    let G := (Int.gcd p u:ℤ)*(Int.gcd r v:ℤ)
    ((p+u)*(r+v)*T*G≤2*oddRes p u r v*oddHeight g) ∧
      (evenRes p u r v≠0 →
        (p+u)*(r+v)*T*G≤2*abs (evenRes p u r v)*evenHeight g) := by
  let T := base g
  let p := leftGap g
  let u := rightGap g
  let r := downGap g
  let v := upGap g
  let G := (Int.gcd p u:ℤ)*(Int.gcd r v:ℤ)
  obtain ⟨tp,pp,up,rp,vp⟩ := gap_positivity hg
  change 0<T at tp
  change 0<p at pp
  change 0<u at up
  change 0<r at rp
  change 0<v at vp
  obtain ⟨xe,ye,xo,yo⟩ := physical_directions hg
  change evenFirst g=ea p u r v*T+eb p u r v at xe
  change evenSecond g=ec p u r v*T+ed p u r v at ye
  change oddFirst g=oa p u r v*T+ob p u r v at xo
  change oddSecond g=oc p u r v*T+od p u r v at yo
  obtain ⟨va,vc,wa,wc⟩ := slope_dv (Int.gcd_dvd_left p u) (Int.gcd_dvd_right p u)
    (Int.gcd_dvd_left r v) (Int.gcd_dvd_right r v)
  have gp : 0<G := by
    unfold G
    exact mul_pos (by exact_mod_cast Int.gcd_pos_of_ne_zero_left u pp.ne')
      (by exact_mod_cast Int.gcd_pos_of_ne_zero_left v rp.ne')
  obtain ⟨er,orr⟩ := parity_resultants p u r v
  have evenR : ea p u r v*evenSecond g-ec p u r v*evenFirst g=evenRes p u r v := by
    rw [xe,ye]; linear_combination er
  have oddR : oa p u r v*oddSecond g-oc p u r v*oddFirst g=oddRes p u r v := by
    rw [xo,yo]; linear_combination orr
  have oddP : 0<oddRes p u r v := by unfold oddRes leftTerm rightTerm; positivity
  have px : 0<oddFirst g := by rw [xo]; unfold oa ob; positivity
  have pe : 0<evenFirst g := by rw [xe]; unfold ea eb; positivity
  obtain ⟨s,t⟩ := width_bounds pp up rp vp tp
  rw [←xe,←ye] at s
  rw [←xo,←yo] at t
  refine ⟨?_,fun ne => direction_lower pe gp ne va vc evenR s⟩
  have lo := direction_lower px gp oddP.ne' wa wc oddR t
  rw [abs_of_pos oddP] at lo
  exact lo

theorem even_clean_at_zero {g : Grid ℤ} (hg : SortedRootGrid g)
    (h : evenRes (leftGap g) (rightGap g) (downGap g) (upGap g)=0) :
    evenFirst g≠evenSecond g ∧
      ea (leftGap g) (rightGap g) (downGap g) (upGap g)*evenSecond g =
      ec (leftGap g) (rightGap g) (downGap g) (upGap g)*evenFirst g := by
  obtain ⟨tp,pp,up,rp,vp⟩ := gap_positivity hg
  obtain ⟨e₁,e₂,_,_⟩ := physical_directions hg
  have pr : leftGap g≠downGap g := by
    intro eq
    have f : (g 0 1)^3=(g 1 0)^3 := by unfold leftGap downGap at eq; omega
    exact (by decide : (0:Fin 3)≠1) (hg.1 (cube.injective f)).1
  obtain ⟨ne,d⟩ := zero_even pp up rp vp tp pr h
  exact ⟨fun eq => ne (e₁.symm.trans (eq.trans e₂)),by rw [e₁,e₂]; exact d⟩


private theorem proportional_height {x y A C : ℤ} (xp : 0<x)
    (ap : 0<A) (cp : 0<C) (eq : A*y=C*x) :
    directionHeight x y ≤ max A C := by
  let G : ℤ := Int.gcd x y
  let X := x/G
  let Y := y/G
  have gn := Int.gcd_pos_of_ne_zero_left y xp.ne'
  have gp : 0<G := by
    change 0<(Int.gcd x y:ℤ)
    exact_mod_cast gn
  have xx : G*X=x := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have yy : G*Y=y := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have xy : IsCoprime X Y := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd gn)
  have lin : A*Y=C*X := by
    apply mul_left_cancel₀ gp.ne'
    rw [←xx,←yy] at eq
    linear_combination eq
  have dx : X∣A := xy.dvd_of_dvd_mul_right ⟨C,by rw [lin,mul_comm]⟩
  have dy : Y∣C := xy.symm.dvd_of_dvd_mul_right ⟨A,by rw [←lin,mul_comm]⟩
  rcases max_choice x y with h|h
  · have l := Int.le_of_dvd ap dx
    unfold directionHeight
    rw [h]
    exact l.trans (le_max_left _ _)
  · have l := Int.le_of_dvd cp dy
    unfold directionHeight
    rw [h]
    exact l.trans (le_max_right _ _)

/-- The direction height at a zero even resultant uses only the primitive
axial spans, with no translation-height factor. -/
theorem zero_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (h : evenRes (leftGap g) (rightGap g) (downGap g) (upGap g)=0) :
    let p := leftGap g
    let u := rightGap g
    let r := downGap g
    let v := upGap g
    (Int.gcd p u:ℤ)*(Int.gcd r v:ℤ)*evenHeight g ≤ (p+u)*(r+v) := by
  let p := leftGap g
  let u := rightGap g
  let r := downGap g
  let v := upGap g
  let G := (Int.gcd p u:ℤ)*(Int.gcd r v:ℤ)
  let A := ea p u r v/G
  let C := ec p u r v/G
  obtain ⟨tp,pp,up,rp,vp⟩ := gap_positivity hg
  change 0<p at pp
  change 0<u at up
  change 0<r at rp
  change 0<v at vp
  have gp : 0<G := by
    unfold G
    exact mul_pos (by exact_mod_cast Int.gcd_pos_of_ne_zero_left u pp.ne')
      (by exact_mod_cast Int.gcd_pos_of_ne_zero_left v rp.ne')
  obtain ⟨da,dc,_,_⟩ := slope_dv (Int.gcd_dvd_left p u) (Int.gcd_dvd_right p u)
    (Int.gcd_dvd_left r v) (Int.gcd_dvd_right r v)
  have aa : G*A=ea p u r v := Int.mul_ediv_cancel' da
  have cc : G*C=ec p u r v := Int.mul_ediv_cancel' dc
  have ap : 0<A := pos_of_mul_pos_right (aa.symm ▸ (show 0<ea p u r v by unfold ea; positivity)) gp.le
  have cp : 0<C := pos_of_mul_pos_right (cc.symm ▸ (show 0<ec p u r v by unfold ec; positivity)) gp.le
  obtain ⟨xe,ye,_,_⟩ := physical_directions hg
  have xp : 0<evenFirst g := by rw [xe]; unfold ea eb; positivity
  have eq := (even_clean_at_zero hg h).2
  change ea p u r v*evenSecond g=ec p u r v*evenFirst g at eq
  have lin : A*evenSecond g=C*evenFirst g := by
    apply mul_left_cancel₀ gp.ne'
    rw [←aa,←cc] at eq
    linear_combination eq
  have high := mul_le_mul_of_nonneg_left (proportional_height xp ap cp lin) gp.le
  change G*evenHeight g≤(p+u)*(r+v)
  change G*evenHeight g≤G*max A C at high
  rcases max_choice A C with hl|hr
  · rw [hl,aa] at high
    exact high.trans (by unfold ea; nlinarith only [mul_nonneg up.le rp.le])
  · rw [hr,cc] at high
    exact high.trans (by unfold ec; nlinarith only [mul_nonneg pp.le vp.le])

private theorem res_upper {p u r v : ℤ} (pp : 0<p) (up : 0<u) (rp : 0<r) (vp : 0<v) :
    4*oddRes p u r v≤(p+u)^2*(r+v)^2*((p+u)+(r+v)) := by
  let H := p+u
  let V := r+v
  have hp : 0<H := add_pos pp up
  have vp' : 0<V := add_pos rp vp
  have h : 4*p*u≤H^2 := by unfold H; nlinarith only [sq_nonneg (p-u)]
  have v' : 4*r*v≤V^2 := by unfold V; nlinarith only [sq_nonneg (r-v)]
  have qh : p^2+p*u+u^2≤H^2 := by unfold H; nlinarith only [mul_nonneg pp.le up.le]
  have qv : r^2+r*v+v^2≤V^2 := by unfold V; nlinarith only [mul_nonneg rp.le vp.le]
  have a := mul_le_mul (mul_le_mul_of_nonneg_right v' vp'.le) qh
    (by positivity : 0≤p^2+p*u+u^2) (by positivity : 0≤V^2*V)
  have b := mul_le_mul (mul_le_mul_of_nonneg_right h hp.le) qv
    (by positivity : 0≤r^2+r*v+v^2) (by positivity : 0≤H^2*H)
  change 4*oddRes p u r v≤H^2*V^2*(H+V)
  unfold oddRes leftTerm rightTerm
  change 4*(r*v*V*(p^2+p*u+u^2)+p*u*H*(r^2+r*v+v^2))≤H^2*V^2*(H+V)
  linear_combination (norm := (ring_nf; omega)) a+b

private theorem res_abs {p u r v : ℤ} (pp : 0<p) (up : 0<u) (rp : 0<r) (vp : 0<v) :
    abs (evenRes p u r v)≤oddRes p u r v := by
  apply abs_le.mpr
  have lp : 0<leftTerm p u r v := by unfold leftTerm; positivity
  have rp' : 0<rightTerm p u r v := by unfold rightTerm; positivity
  unfold evenRes oddRes
  exact ⟨by linarith only [lp],by linarith only [rp']⟩

private theorem span_cancel {H V T G C D : ℤ} (hp : 0<H) (vp : 0<V)
    (dn : 0≤D) (lo : H*V*T*G≤2*C*D) (hi : 4*C≤H^2*V^2*(H+V)) :
    2*T*G≤H*V*(H+V)*D := by
  apply (mul_le_mul_iff_right₀ (mul_pos hp vp)).mp
  have h := mul_le_mul_of_nonneg_left lo (by decide : (0:ℤ)≤2)
  have v := mul_le_mul_of_nonneg_right hi dn
  linear_combination (norm := (ring_nf; omega)) h+v

/-- In a shallow grid the translation forces large primitive directions
on both parities, except for the exact even resultant cancellation. -/
theorem directional_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    let p := leftGap g
    let u := rightGap g
    let r := downGap g
    let v := upGap g
    let H := p+u
    let V := r+v
    let G := (Int.gcd p u:ℤ)*(Int.gcd r v:ℤ)
    2*base g*G≤H*V*(H+V)*oddHeight g ∧
      (evenRes p u r v≠0 →
        2*base g*G≤H*V*(H+V)*evenHeight g) := by
  let p := leftGap g
  let u := rightGap g
  let r := downGap g
  let v := upGap g
  let H := p+u
  let V := r+v
  let G := (Int.gcd p u:ℤ)*(Int.gcd r v:ℤ)
  obtain ⟨tp,pp,up,rp,vp⟩ := gap_positivity hg
  change 0<p at pp
  change 0<u at up
  change 0<r at rp
  change 0<v at vp
  obtain ⟨e,_,o,_⟩ := physical_directions hg
  have xo : 0<oddFirst g := by rw [o]; unfold oa ob; positivity
  have xe : 0<evenFirst g := by rw [e]; unfold ea eb; positivity
  have dop : 0≤oddHeight g := (height_pos xo (y:=oddSecond g)).le
  have dep : 0≤evenHeight g := (height_pos xe (y:=evenSecond g)).le
  have hp : 0<H := add_pos pp up
  have vp' : 0<V := add_pos rp vp
  have rh : 4*oddRes p u r v≤H^2*V^2*(H+V) := res_upper pp up rp vp
  have re : 4*abs (evenRes p u r v)≤H^2*V^2*(H+V) :=
    (mul_le_mul_of_nonneg_left (res_abs pp up rp vp) (by decide : (0:ℤ)≤4)).trans rh
  obtain ⟨lo,le⟩ := determinant_height hg
  exact ⟨span_cancel hp vp' dop lo rh,fun ne => span_cancel hp vp' dep (le ne) re⟩

/-- The selected middle cube ratio produces a single binary cubic equation.
The statement allows the common content of this parity to be removed first. -/
theorem thue_direction {a b c m n : ℤ} (rel : n*(b^3-a^3)=m*(c^3-a^3)) :
    n*b^3-m*c^3=(n-m)*a^3 := by linear_combination rel

theorem cube_ratio_numerical {a b c s t : ℤ} (cp : 0<c)
    (sp : 0<s) (st : s<t) (h : t^3*b^3-s^3*c^3=(t^3-s^3)*a^3)
    (ap : 0<a) :
    (t*b)^2<(t^3-s^3)*a^3 ∧ (s*c)^2<(t^3-s^3)*a^3 := by
  have dn : 0<(t^3-s^3)*a^3 := mul_pos (sub_pos.mpr (cube st)) (pow_pos ap 3)
  have hi : s*c<t*b := cube.lt_iff_lt.mp (by
    rw [mul_pow,mul_pow]
    linarith only [h,dn])
  have sq := AxialSearch.square_lt_cube_gap (mul_pos sp cp) hi
  rw [show (t*b)^3-(s*c)^3=(t^3-s^3)*a^3 by rw [mul_pow,mul_pow,h]] at sq
  refine ⟨sq,?_⟩
  apply (pow_lt_pow_left₀ hi (mul_pos sp cp).le (by decide : 2≠0)).trans
  exact sq


private theorem pinch {k b c p q r : ℤ} (kp : 0<k) (pp : 0<p) (pq : p<q) (qr : q<r)
    (bp : 0<b) (cp : 0<c) (br : b<r) (cr : c<r)
    (prod : k*b*c=p*q*r) :
    p^3 < k^3*(1+directionHeight (r^3-p^3) (r^3-q^3)) := by
  let x := r^3-p^3
  let y := r^3-q^3
  let D := directionHeight x y
  let G : ℤ := Int.gcd x y
  have qp := pp.trans pq
  have rp := qp.trans qr
  have u : p*q<k*r := by
    apply (mul_lt_mul_iff_left₀ rp).mp
    calc
      p*q*r = k*(b*c) := by linear_combination -prod
      _ < k*(r*r) := mul_lt_mul_of_pos_left (mul_lt_mul'' br cr bp.le cp.le) kp
      _ = _ := by ring
  have x0 : 0<x := sub_pos.mpr (cube (pq.trans qr))
  have dp : 0<D := height_pos (y:=y) x0
  have h : x=G*D := by
    have le : y≤x := by unfold x y; linarith only [cube pq]
    simpa only [max_eq_left le] using max_eq_content_mul x y
  have g : G∣(q^3-p^3) := by
    have h := dvd_sub (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)
    change G∣x-y at h
    convert h using 1
    unfold x y
    ring
  have upper : G≤q^3 := (Int.le_of_dvd (sub_pos.mpr (cube pq)) g).trans
    (by linarith only [pow_pos pp 3])
  have cover : r^3≤(1+D)*q^3 := by
    have hd := mul_le_mul_of_nonneg_right upper dp.le
    have pq' := cube pq
    unfold x at h
    nlinarith only [h,hd,pq']
  change p^3 < k^3*(1+D)
  apply (mul_lt_mul_iff_left₀ (pow_pos qp 3)).mp
  calc
    p^3*q^3 = (p*q)^3 := by ring
    _ < (k*r)^3 := cube u
    _ = k^3*r^3 := by ring
    _ ≤ k^3*((1+D)*q^3) := mul_le_mul_of_nonneg_left cover (pow_nonneg kp.le 3)
    _ = _ := by ring

/-- As the adjacent scores separate from the identity, the usable odd
direction approaches its tied boundary and its reduced height grows. -/
theorem odd_pinching {g : Grid ℤ} (hg : SortedRootGrid g) (ht : x g≠y g) :
    (min (x g) (y g))^3 < (a g)^3*(1+oddHeight g) := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := comparisons hg
  have eq : a g*b g*c g=x g*y g*z g := by
    unfold a b c x y z WholeSquareCanonicalCyclic.cycle WholeSquareCanonicalCyclic.trGrid
    ring
  rcases lt_or_gt_of_ne ht with l|l
  · rw [min_eq_left l.le]
    exact pinch ap (ap.trans ax) l (yb.trans bz) (ap.trans (ax.trans xb))
      (ap.trans (ax.trans xc)) bz cz eq
  · rw [min_eq_right l.le]
    have h := pinch ap (ap.trans ay) l (xb.trans bz) (ap.trans (ax.trans xb))
      (ap.trans (ax.trans xc)) bz cz (show a g*b g*c g=y g*x g*z g by
        linear_combination eq)
    simpa only [oddHeight,oddFirst,oddSecond,directionHeight,Int.gcd_comm,max_comm] using h

/-- Finiteness of the positive solutions of the binary cubic equation
with fixed coefficients and positive fixed smallest score. -/
def BinaryCubicFiniteness : Prop :=
  ∀ m n k : ℤ, 0 < m → m<n → 0<k →
    {v : ℤ×ℤ | 0<v.1 ∧ 0<v.2 ∧ n*v.1^3-m*v.2^3=(n-m)*k^3}.Finite

theorem finite_direction_box (F : BinaryCubicFiniteness) (H K : ℤ) :
    {v : ℤ × (ℤ × ℤ) | 0<v.1 ∧ v.1≤K ∧ 0<v.2.1 ∧ 0<v.2.2 ∧
      ∃ m n : ℤ, 0 < m ∧ m<n ∧ n≤H ∧ n*(v.2.1^3-v.1^3)=m*(v.2.2^3-v.1^3)}.Finite := by
  let P := {p : ℤ×ℤ | 0<p.1 ∧ p.1<p.2 ∧ p.2≤H}
  have fp : P.Finite := ((Set.finite_Icc (1:ℤ) H).prod (Set.finite_Icc (1:ℤ) H)).subset
    (by
      intro p hp
      obtain ⟨p0,p1,p2⟩ := hp
      exact ⟨⟨by omega,by omega⟩,⟨by omega,p2⟩⟩)
  let V (k : ℤ) (p : ℤ×ℤ) :=
    {v : ℤ×ℤ | 0<v.1 ∧ 0<v.2 ∧ p.2*v.1^3-p.1*v.2^3=(p.2-p.1)*k^3}
  let charts := ⋃ k∈Set.Icc (1:ℤ) K, ⋃ p∈P, (fun v => (k,v)) '' V k p
  have fc : charts.Finite := (Set.finite_Icc (1:ℤ) K).biUnion fun k hk =>
    fp.biUnion fun p hp => (F p.1 p.2 k hp.1 hp.2.1 (by have := hk.1; omega)).image _
  apply fc.subset
  rintro ⟨k,v⟩ ⟨kp,kl,bp,cp,m,n,mp,mn,nh,e⟩
  exact Set.mem_iUnion₂.mpr ⟨k,⟨by omega,kl⟩,
    Set.mem_iUnion₂.mpr ⟨(m,n),⟨mp,mn,nh⟩,v,⟨bp,cp,thue_direction e⟩,rfl⟩⟩


/-- The order and common product compare the geometric separation to the
smaller even nonidentity score. -/
theorem smaller_even_gap {g : Grid ℤ} (hg : SortedRootGrid g) :
    (min (x g) (y g))^2 < a g * min (b g) (c g) := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := comparisons hg
  have bal : a g*b g*c g=x g*y g*z g := by
    unfold a b c x y z WholeSquareCanonicalCyclic.cycle WholeSquareCanonicalCyclic.trGrid
    ring
  have xy : (min (x g) (y g))^2≤x g*y g := by
    rcases le_total (x g) (y g) with h|h
    · rw [min_eq_left h,pow_two]
      exact mul_le_mul_of_nonneg_left h (ap.trans ax).le
    · rw [min_eq_right h,pow_two]
      exact mul_le_mul_of_nonneg_right h (ap.trans ay).le
  have zpos := ap.trans (ax.trans (xb.trans bz))
  have bpos := ap.trans (ax.trans xb)
  have cpos := ap.trans (ax.trans xc)
  apply xy.trans_lt
  apply (mul_lt_mul_iff_left₀ zpos).mp
  rcases le_total (b g) (c g) with h|h
  · rw [min_eq_left h,←bal]
    exact mul_lt_mul_of_pos_left cz (mul_pos ap bpos)
  · rw [min_eq_right h,←bal]
    calc
      a g*b g*c g = (a g*c g)*b g := by ring
      _ < (a g*c g)*z g := mul_lt_mul_of_pos_left bz (mul_pos ap cpos)

theorem zero_scale_ratio {p u r v A B : ℤ} (ap : 0<A) (bp : 0<B)
    (zr : evenRes (A*p) (A*u) (B*r) (B*v)=0) :
    B*leftTerm p u r v=A*rightTerm p u r v := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ap.ne') (pow_ne_zero 2 bp.ne'))
  simp only [evenRes,leftTerm,rightTerm] at zr ⊢
  linear_combination zr

/-- The fixed-offset algebraic grids already used for the marked Kummer
control have two simultaneously growing directions. The cubic values
are integral here, with no assertion that their cube roots are rational. -/
theorem fixed_offset_directions {T : ℤ} (tp : 8<T) :
    let E := 195*T+1190
    let F := 195*T+2590
    let O := 225*T+2100
    let P := 120*T+2940
    E=ea 2 5 10 25*T+eb 2 5 10 25 ∧
      F=ec 2 5 10 25*T+ed 2 5 10 25 ∧
      O=oa 2 5 10 25*T+ob 2 5 10 25 ∧
      P=oc 2 5 10 25*T+od 2 5 10 25 ∧
      E≠F ∧ O≠P ∧ T≤8*directionHeight E F ∧ T≤364*directionHeight O P := by
  let E := 195*T+1190
  let F := 195*T+2590
  let O := 225*T+2100
  let P := 120*T+2940
  have ef : E<F := by unfold E F; omega
  have op : P<O := by unfold O P; omega
  refine ⟨by norm_num [E,ea,eb],by norm_num [F,ec,ed],
    by norm_num [O,oa,ob],by norm_num [P,oc,od],ef.ne,op.ne',?_,?_⟩
  · have g : (Int.gcd E F:ℤ) ∣ 1400 := by
      have h := dvd_sub (Int.gcd_dvd_right E F) (Int.gcd_dvd_left E F)
      rwa [show F-E=1400 by unfold E F; ring] at h
    have le := Int.le_of_dvd (by decide : (0:ℤ)<1400) g
    have p : 0<directionHeight E F := height_pos (y:=F) (by unfold E; omega)
    have h := mul_le_mul_of_nonneg_right le p.le
    rw [←max_eq_content_mul,max_eq_right ef.le] at h
    change T≤8*directionHeight E F
    change 195*T+2590≤1400*directionHeight E F at h
    omega
  · have rel : (225:ℤ)*P-120*O=409500 := by unfold P O; ring
    have g := resultant_credit (G:=5) (by decide : (5:ℤ)∣225)
      (by decide : (5:ℤ)∣120) rel
    have le := Int.le_of_dvd (by decide : (0:ℤ)<409500) g
    have q : (Int.gcd O P:ℤ)≤81900 := by omega
    have p : 0<directionHeight O P := height_pos (y:=P) (by unfold O; omega)
    have h := mul_le_mul_of_nonneg_right q p.le
    rw [←max_eq_content_mul,max_eq_left op.le] at h
    change T≤364*directionHeight O P
    change 225*T+2100≤81900*directionHeight O P at h
    omega

#print axioms parity_resultants
#print axioms physical_directions
#print axioms one_distinct
#print axioms resultant_credit
#print axioms direction_lower
#print axioms zero_even
#print axioms determinant_height
#print axioms even_clean_at_zero
#print axioms zero_height
#print axioms directional_floor
#print axioms thue_direction
#print axioms cube_ratio_numerical
#print axioms odd_pinching
#print axioms finite_direction_box
#print axioms smaller_even_gap
#print axioms zero_scale_ratio
#print axioms fixed_offset_directions

end OMA.SemiMagicCubes.WholeSquareParityDirectionHeight
