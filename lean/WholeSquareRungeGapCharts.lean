import WholeSquareParallelExplicit
import WholeSquareNineCornerCharts

/-! Full-grid normalization by a root difference, including its boundary
and the transfer of one denominator bound across a comparable grid. -/
namespace OMA.SemiMagicCubes.WholeSquareRungeGapCharts

open ResearchClaims PrimitiveRoots WholeSquareParallelExplicit

abbrev Cell := Fin 3 × Fin 3

def commonDen (g : Grid ℤ) (d : ℕ) : ℕ :=
  (Finset.univ : Finset Cell).lcm (fun p => ((g p.1 p.2 : ℚ)/d).den)

/-- A projective normalization by any positive integer has precisely that
common denominator on a primitive array. -/
theorem commonDen_eq {g : Grid ℤ} (prim : Primitive g) {d : ℕ} (dp : 0 < d) :
    commonDen g d = d := by
  let q := commonDen g d
  have qd : q ∣ d := by
    apply Finset.lcm_dvd
    intro p _
    exact_mod_cast (show ((((g p.1 p.2 : ℚ)/d).den : ℤ)) ∣ (d:ℤ) by
      simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd (g p.1 p.2) (d:ℤ))
  let k := d / q
  have eq : k*q=d := Nat.div_mul_cancel qd
  have all (i j : Fin 3) : (k:ℤ) ∣ g i j := by
    let r : ℚ := (g i j : ℚ)/d
    have rq : r.den ∣ q := Finset.dvd_lcm (Finset.mem_univ (i,j))
    obtain ⟨a,ha⟩ := rq
    refine ⟨(a:ℤ)*r.num,?_⟩
    have er : (g i j : ℚ)=r*d := by
      dsimp [r]
      field_simp [Nat.ne_of_gt dp]
    have eqQ : (d:ℚ)=(k:ℚ)*q := by exact_mod_cast eq.symm
    have haQ : (q:ℚ)=(r.den:ℚ)*a := by exact_mod_cast ha
    apply Int.cast_injective (α:=ℚ)
    push_cast
    calc
      (g i j : ℚ) = r*d := er
      _ = (k:ℚ)*((a:ℚ)*(r*r.den)) := by rw [eqQ,haQ]; ring
      _ = _ := by rw [Rat.mul_den_eq_num]
  have k1 : k=1 := by
    by_contra h
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
    exact prim p hp (fun i j => (Int.natCast_dvd_natCast.mpr pd).trans (all i j))
  simpa only [k1,one_mul] using eq

def Comparable (g : Grid ℤ) (C : ℕ) : Prop :=
  ∀ i j, g 2 2 ≤ (C:ℤ)*g i j

/-- Normalizing by a cell itself makes a denominator cutoff a height cutoff
immediately on the comparable chamber. -/
theorem comparable_cell_chart_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {C B : ℕ} (comp : Comparable g C) (i j : Fin 3)
    (cap : commonDen g (g i j).toNat ≤ B) :
    g 2 2 ≤ (C:ℤ)*(B:ℤ) := by
  have p := hg.2.1 i j
  rw [commonDen_eq prim (d := (g i j).toNat) (by omega)] at cap
  exact (comp i j).trans (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg C))

private theorem top {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (Fin.le_last j)).trans
    ((hg.2.2.2.1 2).monotone (Fin.le_last i))

/-- The selected horizontal step bounds each parallel step by a factor C².
The transpose supplies the same result for vertical steps. -/
theorem comparable_parallel {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℕ} (comp : Comparable g C) (i r : Fin 3) {j l : Fin 3} (jl : j < l) :
    g i l-g i j ≤ (C:ℤ)^2*(g r l-g r j) := by
  let Z := g 2 2
  let a := g i j
  let b := g i l
  let u := g r j
  let v := g r l
  let X := a^2+a*b+b^2
  let Y := u^2+u*v+v^2
  have ap : 0<a := hg.2.1 i j
  have bp : 0<b := hg.2.1 i l
  have up : 0<u := hg.2.1 r j
  have vp : 0<v := hg.2.1 r l
  have ab : a<b := hg.2.2.1 i jl
  have uv : u<v := hg.2.2.1 r jl
  have zp : 0<Z := hg.2.1 2 2
  have xl : 3*a^2 ≤ X := by
    dsimp [X]
    nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr ab.le),
      mul_nonneg (add_nonneg ap.le bp.le) (sub_nonneg.mpr ab.le)]
  have yu : Y ≤ 3*Z^2 := by
    dsimp [Y]
    nlinarith only [pow_le_pow_left₀ up.le (top hg r j) 2,
      pow_le_pow_left₀ vp.le (top hg r l) 2,
      mul_le_mul (top hg r j) (top hg r l) vp.le zp.le]
  have zc : Z^2 ≤ (C:ℤ)^2*a^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ zp.le (comp i j) 2
  have cc : 0 ≤ (C:ℤ)^2 := sq_nonneg _
  have yx : Y ≤ (C:ℤ)^2*X := by
    calc
      Y ≤ 3*Z^2 := yu
      _ ≤ 3*((C:ℤ)^2*a^2) := mul_le_mul_of_nonneg_left zc (by decide)
      _ = (C:ℤ)^2*(3*a^2) := by ring
      _ ≤ (C:ℤ)^2*X := mul_le_mul_of_nonneg_left xl cc
  have shared : (b-a)*X=(v-u)*Y := by
    dsimp [a,b,u,v,X,Y]
    linear_combination AxialSearch.rectangle hg r i j l
  have xp : 0<X := (by positivity : 0<3*a^2).trans_le xl
  apply le_of_mul_le_mul_right _ xp
  change (b-a)*X ≤ ((C:ℤ)^2*(v-u))*X
  rw [shared]
  calc
    (v-u)*Y ≤ (v-u)*((C:ℤ)^2*X) := mul_le_mul_of_nonneg_left yx (sub_nonneg.mpr uv.le)
    _ = _ := by ring

/-- A bound for the common denominator of one of the nine horizontal
difference charts gives the existing effective box on the comparable slice.
Transposing gives all nine vertical choices as well. -/
theorem comparable_gap_chart_bound (beg : BEGCubic) {g : Grid ℤ}
    (hg : SortedRootGrid g) (prim : Primitive g) {C B : ℕ} (comp : Comparable g C)
    (r : Fin 3) {j l : Fin 3} (jl : j < l)
    (cap : commonDen g (g r l-g r j).toNat ≤ B) :
    g 2 2 ≤ (parallelBound (C^2*B) : ℤ) := by
  have dp : 0 < g r l-g r j := sub_pos.mpr (hg.2.2.1 r jl)
  rw [commonDen_eq prim (d := (g r l-g r j).toNat) (by omega)] at cap
  have e : g r l-g r j ≤ (B:ℤ) := by omega
  apply height_of_parallel_steps beg hg jl
  intro i
  calc
    _ ≤ (C:ℤ)^2*(g r l-g r j) := comparable_parallel hg comp i r jl
    _ ≤ (C:ℤ)^2*(B:ℤ) := mul_le_mul_of_nonneg_left e (sq_nonneg _)
    _ = _ := by push_cast; ring

def AdditiveCubes {K : Type} [CommRing K] (g : Grid K) : Prop :=
  ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3

private theorem cube_phase {K : Type} [Field K] {w a b : K}
    (w3 : w^3=1) (wn : w≠1) :
    b^3=a^3 ↔ b=a ∨ b=w*a ∨ b=w^2*a := by
  have dw : (w-1)*(w^2+w+1)=0 := by linear_combination w3
  have sum := (mul_eq_zero.mp dw).resolve_left (sub_ne_zero.mpr wn)
  have f : (b-a)*(b-w*a)*(b-w^2*a)=b^3-a^3 := by
    linear_combination (a^2*b-a*b^2)*sum+(a^2*b-a^3)*w3
  rw [←sub_eq_zero,←f,mul_eq_zero,mul_eq_zero,or_assoc]
  simp only [sub_eq_zero]

/-- At the infinity of the chart normalized by g₀₂ − g₀₀ there are nine
linear phase choices. The two other rows split independently. -/
theorem gap_boundary_iff {K : Type} [Field K] {w : K} (w3 : w^3=1) (wn : w≠1)
    {g : Grid K} (h : AdditiveCubes g) :
    g 0 2=g 0 0 ↔
      g 0 2=g 0 0 ∧
      (g 1 2=g 1 0 ∨ g 1 2=w*g 1 0 ∨ g 1 2=w^2*g 1 0) ∧
      (g 2 2=g 2 0 ∨ g 2 2=w*g 2 0 ∨ g 2 2=w^2*g 2 0) := by
  constructor
  · intro e
    have p (i : Fin 3) : g i 2^3=g i 0^3 := by
      have hh := h i 2
      rw [e] at hh
      exact add_right_cancel hh
    exact ⟨e,(cube_phase w3 wn).mp (p 1),(cube_phase w3 wn).mp (p 2)⟩
  · exact And.left

/-- Real points at this infinity necessarily lie on the equal-phase branch. -/
theorem real_gap_boundary {g : Grid ℝ} (h : AdditiveCubes g) (e : g 0 2=g 0 0) :
    ∀ i, g i 2=g i 0 := by
  intro i
  have hh := h i 2
  rw [e] at hh
  exact (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective (add_right_cancel hh)

def collision {K : Type} [CommRing K] : Grid K :=
  fun _ j => if j=1 then 1 else 0

/-- One nonzero projective point lies on every one of the nine phase choices. -/
theorem all_phases_meet {K : Type} [Field K] (v w : K) :
    AdditiveCubes (collision : Grid K) ∧ collision 0 1=(1:K) ∧
    collision 0 2=(collision 0 0:K) ∧
    collision 1 2=v*collision 1 0 ∧ collision 2 2=w*collision 2 0 := by
  exact ⟨fun _ j => by simp [collision],by simp [collision],
    by simp [collision],by simp [collision],by simp [collision]⟩

def repeatedRows (n : ℕ) : Grid ℤ := fun _ j => 2*(n:ℤ)+1+(j.val:ℤ)

private theorem repeated_coprime (n : ℕ) (u : ℕ) (j l : Fin 3) (jl : j < l)
    (a : (u:ℤ) ∣ repeatedRows n 0 j) (b : (u:ℤ) ∣ repeatedRows n 0 l) :
    u=1 := by
  have e : (u:ℤ) ∣ (l.val:ℤ)-(j.val:ℤ) := by
    rw [show (l.val:ℤ)-(j.val:ℤ)=repeatedRows n 0 l-repeatedRows n 0 j by
      unfold repeatedRows
      ring]
    exact dvd_sub b a
  have jlNat : j.val < l.val := jl
  have jl' : (j.val:ℤ)<l.val := by exact_mod_cast jlNat
  have lb : (l.val:ℤ)<3 := by exact_mod_cast l.isLt
  have jn : 0 ≤ (j.val:ℤ) := Int.natCast_nonneg _
  have un (h : (u:ℤ) ∣ 1) : u=1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)
  rcases (show (l.val:ℤ)-(j.val:ℤ)=1 ∨ (l.val:ℤ)-(j.val:ℤ)=2 by omega) with one|two
  · rw [one] at e
    exact un e
  · have j0 : (j.val:ℤ)=0 := by omega
    have aa : (u:ℤ) ∣ 2*(n:ℤ)+1 := by simpa [repeatedRows,j0] using a
    rw [two] at e
    apply un
    rw [show (1:ℤ)=2*(n:ℤ)+1-(n:ℤ)*2 by ring]
    exact dvd_sub aa (dvd_mul_of_dvd_right e (n:ℤ))

/-- Exact points on the repeated-row locus are comparable and keep all nine
four-corner normalization factors equal to one, with unbounded maximum. -/
theorem repeated_corner_models (n : ℕ) :
    let g := repeatedRows n
    AdditiveCubes g ∧ Primitive g ∧ Comparable g 3 ∧ g 2 2=2*(n:ℤ)+3 ∧
      (∀ i j, WholeSquareNineCornerCharts.scale g i j=1) := by
  dsimp only
  refine ⟨fun _ _ => by simp [repeatedRows,add_comm], ?_, ?_, by norm_num [repeatedRows]; ring, ?_⟩
  · intro p hp h
    exact hp.ne_one (repeated_coprime n p 0 1 (by decide) (h 0 0) (h 0 1))
  · intro i j
    have jp : 0 ≤ (j.val:ℤ) := Int.natCast_nonneg _
    have np : 0 ≤ (n:ℤ) := Int.natCast_nonneg _
    norm_num [repeatedRows]
    omega
  · intro i j
    let u := WholeSquareNineCornerCharts.scale (repeatedRows n) i j
    have h := (WholeSquareNineCornerCharts.scale_dvd_iff (repeatedRows n) i j u).mp (dvd_refl _)
    let r : Fin 3 := if i=0 then 1 else 0
    have rn : r≠i := by fin_cases i <;> decide
    have e (k : Fin 3) (kn : k≠j) : (u:ℤ) ∣ repeatedRows n 0 k := h r k rn kn
    fin_cases j
    · exact repeated_coprime n u 1 2 (by decide) (e 1 (by decide)) (e 2 (by decide))
    · exact repeated_coprime n u 0 2 (by decide) (e 0 (by decide)) (e 2 (by decide))
    · exact repeated_coprime n u 0 1 (by decide) (e 0 (by decide)) (e 1 (by decide))

/-- Residue classes of the two phases, up to complex conjugation. -/
def phaseOrbit (p : Fin 3 × Fin 3) : ℕ :=
  min (3*p.1.val+p.2.val) (3*((3-p.1.val)%3)+(3-p.2.val)%3)

theorem phase_orbit_count :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).image phaseOrbit).card=5 := by
  decide +kernel

/-- The nonzero homogeneous solutions at infinity of the fixed-step
quadrics are exactly the four sign choices on the first coordinate chart. -/
theorem step_pole_signs {K : Type} [Field K] {a b c x y z r s : K}
    (bn : b≠0) (cn : c≠0) (rb : r^2=a/b) (sc : s^2=a/c)
    (nonzero : x≠0 ∨ y≠0 ∨ z≠0) :
    (a*x^2=b*y^2 ∧ a*x^2=c*z^2) ↔
      x≠0 ∧ (y/x=r ∨ y/x=-r) ∧ (z/x=s ∨ z/x=-s) := by
  have ratio {d v : K} (dn : d≠0) (xn : x≠0) :
      a*x^2=d*v^2 ↔ (v/x)^2=a/d := by
    rw [div_pow,div_eq_div_iff (pow_ne_zero _ xn) dn]
    constructor <;> intro e <;> linear_combination -e
  constructor
  · rintro ⟨eqy,eqz⟩
    have xn : x≠0 := by
      intro xz
      have vanish {d v : K} (dn : d≠0) (e : a*x^2=d*v^2) : v=0 := by
        by_contra vn
        have h : (0:K)=d*v^2 := by simpa [xz] using e
        exact mul_ne_zero dn (pow_ne_zero _ vn) h.symm
      rcases nonzero with hx|hy|hz
      · exact hx xz
      · exact hy (vanish bn eqy)
      · exact hz (vanish cn eqz)
    exact ⟨xn,sq_eq_sq_iff_eq_or_eq_neg.mp (((ratio bn xn).mp eqy).trans rb.symm),
      sq_eq_sq_iff_eq_or_eq_neg.mp (((ratio cn xn).mp eqz).trans sc.symm)⟩
  · rintro ⟨xn,ey,ez⟩
    exact ⟨(ratio bn xn).mpr ((sq_eq_sq_iff_eq_or_eq_neg.mpr ey).trans rb),
      (ratio cn xn).mpr ((sq_eq_sq_iff_eq_or_eq_neg.mpr ez).trans sc)⟩

/-- Two distinct parallel integral steps in the same positive square class
give a direct cutoff, using only the two equal cube gaps. -/
theorem square_class_cutoff {a b d e k u v Z C B : ℤ}
    (ap : 0 < a) (bp : 0 < b) (kp : 0 < k) (up : 0 < u) (vp : 0 < v)
    (Cp : 0 < C) (za : Z ≤ C*a) (zb : Z ≤ C*b)
    (kd : d=k*u^2) (ke : e=k*v^2) (de : d≠e)
    (dB : d≤B) (eB : e≤B) (eq : (a+d)^3-a^3=(b+e)^3-b^3) :
    12*Z < C*B^3 := by
  let X := u*(2*a+d)
  let Y := v*(2*b+e)
  have dp : 0 < d := by rw [kd]; positivity
  have ep : 0 < e := by rw [ke]; positivity
  have xp : 0 < X := by dsimp [X]; positivity
  have yp : 0 < Y := by dsimp [Y]; positivity
  have h : 3*k*(X+Y)*(X-Y)=e^3-d^3 := by
    dsimp [X,Y]
    linear_combination 4*eq-3*(2*a+d)^2*kd+3*(2*b+e)^2*ke
  have ne : X≠Y := by
    intro he
    rw [he,sub_self,mul_zero] at h
    exact de ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective
      (sub_eq_zero.mp h.symm).symm)
  have gap : 1 ≤ |X-Y| := by
    rcases lt_or_gt_of_ne ne with xy|yx
    · rw [abs_of_neg (sub_neg.mpr xy)]
      omega
    · rw [abs_of_pos (sub_pos.mpr yx)]
      omega
  have hsize : 3*k*(X+Y) ≤ |e^3-d^3| := by
    rw [←h,abs_mul,abs_of_pos (show 0<3*k*(X+Y) by positivity)]
    simpa using mul_le_mul_of_nonneg_left gap (show 0≤3*k*(X+Y) by positivity)
  have xlo : 2*a≤X := by
    change 2*a≤u*(2*a+d)
    nlinarith only [mul_nonneg (show 0≤u-1 by omega) (show 0≤2*a+d by positivity),dp]
  have ylo : 2*b≤Y := by
    change 2*b≤v*(2*b+e)
    nlinarith only [mul_nonneg (show 0≤v-1 by omega) (show 0≤2*b+e by positivity),ep]
  have before : 4*Z ≤ C*(X+Y) := by
    linarith only [za,zb,mul_le_mul_of_nonneg_left (add_le_add xlo ylo) Cp.le]
  have after : C*(X+Y) ≤ C*k*(X+Y) := by
    have q := mul_le_mul_of_nonneg_left (show 1≤k by omega) Cp.le
    simpa using mul_le_mul_of_nonneg_right q (add_nonneg xp.le yp.le)
  have low : 12*Z ≤ C*(3*k*(X+Y)) := by linear_combination 3*before+3*after
  have hi : |e^3-d^3| < B^3 := by
    apply abs_lt.mpr
    constructor <;> nlinarith only [pow_le_pow_left₀ dp.le dB 3,
      pow_le_pow_left₀ ep.le eB 3,show 0<d^3 by positivity,show 0<e^3 by positivity]
  exact low.trans_lt (mul_lt_mul_of_pos_left (hsize.trans_lt hi) Cp)

/-- The matching-square-class cutoff on a full comparable grid, with
B bounding the ordinary steps along the chosen pair of columns. -/
theorem comparable_square_class_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℕ} (comp : Comparable g C) {B k u v : ℤ}
    (kp : 0<k) (up : 0<u) (vp : 0<v) {r s j l : Fin 3}
    (rs : r<s) (jl : j<l)
    (kd : g r l-g r j=k*u^2) (ke : g s l-g s j=k*v^2)
    (dB : g r l-g r j≤B) (eB : g s l-g s j≤B) :
    12*g 2 2 < (C:ℤ)*B^3 := by
  have Cpos : 0<(C:ℤ) := by
    have e := (hg.2.1 2 2).trans_le (comp 2 2)
    exact pos_of_mul_pos_left e (hg.2.1 2 2).le
  have strict := mixed_difference_pos (g r j) (g r l) (g s j) (g s l)
    (hg.2.1 r j) (hg.2.2.1 r jl) (hg.2.2.2.1 j rs)
    ((AxialSearch.rectangle hg r s j l).trans (add_comm _ _))
  refine square_class_cutoff (hg.2.1 r j) (hg.2.1 s j) kp up vp Cpos
    (comp r j) (comp s j) kd ke (by omega) dB eB ?_
  rw [show g r j+(g r l-g r j)=g r l by ring, show g s j+(g s l-g s j)=g s l by ring]
  linarith only [AxialSearch.rectangle hg r s j l]

private theorem square_integer {q : ℚ} {n : ℤ} (e : q^2=n) :
    ∃ t : ℤ, t^2=n := by
  have h : q.den^2=1 := by rw [←Rat.den_pow,e,Rat.den_intCast]
  have H : q.den=1 := (Nat.pow_eq_one.mp h).resolve_right (by decide)
  refine ⟨q.num,?_⟩
  have eq := Rat.coe_int_num_of_den_eq_one H
  rw [←eq] at e
  exact_mod_cast e

/-- The three-step obstruction already occurs on genuine positive pairs.
The cube gap is shared and the two independent square classes are 13 and 43. -/
theorem independent_step_example :
    (115:ℤ)^3-72^3=1147627 ∧ (178:ℤ)^3-165^3=1147627 ∧
    (619:ℤ)^3-618^3=1147627 ∧ (619:ℤ)≤9*72 ∧
    (¬ ∃ q : ℚ, q^2=13) ∧ (¬ ∃ q : ℚ, q^2=43) ∧ (¬ ∃ q : ℚ, q^2=13*43) := by
  have mod5 : ∀ t : ZMod 5, t^2≠13 ∧ t^2≠43 := by decide +kernel
  have mod7 : ∀ t : ZMod 7, t^2≠13*43 := by decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · rintro ⟨q,h⟩
    obtain ⟨t,ht⟩ := square_integer (n := 13) h
    exact (mod5 (t:ZMod 5)).1 (by exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 5)) ht)
  · rintro ⟨q,h⟩
    obtain ⟨t,ht⟩ := square_integer (n := 43) h
    exact (mod5 (t:ZMod 5)).2 (by exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 5)) ht)
  · rintro ⟨q,h⟩
    have e : q^2=(((13*43:ℤ)):ℚ) := by simpa only [Int.cast_mul,Int.cast_ofNat] using h
    obtain ⟨t,ht⟩ := square_integer e
    have hc := congrArg (fun x : ℤ => (x:ZMod 7)) ht
    push_cast at hc
    exact mod7 (t:ZMod 7) hc

#print axioms phase_orbit_count
#print axioms step_pole_signs
#print axioms square_class_cutoff
#print axioms comparable_square_class_bound
#print axioms independent_step_example
#print axioms commonDen_eq
#print axioms comparable_cell_chart_bound
#print axioms comparable_parallel
#print axioms comparable_gap_chart_bound
#print axioms gap_boundary_iff
#print axioms real_gap_boundary
#print axioms all_phases_meet
#print axioms repeated_corner_models

end OMA.SemiMagicCubes.WholeSquareRungeGapCharts
