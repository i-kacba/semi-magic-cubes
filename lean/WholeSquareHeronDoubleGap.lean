import WholeSquareHeronTraceGapHeight

/-! Signed incidence and simultaneous spacing of two Heron product gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronDoubleGap

open scoped BigOperators
open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScale (ZTable)
open WholeSquareUnitaryScaleLocal (Grid pair trace corner)
open WholeSquareRarityCornerProduct (Physical height height_attained root_le_height)
open WholeSquareHeronTraceGapHeight (gap)
open WholeSquareHeronGlobalMenu (raw)

private theorem three_terms {R : Type*} [AddCommMonoid R] (f : I → R) (c : I) :
    f (first c)+f (second c)+f (third c)=∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases c <;> simp [first,second,third] <;> ac_rfl

/-- Two equal column sums give this cleared identity, without the
third column or any row sum. -/
theorem column_balance {R : Type*} [CommRing R] {x y a b u v S : R}
    (left : x+a+b=S) (right : y+u+v=S) :
    (x*a-y*u)+(x*b-y*v)=(x-y)*(S-x-y) := by
  linear_combination x*left-y*right

/-- With just two columns, two tied products at a shared row would
give a forbidden positive rational Fermat triple. -/
theorem two_column_flt {x y a b u v : ℚ} (xy : x≠y)
    (ap : 0<a) (bp : 0<b) (yp : 0<y) (S : ℚ)
    (left : x^3+a^3+b^3=S) (right : y^3+u^3+v^3=S) :
    ¬ ((x*a=y*u) ∧ (x*b=y*v)) := by
  rintro ⟨ta,tb⟩
  have ha := congrArg (fun z : ℚ => z^3) ta
  have hb := congrArg (fun z : ℚ => z^3) tb
  simp only [mul_pow] at ha hb
  have balance := column_balance left right
  rw [ha,hb,sub_self,sub_self,zero_add] at balance
  have injective : Function.Injective (fun z : ℚ => z^3) :=
    (Odd.strictMono_pow (by decide : Odd (3:ℕ))).injective
  have nz : x^3-y^3≠0 := sub_ne_zero.mpr (fun e => xy (injective e))
  have eq := (mul_eq_zero.mp balance.symm).resolve_left nz
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b y ap.ne' bp.ne' yp.ne'
  linarith only [left,eq]

/-- With both axes, the sum of the two incident signed value-product
gaps is a single axial difference times the complementary cell. -/
theorem incident_value_balance {R : Type*} [CommRing R] (v : Grid R) (S : R)
    (rows : ∀ i, ∑ j,v i j=S) (cols : ∀ j, ∑ i,v i j=S) (i c : I) :
    (pair v (first i) (first c)-pair v (first i) (second c))+
    (pair v (second i) (first c)-pair v (second i) (second c)) =
    (v i (first c)-v i (second c))*v i (third c) := by
  have fact (j : I) : pair v (first i) j+pair v (second i) j=
      v i j*(S-v i j) := by
    rw [←cols j,Fin.sum_univ_three]
    fin_cases i <;> simp [pair,first,second] <;> ring
  have row := (three_terms (v i) c).trans (rows i)
  calc
    _ = (pair v (first i) (first c)+pair v (second i) (first c))-
        (pair v (first i) (second c)+pair v (second i) (second c)) := by ring
    _ = _ := by
      rw [fact,fact,show v i (third c)=S-v i (first c)-v i (second c) by linear_combination row]
      ring

def axial (g : ZTable) (i c : I) : ℤ := g i (first c)^3-g i (second c)^3
def rootGap (g : ZTable) (r c : I) : ℤ := pair g r (first c)-pair g r (second c)
def productNorm (g : ZTable) (r c : I) : ℤ :=
  let a := pair g r (first c)
  let b := pair g r (second c)
  a^2+a*b+b^2

theorem gap_factor (g : ZTable) (r c : I) :
    gap g r c = rootGap g r c * productNorm g r c := by
  unfold gap rootGap productNorm
  ring

theorem incident_balance {g : ZTable} {S : ℤ} (h : Physical g S) (i c : I) :
    gap g (first i) c+gap g (second i) c = axial g i c * g i (third c)^3 := by
  simpa [gap,axial,pair,mul_pow] using
    incident_value_balance (fun i j => g i j^3) S h.rows h.cols i c

/-- The same identity retains signs when spacing is measured before
cubing the two row-pair products. -/
theorem signed_root_gap_balance {g : ZTable} {S : ℤ} (h : Physical g S) (i c : I) :
    let x := g i (first c)
    let y := g i (second c)
    rootGap g (first i) c * productNorm g (first i) c +
      rootGap g (second i) c * productNorm g (second i) c =
      (x-y)*(x^2+x*y+y^2)*g i (third c)^3 := by
  rw [←gap_factor,←gap_factor,incident_balance h i c]
  unfold axial
  dsimp
  ring

/-- The incident sums recover the three signed gaps exactly. -/
theorem inverse_incident {g : ZTable} {S : ℤ} (h : Physical g S) (c : I) :
    let w (i : I) := axial g i c * g i (third c)^3
    2*gap g 0 c=w 0+w 1-w 2 ∧
      2*gap g 1 c=w 0+w 2-w 1 ∧ 2*gap g 2 c=w 1+w 2-w 0 := by
  let w (i : I) := axial g i c * g i (third c)^3
  have e₀ : gap g 0 c+gap g 1 c=w 0 := incident_balance h 0 c
  have e₁ : gap g 0 c+gap g 2 c=w 1 := incident_balance h 1 c
  have e₂ : gap g 1 c+gap g 2 c=w 2 := incident_balance h 2 c
  change 2*gap g 0 c=w 0+w 1-w 2 ∧
    2*gap g 1 c=w 0+w 2-w 1 ∧ 2*gap g 2 c=w 1+w 2-w 0
  refine ⟨?_,?_,?_⟩ <;> linarith only [e₀,e₁,e₂]

private theorem cube_mono : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem endpoints_ne (c : I) : first c ≠ second c := by
  fin_cases c <;> decide

private theorem axial_ne {g : ZTable} {S : ℤ} (h : Physical g S) (i c : I) :
    axial g i c ≠ 0 := by
  intro eq
  have t := cube_mono.injective (sub_eq_zero.mp eq)
  exact endpoints_ne c ((h.distinct t).2)

private theorem incident_labels :
    ∀ r s : I, r≠s → ∃ i : I,
      (first i=r ∧ second i=s) ∨ (first i=s ∧ second i=r) := by
  decide +kernel

/-- There is at most one zero gap for a fixed pair of columns. -/
theorem no_double_tie {g : ZTable} {S : ℤ} (h : Physical g S)
    (c : I) {r s : I} (rs : r≠s) :
    ¬ (gap g r c=0 ∧ gap g s c=0) := by
  rintro ⟨hr,hs⟩
  obtain ⟨i,hi|hi⟩ := incident_labels r s rs
  all_goals
    have bal := incident_balance h i c
    rw [hi.1,hi.2,hr,hs,zero_add] at bal
    exact (mul_ne_zero (axial_ne h i c) (pow_ne_zero _ (h.pos _ _).ne')) bal.symm

/-- The nonzero gaps include both signs on every pair of columns. -/
theorem both_gap_signs {g : ZTable} {S : ℤ} (h : Physical g S) (c : I) :
    ∃ r s : I, 0<gap g r c ∧ gap g s c<0 := by
  have sum : (∑ i, axial g i c)=0 := by
    simp [axial,Finset.sum_sub_distrib,h.cols]
  rw [Fin.sum_univ_three] at sum
  have pos : ∃ r : I, 0<gap g r c := by
    by_contra! no
    have read (i : I) : axial g i c≤0 := by
      by_contra! b
      have positive := mul_pos b (pow_pos (h.pos i (third c)) 3)
      rw [←incident_balance h i c] at positive
      linarith only [positive,no (first i),no (second i)]
    have strict := lt_of_le_of_ne (read 0) (axial_ne h 0 c)
    linarith only [strict,read 1,read 2,sum]
  have neg : ∃ r : I, gap g r c<0 := by
    by_contra! no
    have read (i : I) : 0≤axial g i c := by
      by_contra! b
      have negative := mul_neg_of_neg_of_pos b (pow_pos (h.pos i (third c)) 3)
      rw [←incident_balance h i c] at negative
      linarith only [negative,no (first i),no (second i)]
    have strict := lt_of_le_of_ne (read 0) (axial_ne h 0 c).symm
    linarith only [strict,read 1,read 2,sum]
  obtain ⟨r,hr⟩ := pos
  obtain ⟨s,hs⟩ := neg
  exact ⟨r,s,hr,hs⟩

theorem two_nonzero_gaps {g : ZTable} {S : ℤ} (h : Physical g S) (c : I) :
    ∃ r s : I, r≠s ∧ gap g r c≠0 ∧ gap g s c≠0 := by
  obtain ⟨r,s,hr,hs⟩ := both_gap_signs h c
  have rs : r≠s := by intro e; subst s; linarith only [hr,hs]
  exact ⟨r,s,rs,hr.ne',hs.ne⟩

theorem transpose_physical {g : ZTable} {S : ℤ} (h : Physical g S) :
    Physical (fun i j => g j i) S := by
  refine ⟨fun i j => h.pos j i,?_,h.cols,h.rows⟩
  intro i j k l eq
  have e := h.distinct eq
  exact ⟨e.2,e.1⟩

/-- The two small gaps must together pay the exact axial cube
difference times the complementary cube. -/
theorem simultaneous_lower {g : ZTable} {S : ℤ} (h : Physical g S) (i c : I) :
    |axial g i c| * g i (third c)^3 ≤ 2*max |gap g (first i) c| |gap g (second i) c| := by
  have eq : |gap g (first i) c+gap g (second i) c| =
      |axial g i c| * g i (third c)^3 := by
    rw [incident_balance h i c,abs_mul,abs_of_pos (pow_pos (h.pos i (third c)) 3)]
  rw [←eq]
  calc
    _ ≤ |gap g (first i) c| + |gap g (second i) c| := abs_add_le _ _
    _ ≤ _ := by
      linarith only [le_max_left |gap g (first i) c| |gap g (second i) c|,
        le_max_right |gap g (first i) c| |gap g (second i) c|]

private theorem axial_spacing {x y m : ℤ} (mp : 0 < m) (xm : m ≤ x) (ym : m ≤ y) (xy : x≠y) :
    3*m^2+3*m+1 ≤ |x^3-y^3| := by
  have lower {a b : ℤ} (am : m≤a) (ab : a<b) : 3*m^2+3*m+1≤b^3-a^3 := by
    have next := cube_mono.monotone (show a+1≤b by omega)
    have square := pow_le_pow_left₀ mp.le am 2
    nlinarith only [next,square,am]
  rcases lt_or_gt_of_ne xy with hx|hy
  · rw [abs_of_neg (sub_neg.mpr (cube_mono hx))]
    linarith only [lower xm hx]
  · rw [abs_of_pos (sub_pos.mpr (cube_mono hy))]
    exact lower ym hy

private theorem endpoint_roots_ne {g : ZTable} {S : ℤ} (h : Physical g S) (i c : I) :
    g i (first c)≠g i (second c) := fun eq => endpoints_ne c ((h.distinct eq).2)

theorem incident_spacing {g : ZTable} {S m : ℤ} (h : Physical g S) (mp : 0 < m)
    (lower : ∀ i j, m ≤ g i j) (i c : I) :
    m^3*(3*m^2+3*m+1) ≤ 2*max |gap g (first i) c| |gap g (second i) c| := by
  have step := axial_spacing mp (lower i (first c)) (lower i (second c)) (endpoint_roots_ne h i c)
  have size := cube_mono.monotone (lower i (third c))
  calc
    _ = (3*m^2+3*m+1)*m^3 := by ring
    _ ≤ |axial g i c| * g i (third c)^3 :=
      mul_le_mul step size (pow_nonneg mp.le _) (abs_nonneg _)
    _ ≤ _ := simultaneous_lower h i c

private theorem two_of_incident {P : I → Prop}
    (h : ∀ i, P (first i) ∨ P (second i)) : ∃ r s, r≠s ∧ P r ∧ P s := by
  have h01 : P 0 ∨ P 1 := h 0
  have h02 : P 0 ∨ P 2 := h 1
  have h12 : P 1 ∨ P 2 := h 2
  rcases h01 with h0|h1
  · rcases h12 with h1|h2
    · exact ⟨0,1,by decide,h0,h1⟩
    · exact ⟨0,2,by decide,h0,h2⟩
  · rcases h02 with h0|h2
    · exact ⟨0,1,by decide,h0,h1⟩
    · exact ⟨1,2,by decide,h1,h2⟩

theorem two_cubed_spacing {g : ZTable} {S m : ℤ} (h : Physical g S) (mp : 0 < m)
    (lower : ∀ i j, m ≤ g i j) (c : I) : ∃ r s : I, r≠s ∧
    m^3*(3*m^2+3*m+1)≤2 * |gap g r c| ∧ m^3*(3*m^2+3*m+1)≤2 * |gap g s c| := by
  apply two_of_incident
  intro i
  have bound := incident_spacing h mp lower i c
  rcases le_total |gap g (first i) c| |gap g (second i) c| with le|le
  · exact Or.inr (by rwa [max_eq_right le] at bound)
  · exact Or.inl (by rwa [max_eq_left le] at bound)

theorem cubed_gap_upper {g : ZTable} {S Z : ℤ} (h : Physical g S)
    (upper : ∀ i j, g i j≤Z) (r c : I) :
    |gap g r c| ≤ 3*Z^4 * |rootGap g r c| := by
  let a := pair g r (first c)
  let b := pair g r (second c)
  have ap : 0<a := mul_pos (h.pos _ _) (h.pos _ _)
  have bp : 0<b := mul_pos (h.pos _ _) (h.pos _ _)
  have zp : 0<Z := (h.pos 0 0).trans_le (upper _ _)
  have ale : a≤Z^2 := by
    rw [pow_two]
    exact mul_le_mul (upper _ _) (upper _ _) (h.pos _ _).le zp.le
  have ble : b≤Z^2 := by
    rw [pow_two]
    exact mul_le_mul (upper _ _) (upper _ _) (h.pos _ _).le zp.le
  have bb : a^2+a*b+b^2 ≤ 3*Z^4 := by
    have a2 := pow_le_pow_left₀ ap.le ale 2
    have b2 := pow_le_pow_left₀ bp.le ble 2
    have ab := mul_le_mul ale ble bp.le (sq_nonneg Z)
    nlinarith only [a2,b2,ab]
  change |a^3-b^3| ≤ 3*Z^4 * |a-b|
  rw [show a^3-b^3=(a^2+a*b+b^2)*(a-b) by ring,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right bb (abs_nonneg _)

theorem two_root_spacing {g : ZTable} {S m Z : ℤ} (h : Physical g S) (mp : 0 < m)
    (lower : ∀ i j, m ≤ g i j) (upper : ∀ i j, g i j≤Z) (c : I) :
    ∃ r s : I, r≠s ∧ m^3*(3*m^2+3*m+1)≤6*Z^4 * |rootGap g r c| ∧
      m^3*(3*m^2+3*m+1)≤6*Z^4 * |rootGap g s c| := by
  obtain ⟨r,s,rs,hr,hs⟩ := two_cubed_spacing h mp lower c
  refine ⟨r,s,rs,?_,?_⟩
  · nlinarith only [hr,cubed_gap_upper h upper r c]
  · nlinarith only [hs,cubed_gap_upper h upper s c]

/-- Using the maximum root as the complementary cell gives an
unconditional cubic lower floor for the largest cubed product gap. -/
theorem maximum_gap_floor {g : ZTable} {S : ℤ} (h : Physical g S) :
    ∃ r c : I, 7*height g^3 ≤ 2 * |gap g r c| := by
  obtain ⟨i,j,hij⟩ := height_attained g
  rw [hij]
  have surj : ∀ j : I, ∃ c : I, third c=j := by decide +kernel
  obtain ⟨c,hc⟩ := surj j
  have ax : 7≤ |axial g i c| := by
    simpa [axial] using axial_spacing (m:=1) (by decide)
      (h.pos i (first c)) (h.pos i (second c)) (endpoint_roots_ne h i c)
  have bound' := simultaneous_lower h i c
  rw [hc] at bound'
  have bound : 7*g i j^3 ≤ 2*max |gap g (first i) c| |gap g (second i) c| :=
    (mul_le_mul_of_nonneg_right ax (pow_nonneg (h.pos i j).le 3)).trans bound'
  rcases le_total |gap g (first i) c| |gap g (second i) c| with le|le
  · exact ⟨second i,c,bound.trans_eq (congrArg (fun u : ℤ => 2*u) (max_eq_right le))⟩
  · exact ⟨first i,c,bound.trans_eq (congrArg (fun u : ℤ => 2*u) (max_eq_left le))⟩

def ConstantPacket (g : ZTable) (r : I) : Prop := ∀ j : I, pair g r j=pair g r 0

/-- The other parallel packets have nonzero gaps across all column pairs. -/
theorem constant_parallel {g : ZTable} {S : ℤ} (h : Physical g S)
    {r s : I} (rs : r≠s) (constant : ConstantPacket g r) (c : I) : gap g s c≠0 := by
  intro eq
  apply no_double_tie h c rs
  refine ⟨?_,eq⟩
  unfold gap
  rw [constant (first c),constant (second c),sub_self]

theorem constant_packet_discriminant {g : ZTable} {S : ℤ} (h : Physical g S) {r : I}
    (constant : ConstantPacket g r) : raw g=-3*(pair g r 0)^6 := by
  have key := WholeSquareHeronSexticMenu.common_D (fun i j => g i j^3) S h.rows h.cols r 0
  have read (j : I) : pair (fun i j => g i j^3) r j = (pair g r 0)^3 := by
    rw [←constant j]
    simp [pair,mul_pow]
  unfold trace corner at key
  simp only [read] at key
  unfold raw
  linear_combination -key

/-- Perpendicular constant packets give opposite equal roots at their
crossing rectangle. Thus at most one constant packet exists over both axes. -/
theorem constant_perpendicular {g : ZTable} {S : ℤ} (h : Physical g S)
    {r c : I} (row : ConstantPacket g r)
    (col : ConstantPacket (fun i j => g j i) c) : False := by
  let a := g (first r) (first c)
  let b := g (first r) (second c)
  let d := g (second r) (first c)
  let e := g (second r) (second c)
  have left : a*d=b*e := (row (first c)).trans (row (second c)).symm
  have right : a*b=d*e := (col (first r)).trans (col (second r)).symm
  have f : a*((d-b)*(d+b))=0 := by linear_combination d*left-b*right
  have mid := (mul_eq_zero.mp f).resolve_left (h.pos _ _).ne'
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp mid).resolve_right (add_pos (h.pos _ _) (h.pos _ _)).ne')
  exact endpoints_ne c ((h.distinct eq).2)

#print axioms column_balance
#print axioms two_column_flt
#print axioms incident_value_balance
#print axioms incident_balance
#print axioms gap_factor
#print axioms signed_root_gap_balance
#print axioms inverse_incident
#print axioms no_double_tie
#print axioms both_gap_signs
#print axioms two_nonzero_gaps
#print axioms transpose_physical
#print axioms simultaneous_lower
#print axioms incident_spacing
#print axioms two_cubed_spacing
#print axioms cubed_gap_upper
#print axioms two_root_spacing
#print axioms maximum_gap_floor
#print axioms constant_parallel
#print axioms constant_packet_discriminant
#print axioms constant_perpendicular
end OMA.SemiMagicCubes.WholeSquareHeronDoubleGap
