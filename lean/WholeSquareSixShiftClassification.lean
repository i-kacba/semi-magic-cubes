import WholeSquareSixShiftGrowth
import WholeSquareSixShiftShared
import WholeSquareSixShiftResidues
import WholeSquareSixShiftIsogeny

/-! Classification of the three simultaneous shifts and exclusion on all six grid bands. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftClassification

open WholeSquareSixShiftArithmetic
open WholeSquareSixShiftSaturation
open WholeSquareSixShiftDenominators
open WholeSquareSixShiftResidues
open WholeSquareSixShiftCanonical (heightLaw)
open WholeSquareSixShiftWeakThree (weak_of_nine generate)
open WholeSquareSixShiftIsogeny (at_most_nine)
open WholeSquareSixShiftLocal (local_digit)
open WholeSquareSixShiftGrowth (prime_growth)
open WholeSquareSixShiftBands
open WholeSquareParityRectangleShift (shiftThree)
open ResearchClaims WholeSquarePrimitiveFiniteness

theorem point_ext {x y u v : ℚ} (e : y^2=x^3+9) (f : v^2=u^3+9)
    (hx : x=u) (hy : y=v) : point x y e=point u v f := by subst u v; rfl

theorem avoiding_vertical (h : HeightLaw) {k : ℕ} (big : 2≤k) {x y : ℚ}
    (e : y^2=x^3+9) (atPoint : (k:ℤ) • B=point x y e) : x≠3 := by
  rintro rfl
  rcases same_X e (v:=6) (by norm_num) with eq|eq
  all_goals
    change _ = _ at eq
    have rr := congrArg h.value (atPoint.trans eq)
    rw [h.scale] at rr
    try rw [value_neg] at rr
    change (k:ℝ)^2*h.value B=h.value B at rr
    have bb := h.base
    have gp : (4:ℝ)≤(k:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left big 2
    nlinarith [mul_le_mul_of_nonneg_right gp (by linarith : 0≤h.value B)]

def Chart (n : ℕ) : Prop :=
  let q := positiveMultiple (R:=ℚ) n
  let x := q.X/q.D^2
  let y := q.Y/q.D^3
  q.D≠0 ∧ ∃ e : y^2=x^3+9, (n:ℤ) • B=point x y e

theorem positive_chart (h : HeightLaw) (n : ℕ) (nz : 0<n) : Chart n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      refine ⟨by decide,by exact ⟨by norm_num [positiveMultiple],by norm_num [positiveMultiple,B,point]⟩⟩
    | 2 =>
      refine ⟨by decide,by norm_num [positiveMultiple],?_⟩
      rw [show ((2:ℕ):ℤ)=2 by decide,two_B]; apply point_ext <;> norm_num [positiveMultiple]
    | k+3 =>
      let q := positiveMultiple (R:=ℚ) (k+2)
      let x := q.X/q.D^2
      let y := q.Y/q.D^3
      obtain ⟨dn,e,atPoint⟩ := ih (k+2) (by omega) (by omega)
      change q.D≠0 at dn; change y^2=x^3+9 at e
      change ((k+2:ℕ):ℤ) • B=point x y e at atPoint
      have ne := avoiding_vertical h (by omega : 2≤k+2) e atPoint
      have nzH : 3*q.D^2-q.X≠0 := by
        intro z; apply ne
        exact (div_eq_iff (pow_ne_zero 2 dn)).mpr (by linarith)
      obtain ⟨xe,ye⟩ := next_affine q dn nzH
      obtain ⟨eq,ch⟩ := chord_chart e (a:=3) (b:=6) (by norm_num) ne
      have re : ((next q).Y/(next q).D^3)^2=((next q).X/(next q).D^2)^3+9 := by
        rw [xe,ye]; exact eq
      refine ⟨mul_ne_zero dn nzH,re,?_⟩
      rw [show ((k+3:ℕ):ℤ)=((k+2:ℕ):ℤ)+1 by omega,add_zsmul,one_zsmul,atPoint]
      change point x y e+point 3 6 _=_
      rw [ch]; exact point_ext _ _ xe.symm ye.symm

theorem reading (h : HeightLaw) (n : ℤ) (nz : n≠0) : readValue n=(Y (n • B)-3)/3 := by
  obtain ⟨dn,e,rep⟩ := positive_chart h n.natAbs (Int.natAbs_pos.mpr nz)
  let q := positiveMultiple (R:=ℚ) n.natAbs
  change q.D≠0 at dn
  have intW := map_word (R:=ℚ) n
  have rwF : readValue n=(word (R:=ℚ) n).1/(word (R:=ℚ) n).2 := by
    unfold readValue; rw [←intW]
  rw [rwF]
  change ((if n<0 then -q.Y else q.Y)-3*q.D^3)/(3*q.D^3)=(Y (n • B)-3)/3
  change (n.natAbs:ℤ) • B=point (q.X/q.D^2) (q.Y/q.D^3) e at rep
  rw [Int.natCast_natAbs] at rep
  by_cases neg : n<0
  · rw [abs_of_neg neg,neg_zsmul] at rep
    have eq := congrArg Neg.neg rep
    rw [neg_neg,neg_chart] at eq
    rw [if_pos neg,eq]; change _=(- (q.Y/q.D^3)-3)/3
    field_simp [dn]
  · rw [abs_of_nonneg (by omega)] at rep
    rw [if_neg neg,rep]; change _=(q.Y/q.D^3-3)/3
    field_simp [dn]

theorem reading_nonzero (h : HeightLaw) {n : ℤ} (nz : n≠0) : readValue n≠0 := by
  rw [reading h n nz]
  have np : 0<h.value (n • B) := by
    rw [h.scale]
    exact mul_pos (sq_pos_of_ne_zero (by exact_mod_cast nz)) (by linarith [h.base.1])
  have pt : n • B≠0 := by intro e; rw [e,value_zero] at np; linarith
  obtain ⟨x,y,e,rep⟩ := affine_of_nonzero pt
  rw [rep]; intro no
  change (y-3)/3=0 at no
  have yy : y=3 := by linarith
  subst y
  have xx : x=0 := by
    have z : x^3=0 := by linarith
    exact (pow_eq_zero_iff (by decide : 3≠0)).mp z
  subst x
  have vt : h.value T=0 := by simpa [value_zero h] using value_translate h 0 1
  change n • B=T at rep
  rw [rep,vt] at np; linarith

theorem orbit : OrbitArithmetic where
  parametrize r hr := by
    obtain ⟨x,e⟩ := hr
    obtain ⟨n,n3,rep⟩ := shift_multiple e (generate (weak_of_nine at_most_nine) _)
    refine ⟨n,n3,?_⟩
    rw [reading heightLaw n (by omega),←rep]; change (3*(r^3+1)-3)/3=r^3; ring
  nonzero _ n3 := reading_nonzero heightLaw (by omega)
  height := ⟨heightLaw.value B,heightLaw.base.1,fun _ => concrete_denominators heightLaw (local_digit prime_growth)
    (fun m hm => reading heightLaw m (by omega))⟩

theorem rational_classification
    (r s : ℚ) : shiftThree r ∧ shiftThree s ∧ shiftThree (r*s) ↔
      (r=1 ∧ shiftThree s) ∨ (s=1 ∧ shiftThree r) :=
  rational_locus orbit r s

theorem five_rational_coordinates
    {r s x y z : ℚ} (hr : r^3+2=3*x^3) (hs : s^3+2=3*y^3) (ht : (r*s)^3+2=3*z^3) :
    (r=1 ∧ x=1 ∧ z=y) ∨ (s=1 ∧ y=1 ∧ z=x) :=
  five_coordinates orbit hr hs ht

theorem six_bands
    {g : Grid ℤ} (hg : g∈candidates) :
    ¬WholeSquareParityRectangleShift.threeOnRowBand g ∧
    ¬WholeSquareParityRectangleShift.threeOnRowBand (WholeSquareMixedCubicBand.transpose g) :=
  no_grid_band orbit hg


/-- The noncyclic conclusion uses the same nine canonical classes on both axes. -/
theorem six_unequal_supports {g : Grid ℤ} (hg : g∈candidates) :
    let different (c : Fin 3 → WholeSquareParityRectangleShift.ShiftRep) : Prop :=
      ¬∀ p : ℕ, p.Prime → (p∣(c 2).d ↔ p∣(c 0).d) ∧ (p∣(c 0).d ↔ p∣(c 1).d)
    (∀ i, different (WholeSquareSixShiftShared.cells hg i)) ∧
      (∀ j, different (fun i => WholeSquareSixShiftShared.cells hg i j)) := by
  dsimp only
  have row {u : Grid ℤ} (hu : u∈candidates) (i : Fin 3) :
      ¬∀ p : ℕ, p.Prime → (p∣(WholeSquareSixShiftShared.cells hu i 2).d ↔ p∣(WholeSquareSixShiftShared.cells hu i 0).d) ∧
        (p∣(WholeSquareSixShiftShared.cells hu i 0).d ↔ p∣(WholeSquareSixShiftShared.cells hu i 1).d) := by
    apply unequal_support orbit _ _ _ (WholeSquareSixShiftShared.row_product hu i)
    all_goals rw [WholeSquareSixShiftShared.cells,WholeSquareSixShiftShared.rep_ratio]
    all_goals exact (WholeSquareMixedCubicBand.ratio_range hu i _).2
  refine ⟨row hg,fun j same => row (WholeSquareSixShiftShared.transposed hg) j ?_⟩
  intro p hp
  rw [WholeSquareSixShiftShared.cells_transpose hg,WholeSquareSixShiftShared.cells_transpose hg,
    WholeSquareSixShiftShared.cells_transpose hg]
  exact same p hp


open WholeSquareParityRectangleShift (ShiftRep)
open WholeSquareSixShiftShared (cells transposed cells_transpose remainder_digit)

def digit (c : ShiftRep) (p : ℕ) : ZMod 3 := c.d.factorization p

/-- Two shared classes are independent when two prime valuation digits give a
nonzero two-by-two minor. The witnesses can depend on the band. -/
def HasMinor (c : Fin 3 → ShiftRep) : Prop :=
  ∃ i j : Fin 3, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    digit (c i) p*digit (c j) q-digit (c i) q*digit (c j) p≠0

theorem support_minor {c : Fin 3 → ShiftRep}
    (free : ∀ i p, (c i).d.factorization p<3)
    (diff : ¬∀ p : ℕ, p.Prime → (p∣(c 2).d ↔ p∣(c 0).d) ∧ (p∣(c 0).d ↔ p∣(c 1).d)) :
    HasMinor c := by
  have nz (i : Fin 3) {p : ℕ} (hp : p.Prime) : digit (c i) p≠0 ↔ p∣(c i).d := by
    change ((c i).d.factorization p:ZMod 3)≠0 ↔ _
    rw [Ne,ZMod.natCast_eq_zero_iff]
    have h := free i p
    have equiv : 0<(c i).d.factorization p ↔ p∣(c i).d :=
      ⟨fun z => Nat.dvd_of_factorization_pos z.ne',hp.factorization_pos_of_dvd (c i).d_ne⟩
    omega
  by_contra none
  apply diff
  intro p hp
  have incl (i j : Fin 3) (hit : p∣(c i).d) : p∣(c j).d := by
    by_contra miss
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (c j).no_one_two.1
    apply none
    refine ⟨i,j,p,q,hp,hq,?_⟩
    have z : digit (c j) p=0 := by_contra (fun h => miss ((nz j hp).mp h))
    rw [z,mul_zero,sub_zero]
    exact mul_ne_zero ((nz i hp).mpr hit) ((nz j hq).mpr dq)
  exact ⟨⟨incl 2 0,incl 0 2⟩,⟨incl 0 1,incl 1 0⟩⟩

theorem six_independent_pairs {g : Grid ℤ} (hg : g∈candidates) :
    (∀ i, HasMinor (cells hg i)) ∧ (∀ j, HasMinor (fun i => cells hg i j)) := by
  have free (i j : Fin 3) (p : ℕ) : (cells hg i j).d.factorization p<3 := by
    change (WholeSquareSixShiftShared.remainder _).factorization p<3
    rw [remainder_digit]; omega
  obtain ⟨rows,cols⟩ := six_unequal_supports hg
  exact ⟨fun i => support_minor (free i) (rows i),
    fun j => support_minor (fun i => free i j) (cols j)⟩


/-- Independence on all six bands and the row-column divisor bound on the same
nine classes, for every sorted integer grid and every positive common scale. -/
theorem full_grid {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ c : Grid ShiftRep,
      (∀ i j, (c i j).ratio=WholeSquareMixedCubicBand.ratio g i j ∧
        ∀ p : ℕ, (c i j).d.factorization p<3) ∧
      (∀ i, HasMinor (c i)) ∧ (∀ j, HasMinor (fun i => c i j)) ∧
      ∀ i j, (c i j).d ∣ (6*Nat.gcd (WholeSquareSixShiftShared.lineClass (c i))
        (WholeSquareSixShiftShared.lineClass (fun a => c a j)))^2 := by
  obtain ⟨d,u,dp,sort,prim,eq⟩ := PrimitiveRoots.primitive_factor hg
  have hu : u∈candidates := ⟨sort,prim⟩
  have same (i j : Fin 3) : WholeSquareMixedCubicBand.ratio g i j=WholeSquareMixedCubicBand.ratio u i j := by
    let a := WholeSquareMixedCubicBand.lo i
    let b := WholeSquareMixedCubicBand.hi i
    let v := WholeSquareMixedCubicBand.lo j
    let w := WholeSquareMixedCubicBand.hi j
    change (g a v:ℚ)*g b w/((g a w:ℚ)*g b v)=(u a v:ℚ)*u b w/((u a w:ℚ)*u b v)
    simp only [eq,Int.cast_mul]
    have dn : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
    have h1 : (u a w:ℚ)≠0 := by exact_mod_cast (sort.2.1 a w).ne'
    have h2 : (u b v:ℚ)≠0 := by exact_mod_cast (sort.2.1 b v).ne'
    field_simp [dn,h1,h2]
  obtain ⟨rows,cols⟩ := six_independent_pairs hu
  refine ⟨cells hu,fun i j => ⟨(WholeSquareSixShiftShared.rep_ratio ..).trans (same i j).symm,?_⟩,
    rows,cols,?_⟩
  · intro p
    change (WholeSquareSixShiftShared.remainder _).factorization p<3
    rw [remainder_digit]; omega
  · intro i j
    have col : cells (transposed hu) j=fun a => cells hu a j := funext (fun a => cells_transpose hu a j)
    simpa only [←col] using WholeSquareSixShiftShared.crossing_divisor hu i j

#print axioms full_grid

#print axioms support_minor
#print axioms six_independent_pairs

#print axioms six_unequal_supports
#print axioms point_ext
#print axioms avoiding_vertical
#print axioms positive_chart
#print axioms reading
#print axioms reading_nonzero
#print axioms orbit
#print axioms rational_classification
#print axioms five_rational_coordinates
#print axioms six_bands

end OMA.SemiMagicCubes.WholeSquareSixShiftClassification
