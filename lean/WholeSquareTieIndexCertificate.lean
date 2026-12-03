import WholeSquareTieIndexSieve
import WitnessFixedSumFactor

/-! Small-period certificates for the signed-index equations on the three Plane charts.
The literal data are witnesses. The kernel checks the full orbit, its affine readings
and every possible third reading for each pair of interior indices. -/
namespace OMA.SemiMagicCubes.WholeSquareTieIndexCertificate

set_option maxRecDepth 8192

open ExclusiveDiagonalMW (addN mulN inv)
open OMA.WitnessFixedSum (powMod powMod_eq)

abbrev Coords := Option (ℕ × ℕ)

def step (p : ℕ) : Coords → Coords
  | none => some (3,6)
  | some (x,y) =>
    if x=3 ∧ y=(p-6)%p then none else
    let s := if x=3 then 3*x^2*powMod (2*y) (p-2) p%p
      else (y+(p-6))*powMod (x+(p-3)) (p-2) p%p
    let X := (s^2+(p-x)+(p-3))%p
    some (X,(p-(s*(X+(p-x))+y)%p)%p)

theorem step_eq {p : ℕ} (hp : p-2 < 18446744073709551616) (P : Coords) :
    step p P = addN p P (some (3,6)) := by
  rcases P with _ | ⟨x,y⟩
  · rfl
  · simp only [step,addN,inv,powMod_eq hp]

/-- Every checked edge starts at the preceding scalar multiple, including the edge
back to infinity. Exact order is unnecessary. -/
theorem orbit_eq {p t : ℕ} (hp : p-2 < 18446744073709551616) (c : List Coords)
    (start : (getElem! c (0)) = none)
    (edges : ∀ i : Fin t, step p (getElem! c (i.val)) = (getElem! c (i.val+1))) {k : ℕ} (bound : k≤t) :
    mulN p (some (3,6)) k = (getElem! c (k)) := by
  induction k with
  | zero => exact start.symm
  | succ k ih =>
    rw [mulN, ih (by omega), ←step_eq hp]
    exact edges ⟨k,by omega⟩

def readingCheck {p : ℕ} (P : Coords) (u : ZMod p) : Bool :=
  match P with
  | none => false
  | some (_,y) => decide (3*u+3 = (y : ZMod p))

/-- The three comparisons share their pair coefficients and their orbit data. -/
def excludesInterior {p : ℕ} (r : List (ZMod p)) : Bool :=
  r.tail.all fun u => r.tail.all fun v =>
    let e := (1-u)*(1-v)
    let s := 2-u-v
    let t := 1-u*v
    let f := (1-v)^2
    r.all fun w => ((1-w)*s != e) && ((1-w)*(s-e) != e) && ((1-w)*t != f)

structure Table (p d : ℕ) where
  orbit : List Coords
  reads : List (ZMod p)
  start : (getElem! orbit (0)) = none
  stop : (getElem! orbit (3*d)) = none
  edges : ∀ i : Fin (3*d), step p (getElem! orbit (i.val)) = (getElem! orbit (i.val+1))
  values : ∀ i : Fin d, readingCheck (getElem! orbit (1+3*i.val)) (getElem! reads (i.val)) = true
  covered : ∀ i : Fin d, (getElem! reads (i.val)) ∈ reads ∧ (i.val = 0 ∨ (getElem! reads (i.val)) ∈ reads.tail)
  checked : excludesInterior reads = true


open WholeSquareTieIndexSieve (LocalEquation RationalEquation eligible localReading readCoords
  transfers localReading_of_mulN)
open WholeSquareSixShiftBands (readValue)

theorem excludesInterior_sound {p : ℕ} (r : List (ZMod p)) (check : excludesInterior r)
    {u v w : ZMod p} (hu : u ∈ r.tail) (hv : v ∈ r.tail) (hw : w ∈ r) (kind : Fin 3) :
    ¬ LocalEquation kind (u,1) (v,1) (w,1) := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check u hu) v hv) w hw
  simp only [Bool.and_eq_true, bne_iff_ne] at a
  obtain ⟨⟨hs,hd⟩,hp⟩ := a
  fin_cases kind <;> simp_all [LocalEquation]

theorem period_residue {d : ℕ} (hd : 0<d) {n : ℤ} (hn : n%3=1) :
    (n % ((3*d : ℕ) : ℤ)).toNat = 1+3*((n/3)%(d:ℤ)).toNat := by
  let h := n/3
  have pos : (0:ℤ)<d := by exact_mod_cast hd
  have lo := Int.emod_nonneg h (by omega : (d:ℤ)≠0)
  have hi := Int.emod_lt_of_pos h pos
  have hn' : n=1+3*h := by dsimp [h]; omega
  have split : n=(1+3*(h%d))+(3*(d:ℤ))*(h/d) := by
    calc
      n = 1+3*(h%d+(d:ℤ)*(h/d)) := by rwa [Int.emod_add_mul_ediv]
      _ = _ := by ring
  change (n % ((3:ℤ)*d)).toNat = 1+3*(h%d).toNat
  conv_lhs => rw [split, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The signed multiplier selects one checked affine residue. Only the zero
residue of (n−1)/3 is permitted to use the first entry. -/
theorem reading_mem {p d : ℕ} [Fact p.Prime] (away : ¬p∣6)
    (hp : 6<p) (small : p-2 < 18446744073709551616) (hd : 0<d) (T : Table p d)
    {n : ℤ} (hn : n%3=1) :
    ∃ u ∈ T.reads, localReading away n=(u,1) ∧ ((d:ℤ)∣n/3 ∨ u ∈ T.reads.tail) := by
  have base : some ((3:ZMod p).val,(6:ZMod p).val) = (some (3,6) : Coords) := by
    have a := ZMod.val_cast_of_lt (show 3<p by omega)
    have b := ZMod.val_cast_of_lt hp
    simpa using congrArg₂ (fun x y : ℕ => some (x,y)) a b
  have ann := (orbit_eq small T.orbit T.start T.edges (le_refl (3*d))).trans T.stop
  have h := localReading_of_mulN away (show 0<3*d by omega) (base.symm ▸ ann) n
  let i : Fin d := ⟨((n/3)%(d:ℤ)).toNat, by
    have pos : (0:ℤ)<d := by exact_mod_cast hd
    have hi := Int.emod_lt_of_pos (n/3) pos
    omega⟩
  have idx := period_residue hd hn
  change (n % ((3*d : ℕ) : ℤ)).toNat = 1+3*i.val at idx
  rw [base, idx, orbit_eq small T.orbit T.start T.edges (by have := i.isLt; omega)] at h
  obtain ⟨mem,axis⟩ := T.covered i
  refine ⟨_,mem,h.trans ?_,axis.imp (fun z => ?_) id⟩
  · have c := T.values i
    cases e : getElem! T.orbit (1+3*i.val) with
    | none => simp [e,readingCheck] at c
    | some s =>
      rcases s with ⟨x,y⟩
      simp only [e,readingCheck,decide_eq_true_eq] at c
      change (((y:ZMod p)-3)/3,1) = (_,1)
      congr 1
      apply (div_eq_iff ?_).2
      · linear_combination -c
      · intro hz
        have h3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
        exact away (dvd_trans h3 (by decide))
  · apply Int.dvd_of_emod_eq_zero
    change ((n/3)%(d:ℤ)).toNat=0 at z
    have lo := Int.emod_nonneg (n/3) (by omega : (d:ℤ) ≠ 0)
    omega

/-- Passing all indicated projective tests. -/
def Passes (ps : List ℕ) (kind : Fin 3) (n m k : ℤ) : Prop :=
  ∀ p ∈ ps, ∀ [Fact p.Prime] (away : ¬p∣6),
    LocalEquation kind (localReading away n) (localReading away m) (localReading away k)

theorem passes_of_rational (ps : List ℕ) (kind : Fin 3) {n m k : ℤ}
    (hn : n%3=1) (hm : m%3=1) (hk : k%3=1)
    (eqn : RationalEquation kind (readValue n) (readValue m) (readValue k)) :
    Passes ps kind n m k := by
  intro p _ inst away
  exact transfers away kind (by omega : n≠0) (by omega : m≠0) (by omega : k≠0) eqn

/-- Each survivor of the listed tests has this divisor in the product of its
first two quotient indices. The third index has no height cap. -/
def ProductDivisor (ps : List ℕ) (d : ℕ) : Prop :=
  ∀ (kind : Fin 3) {n m k : ℤ}, n%3=1 → m%3=1 → k%3=1 →
    Passes ps kind n m k → d ∣ ((n/3)*(m/3)).natAbs

theorem divisor_of_table {p d : ℕ} [Fact p.Prime] (away : ¬p∣6)
    (hp : 6<p) (small : p-2 < 18446744073709551616) (hd : 0<d) (T : Table p d) :
    ProductDivisor [p] d := by
  intro kind n m k hn hm hk checks
  have eqn := checks p (by simp) away
  obtain ⟨u,_,eu,hu⟩ := reading_mem away hp small hd T hn
  obtain ⟨v,_,ev,hv⟩ := reading_mem away hp small hd T hm
  obtain ⟨w,hw,ew,_⟩ := reading_mem away hp small hd T hk
  rw [eu,ev,ew] at eqn
  change (d:ℤ).natAbs ∣ _
  apply Int.natAbs_dvd_natAbs.mpr
  rcases hu with hu|hu
  · exact dvd_mul_of_dvd_left hu _
  rcases hv with hv|hv
  · exact dvd_mul_of_dvd_right hv _
  exact (excludesInterior_sound T.reads T.checked hu hv hw kind eqn).elim

theorem product_coprime {a b : ℕ} {ps qs : List ℕ} (cop : a.Coprime b)
    (ha : ProductDivisor ps a) (hb : ProductDivisor qs b) : ProductDivisor (ps++qs) (a*b) := by
  intro kind n m k hn hm hk checks
  apply cop.mul_dvd_of_dvd_of_dvd
  · exact ha kind hn hm hk (fun p hp => checks p (List.mem_append_left _ hp))
  · exact hb kind hn hm hk (fun p hp => checks p (List.mem_append_right _ hp))

theorem no_survivor_of_product {D M : ℕ} {ps : List ℕ} (dvd : ProductDivisor ps D) (size : M*M<D)
    {bound : ℤ} (scale : bound≤3*(M:ℤ)+1)
    (kind : Fin 3) {n m k : ℤ} (hn : eligible bound n) (hm : eligible bound m)
    (hk : k%3=1) : ¬ Passes ps kind n m k := by
  intro eqn
  have limits {x : ℤ} (hx : eligible bound x) : (x/3).natAbs≤M ∧ x/3≠0 := by
    obtain ⟨hl,hu,cong,ne⟩ := hx
    constructor
    · have h : |x/3| ≤ (M:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
      rw [←Int.natCast_natAbs] at h
      exact_mod_cast h
    · omega
  obtain ⟨an,nn⟩ := limits hn
  obtain ⟨am,mn⟩ := limits hm
  have divides := dvd kind hn.2.2.1 hm.2.2.1 hk eqn
  have positive := Int.natAbs_pos.mpr (mul_ne_zero nn mn)
  have lowerBound := Nat.le_of_dvd positive divides
  rw [Int.natAbs_mul] at lowerBound
  exact (Nat.not_lt_of_ge (lowerBound.trans (Nat.mul_le_mul an am))) size

def orbit8 : List Coords :=
  [none, some (3,6), some (19305,8047), some (3314,16230), some (1728,18920),
    some (17113,13902), some (7171,15555), some (14210,15105), some (13606,19732), some (4952,18179),
    some (1363,3759), some (13377,5697), some (282,0), some (13377,14896), some (1363,16834),
    some (4952,2414), some (13606,861), some (14210,5488), some (7171,5038), some (17113,6691),
    some (1728,1673), some (3314,4363), some (19305,12546), some (3,20587), none]

def reads8 : List (ZMod 20593) :=
  [1, 13170, 5034, 1252, 18693, 286, 15958, 4181]

def table8 : Table 20593 8 where
  orbit := orbit8
  reads := reads8
  start := by decide +kernel
  stop := by decide +kernel
  edges := by decide +kernel
  values := by decide +kernel
  covered := by decide +kernel
  checked := by decide +kernel

theorem divisor8 : ProductDivisor [20593] 8 := by
  let : Fact (Nat.Prime 20593) := ⟨by norm_num1⟩
  exact divisor_of_table (p:=20593) (by decide) (by decide) (by decide) (by decide) table8

def orbit9 : List Coords :=
  [none, some (3,6), some (11451,14954), some (16572,12227), some (14277,17035),
    some (2269,15901), some (9668,16105), some (40,20106), some (6,15), some (0,3),
    some (20357,20358), some (11402,12538), some (7413,3905), some (16633,1272), some (16633,19087),
    some (7413,16454), some (11402,7821), some (20357,1), some (0,20356), some (6,20344),
    some (40,253), some (9668,4254), some (2269,4458), some (14277,3324), some (16572,8132),
    some (11451,5405), some (3,20353), none]

def reads9 : List (ZMod 20359) :=
  [1, 19250, 6701, 6785, 423, 2606, 20353, 1485, 8587]

def table9 : Table 20359 9 where
  orbit := orbit9
  reads := reads9
  start := by decide +kernel
  stop := by decide +kernel
  edges := by decide +kernel
  values := by decide +kernel
  covered := by decide +kernel
  checked := by decide +kernel

theorem divisor9 : ProductDivisor [20359] 9 := by
  let : Fact (Nat.Prime 20359) := ⟨by norm_num1⟩
  exact divisor_of_table (p:=20359) (by decide) (by decide) (by decide) (by decide) table9

def orbit11 : List Coords :=
  [none, some (3,6), some (350,617), some (378,858), some (61,1111),
    some (545,472), some (946,530), some (137,434), some (691,780), some (518,678),
    some (597,355), some (898,922), some (412,790), some (236,426), some (15,517),
    some (337,183), some (999,1033), some (999,90), some (337,940), some (15,606),
    some (236,697), some (412,333), some (898,201), some (597,768), some (518,445),
    some (691,343), some (137,689), some (946,593), some (545,651), some (61,12),
    some (378,265), some (350,506), some (3,1117), none]

def reads11 : List (ZMod 1123) :=
  [1, 1118, 518, 866, 141, 1092, 201, 66, 862, 216, 542]

def table11 : Table 1123 11 where
  orbit := orbit11
  reads := reads11
  start := by decide +kernel
  stop := by decide +kernel
  edges := by decide +kernel
  values := by decide +kernel
  covered := by decide +kernel
  checked := by decide +kernel

theorem divisor11 : ProductDivisor [1123] 11 := by
  let : Fact (Nat.Prime 1123) := ⟨by norm_num1⟩
  exact divisor_of_table (p:=1123) (by decide) (by decide) (by decide) (by decide) table11

def orbit13 : List Coords :=
  [none, some (3,6), some (1252,12219), some (18500,753), some (7540,14788),
    some (15088,3813), some (2052,11735), some (11573,6683), some (9976,19922), some (17570,10000),
    some (5856,14802), some (18410,451), some (9374,3698), some (19520,3063), some (5591,17171),
    some (6264,13878), some (19785,14615), some (5768,9917), some (12837,17979), some (3863,13820),
    some (3863,6227), some (12837,2068), some (5768,10130), some (19785,5432), some (6264,6169),
    some (5591,2876), some (19520,16984), some (9374,16349), some (18410,19596), some (5856,5245),
    some (17570,10047), some (9976,125), some (11573,13364), some (2052,8312), some (15088,16234),
    some (7540,5259), some (18500,19294), some (1252,7828), some (3,20041), none]

def reads13 : List (ZMod 20047) :=
  [1, 18293, 8909, 4933, 1020, 11553, 11288, 10058, 7640, 6531, 6723, 18775,
    15973]

def table13 : Table 20047 13 where
  orbit := orbit13
  reads := reads13
  start := by decide +kernel
  stop := by decide +kernel
  edges := by decide +kernel
  values := by decide +kernel
  covered := by decide +kernel
  checked := by decide +kernel

theorem divisor13 : ProductDivisor [20047] 13 := by
  let : Fact (Nat.Prime 20047) := ⟨by norm_num1⟩
  exact divisor_of_table (p:=20047) (by decide) (by decide) (by decide) (by decide) table13

def orbit17 : List Coords :=
  [none, some (3,6), some (191524,217310), some (39553,164884), some (145378,172042),
    some (22618,27235), some (33857,162404), some (169922,135247), some (98351,40276), some (40875,100722),
    some (137556,127986), some (88405,181080), some (73643,215810), some (37162,167833), some (191274,146439),
    some (62696,213394), some (8844,78215), some (229796,27789), some (32192,92013), some (146001,82176),
    some (147694,134750), some (22258,50874), some (40035,74172), some (229830,123126), some (65820,227111),
    some (151821,159594), some (151821,76129), some (65820,8612), some (229830,112597), some (40035,161551),
    some (22258,184849), some (147694,100973), some (146001,153547), some (32192,143710), some (229796,207934),
    some (8844,157508), some (62696,22329), some (191274,89284), some (37162,67890), some (73643,19913),
    some (88405,54643), some (137556,107737), some (40875,135001), some (98351,195447), some (169922,100476),
    some (33857,73319), some (22618,208488), some (145378,63681), some (39553,70839), some (191524,18413),
    some (3,235717), none]

def reads17 : List (ZMod 235723) :=
  [1, 214495, 202230, 42661, 213092, 104645, 27391, 24723, 53197, 194680, 112231, 226459,
    186909, 175362, 65148, 69495, 84711]

def table17 : Table 235723 17 where
  orbit := orbit17
  reads := reads17
  start := by decide +kernel
  stop := by decide +kernel
  edges := by decide +kernel
  values := by decide +kernel
  covered := by decide +kernel
  checked := by decide +kernel

theorem divisor17 : ProductDivisor [235723] 17 := by
  let : Fact (Nat.Prime 235723) := ⟨by norm_num1⟩
  exact divisor_of_table (p:=235723) (by decide) (by decide) (by decide) (by decide) table17

def orbit19 : List Coords :=
  [none, some (3,6), some (12349,71015), some (85580,141097), some (133207,92726),
    some (169316,98578), some (32665,170512), some (79570,197584), some (158258,1), some (43734,170512),
    some (44584,58100), some (184022,89951), some (70729,52140), some (157823,169043), some (52251,90102),
    some (121200,27087), some (194023,197346), some (93759,135984), some (79035,52140), some (97273,79573),
    some (90255,29926), some (56510,141097), some (72693,182222), some (174387,93935), some (55509,56502),
    some (142266,6741), some (22644,116929), some (47835,52140), some (192108,192328), some (192108,5271),
    some (47835,145459), some (22644,80670), some (142266,190858), some (55509,141097), some (174387,103664),
    some (72693,15377), some (56510,56502), some (90255,167673), some (97273,118026), some (79035,145459),
    some (93759,61615), some (194023,253), some (121200,170512), some (52251,107497), some (157823,28556),
    some (70729,145459), some (184022,107648), some (44584,139499), some (43734,27087), some (158258,197598),
    some (79570,15), some (32665,27087), some (169316,99021), some (133207,104873), some (85580,56502),
    some (12349,126584), some (3,197593), none]

def reads19 : List (ZMod 197599) :=
  [1, 96774, 197593, 85232, 122213, 65781, 158256, 126606, 2246, 195841, 26889, 100420,
    55890, 152270, 167564, 101748, 65865, 33006, 108060]

def table19 : Table 197599 19 where
  orbit := orbit19
  reads := reads19
  start := by decide +kernel
  stop := by decide +kernel
  edges := by decide +kernel
  values := by decide +kernel
  covered := by decide +kernel
  checked := by decide +kernel

theorem divisor19 : ProductDivisor [197599] 19 := by
  let : Fact (Nat.Prime 197599) := ⟨by norm_num1⟩
  exact divisor_of_table (p:=197599) (by decide) (by decide) (by decide) (by decide) table19

def orbit29 : List Coords :=
  [none, some (3,6), some (73025,186219), some (231562,101838), some (14255,178952),
    some (57418,118896), some (124108,1254), some (29962,180802), some (105779,11048), some (200099,113957),
    some (18648,178635), some (28845,80194), some (53362,57843), some (156632,55670), some (225010,31320),
    some (72893,147040), some (232431,121467), some (180113,1010), some (209309,171372), some (214383,12989),
    some (107164,69285), some (99554,73848), some (58409,2384), some (24977,6171), some (210776,143142),
    some (149466,99989), some (200213,126939), some (118205,108842), some (220169,129406), some (208626,217534),
    some (107549,73429), some (171515,188110), some (49931,199607), some (101639,171593), some (190867,74879),
    some (126773,167989), some (21717,180929), some (4949,116251), some (105752,8519), some (134881,26866),
    some (202406,113080), some (82855,122769), some (111865,110626), some (17098,38540), some (17098,195143),
    some (111865,123057), some (82855,110914), some (202406,120603), some (134881,206817), some (105752,225164),
    some (4949,117432), some (21717,52754), some (126773,65694), some (190867,158804), some (101639,62090),
    some (49931,34076), some (171515,45573), some (107549,160254), some (208626,16149), some (220169,104277),
    some (118205,124841), some (200213,106744), some (149466,133694), some (210776,90541), some (24977,227512),
    some (58409,231299), some (99554,159835), some (107164,164398), some (214383,220694), some (209309,62311),
    some (180113,232673), some (232431,112216), some (72893,86643), some (225010,202363), some (156632,178013),
    some (53362,175840), some (28845,153489), some (18648,55048), some (200099,119726), some (105779,222635),
    some (29962,52881), some (124108,232429), some (57418,114787), some (14255,54731), some (231562,131845),
    some (73025,47464), some (3,233677), none]

def reads29 : List (ZMod 233683) :=
  [1, 137544, 216055, 59544, 96450, 40488, 82223, 78688, 111223, 198923, 218491, 102853,
    194538, 193481, 90740, 192759, 152948, 21897, 89252, 5382, 191369, 231625, 210587, 155451,
    223242, 51162, 152105, 194050, 171609]

def table29 : Table 233683 29 where
  orbit := orbit29
  reads := reads29
  start := by decide +kernel
  stop := by decide +kernel
  edges := by decide +kernel
  values := by decide +kernel
  covered := by decide +kernel
  checked := by decide +kernel

theorem divisor29 : ProductDivisor [233683] 29 := by
  let : Fact (Nat.Prime 233683) := ⟨by norm_num1⟩
  exact divisor_of_table (p:=233683) (by decide) (by decide) (by decide) (by decide) table29

def sevenPrimes : List ℕ := [20593, 20359, 1123, 20047, 235723, 197599, 233683]

theorem seven_periods : ProductDivisor sevenPrimes (8*9*11*13*17*19*29) :=
  product_coprime (by decide : Nat.Coprime (8*9*11*13*17*19) 29)
      (product_coprime (by decide : Nat.Coprime (8*9*11*13*17) 19)
      (product_coprime (by decide : Nat.Coprime (8*9*11*13) 17)
      (product_coprime (by decide : Nat.Coprime (8*9*11) 13)
      (product_coprime (by decide : Nat.Coprime (8*9) 11)
      (product_coprime (by decide : Nat.Coprime (8) 9)
      (divisor8) divisor9) divisor11) divisor13) divisor17) divisor19) divisor29

theorem no_survivor_19100 (kind : Fin 3) {n m k : ℤ}
    (hn : eligible 19100 n) (hm : eligible 19100 m) (hk : k%3=1) :
    ¬ Passes sevenPrimes kind n m k :=
  no_survivor_of_product (M:=6367) seven_periods (by decide) (by decide) kind hn hm hk

theorem no_equation_19100 (kind : Fin 3) {n m k : ℤ}
    (hn : eligible 19100 n) (hm : eligible 19100 m) (hk : k%3=1) :
    ¬ RationalEquation kind (readValue n) (readValue m) (readValue k) :=
  fun h => no_survivor_19100 kind hn hm hk
    (passes_of_rational _ kind hn.2.2.1 hm.2.2.1 hk h)


#print axioms step_eq
#print axioms orbit_eq
#print axioms excludesInterior_sound
#print axioms period_residue
#print axioms reading_mem
#print axioms passes_of_rational
#print axioms divisor_of_table
#print axioms product_coprime
#print axioms no_survivor_of_product
#print axioms divisor8
#print axioms divisor9
#print axioms divisor11
#print axioms divisor13
#print axioms divisor17
#print axioms divisor19
#print axioms divisor29
#print axioms seven_periods
#print axioms no_survivor_19100
#print axioms no_equation_19100
end OMA.SemiMagicCubes.WholeSquareTieIndexCertificate

