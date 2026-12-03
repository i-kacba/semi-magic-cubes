import WholeSquareHigherShiftReadings
import WholeSquareCofactorContentSplit
import RowPrimePatternControl

/-! Extension of every chosen shifted-class minor and the condition for a
restricted set of primes to supply an extension. -/
namespace OMA.SemiMagicCubes.WholeSquareShiftRankExtension

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSixShiftClassification (digit six_independent_pairs)
open WholeSquareSixShiftShared (cells remainder part_pos remainder_digit decompose cubeRootPart)
open WholeSquareSixShiftGlobal (Cell Plane)
open WholeSquareMixedCubicBand (lo hi)
open scoped BigOperators

abbrev I := Fin 3

def minor2 {F P : Type*} [CommRing F] (M : P → Cell → F) (p q : P) (a b : Cell) :=
  M p a*M q b-M p b*M q a

def minor3 {F P : Type*} [CommRing F] (M : P → Cell → F) (p q r : P) (a b c : Cell) :=
  minor2 M p q a b * M r c - minor2 M r q a b * M p c - minor2 M p r a b * M q c

theorem row_span_iff {F P : Type*} [Field F] {M : P → Cell → F} {p q r : P} {a b : Cell}
    (pivot : minor2 M p q a b ≠ 0) :
    (∃ x y : F, ∀ c, M r c=x*M p c+y*M q c) ↔
      ∀ c, minor3 M p q r a b c=0 := by
  constructor
  · rintro ⟨x,y,h⟩ c
    simp only [minor3,minor2,h]
    ring
  · intro h
    refine ⟨minor2 M r q a b/minor2 M p q a b,minor2 M p r a b/minor2 M p q a b,fun c => ?_⟩
    apply mul_right_cancel₀ pivot
    have eq := h c
    unfold minor3 at eq
    rw [add_mul,mul_right_comm (_ / _) (M p c),div_mul_cancel₀ _ pivot,
      mul_right_comm (_ / _) (M q c),div_mul_cancel₀ _ pivot]
    linear_combination eq

theorem distinct_extension {F P : Type*} [CommRing F] {M : P → Cell → F}
    {p q r : P} {a b c : Cell} (nonzero : minor3 M p q r a b c≠0) :
    r≠p ∧ r≠q ∧ c≠a ∧ c≠b := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  all_goals subst_vars; apply nonzero; unfold minor3 minor2; ring

def valuationTable (c : Grid WholeSquareParityRectangleShift.ShiftRep) (p : ℕ) (e : Cell) :
    ZMod 3 := digit (c e.1 e.2) p

theorem extend_minor {c : Grid WholeSquareParityRectangleShift.ShiftRep}
    (outside : ¬ Plane c) {p q : ℕ} {a b : Cell}
    (pivot : minor2 (valuationTable c) p q a b ≠ 0) :
    ∃ r : ℕ, ∃ d : Cell, r.Prime ∧ r≠p ∧ r≠q ∧ d≠a ∧ d≠b ∧
      minor3 (valuationTable c) p q r a b d≠0 := by
  classical
  by_contra absent
  apply outside
  refine ⟨valuationTable c p,valuationTable c q,fun r rp => ?_⟩
  apply (row_span_iff pivot).mpr
  intro d
  by_contra nonzero
  obtain ⟨hp,hq,ha,hb⟩ := distinct_extension nonzero
  exact absent ⟨r,d,rp,hp,hq,ha,hb,nonzero⟩

theorem six_band_extensions {g : Grid ℤ} (hg : g∈candidates) (outside : ¬ Plane (cells hg)) :
    let M := valuationTable (cells hg)
    (∀ i : I, ∃ j k : I, ∃ p q r : ℕ, ∃ d : Cell, p.Prime ∧ q.Prime ∧ r.Prime ∧
      minor2 M p q (i,j) (i,k)≠0 ∧ minor3 M p q r (i,j) (i,k) d≠0) ∧
    (∀ j : I, ∃ i k : I, ∃ p q r : ℕ, ∃ d : Cell, p.Prime ∧ q.Prime ∧ r.Prime ∧
      minor2 M p q (i,j) (k,j)≠0 ∧ minor3 M p q r (i,j) (k,j) d≠0) := by
  obtain ⟨rows,cols⟩ := six_independent_pairs hg
  constructor
  · intro i
    obtain ⟨j,k,p,q,hp,hq,h⟩ := rows i
    have pivot : minor2 (valuationTable (cells hg)) p q (i,j) (i,k)≠0 := by
      simpa only [minor2,valuationTable,mul_comm] using h
    obtain ⟨r,d,hr,_,_,_,_,hd⟩ := extend_minor outside pivot
    exact ⟨j,k,p,q,r,d,hp,hq,hr,pivot,hd⟩
  · intro j
    obtain ⟨i,k,p,q,hp,hq,h⟩ := cols j
    have pivot : minor2 (valuationTable (cells hg)) p q (i,j) (k,j)≠0 := by
      simpa only [minor2,valuationTable,mul_comm] using h
    obtain ⟨r,d,hr,_,_,_,_,hd⟩ := extend_minor outside pivot
    exact ⟨i,k,p,q,r,d,hp,hq,hr,pivot,hd⟩

/-- This tests all extensions at once for any proposed set of carriers. -/
theorem carrier_extension_iff {F : Type*} [Field F] {M : ℕ → Cell → F} {p q : ℕ} {a b : Cell}
    (pivot : minor2 M p q a b≠0) (carrier : Set ℕ) :
    (∃ r ∈ carrier, ∃ d, minor3 M p q r a b d≠0) ↔
      ∃ r ∈ carrier, ¬ ∃ x y : F, ∀ c, M r c=x*M p c+y*M q c := by
  classical
  simp only [row_span_iff pivot,not_forall]

def upperProduct (v : Grid ℤ) (e : Cell) : ℤ :=
  v (lo e.1) (lo e.2)*v (hi e.1) (hi e.2)

def lowerProduct (v : Grid ℤ) (e : Cell) : ℤ :=
  v (lo e.1) (hi e.2)*v (hi e.1) (lo e.2)

def vertical (v : Grid ℤ) (i : I) := v (hi i) 0-v (lo i) 0
def horizontal (v : Grid ℤ) (j : I) := v 0 (hi j)-v 0 (lo j)

def Additive (v : Grid ℤ) : Prop := ∀ i j, v i j+v 0 0=v i 0+v 0 j

theorem raw_defect {v : Grid ℤ} (hv : Additive v) (e : Cell) :
    lowerProduct v e-upperProduct v e=vertical v e.1*horizontal v e.2 := by
  have rect : v (hi e.1) (hi e.2) =
      v (lo e.1) (hi e.2)+v (hi e.1) (lo e.2)-v (lo e.1) (lo e.2) := by
    linarith only [hv (hi e.1) (hi e.2),hv (lo e.1) (hi e.2),
      hv (hi e.1) (lo e.2),hv (lo e.1) (lo e.2)]
  have row : v (hi e.1) (lo e.2)-v (lo e.1) (lo e.2)=vertical v e.1 := by
    unfold vertical
    linarith only [hv (hi e.1) (lo e.2),hv (lo e.1) (lo e.2)]
  have col : v (lo e.1) (hi e.2)-v (lo e.1) (lo e.2)=horizontal v e.2 := by
    unfold horizontal
    linarith only [hv (lo e.1) (hi e.2),hv (lo e.1) (lo e.2)]
  rw [←row,←col]
  unfold upperProduct lowerProduct
  rw [rect]
  ring

theorem shift_defect_support {F : Type*} [Field F] {A B : F}
    (three : (3:F)≠0) (shift : A+2*B=0) :
    B-A=0 ↔ B=0 := by
  have eq : B-A=3*B := by linear_combination -shift
  rw [eq,mul_eq_zero]
  simp [three]

theorem reduced_shift_implies_raw {F : Type*} [Field F] {a b A B : F}
    (bb : b≠0) (cross : a*B=b*A) (shift : a+2*b=0) : A+2*B=0 := by
  apply mul_left_cancel₀ bb
  linear_combination -cross+B*shift

theorem long_short_hit {F : Type*} [Field F] {u v w : F} (two : (2:F)≠0)
    (prod : u*v=w) (long : w = -2) (short : u = -2) : v=1 := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr two)
  calc
    (-2:F)*v = u*v := by rw [short]
    _ = w := prod
    _ = (-2:F)*1 := by rw [long,mul_one]

def gapCarrier (v : Grid ℤ) := (∏ i, vertical v i)*(∏ j, horizontal v j)

theorem full_gap_carrier (g : Grid ℤ) :
    gapCarrier (fun i j => g i j^3) = SixGaps.gapProduct g := by
  simp [gapCarrier,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,vertical,horizontal,
    lo,hi,indexPair,Fin.prod_univ_three]
  ring

theorem cofactor_support {g : Grid ℤ} (hg : g∈candidates) {S : Finset ℕ}
    (hs : WholeSquareTwoAgreementResidual.Eligible g S) {p : ℕ}
    (h : (p:ℤ) ∣ WholeSquareDoubleLineCofactorAspect.afterInert g S) :
    (p:ℤ) ∣ gapCarrier (fun i j => g i j^3) := by
  rw [full_gap_carrier]
  exact h.trans (WholeSquareCofactorContentSplit.cofactor_dvd hg.1 hs)

def shifted (v : Grid ℤ) (e : Cell) := upperProduct v e+2*lowerProduct v e

private def place (i a : I) : I := if a=lo i then 0 else if a=hi i then 1 else 2

/-- Place one exact shifted hit on an arbitrary card before taking residues. -/
def template (e : Cell) (t : ℤ) : Grid ℤ := fun i j =>
  5+t+(![0,-6,7] : I → ℤ) (place e.1 i)+(![0,5,16] : I → ℤ) (place e.2 j)

theorem template_additive (e : Cell) (t : ℤ) : Additive (template e t) := by
  intro i j
  unfold template
  ring

theorem template_units (e : Cell) :
    (∀ i j, 0<(template e 0 i j).natAbs ∧ (template e 0 i j).natAbs < 3000) ∧
    (∀ i, 0<(vertical (template e 0) i).natAbs ∧ (vertical (template e 0) i).natAbs < 3000) ∧
    (∀ j, 0<(horizontal (template e 0) j).natAbs ∧ (horizontal (template e 0) j).natAbs < 3000) ∧
    (∀ f, f≠e → 0<(shifted (template e 0) f).natAbs ∧
      (shifted (template e 0) f).natAbs < 3000) ∧
    (∀ f, let v := template e 0
      0<(lowerProduct v f+2*upperProduct v f).natAbs ∧
        (lowerProduct v f+2*upperProduct v f).natAbs<3000) := by
  revert e
  decide +kernel

theorem marked_translation (e : Cell) (t : ℤ) : shifted (template e t) e=3*t*(t+9) := by
  have corners : ∀ e : Cell,
      template e 0 (lo e.1) (lo e.2)=5 ∧ template e 0 (lo e.1) (hi e.2)=10 ∧
      template e 0 (hi e.1) (lo e.2)= -1 ∧ template e 0 (hi e.1) (hi e.2)=4 := by
    decide +kernel
  have move (i j : I) : template e t i j=template e 0 i j+t := by
    unfold template
    ring
  obtain ⟨a,b,c,d⟩ := corners e
  simp only [shifted,upperProduct,lowerProduct,move,a,b,c,d]
  ring

theorem marked_depth_one {p : ℕ} (hp : p.Prime) (large : 3000 < p) (e : Cell) :
    (p:ℤ) ∣ shifted (template e p) e ∧ ¬ (p:ℤ)^2 ∣ shifted (template e p) e := by
  rw [marked_translation,mul_comm (3:ℤ) p,mul_assoc]
  refine ⟨dvd_mul_right _ _,fun h => ?_⟩
  rw [pow_two] at h
  have pos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have d := Int.dvd_of_mul_dvd_mul_left pos.ne' h
  have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_mul.mp d with h | h
  · have le := Int.le_of_dvd (by decide : (0:ℤ)<3) h
    exact (by exact_mod_cast large : (3000:ℤ)<p).not_ge (le.trans (by decide))
  · have nine := dvd_sub h (dvd_refl (p:ℤ))
    have le := Int.le_of_dvd (by decide : (0:ℤ)<9) (by simpa using nine)
    exact (by exact_mod_cast large : (3000:ℤ)<p).not_ge (le.trans (by decide))

/-- The marked local table satisfies the nine cube equations simultaneously. -/
theorem local_cube_lift {p : ℕ} [Fact p.Prime] (three : (3:ZMod p)≠0)
    {v : Grid ℤ}
    (residues : ∀ i j, ∃ a : ℤ, (a:ZMod p)≠0 ∧ (a:ZMod p)^3=(v i j:ZMod p)) :
    ∃ roots : Grid ℤ_[p], ∀ i j, roots i j^3=v i j := by
  have some_root (i j : I) : ∃ ρ : ℤ_[p], ρ^3=v i j := by
    obtain ⟨a,na,eq⟩ := residues i j
    obtain ⟨rho,cube,_⟩ := RowPrimePatternControl.root_near (p:=p) (u:=v i j) (A:=a)
      (by push_cast; exact mul_ne_zero three (pow_ne_zero 2 na))
      (by push_cast; rw [eq,sub_self])
    exact ⟨rho,cube⟩
  choose roots h using some_root
  exact ⟨roots,h⟩

open WholeSquareHigherShiftReadings (Reading witness rep private_digit prime_witness singleton_masks)

theorem private_control {a b c : Cell} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    let M p e := digit (rep (e,false)) p
    minor3 M (witness (a,false)) (witness (b,false)) (witness (c,false)) a b c=1 := by
  dsimp only
  simp [minor3,minor2,private_digit,ab,ab.symm,ac,ac.symm,bc,bc.symm]

theorem no_shared_good_support_in_ratio_control {p : ℕ} (good : ¬ p∣6) {a b : Cell}
    (ha : digit (rep (a,false)) p≠0) (hb : digit (rep (b,false)) p≠0) : a=b := by
  have hit {c : Cell} (h : digit (rep (c,false)) p≠0) : p∣(rep (c,false)).d := by
    apply Nat.dvd_of_factorization_pos
    intro zero
    exact h (by simp [digit,zero])
  exact singleton_masks good (hit ha) (hit hb)

def eightValues : Grid ℤ := fun i j => eightCube i j
def eightShift (e : Cell) : ℚ := (upperProduct eightValues e:ℚ)/lowerProduct eightValues e+2
def eightN (e : Cell) : ℕ := (eightShift e).num.natAbs
def missing : ℕ := eightCube 2 1

theorem eight_support_certificate :
    (∀ a b : Cell, a≠b → (eightN a).gcd (eightN b) ∣ 6) ∧
    (∀ a, (eightN a).gcd (gapCarrier eightValues).natAbs ∣ 6) ∧
    (∀ a, (eightN a).Coprime missing) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def eightGood : Grid ℕ :=
  !![3300768050943827897,33726448081,31693181573421743311;
      76882273919601613809539,1551530375507969,843864086798905106312351;
      1115203762675867,136223,147640187372371]

private def small : Grid ℕ := !![3,1,1;6,1,1;6,6,3]
private def floors : Grid ℕ := !![1488921,3230,3164622;42521516,115767,94498337;103701,51,52852]

theorem eight_good_certificate : ∀ a : Cell,
    let c := eightGood a.1 a.2
    let k := floors a.1 a.2
    eightN a=small a.1 a.2*c ∧ small a.1 a.2 ∣ 6 ∧
      small a.1 a.2≠0 ∧ c.Coprime 6 ∧ k^3<c ∧ c<(k+1)^3 := by
  decide +kernel

theorem eight_private_prime (a : Cell) :
    ∃ p : ℕ, p.Prime ∧ ¬p∣6 ∧ (eightN a).factorization p%3≠0 ∧
      ¬p∣(gapCarrier eightValues).natAbs ∧ ¬p∣missing ∧
      ∀ b : Cell, a≠b → ¬p∣eightN b := by
  classical
  let c := eightGood a.1 a.2
  let k := floors a.1 a.2
  obtain ⟨eq,ds,sn,co,lo,hi⟩ := eight_good_certificate a
  change k^3<c at lo
  change c<(k+1)^3 at hi
  have cn : c≠0 := ((Nat.zero_le _).trans_lt lo).ne'
  have v : ∃ p : ℕ, p.Prime ∧ ¬ p∣6 ∧ c.factorization p%3≠0 := by
    by_contra absent
    have rem : remainder c=1 := by
      apply Nat.eq_of_factorization_eq (part_pos c (· % 3) (by decide)).ne' (by decide)
      intro p
      have val : c.factorization p%3=0 := by
        by_cases prime : p.Prime
        · by_cases s : p∣6
          · have n : ¬p∣c := fun d => prime.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd d s)
            simp [Nat.factorization_eq_zero_of_not_dvd n]
          · by_contra nz
            exact absent ⟨p,prime,s,nz⟩
        · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
      exact (remainder_digit c p).trans (by simpa using val)
    have cube := decompose c cn
    rw [rem,one_mul] at cube
    rcases le_or_gt (cubeRootPart c) k with le|gt
    · have h := Nat.pow_le_pow_left le 3
      omega
    · have h := Nat.pow_le_pow_left (show k+1≤cubeRootPart c by omega) 3
      omega
  obtain ⟨p,hp,good,nonzero⟩ := v
  have nd : ¬p∣small a.1 a.2 := fun h => good (h.trans ds)
  have support : (eightN a).factorization p%3≠0 := by
    rw [eq,Nat.factorization_mul sn cn,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
    exact nonzero
  have pd : p∣eightN a := by
    apply Nat.dvd_of_factorization_pos
    intro z
    exact support (by simp [z])
  obtain ⟨share,gaps,J⟩ := eight_support_certificate
  exact ⟨p,hp,good,support,fun h => good ((Nat.dvd_gcd pd h).trans (gaps a)),
    fun h => hp.not_dvd_one ((J a).gcd_eq_one ▸ Nat.dvd_gcd pd h),
    fun b ab h => good ((Nat.dvd_gcd pd h).trans (share a b ab))⟩

def eightNumDigits (p : ℕ) (e : Cell) : ZMod 3 := (eightN e).factorization p

theorem eight_bad_pivot :
    minor2 eightNumDigits 2 3 (2,0) (2,2)=1 := by
  have one {p n : ℕ} (prime : p.Prime) (nonzero : n≠0) (d : p∣n) (s : ¬p^2∣n) :
      n.factorization p=1 := by
    have a := prime.factorization_pos_of_dvd nonzero d
    have b := mt (prime.pow_dvd_iff_le_factorization nonzero).mpr s
    omega
  have a : (eightN (2,0)).factorization 2=1 := one (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b : (eightN (2,2)).factorization 3=1 := one (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c : (eightN (2,2)).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide +kernel)
  simp [minor2,eightNumDigits,a,b,c]

theorem eight_missing_residues : missing%2=1 ∧ missing%9=8 := by decide +kernel

theorem eight_real_completion :
    ∃ g : Grid ℝ, SortedRootGrid g ∧ (∀ i j, g i j^3=(eightCube i j:ℝ)) ∧
      ∀ i j, (i,j)≠(2,1) → g i j=(eightRoots i j:ℝ) := by
  have ordered : (∀ i j, 0<eightCube i j) ∧
      (∀ i j k, j<k → eightCube i j<eightCube i k) ∧
      (∀ i j k, j<k → eightCube j i<eightCube k i) := by
    decide +kernel
  let g (i j : I) := (eightCube i j:ℝ) ^ (1/3:ℝ)
  have pos (i j : I) : 0 < (eightCube i j:ℝ) := by exact_mod_cast ordered.1 i j
  have cube (i j : I) : g i j^3=(eightCube i j:ℝ) := by
    change ((eightCube i j:ℝ)^(1/3:ℝ))^3=_
    rw [←Real.rpow_mul_natCast (pos i j).le]
    norm_num
  have mono := Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)
  refine ⟨g,⟨?_,fun i j => Real.rpow_pos_of_pos (pos i j) _,?_,?_,?_⟩,cube,?_⟩
  · intro i k j l eq
    have v := congrArg (fun t : ℝ => t^3) eq
    rw [cube,cube] at v
    exact eightCube_certificate.2.1 i j k l (by exact_mod_cast v)
  · intro i j k jk
    apply mono.lt_iff_lt.mp
    change g i j^3<g i k^3
    rw [cube,cube]
    exact_mod_cast ordered.2.1 i j k jk
  · intro i j k jk
    apply mono.lt_iff_lt.mp
    change g j i^3<g k i^3
    rw [cube,cube]
    exact_mod_cast ordered.2.2 i j k jk
  · intro i j
    simp only [cube]
    exact_mod_cast eightCube_certificate.1 i j
  · intro i j known
    apply mono.injective
    change g i j^3=(eightRoots i j:ℝ)^3
    rw [cube]
    exact_mod_cast (eightCube_certificate.2.2.1 i j known).2

/-- In the cubic completion the shifted rows are the reduced numerator
rows scaled by ramification. No extension of the two bad-prime rows can
meet an axial gap or hit two cards. -/
theorem eight_every_completion_extension {P : Type*}
    (base : P → ℕ) (prime : ∀ r, (base r).Prime)
    (ram : P → ZMod 3) (M : P → Cell → ZMod 3)
    (reads : ∀ r e, M r e=ram r*eightNumDigits (base r) e)
    {p q : P} (p2 : base p=2) (q3 : base q=3) (ep : ram p=1) (eq : ram q=1)
    {r : P} {c : Cell} (extension : minor3 M p q r (2,0) (2,2) c≠0) :
    ¬base r∣(gapCarrier eightValues).natAbs ∧
      ∀ a b, M r a≠0 → M r b≠0 → a=b := by
  have hp (e : Cell) : M p e=eightNumDigits 2 e := by simp [reads,p2,ep]
  have hq (e : Cell) : M q e=eightNumDigits 3 e := by simp [reads,q3,eq]
  have pivot : minor2 M p q (2,0) (2,2)≠0 := by
    simpa [minor2,hp,hq] using (show minor2 eightNumDigits 2 3 (2,0) (2,2)≠0 by
      rw [eight_bad_pivot]; exact one_ne_zero)
  have row := (row_span_iff (r:=r) pivot).not.mpr (fun zero => extension (zero c))
  have good : ¬base r∣6 := by
    intro d
    have d' : base r∣2*3 := d
    rcases (prime r).dvd_mul.mp d' with a|b
    · have h := (Nat.dvd_prime Nat.prime_two).mp a |>.resolve_left (prime r).ne_one
      apply row
      exact ⟨ram r,0,fun e => by simp only [reads r,h,hp,zero_mul,add_zero]⟩
    · have h := (Nat.dvd_prime Nat.prime_three).mp b |>.resolve_left (prime r).ne_one
      apply row
      exact ⟨0,ram r,fun e => by simp only [reads r,h,hq,zero_mul,zero_add]⟩
  have num (e : Cell) (h : M r e≠0) : base r∣eightN e := by
    apply Nat.dvd_of_factorization_pos
    intro z
    exact h (by simp [reads,eightNumDigits,z])
  obtain ⟨share,gaps,_⟩ := eight_support_certificate
  refine ⟨fun d => row ⟨0,0,fun e => ?_⟩,fun a b ha hb => ?_⟩
  · simp only [zero_mul,add_zero]
    by_contra hn
    exact good ((Nat.dvd_gcd (num e hn) d).trans (gaps e))
  · by_contra ne
    exact good ((Nat.dvd_gcd (num a ha) (num b hb)).trans (share a b ne))

#print axioms row_span_iff
#print axioms distinct_extension
#print axioms extend_minor
#print axioms six_band_extensions
#print axioms carrier_extension_iff
#print axioms raw_defect
#print axioms shift_defect_support
#print axioms reduced_shift_implies_raw
#print axioms long_short_hit
#print axioms full_gap_carrier
#print axioms cofactor_support
#print axioms template_additive
#print axioms template_units
#print axioms marked_translation
#print axioms marked_depth_one
#print axioms local_cube_lift
#print axioms private_control
#print axioms no_shared_good_support_in_ratio_control
#print axioms eight_support_certificate
#print axioms eight_good_certificate
#print axioms eight_private_prime
#print axioms eight_bad_pivot
#print axioms eight_missing_residues
#print axioms eight_real_completion
#print axioms eight_every_completion_extension

end OMA.SemiMagicCubes.WholeSquareShiftRankExtension
