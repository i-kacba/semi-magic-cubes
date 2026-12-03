import WholeSquareRectanglePhaseProjective
import WholeSquareTieDemjanenko
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Arithmetic and effective rank gates for a supplied rooted tie profile. -/
namespace OMA.SemiMagicCubes.WholeSquarePlaneFibreEffectivity

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareRectangleDefectShape (gapGcd rowGap colGap)
open WholeSquareRectanglePhaseProjective (offsets root_coprime)
open RationalGapDenominator (isCoprime_of_primes)

abbrev Index := Fin 3

def pivot (g : Grid ℤ) (r c : Equiv.Perm Index) : ℤ := g (r 0) (c 0)

def axes (g : Grid ℤ) (r c : Equiv.Perm Index) : Fin 4 → ℤ :=
  ![g (r 1) (c 0), g (r 2) (c 0), g (r 0) (c 1), g (r 0) (c 2)]

def complement (m a : ℤ) : ℚ := ((a^3-m^3 : ℤ):ℚ)/((a^3 : ℤ):ℚ)

def commonNumerator (a : Fin 4 → ℚ) : ℕ := Finset.univ.gcd fun i => (a i).num.natAbs

private theorem num_dvd_reduced_gap {P H : ℤ} (hP : P ≠ 0) :
    (((H:ℚ)/((P:ℤ):ℚ)).num) ∣ H := by
  rw [← Rat.divInt_eq_div]
  exact Rat.num_dvd _ hP

private theorem dvd_reduced_gap {P H G : ℤ} (hP : P ≠ 0) (cop : IsCoprime G P)
    (dvd : G ∣ H) : G ∣ (((H:ℚ)/((P:ℤ):ℚ)).num) := by
  obtain ⟨k,hk,hP'⟩ := Rat.num_den_mk (q := (H:ℚ)/((P:ℤ):ℚ)) (n := H)
    hP (by rw [Rat.divInt_eq_div])
  have kd : k ∣ P := ⟨_,hP'⟩
  exact (cop.of_isCoprime_of_dvd_right kd).dvd_of_dvd_mul_left (hk ▸ dvd)

private theorem gap_dvd_iff {g : Grid ℤ} (hg : g ∈ candidates) (r c : Equiv.Perm Index)
    (D : ℤ) : D ∣ gapGcd g ↔ ∀ i, D ∣ (axes g r c i)^3-(pivot g r c)^3 := by
  constructor
  · intro h
    have cell (i j : Index) : D ∣ g i j^3-(pivot g r c)^3 := by
      simpa only [pivot, sub_sub_sub_cancel_right] using
        h.trans (dvd_sub (offsets hg i j) (offsets hg (r 0) (c 0)))
    intro i
    fin_cases i <;> exact cell _ _
  · intro h
    have row (i : Index) : D ∣ g i (c 0)^3-(pivot g r c)^3 := by
      obtain ⟨j,rfl⟩ := r.surjective i
      fin_cases j
      · simp [pivot]
      · exact h 0
      · exact h 1
    have col (j : Index) : D ∣ g (r 0) j^3-(pivot g r c)^3 := by
      obtain ⟨i,rfl⟩ := c.surjective j
      fin_cases i
      · simp [pivot]
      · exact h 2
      · exact h 3
    have cell (i j : Index) : D ∣ g i j^3-(pivot g r c)^3 := by
      have e := AxialSearch.rectangle hg.1 i (r 0) j (c 0)
      change g i j^3+(pivot g r c)^3 = _ at e
      have e' : g i j^3-(pivot g r c)^3 =
          (g i (c 0)^3-(pivot g r c)^3)+(g (r 0) j^3-(pivot g r c)^3) := by linarith
      rw [e']
      exact dvd_add (row i) (col j)
    apply Int.natAbs_dvd_natAbs.mp
    rw [gapGcd, Int.natAbs_natCast, Nat.dvd_gcd_iff]
    constructor <;> apply Finset.dvd_gcd <;> intro i _
    · apply Int.natAbs_dvd_natAbs.mpr
      simpa only [rowGap, sub_sub_sub_cancel_right] using
        dvd_sub (cell (WholeSquareMixedCubicBand.hi i) 0) (cell (WholeSquareMixedCubicBand.lo i) 0)
    · apply Int.natAbs_dvd_natAbs.mpr
      simpa only [colGap, sub_sub_sub_cancel_right] using
        dvd_sub (cell 0 (WholeSquareMixedCubicBand.hi i)) (cell 0 (WholeSquareMixedCubicBand.lo i))

/-- This holds after any row and column reindexing, including a reversed tie chart. -/
theorem gap_eq_common_numerators {g : Grid ℤ} (hg : g ∈ candidates) (r c : Equiv.Perm Index) :
    gapGcd g = (commonNumerator (fun i => complement (pivot g r c) (axes g r c i)):ℤ) := by
  let G := (gapGcd g).natAbs
  let t (i : Fin 4) := complement (pivot g r c) (axes g r c i)
  let N := commonNumerator t
  have cast : (G:ℤ) = gapGcd g := Int.natAbs_of_nonneg (by unfold gapGcd; positivity)
  have cop (i j : Index) : IsCoprime (gapGcd g) (g i j^3) := by
    have h := root_coprime hg (D:=G) (cast ▸ dvd_refl _) i j
    rw [cast] at h
    exact h.symm.pow_right
  have proper (i : Fin 4) : axes g r c i ≠ 0 := by
    fin_cases i <;> exact (hg.1.2.1 _ _).ne'
  have copAxis (i : Fin 4) : IsCoprime (gapGcd g) ((axes g r c i)^3) := by
    fin_cases i <;> exact cop _ _
  have gN : G ∣ N := by
    apply Finset.dvd_gcd
    intro i _
    have d := (gap_dvd_iff hg r c (gapGcd g)).mp (dvd_refl _) i
    exact Int.natAbs_dvd_natAbs.mpr (dvd_reduced_gap (pow_ne_zero _ (proper i)) (copAxis i) d)
  have Ng : N ∣ G := by
    have dd : (N:ℤ) ∣ gapGcd g := (gap_dvd_iff hg r c _).mpr fun i => by
      have dN : N ∣ (t i).num.natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      have d : (N:ℤ) ∣ (t i).num :=
        Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using dN)
      exact d.trans (num_dvd_reduced_gap (pow_ne_zero _ (proper i)))
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dd
  calc
    gapGcd g = (G:ℤ) := cast.symm
    _ = (N:ℤ) := by exact_mod_cast Nat.dvd_antisymm gN Ng

def limits (T L x : ℚ) : Fin 4 → ℚ := ![x,T*x,L/x,T*(L/x)]

private theorem pow_dvd_num_iff {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    {t : ℚ} (ht : t ≠ 0) : p^n ∣ t.num.natAbs ↔ (n:ℤ) ≤ padicValRat p t := by
  have hnum := Rat.num_ne_zero.mpr ht
  rw [padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hnum),padicValRat_def,padicValInt]
  by_cases hnump : p ∣ t.num.natAbs
  · have hden : ¬ p ∣ t.den := by
      intro h
      have co := Int.isCoprime_iff_nat_coprime.mp (Rat.isCoprime_num_den t)
      rw [Int.natAbs_natCast] at co
      exact hp.out.ne_one (Nat.dvd_one.mp (by simpa [co.gcd_eq_one] using Nat.dvd_gcd hnump h))
    rw [padicValNat.eq_zero_of_not_dvd hden,Nat.cast_zero,sub_zero]
    exact_mod_cast (Iff.rfl : n ≤ padicValNat p t.num.natAbs ↔ _)
  · rw [padicValNat.eq_zero_of_not_dvd hnump]
    omega

/-- This is an exact prime-power test for the common numerator on the whole
parameter line. In a physical normalization it is the corresponding test for G. -/
theorem common_numerator_depth {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {T L x : ℚ} (hT : T ≠ 0) (hL : L ≠ 0) (hx : x ≠ 0) :
    p^n ∣ commonNumerator (limits T L x) ↔
      (n:ℤ) ≤ min 0 (padicValRat p T) +
        min (padicValRat p x) (padicValRat p L-padicValRat p x) := by
  unfold commonNumerator
  rw [Finset.dvd_gcd_iff]
  simp only [Finset.mem_univ,forall_const,Fin.forall_fin_succ,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,limits,Fin.forall_fin_zero]
  rw [pow_dvd_num_iff hn hx,pow_dvd_num_iff hn (mul_ne_zero hT hx),
    pow_dvd_num_iff hn (div_ne_zero hL hx),
    pow_dvd_num_iff hn (mul_ne_zero hT (div_ne_zero hL hx))]
  rw [padicValRat.mul hT hx,padicValRat.mul hT (div_ne_zero hL hx),padicValRat.div hL hx]
  simp only [and_true]
  by_cases a : 0 ≤ padicValRat p T
  · rw [min_eq_left a, zero_add, le_min_iff]
    constructor
    · rintro ⟨i,_,j,_⟩
      exact ⟨i,j⟩
    · rintro ⟨i,j⟩
      exact ⟨i,by omega,j,by omega⟩
  · rw [min_eq_right (lt_of_not_ge a).le]
    conv_rhs => rw [← sub_le_iff_le_add', le_min_iff]
    constructor
    · rintro ⟨_,i,_,j⟩
      exact ⟨by omega,by omega⟩
    · rintro ⟨i,j⟩
      exact ⟨by omega,by omega,by omega,by omega⟩

/-- At a prime where L is a unit the entire common scale is invisible
to the p-adic parameter, regardless of its depth or proximity to a branch. -/
theorem common_numerator_unit {p : ℕ} [Fact p.Prime] {T L x : ℚ}
    (hT : T ≠ 0) (hL : L ≠ 0) (hx : x ≠ 0) (unit : padicValRat p L = 0) :
    ¬ p ∣ commonNumerator (limits T L x) := by
  rw [←pow_one p, common_numerator_depth (by decide : 0 < 1) hT hL hx, unit]
  omega

abbrev Cell := Index × Index
abbrev AxisLine := Bool × Index

def onLine (l : AxisLine) (c : Cell) : Bool :=
  if l.1 then decide (c.1=l.2) else decide (c.2=l.2)

private def branchLine : Fin 6 → AxisLine :=
  ![(false,0),(true,0),(true,1),(true,2),(false,1),(false,2)]

private def branchVal : Fin 6 → Fin 4 → ℤ :=
  ![![0,0,-1,-1],![-1,-1,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]

private def branchRootVal (b : Fin 6) (c : Cell) : ℤ :=
  (![(0:ℤ),-branchVal b 0,-branchVal b 1] c.1)+
    (![(0:ℤ),-branchVal b 2,-branchVal b 3] c.2)

/-- In branch order 0, infinity, 1, 1/T, L, TL, subtracting the minimum
root valuation leaves the advertised unit line. Valuations are in units
of one third of the contact depth. -/
theorem branch_unit_lines : ∀ (b : Fin 6) (c : Cell),
    let m : ℤ := if b.val < 2 then 0 else -1
    m ≤ branchRootVal b c ∧
      (branchRootVal b c=m ↔ onLine (branchLine b) c=true) := by
  decide +kernel

/-- Every triple can be made to have exactly one unit by choosing one
of the six possible unit lines. -/
theorem singleton_line : ∀ a b c : Cell, a ≠ b → a ≠ c → b ≠ c →
    ∃ l : AxisLine, (onLine l a).toNat+(onLine l b).toNat+(onLine l c).toNat=1 := by
  decide +kernel

/-- Two nonunits and one unit force a prime into the reduced triple
of ordinary steps. The other step that is a unit prevents cancellation. -/
theorem two_nonunits_survive_reduction {p : ℕ} (hp : p.Prime) {a b c : ℤ} (h : a < c)
    (pattern : ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ ¬ (p:ℤ) ∣ c) ∨
      ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ c ∧ ¬ (p:ℤ) ∣ b) ∨
      ((p:ℤ) ∣ b ∧ (p:ℤ) ∣ c ∧ ¬ (p:ℤ) ∣ a)) :
    let u : ℚ := ((b-a:ℤ):ℚ)/((c-a:ℤ):ℚ)
    (p:ℤ) ∣ u.num ∨ (p:ℤ) ∣ ((u.den:ℤ)-u.num) ∨ (p:ℤ) ∣ (u.den:ℤ) := by
  let u : ℚ := ((b-a:ℤ):ℚ)/((c-a:ℤ):ℚ)
  let R : ℤ := u.num
  let V : ℤ := u.den
  change (p:ℤ) ∣ R ∨ (p:ℤ) ∣ V-R ∨ (p:ℤ) ∣ V
  obtain ⟨D, hab, hac⟩ := Rat.num_den_mk (q:=u) (n:=b-a) (sub_ne_zero.mpr h.ne')
    (by simp [u,Rat.divInt_eq_div])
  change b-a=D*R at hab
  change c-a=D*V at hac
  have hbc : c-b=D*(V-R) := by linear_combination hac-hab
  have pp := Nat.prime_iff_prime_int.mp hp
  rcases pattern with ⟨a0,b0,c0⟩ | ⟨a0,c0,b0⟩ | ⟨b0,c0,a0⟩
  · have no : ¬ (p:ℤ) ∣ D := by
      intro d
      have h' : (p:ℤ) ∣ c-a := hac.symm ▸ d.mul_right V
      have combined := dvd_add h' a0
      exact c0 (by rwa [sub_add_cancel] at combined)
    exact Or.inl ((pp.dvd_mul.mp (hab ▸ dvd_sub b0 a0)).resolve_left no)
  · have no : ¬ (p:ℤ) ∣ D := by
      intro d
      have h' : (p:ℤ) ∣ b-a := hab.symm ▸ d.mul_right R
      have combined := dvd_add h' a0
      exact b0 (by rwa [sub_add_cancel] at combined)
    exact Or.inr (Or.inr ((pp.dvd_mul.mp (hac ▸ dvd_sub c0 a0)).resolve_left no))
  · have no : ¬ (p:ℤ) ∣ D := by
      intro d
      have h' : (p:ℤ) ∣ b-a := hab.symm ▸ d.mul_right R
      have combined := dvd_sub b0 h'
      exact a0 (by rwa [sub_sub_cancel] at combined)
    exact Or.inr (Or.inl ((pp.dvd_mul.mp (hbc ▸ dvd_sub c0 b0)).resolve_left no))

theorem every_triple_has_new_step_prime (g : Cell → ℤ) (S : Finset ℕ)
    (lines : ∀ l : AxisLine, ∃ p : ℕ, p.Prime ∧ p ∉ S ∧
      ∀ i, ((p:ℤ) ∣ g i) ↔ onLine l i=false)
    {a b c : Cell} (hab : g a < g b) (hbc : g b < g c) :
    let u : ℚ := ((g b-g a:ℤ):ℚ)/((g c-g a:ℤ):ℚ)
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧
      ((p:ℤ) ∣ u.num ∨ (p:ℤ) ∣ ((u.den:ℤ)-u.num) ∨ (p:ℤ) ∣ (u.den:ℤ)) := by
  obtain ⟨l,hl⟩ := singleton_line a b c (ne_of_apply_ne g hab.ne)
    (ne_of_apply_ne g (hab.trans hbc).ne) (ne_of_apply_ne g hbc.ne)
  obtain ⟨p,hp,hs,hline⟩ := lines l
  have pattern : ((p:ℤ) ∣ g a ∧ (p:ℤ) ∣ g b ∧ ¬ (p:ℤ) ∣ g c) ∨
      ((p:ℤ) ∣ g a ∧ (p:ℤ) ∣ g c ∧ ¬ (p:ℤ) ∣ g b) ∨
      ((p:ℤ) ∣ g b ∧ (p:ℤ) ∣ g c ∧ ¬ (p:ℤ) ∣ g a) := by
    simp only [hline]
    cases ha : onLine l a <;> cases hb : onLine l b <;> cases hc : onLine l c <;>
      simp_all
  exact ⟨p,hp,hs,two_nonunits_survive_reduction hp (hab.trans hbc) pattern⟩

private theorem small_cube_difference {a b : ℤ} (ha : 0 < a) (hab : a < b)
    (h : b^3-a^3 ∣ 27) : False := by
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have pos : 0 < b^3-a^3 := sub_pos.mpr (mono hab)
  have cap := Int.le_of_dvd (by decide : (0:ℤ) < 27) h
  have small : b ≤ 3 := by
    by_contra! hbig
    have hb : 4 ≤ b := by omega
    have hstep := mono.monotone (show a ≤ b-1 by omega)
    have big := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 3*b+9 by omega)
    nlinarith only [cap,hstep,big]
  have bmin : 2 ≤ b := by omega
  have amin : 1 ≤ a := by omega
  interval_cases b <;> interval_cases a <;> norm_num at h

/-- The j-invariant of the signed rectangle factor E_(a/b)^3 cannot
be integral. This rules out a CM factor from either signed rectangle map. -/
theorem rectangle_j_nonintegral {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b)
    (cop : IsCoprime a b) :
    ¬ ∃ J : ℤ, J*(a^9*(b^3-a^3)) = 27*b^3*(9*b^3-8*a^3)^3 := by
  rintro ⟨J,hJ⟩
  let D := b^3-a^3
  let C := 9*b^3-8*a^3
  have avoid (p : ℕ) (hp : p.Prime) (pd : (p:ℤ) ∣ D) : ¬ (p:ℤ) ∣ b^3 := by
    intro pb
    have pp := Nat.prime_iff_prime_int.mp hp
    have pa : (p:ℤ) ∣ a^3 := by simpa [D] using dvd_sub pb pd
    exact pp.not_isUnit (cop.isUnit_of_dvd' (pp.dvd_of_dvd_pow pa) (pp.dvd_of_dvd_pow pb))
  have cd : IsCoprime D (b^3*C^3) := by
    apply isCoprime_of_primes
    intro p hp pd pc
    have pp := Nat.prime_iff_prime_int.mp hp
    have cc := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp pc).resolve_left (avoid p hp pd))
    have div := dvd_sub cc (pd.mul_left (8:ℤ))
    exact avoid p hp pd (by simpa only [show C-8*D=b^3 by dsimp [C,D]; ring] using div)
  have div : D ∣ 27*(b^3*C^3) := ⟨J*a^9, by dsimp [D,C]; nlinarith only [hJ]⟩
  have short := cd.dvd_of_dvd_mul_right div
  change b^3-a^3 ∣ 27 at short
  rcases lt_or_gt_of_ne ne with h|h
  · exact small_cube_difference ha h short
  · have hn := neg_dvd.mpr short
    rw [neg_sub] at hn
    exact small_cube_difference hb h hn

theorem rectangle_j_rational_nonintegral {r : ℚ} (hr : 0 < r) (hne : r ≠ 1) :
    ¬ ∃ J : ℤ, (J:ℚ)*(r^9*(1-r^3)) = 27*(9-8*r^3)^3 := by
  let a := r.num
  let b : ℤ := r.den
  have ap : 0 < a := Rat.num_pos.mpr hr
  have bp : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
  have eq : r=(a:ℚ)/b := (Rat.num_div_den r).symm
  have ne : a ≠ b := by
    intro he
    apply hne
    rw [eq,he,div_self (by exact_mod_cast bp.ne')]
  rintro ⟨J,hJ⟩
  apply rectangle_j_nonintegral ap bp ne (Rat.isCoprime_num_den r)
  refine ⟨J,Int.cast_injective (α:=ℚ) ?_⟩
  push_cast
  rw [eq] at hJ
  field_simp [show (b:ℚ) ≠ 0 by exact_mod_cast bp.ne'] at hJ
  linear_combination hJ

open scoped BigOperators

private abbrev Character := Fin 4 → ZMod 3

private def swapped (e : Character) : Character := ![e 2,e 3,e 0,e 1]

private def weight (e : Character) : Fin 6 → ZMod 3 :=
  ![e 0,e 1,e 2,e 3,-e 2-e 3,-e 0-e 1]

private def support (e : Character) : ℕ := (Finset.univ.filter fun i => weight e i ≠ 0).card

/-- None of the twelve five-branch character lines is fixed by the
canonical base involution. Inversion pairs are counted before quotienting by sign. -/
theorem five_branch_characters_swapped : ∀ e : Character,
    support e = 5 → swapped e ≠ e ∧ swapped e ≠ -e := by
  decide +kernel

/-- The two six-branch lines are respectively even and odd for this involution. -/
theorem six_branch_characters : ∀ e : Character, support e = 6 →
    e = ![1,1,1,1] ∨ e = -(![1,1,1,1] : Character) ∨
    e = ![1,1,-1,-1] ∨ e = -(![1,1,-1,-1] : Character) := by
  decide +kernel

theorem odd_character_quotient {K : Type*} [Field K] {T L x z y : K}
    (paired : x*z=L) (nz : y ≠ 0)
    (lift : y^3*((1-z)*(1-T*z))=(1-x)*(1-T*x)) :
    let u := x+z
    let v := y+1/y
    let F := (1+L-u)*(1+T^2*L-T*u)
    let N := 2-(1+T)*u+T*(u^2-2*L)
    N^2=(v-1)^2*(v+2)*F := by
  dsimp only
  have f := WholeSquareTieFibreTrace.paired_radicals T x z
  rw [paired] at f
  let A := (1-x)*(1-T*x)
  let B := (1-z)*(1-T*z)
  have ff : A*B=(1+L-(x+z))*(1+T^2*L-T*(x+z)) := by
    dsimp [A,B]
    linear_combination f
  have n : 2-(1+T)*(x+z)+T*((x+z)^2-2*L)=A+B := by
    dsimp [A,B]
    linear_combination 2*T*paired
  have lift' : y^3*B=A := lift
  rw [n,←ff,←lift']
  field_simp [nz]
  ring

theorem inversion_genus_arithmetic : (6:ℤ)=2*(2*1-2)+6 ∧
    (6:ℤ)=2*(2*2-2)+2 := by norm_num

/-- Products of the four anchored ratios give the three repeated
rectangle ratios on a physical tie. The indices are the three pairs on each axis. -/
theorem repeated_rectangle_ratios {p q r : ℚ} (hp : p ≠ 0) (hr : r ≠ 0) :
    r/(p*r)=1/p ∧ (q*r)/r=q ∧ (p*r)*(q*r)/(r*r)=p*q := by
  constructor
  · field_simp
  constructor
  · field_simp
  · field_simp

private def half (i : ZMod 6) : Bool := decide (i.val < 3)

private def dihedral (a : ZMod 6) (reverse : Bool) (i : ZMod 6) : ZMod 6 :=
  if reverse then a-i else i+a

/-- In the cyclic order of the six marks only four dihedral operations
preserve the unordered pair of consecutive triples. -/
theorem block_dihedral : ∀ (a : ZMod 6) (reverse : Bool),
    (∃ swap : Bool, ∀ i, half (dihedral a reverse i) = xor (half i) swap) →
      (reverse = false ∧ (a=0 ∨ a=3)) ∨ (reverse = true ∧ (a=2 ∨ a=5)) := by
  decide +kernel

/-- The profile needed for the only possible extra within-block reflection
fails the positive rooted anchor test. -/
theorem rooted_reflection_excluded {T L p q r : ℚ} (hT : T ≠ 0) (hT1 : T-1 ≠ 0)
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr : r^3=1-T*L)
    (hp : (p*r)^3=1-L) (hq : (q*r)^3=1-T^2*L) :
    (1-T*L)/(T-1) ≠ 1 := by
  intro eq
  have lin := (div_eq_iff hT1).mp eq
  apply WholeSquareTieDemjanenko.two_moving_impossible hT hT1 hr0 hr1 hr hp hq
  left
  apply (div_eq_iff hT1).mpr
  linear_combination -2*lin

/-- In the five-mark cyclic factors the other triple is proportional
to three nonzero cubes after sending the unique weight-two point to infinity.
An affine reflection would require the sum of two of those cubes to be the third. -/
theorem picard_reflection_excluded {k a b c : ℚ} (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    k*a^3+k*b^3 ≠ k*c^3 := by
  intro eq
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b c ha hb hc
  apply mul_left_cancel₀ hk
  rw [mul_add,eq]

private theorem strict_convex_abs_pow : StrictConvexOn ℝ Set.univ
    (fun x : ℝ => |x|^((4:ℝ)/3)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb sum
  simp only [smul_eq_mul]
  by_cases habs : |x| = |y|
  · have hy : y = -x := by
      have h := (abs_eq_abs.mp habs).resolve_left hxy
      linarith
    have xn : x ≠ 0 := by
      intro z
      apply hxy
      linarith
    have hdiff : |a-b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have strict : |a*x+b*y| < |x| := by
      rw [hy,show a*x+b*(-x)=(a-b)*x by ring,abs_mul]
      exact mul_lt_of_lt_one_left (abs_pos.mpr xn) hdiff
    calc
      _ < |x|^((4:ℝ)/3) := Real.rpow_lt_rpow (abs_nonneg _) strict (by norm_num)
      _ = a*|x|^((4:ℝ)/3)+b*|y|^((4:ℝ)/3) := by
        rw [←habs,←add_mul,sum,one_mul]
  · have upper : |a*x+b*y| ≤ a*|x|+b*|y| := by
      have h := abs_add_le (a*x) (b*y)
      rwa [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb] at h
    have cv := (strictConvexOn_rpow (p:=((4:ℝ)/3)) (by norm_num)).2
      (show |x| ∈ Set.Ici 0 from abs_nonneg x) (show |y| ∈ Set.Ici 0 from abs_nonneg y)
      habs ha hb sum
    exact (Real.rpow_le_rpow (abs_nonneg _) upper (by norm_num)).trans_lt
      (by simpa only [smul_eq_mul] using cv)

/-- A nonvertical finite hyperflex would give this relation at every
finite branch of a real Picard model with four distinct real roots. -/
theorem picard_hyperflex_obstruction {r s t A B : ℝ} (hrs : r < s) (hst : s < t)
    (hr : r^4=(A+B*r)^3) (hs : s^4=(A+B*s)^3) (ht : t^4=(A+B*t)^3) : False := by
  have read (x : ℝ) (hx : x^4=(A+B*x)^3) : |x|^((4:ℝ)/3) = A+B*x := by
    apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
    calc
      (|x|^((4:ℝ)/3))^3 = |x|^((4:ℝ)/3*3) := by
        rw [Real.rpow_mul (abs_nonneg x)]
        norm_num
      _ = x^4 := by
        rw [show (4:ℝ)/3*3=4 by norm_num,←show ((4:ℕ):ℝ)=4 by norm_num,
          Real.rpow_natCast,Even.pow_abs (by decide : Even 4)]
      _ = (A+B*x)^3 := hx
  let a := (t-s)/(t-r)
  let b := (s-r)/(t-r)
  have denom : 0 < t-r := sub_pos.mpr (hrs.trans hst)
  have ap : 0 < a := div_pos (sub_pos.mpr hst) denom
  have bp : 0 < b := div_pos (sub_pos.mpr hrs) denom
  have sum : a+b=1 := by dsimp [a,b]; field_simp [denom.ne']; ring
  have mix : a*r+b*t=s := by dsimp [a,b]; field_simp [denom.ne']; ring
  have h := strict_convex_abs_pow.2 (Set.mem_univ r) (Set.mem_univ t)
    (hrs.trans hst).ne ap bp sum
  simp only [smul_eq_mul] at h
  rw [mix,read s hs,read r hr,read t ht] at h
  nlinarith only [h,congrArg (fun x : ℝ => A*x) sum,congrArg (fun x : ℝ => B*x) mix]

/-- All four fixed-degree height comparisons have this divisor budget on C_82. -/
theorem two_map_degree_budgets :
    7*(2*54-81) = (189:ℕ) ∧ 7*(3*81-2*108) = 189 ∧ 2*82 ≤ (189:ℕ) := by
  norm_num

/-- With two orthogonal maps, the degree comparisons give an explicit
cutoff whenever their values are dependent in the Mordell--Weil group. -/
theorem two_map_height {h C a b g : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C)
    (ha : h/2-C ≤ a) (hb : h/2-C ≤ b)
    (plus : a+b+2*g ≤ 3*h/2+C) (minus : a+b-2*g ≤ 3*h/2+C)
    {u v : ℝ} (nz : 0 < u^2+v^2) (relation : a*u^2+b*v^2+2*g*u*v=0) :
    h ≤ 10*C := by
  have gbound : |g| ≤ h/4+3*C/2 := by
    apply abs_le.mpr
    exact ⟨by linarith, by linarith⟩
  let d := h/4+3*C/2
  have dp : 0 ≤ d := by dsimp [d]; positivity
  have small : 2*|u*v| ≤ u^2+v^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  have cross : -(d*(u^2+v^2)) ≤ 2*g*u*v := by
    have h' : |2*g*u*v| ≤ d*(u^2+v^2) := calc
      _ = |g| * (2 * |u*v|) := by
        rw [show 2*g*u*v=g*(2*(u*v)) by ring,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      _ ≤ _ := mul_le_mul gbound small (by positivity) dp
    exact (neg_le_neg h').trans (neg_abs_le _)
  have a' := mul_le_mul_of_nonneg_right ha (sq_nonneg u)
  have b' := mul_le_mul_of_nonneg_right hb (sq_nonneg v)
  have total : (h/4-5*C/2)*(u^2+v^2) ≤ 0 := by
    dsimp [d] at cross
    nlinarith only [a',b',cross,relation]
  have coef := nonpos_of_mul_nonpos_left total nz
  linarith

def PositiveCube (t : ℚ) : Prop :=
  0 < t ∧ (Nat.nthRoot 3 t.num.natAbs)^3=t.num.natAbs ∧
    (Nat.nthRoot 3 t.den)^3=t.den

instance (t : ℚ) : Decidable (PositiveCube t) :=
  inferInstanceAs (Decidable (0 < t ∧ (Nat.nthRoot 3 t.num.natAbs)^3=t.num.natAbs ∧
    (Nat.nthRoot 3 t.den)^3=t.den))

theorem positiveCube_iff (t : ℚ) : PositiveCube t ↔ ∃ z : ℚ, 0 < z ∧ z^3=t := by
  constructor
  · rintro ⟨pos,hn,hd⟩
    let z : ℚ := (Nat.nthRoot 3 t.num.natAbs:ℚ)/(Nat.nthRoot 3 t.den:ℚ)
    have eq : z^3=t := by
      dsimp [z]
      rw [div_pow,←Nat.cast_pow,←Nat.cast_pow,hn,hd,←Int.cast_natCast,
        Int.natAbs_of_nonneg (Rat.num_pos.mpr pos).le,Rat.num_div_den]
    have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    exact ⟨z,mono.lt_iff_lt.mp (by simpa [eq] using pos),eq⟩
  · rintro ⟨z,hz,rfl⟩
    simp only [PositiveCube,Rat.num_pow,Rat.den_pow,Int.natAbs_pow,
      Nat.nthRoot_pow (by decide : 3 ≠ 0),and_self,and_true]
    exact pow_pos hz 3

def PositiveLift (T L x : ℚ) : Prop :=
  0 < x ∧ ∀ i : Fin 4, PositiveCube (1-limits T L x i)

instance (T L x : ℚ) : Decidable (PositiveLift T L x) :=
  inferInstanceAs (Decidable (0 < x ∧ ∀ i : Fin 4, PositiveCube (1-limits T L x i)))

def parameterHeight (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- The ninth cube is implicit in the supplied, rooted, anchored profile.
The filter itself checks exactly the four remaining positive rational cubes. -/
def boundedParameters (T L : ℚ) (B : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B).image fun t : ℕ × ℕ => (t.1:ℚ)/t.2).filter
    fun x => PositiveLift T L x ∧ parameterHeight x ≤ B

theorem mem_boundedParameters {T L x : ℚ} {B : ℕ} :
    x ∈ boundedParameters T L B ↔ PositiveLift T L x ∧ parameterHeight x ≤ B := by
  rw [boundedParameters, Finset.mem_filter]
  refine ⟨And.right,?_⟩
  rintro h
  have np := Rat.num_pos.mpr h.1.1
  have npa : 0 < x.num.natAbs := Int.natAbs_pos.mpr np.ne'
  have eq : (x.num.natAbs:ℚ)/x.den=x := by
    rw [←Int.cast_natCast, Int.natAbs_of_nonneg np.le, Rat.num_div_den]
  exact ⟨Finset.mem_image.mpr ⟨(x.num.natAbs,x.den),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨npa,(le_max_left _ _).trans h.2⟩, Finset.mem_Icc.mpr
      ⟨x.den_pos,(le_max_right _ _).trans h.2⟩⟩,eq⟩,h⟩

/-- Pointwise height inputs from two distinct orthogonal elliptic maps
with rational Mordell--Weil rank less than two on their common target. -/
def TwoMapInput (T L : ℚ) (C : ℝ) : Prop :=
  ∀ x : ℚ, PositiveLift T L x →
    let h := Real.log (parameterHeight x)
    ∃ a b g u v : ℝ, h/2-C ≤ a ∧ h/2-C ≤ b ∧
      a+b+2*g ≤ 3*h/2+C ∧ a+b-2*g ≤ 3*h/2+C ∧
      0 < u^2+v^2 ∧ a*u^2+b*v^2+2*g*u*v=0

theorem enumerate_of_two_maps {T L : ℚ} {C : ℝ} (hC : 0 ≤ C)
    (input : TwoMapInput T L C) {B : ℕ} (cap : Real.exp (10*C) ≤ B) (x : ℚ) :
    x ∈ boundedParameters T L B ↔ PositiveLift T L x := by
  rw [mem_boundedParameters]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨a,b,g,u,v,ha,hb,hp,hm,hnz,hrelation⟩ := input x h
  have hHeight : 1 ≤ parameterHeight x := x.den_pos.trans_le (le_max_right _ _)
  have hHeight' : (1:ℝ) ≤ (parameterHeight x:ℝ) := by exact_mod_cast hHeight
  have hlog := two_map_height (Real.log_nonneg hHeight') hC ha hb hp hm hnz hrelation
  have H := (Real.exp_le_exp.mpr hlog).trans cap
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hHeight')] at H
  exact_mod_cast H

#print axioms gap_eq_common_numerators
#print axioms common_numerator_depth
#print axioms common_numerator_unit
#print axioms branch_unit_lines
#print axioms singleton_line
#print axioms two_nonunits_survive_reduction
#print axioms every_triple_has_new_step_prime
#print axioms rectangle_j_nonintegral
#print axioms rectangle_j_rational_nonintegral
#print axioms five_branch_characters_swapped
#print axioms six_branch_characters
#print axioms odd_character_quotient
#print axioms inversion_genus_arithmetic
#print axioms repeated_rectangle_ratios
#print axioms block_dihedral
#print axioms rooted_reflection_excluded
#print axioms picard_reflection_excluded
#print axioms picard_hyperflex_obstruction
#print axioms two_map_degree_budgets
#print axioms two_map_height
#print axioms positiveCube_iff
#print axioms mem_boundedParameters
#print axioms enumerate_of_two_maps

end OMA.SemiMagicCubes.WholeSquarePlaneFibreEffectivity
