import WholeSquareParityNumerator

/-! A finite menu of ordinary transversal readings for deep binary phases. -/
namespace OMA.SemiMagicCubes.WholeSquareBinaryReadouts

open ResearchClaims
open WholeSquareOrdinaryTransversals (odd even ordinary strict_cross_order)
open WholeSquareCofactorCenterCRT (total)
open WholeSquareParityNumerator
open scoped BigOperators

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem count_certificate : ∀ a b c d e f : Fin 4,
    a.val+b.val+c.val=d.val+e.val+f.val →
      (a=b ∧ b=c) ∨ (d=e ∧ e=f) ∨
      (a=d ∨ a=e ∨ a=f) ∨ (b=d ∨ b=e ∨ b=f) ∨ (c=d ∨ c=e ∨ c=f) := by
  decide +kernel

/-- Two triples with entries in `0,…,3` and the same sum either have a
constant triple or share a value between the triples. -/
theorem balanced_or_cross (E O : Fin 3 → Fin 4)
    (sum : (E 0).val+(E 1).val+(E 2).val=(O 0).val+(O 1).val+(O 2).val) :
    (∀ i, E i=E 0) ∨ (∀ i, O i=O 0) ∨ ∃ i j, E i=O j := by
  rcases count_certificate (E 0) (E 1) (E 2) (O 0) (O 1) (O 2) sum with
    ⟨a,b⟩|⟨a,b⟩|((h|h|h)|(h|h|h)|(h|h|h))
  · left
    intro i
    fin_cases i
    · rfl
    · exact a.symm
    · exact (a.trans b).symm
  · right
    left
    intro i
    fin_cases i
    · rfl
    · exact a.symm
    · exact (a.trans b).symm
  all_goals
    right
    right
    first | exact ⟨0,0,h⟩ | exact ⟨0,1,h⟩ | exact ⟨0,2,h⟩ |
      exact ⟨1,0,h⟩ | exact ⟨1,1,h⟩ | exact ⟨1,2,h⟩ |
      exact ⟨2,0,h⟩ | exact ⟨2,1,h⟩ | exact ⟨2,2,h⟩

private theorem centered_of_constant {n : ℕ} (three : IsUnit (3:ZMod n))
    {g : Grid ℤ} {r : ℤ} (hr : total g=3*r) (b : Bool)
    {k : ZMod n} (same : ∀ i, (reading b g i : ZMod n)=k) :
    ∀ i, (n:ℤ) ∣ reading b g i-r := by
  have e := congrArg (Int.castRingHom (ZMod n)) ((parity_sum b g).trans hr)
  simp only [map_add,map_mul,Int.coe_castRingHom,same,Int.cast_ofNat] at e
  have eq : (3:ZMod n)*k=3*(r:ZMod n) := by linear_combination e
  have rr := three.mul_left_cancel eq
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [Int.cast_sub,same,rr,sub_self]

/-- At binary precision a full grid gives either a centered parity or
a cross-parity agreement on a strictly nonzero ordinary difference. -/
theorem binary_readout {n : ℕ} (three : IsUnit (3:ZMod n))
    {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ} (hr : total g=3*r)
    {E O : Fin 3 → Fin 4} {a d : ZMod n}
    (evenPhase : ∀ i, (even g i : ZMod n)=a+d*(E i).val)
    (oddPhase : ∀ i, (odd g i : ZMod n)=a+d*(O i).val)
    (sum : (E 0).val+(E 1).val+(E 2).val=(O 0).val+(O 1).val+(O 2).val) :
    (∃ b : Bool, ∀ i, (n:ℤ)∣reading b g i-r) ∨
    (∃ i j, (n:ℤ)∣odd g j-even g i ∧ odd g j-even g i ≠ 0) := by
  rcases balanced_or_cross E O sum with h|h|⟨i,j,h⟩
  · left
    exact ⟨true,centered_of_constant three hr true (fun i => by
      simpa only [reading,if_true,h i] using evenPhase i)⟩
  · left
    exact ⟨false,centered_of_constant three hr false (fun i => by
      simpa only [reading,Bool.false_eq_true,if_false,h i] using oddPhase i)⟩
  · right
    obtain ⟨a0,a1,b0,b1,c0,c1,z,_,_⟩ := strict_cross_order hg
    refine ⟨i,j,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,sub_ne_zero.mpr ?_⟩
    · simp only [Int.cast_sub,evenPhase,oddPhase,h,sub_self]
    · fin_cases j
      · fin_cases i
        · exact a0.ne'
        · exact b0.ne
        · exact b1.ne
      · fin_cases i
        · exact a1.ne'
        · exact c0.ne
        · exact c1.ne
      · exact (z i).ne'

/-- The count hypotheses follow from a binary labeling of the physical cells. -/
theorem binary_cell_readout {n : ℕ} (three : IsUnit (3:ZMod n))
    {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ} (hr : total g=3*r)
    (tag : Grid (Fin 2)) {a d : ZMod n}
    (h : ∀ i j, (g i j : ZMod n)=a+d*(tag i j).val) :
    (∃ b : Bool, ∀ i, (n:ℤ)∣reading b g i-r) ∨
    (∃ i j, (n:ℤ)∣odd g j-even g i ∧ odd g j-even g i ≠ 0) := by
  let m : Grid ℤ := fun i j => (tag i j).val
  have cell (i j : Fin 3) : 0 ≤ m i j ∧ m i j ≤ 1 := by
    have t := (tag i j).isLt
    dsimp [m]
    omega
  have ord (σ : Fin 3 → Fin 3) : 0≤ordinary m σ ∧ ordinary m σ<4 := by
    unfold ordinary
    have h0 := cell 0 (σ 0)
    have h1 := cell 1 (σ 1)
    have h2 := cell 2 (σ 2)
    omega
  have range (b : Bool) (i : Fin 3) : 0≤reading b m i ∧ reading b m i<4 := by
    cases b <;> fin_cases i <;> exact ord _
  let c (b : Bool) (i : Fin 3) : Fin 4 := ⟨(reading b m i).toNat,by
    obtain ⟨lo,hi⟩ := range b i
    omega⟩
  have counting (b : Bool) (i : Fin 3) : ((c b i).val:ℤ)=reading b m i :=
    Int.toNat_of_nonneg (range b i).1
  have sum : (c true 0).val+(c true 1).val+(c true 2).val =
      (c false 0).val+(c false 1).val+(c false 2).val := by
    have t := (parity_sum true m).trans (parity_sum false m).symm
    rw [← counting true 0,← counting true 1,← counting true 2,
      ← counting false 0,← counting false 1,← counting false 2] at t
    exact_mod_cast t
  have phase (b : Bool) (i : Fin 3) : (reading b g i : ZMod n)=3*a+d*(c b i).val := by
    have cast : ((c b i).val : ZMod n) = (reading b m i : ZMod n) := by
      have e := congrArg (Int.castRingHom (ZMod n)) (counting b i)
      simpa only [Int.coe_castRingHom,Int.cast_natCast] using e
    rw [cast]
    cases b <;> fin_cases i <;>
      simp [reading,even,odd,ordinary,Matrix.cons_val_two,h,m] <;> ring
  exact binary_readout three hg hr (phase true) (phase false) sum

/-- Each physical row and column has a repeated binary phase, and every
one of those six lines supplies a copy of the modulus to the step product. -/
theorem binary_steps_dvd {n : ℕ} {g : Grid ℤ}
    (tag : Grid (Fin 2)) {a d : ZMod n}
    (h : ∀ i j, (g i j : ZMod n)=a+d*(tag i j).val) :
    (n:ℤ)^6 ∣ WholeSquarePairContentHeight.rootSteps g := by
  have same {i j k l : Fin 3} (e : tag i j=tag k l) : (n:ℤ)∣g i j-g k l := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub,h,e,sub_self]
  have two : ∀ u v w : Fin 2, u=v ∨ u=w ∨ v=w := by decide +kernel
  have line (g : Fin 3 → ℤ) (t : Fin 3 → Fin 2)
      (hs : ∀ i k, t i=t k → (n:ℤ)∣g k-g i) :
      (n:ℤ)∣(g 1-g 0)*(g 2-g 0)*(g 2-g 1) := by
    rcases two (t 0) (t 1) (t 2) with e|e|e
    · exact (hs 0 1 e).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    · exact (hs 0 2 e).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
    · exact (hs 1 2 e).trans (dvd_mul_left _ _)
  have col (j : Fin 3) := line (fun i => g i j) (fun i => tag i j) (fun i k e => same e.symm)
  have row (i : Fin 3) := line (g i) (tag i) (fun j l e => same e.symm)
  have axis (x : Grid ℤ) : WholeSquareLineContentHeight.allRootSteps x =
      ∏ j : Fin 3, (x 1 j-x 0 j)*(x 2 j-x 0 j)*(x 2 j-x 1 j) := by
    simp only [WholeSquareLineContentHeight.allRootSteps,
      WholeSquareLineContentHeight.rootStepProduct,Finset.prod_mul_distrib]
  have eqn : WholeSquarePairContentHeight.rootSteps g =
      (∏ j : Fin 3, (g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)) *
      ∏ i : Fin 3, (g i 1-g i 0)*(g i 2-g i 0)*(g i 2-g i 1) := by
    rw [WholeSquarePairContentHeight.rootSteps,axis g,axis (SixGaps.transpose g)]
    rfl
  rw [eqn,Fin.prod_univ_three,Fin.prod_univ_three,show (n:ℤ)^6=((n*n)*n)*((n*n)*n) by ring]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (col 0) (col 1)) (col 2))
    (mul_dvd_mul (mul_dvd_mul (row 0) (row 1)) (row 2))

/-- A cross-parity match of depth s covers the equal-depth binary
numerator when the difference is cubed. -/
theorem cross_cover {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {s : ℕ} {i j : Fin 3} (ne : odd g j-even g i ≠ 0)
    (hΔ : padicValInt p (SixGaps.gapProduct g) ≤ 6*s)
    (hJ : 6*s ≤ padicValInt p (WholeSquarePairContentHeight.rootSteps g))
    (h : (p:ℤ)^s∣odd g j-even g i) :
    padicValInt p (WholeSquareQuarticNumeratorWidth.uncovered g ((odd g j-even g i)^3))=0 := by
  have hp := pow_dvd_pow_of_dvd h 3
  rw [←pow_mul,Nat.mul_comm] at hp
  have hn := pow_ne_zero 3 ne
  exact WholeSquareMomentNumerator.covered_at hg hn hΔ hJ
    (((padicValInt_dvd_iff (p:=p) _ _).mp hp).resolve_left hn)

/-- A binary phase modulo a prime power whose depth bounds all six
cube gaps admits a positive cubic-size carrier at this prime. -/
theorem binary_cubic_cover {p s : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    (three : IsUnit (3:ZMod (p^s))) (tag : Grid (Fin 2)) {a d : ZMod (p^s)}
    (h : ∀ i j, (g i j : ZMod (p^s))=a+d*(tag i j).val)
    (hΔ : padicValInt p (SixGaps.gapProduct g) ≤ 6*s) :
    ∃ V : ℤ, 0<V ∧ V≤81*(g 2 2)^3 ∧
      padicValInt p (WholeSquareQuarticNumeratorWidth.uncovered g V)=0 := by
  obtain ⟨r,hr,_,_⟩ := WholeSquareCofactorCenterCRT.zero_representative hg
  have jd : (p:ℤ)^(6*s)∣WholeSquarePairContentHeight.rootSteps g := by
    rw [Nat.mul_comm,pow_mul]
    simpa only [Nat.cast_pow] using binary_steps_dvd tag h
  have jn := (WholeSquareRamifiedCofactor.steps_pos hg).ne'
  have hJ := ((padicValInt_dvd_iff (p:=p) _ _).mp jd).resolve_left jn
  rcases binary_cell_readout three hg hr tag h with ⟨b,hb⟩|⟨i,j,hc,hn⟩
  · have hb' (i : Fin 3) : (p:ℤ)^s∣reading b g i-r := by
      simpa only [Nat.cast_pow] using hb i
    exact ⟨carrier b g r,positive_carrier hg b r,carrier_height hg hr b,
      parity_cover hg b r hΔ hJ hb'⟩
  · let G := odd g j-even g i
    have c0 (i j : Fin 3) : g i j ≤ g 2 2 :=
      ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
    have sums (σ : Fin 3 → Fin 3) : 0 ≤ ordinary g σ ∧ ordinary g σ≤3*g 2 2 := by
      unfold ordinary
      constructor
      · linarith only [hg.2.1 0 (σ 0),hg.2.1 1 (σ 1),hg.2.1 2 (σ 2)]
      · linarith only [c0 0 (σ 0),c0 1 (σ 1),c0 2 (σ 2)]
    have evenBounds : 0≤even g i ∧ even g i≤3*g 2 2 := by fin_cases i <;> exact sums _
    have oddBounds : 0≤odd g j ∧ odd g j≤3*g 2 2 := by fin_cases j <;> exact sums _
    have GB : |G|≤3*g 2 2 := by
      rw [abs_le]
      dsimp [G]
      omega
    have vp : 0 < (|G|)^3 := pow_pos (abs_pos.mpr hn) 3
    have vd : (p:ℤ)^(3*s) ∣ (|G|)^3 := by
      rw [Nat.mul_comm,pow_mul]
      apply pow_dvd_pow_of_dvd
      simpa only [dvd_abs,Nat.cast_pow,G] using hc
    refine ⟨(|G|)^3,vp,?_,WholeSquareMomentNumerator.covered_at hg vp.ne' hΔ hJ
      (((padicValInt_dvd_iff (p:=p) _ _).mp vd).resolve_left vp.ne')⟩
    calc
      _ ≤ (3*g 2 2)^3 := pow_le_pow_left₀ (abs_nonneg _) GB 3
      _ ≤ _ := by nlinarith only [pow_nonneg (hg.2.1 2 2).le 3]

/-- Distinct primes assigned to this comparison give one divisor of
the ordinary difference itself. -/
theorem cross_product (g : Grid ℤ) (i j : Fin 3) (T : Finset ℕ) (s : ℕ → ℕ)
    (prime : ∀ p∈T, p.Prime)
    (h : ∀ p∈T, (p:ℤ)^s p∣odd g j-even g i) :
    (∏ p ∈ T, (p:ℤ)^s p)∣odd g j-even g i :=
  DeterminantCredit.combine_primes _ prime h

#print axioms balanced_or_cross
#print axioms binary_readout
#print axioms binary_cell_readout
#print axioms binary_steps_dvd
#print axioms cross_cover
#print axioms binary_cubic_cover
#print axioms cross_product

end OMA.SemiMagicCubes.WholeSquareBinaryReadouts
