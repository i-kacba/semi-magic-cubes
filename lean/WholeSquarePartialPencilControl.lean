import WholeSquarePartialPencil

/-! Simultaneous controls in two local fields for an integer cube-value grid. -/
namespace OMA.SemiMagicCubes.WholeSquarePartialPencilControl

open ResearchClaims WholeSquareMixedMinor WholeSquarePartialPencil
open scoped Matrix

/-- Each column consists of three cube values with common step `q`. -/
def values (q : ℤ) : Grid ℤ := fun i j => 1 + (j.val : ℤ) + (i.val : ℤ)*q

theorem additive_values (q : ℤ) : SixGapSharpness.IsAdditive (values q) := by
  intro i j
  simp only [values,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero]
  ring

/-- The three row gaps followed by the three column gaps. -/
def axialGaps (q : ℤ) : Fin 6 → ℤ :=
  let B := values q
  ![B 1 0-B 0 0, B 2 0-B 0 0, B 2 0-B 1 0,
    B 0 1-B 0 0, B 0 2-B 0 0, B 0 2-B 0 1]

theorem axialGaps_eq (q : ℤ) : axialGaps q = ![q,2*q,q,1,2,1] := by
  funext i
  fin_cases i <;> norm_num [axialGaps,values] <;> ring

/-- The minimum gap and the common gcd are one. The gap product is `4q³`. -/
theorem gap_data {q : ℤ} (hq : 1 ≤ q) :
    IsLeast (Set.range (axialGaps q)) 1 ∧
    (Finset.univ : Finset (Fin 6)).gcd (fun i => (axialGaps q i).natAbs) = 1 ∧
    SixGapSharpness.gapProduct (values q) = 4*q^3 := by
  rw [axialGaps_eq]
  refine ⟨⟨⟨3,rfl⟩,?_⟩,?_ ,?_⟩
  · rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp <;> omega
  · exact Nat.dvd_one.mp (Finset.gcd_dvd (Finset.mem_univ (3 : Fin 6)))
  · simp [SixGapSharpness.gapProduct,SixGapSharpness.indexPair,Fin.prod_univ_three,values]
    ring

/-- The quotient by `2q³` is a unit with the stated residue. -/
def ExactQuotient {p : ℕ} [Fact p.Prime] (q : ℤ) (x : ℤ_[p]) (d : ZMod p) : Prop :=
  ∃ u : ℤ_[p], x=2*(q : ℤ_[p])^3*u ∧ PadicInt.toZMod u=d ∧ IsUnit u ∧
    x ≠ 0 ∧ x.valuation=3*padicValInt p q

/-- Cubes, anchor, column residues, and the three exact quotients in one local field. -/
def Control (p : ℕ) [Fact p.Prime] (q : ℤ) (b : Fin 3 → ℤ) (d k j : ZMod p) : Prop :=
  ∃ g : Grid ℤ_[p],
    (∀ i l, g i l^3=((values q i l : ℤ) : ℤ_[p])) ∧
    g 0 0=1 ∧ (∀ i l, PadicInt.toZMod (g i l)=(b l : ZMod p)) ∧
    ExactQuotient q (Matrix.of g).det d ∧ ExactQuotient q (minor g) k ∧
    ExactQuotient q (5*(Matrix.of g).det-9*minor g) j

private theorem unit_of_red {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}
    (ha : PadicInt.toZMod a ≠ 0) : IsUnit a := by
  by_contra notUnit
  have dv := (PadicInt.norm_lt_one_iff_dvd a).mp (PadicInt.not_isUnit_iff.mp notUnit)
  apply ha
  rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

private theorem valuation_of_unit {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : IsUnit a) :
    a.valuation = 0 := by
  by_contra nonzero
  have dv := (PadicInt.mem_span_pow_iff_le_valuation a ha.ne_zero 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at dv
  have zero : PadicInt.toZMod a = 0 := by
    rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  exact (ha.map PadicInt.toZMod).ne_zero zero

private theorem exact_quotient {p : ℕ} [Fact p.Prime] {q : ℤ} (hq : q ≠ 0)
    (two : (2 : ZMod p) ≠ 0) {x u : ℤ_[p]} {d : ZMod p}
    (eq : x=2*(q : ℤ_[p])^3*u) (red : PadicInt.toZMod u=d) (nz : d ≠ 0) :
    ExactQuotient q x d := by
  have qu : (q : ℤ_[p]) ≠ 0 := by exact_mod_cast hq
  have pu : IsUnit u := unit_of_red (red ▸ nz)
  have p2 : IsUnit (2 : ℤ_[p]) := unit_of_red (by simpa only [map_ofNat] using two)
  have pc := p2.mul pu
  have ex : x=(q : ℤ_[p])^3*(2*u) := by rw [eq]; ring
  have qv : (q : ℤ_[p]).valuation = padicValInt p q := by
    simp only [PadicInt.valuation,PadicInt.coe_intCast,Padic.valuation_intCast,Int.toNat_natCast]
  refine ⟨u,eq,red,pu,?_ ,?_⟩
  · rw [ex]
    exact mul_ne_zero (pow_ne_zero 3 qu) pc.ne_zero
  · rw [ex,PadicInt.valuation_mul (pow_ne_zero 3 qu) pc.ne_zero,
      PadicInt.valuation_pow,valuation_of_unit pc,add_zero,qv]

private theorem red_detRows {p : ℕ} [Fact p.Prime] (a b c : Fin 3 → ℤ_[p]) :
    PadicInt.toZMod (detRows a b c) =
      detRows (fun i => PadicInt.toZMod (a i)) (fun i => PadicInt.toZMod (b i))
        (fun i => PadicInt.toZMod (c i)) := by
  simp only [detRows,map_add,map_sub,map_mul]

private theorem control_of_residues {p : ℕ} [Fact p.Prime] {q : ℤ} (hq : q ≠ 0)
    (pq : (p : ℤ) ∣ q) (two : (2 : ZMod p) ≠ 0) {b : Fin 3 → ℤ} (b0 : b 0 = 1)
    (simple : ∀ l, (3 : ZMod p)*(b l : ZMod p)^2 ≠ 0)
    (seed : ∀ l, (b l : ZMod p)^3 = ((1+(l.val : ℤ) : ℤ) : ZMod p))
    {d k j : ZMod p}
    (dRed : detRows (fun l => (b l : ZMod p)) (fun l => unitFirst (b l : ZMod p))
      (fun l => unitSecond (b l : ZMod p)) = d)
    (kRed : detRows (fun _ => 1) (fun l => unitFirst (b l : ZMod p))
      (fun l => unitSecond (b l : ZMod p)) = k)
    (jRed : 5*d-9*k=j) (nz : d ≠ 0 ∧ k ≠ 0 ∧ j ≠ 0) : Control p q b d k j := by
  have qMod : (q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr pq
  have root (i l : Fin 3) : ∃ x : ℤ_[p],
      x^3=((values q i l : ℤ) : ℤ_[p]) ∧ PadicInt.toZMod x=(b l : ZMod p) ∧
      (i=0 → l=0 → x=1) := by
    by_cases corner : i=0 ∧ l=0
    · obtain ⟨rfl,rfl⟩ := corner
      exact ⟨1,by simp [values],by simp [b0],fun _ _ => rfl⟩
    · obtain ⟨x,hx,rx⟩ := RowPrimePatternControl.root_near (p := p) (u := values q i l) (A := b l)
        (by push_cast; exact simple l)
        (by rw [Int.cast_sub,Int.cast_pow,seed]; simp [values,qMod])
      exact ⟨x,hx,rx,fun hi hl => (corner ⟨hi,hl⟩).elim⟩
  choose g cubes res anchored using root
  have first (l : Fin 3) : g 1 l^3-g 0 l^3=(q : ℤ_[p]) := by
    rw [cubes,cubes,← Int.cast_sub]
    congr 1
    norm_num [values] <;> ring
  have second (l : Fin 3) : g 2 l^3-g 1 l^3=(q : ℤ_[p]) := by
    rw [cubes,cubes,← Int.cast_sub]
    congr 1
    norm_num [values] <;> ring
  have column (l : Fin 3) := column_mod (res 0 l) (res 1 l) (res 2 l) (simple l) (first l) (second l)
  choose u w line1 line2 ru rw' using column
  obtain ⟨dEq,kEq⟩ := extract (g 0) u w (q : ℤ_[p]) (fun _ => rfl) line1 line2
  let D := detRows (g 0) u w
  let K := detRows (fun _ => 1) u w
  have rD : PadicInt.toZMod D=d := by
    rw [red_detRows]
    simpa only [res,ru,rw'] using dRed
  have rK : PadicInt.toZMod K=k := by
    rw [red_detRows]
    simpa only [map_one,ru,rw'] using kRed
  have rJ : PadicInt.toZMod (5*D-9*K)=j := by
    simpa only [map_sub,map_mul,map_ofNat,rD,rK] using jRed
  have jEq : 5*(Matrix.of g).det-9*minor g=2*(q : ℤ_[p])^3*(5*D-9*K) := by
    rw [dEq,kEq]
    dsimp [D,K]
    ring
  exact ⟨g,cubes,anchored 0 0 rfl rfl,res,exact_quotient hq two dEq rD nz.1,
    exact_quotient hq two kEq rK nz.2.1,exact_quotient hq two jEq rJ nz.2.2⟩

instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
instance primeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

def seedEleven : Fin 3 → ℤ := ![1,7,9]
def seedSeventeen : Fin 3 → ℤ := ![1,8,7]

theorem at_eleven {q : ℤ} (hq : q ≠ 0) (div : (11 : ℤ) ∣ q) :
    Control 11 q seedEleven 4 8 3 :=
  control_of_residues hq div (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem at_seventeen {q : ℤ} (hq : q ≠ 0) (div : (17 : ℤ) ∣ q) :
    Control 17 q seedSeventeen 9 7 16 :=
  control_of_residues hq div (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Both local controls use the same integer value matrix and the same anchor. -/
theorem simultaneous {q : ℤ} (hq : q ≠ 0) (h11 : (11 : ℤ) ∣ q) (h17 : (17 : ℤ) ∣ q) :
    Control 11 q seedEleven 4 8 3 ∧ Control 17 q seedSeventeen 9 7 16 :=
  ⟨at_eleven hq h11,at_seventeen hq h17⟩

theorem prime_powers {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    let q : ℤ := 11^s*17^t
    Control 11 q seedEleven 4 8 3 ∧ Control 17 q seedSeventeen 9 7 16 ∧
      padicValInt 11 q=s ∧ padicValInt 17 q=t := by
  let a : ℤ := 11^s
  let b : ℤ := 17^t
  have anz : a ≠ 0 := pow_ne_zero s (by decide)
  have bnz : b ≠ 0 := pow_ne_zero t (by decide)
  have h11 : (11 : ℤ) ∣ a*b := dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _
  have h17 : (17 : ℤ) ∣ a*b := dvd_mul_of_dvd_right (dvd_pow_self _ ht.ne') _
  obtain ⟨e11,e17⟩ := simultaneous (mul_ne_zero anz bnz) h11 h17
  refine ⟨e11,e17,?_ ,?_⟩
  · change padicValInt 11 (a*b)=s
    rw [padicValInt.mul (p := 11) anz bnz]
    dsimp [a,b]
    rw [WholeSquareBlackboard.padicValInt_pow (by decide : (11 : ℤ) ≠ 0),
      WholeSquareBlackboard.padicValInt_pow (by decide : (17 : ℤ) ≠ 0)]
    simp only [show padicValInt 11 11=1 by decide +kernel,
      show padicValInt 11 17=0 by decide +kernel,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  · change padicValInt 17 (a*b)=t
    rw [padicValInt.mul (p := 17) anz bnz]
    dsimp [a,b]
    rw [WholeSquareBlackboard.padicValInt_pow (by decide : (11 : ℤ) ≠ 0),
      WholeSquareBlackboard.padicValInt_pow (by decide : (17 : ℤ) ≠ 0)]
    simp only [show padicValInt 17 11=0 by decide +kernel,
      show padicValInt 17 17=1 by decide +kernel,Nat.mul_one,Nat.mul_zero,Nat.zero_add]

#print axioms gap_data
#print axioms at_eleven
#print axioms at_seventeen
#print axioms simultaneous
#print axioms prime_powers

end OMA.SemiMagicCubes.WholeSquarePartialPencilControl
