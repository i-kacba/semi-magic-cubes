import WholeSquarePivotDenominatorBalance
import WholeSquareMovingUnits

/-! A simultaneous denominator obstruction with eight integral roots.
The ninth value is a local cube at each prime used in the obstruction. -/
namespace OMA.SemiMagicCubes.WholeSquarePivotDenominatorEscape

open WholeSquarePivotDenominatorBalance
open WholeSquareMovingUnits (rawRoot)

def ellipse (n : ℤ) : Grid :=
  ![![rawRoot n 0 ^ 3, rawRoot n 3 ^ 3, rawRoot n 4 ^ 3],
    ![rawRoot n 2 ^ 3, rawRoot n 1 ^ 3, rawRoot n 5 ^ 3],
    ![rawRoot n 6 ^ 3, rawRoot n 7 ^ 3, rawRoot n 4 ^ 3 + rawRoot n 6 ^ 3 - rawRoot n 0 ^ 3]]

private theorem ellipse_relations (n : ℤ) :
    rawRoot n 0 ^ 3 + rawRoot n 1 ^ 3 = rawRoot n 2 ^ 3 + rawRoot n 3 ^ 3 ∧
    rawRoot n 5 ^ 3 + rawRoot n 0 ^ 3 = rawRoot n 2 ^ 3 + rawRoot n 4 ^ 3 ∧
    rawRoot n 7 ^ 3 + rawRoot n 0 ^ 3 = rawRoot n 6 ^ 3 + rawRoot n 3 ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rawRoot] <;> ring

theorem additive (n : ℤ) : SixGapSharpness.IsAdditive (ellipse n) := by
  obtain ⟨a, b, c⟩ := ellipse_relations n
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ellipse] <;> omega

private theorem ordered {n : ℤ} (hn : 100 ≤ n) :
    0 < ellipse n 0 0 ∧ ellipse n 0 0 < ellipse n 0 1 ∧
    ellipse n 0 1 < ellipse n 1 0 ∧ ellipse n 1 0 < ellipse n 1 1 ∧
    ellipse n 1 1 < ellipse n 2 0 ∧ ellipse n 2 0 < ellipse n 2 1 ∧
    ellipse n 2 1 < ellipse n 0 2 ∧ ellipse n 0 2 < ellipse n 1 2 ∧
    ellipse n 1 2 < ellipse n 2 2 := by
  let t := n - 100
  have ht : 0 ≤ t := by dsimp [t]; omega
  have h : n = t + 100 := by dsimp [t]; omega
  rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ellipse, rawRoot] <;> apply sub_pos.mp <;> ring_nf <;> positivity

theorem positive {n : ℤ} (hn : 100 ≤ n) (i j : I) : 0 < ellipse n i j := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ordered hn
  have p1 := h0.trans h1
  have p2 := p1.trans h2
  have p3 := p2.trans h3
  have p4 := p3.trans h4
  have p5 := p4.trans h5
  have p6 := p5.trans h6
  have p7 := p6.trans h7
  fin_cases i <;> fin_cases j
  · exact h0
  · exact p1
  · exact p6
  · exact p2
  · exact p3
  · exact p7
  · exact p4
  · exact p5
  · exact p7.trans h8

private def positions : Fin 9 → I × I :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (2, 2)]

theorem distinct {n : ℤ} (hn : 100 ≤ n) : (ellipse n).Injective2 := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ordered hn
  have onto : Function.Surjective positions := by decide +kernel
  have mono : StrictMono (fun s : Fin 9 => ellipse n (positions s).1 (positions s).2) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro s
    fin_cases s
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  intro i k j l eq
  obtain ⟨x, hx⟩ := onto (i, j)
  obtain ⟨y, hy⟩ := onto (k, l)
  have hxy : x = y := mono.injective (by simpa only [hx, hy] using eq)
  have pair_eq := hx.symm.trans ((congrArg positions hxy).trans hy)
  exact ⟨congrArg Prod.fst pair_eq, congrArg Prod.snd pair_eq⟩

def topRoot : I → Fin 8 := ![0, 3, 4]
def prime : I → ℕ := ![17, 11, 53]
def residue : I → ℤ := ![1, 6, 4]
def cubeResidue : I → ℤ := ![5, 4, 26]

private theorem prime_fact (t : I) : (prime t).Prime := by fin_cases t <;> decide +kernel

private theorem col_cube (n : ℤ) (t : I) :
    ellipse n 0 t = rawRoot n (topRoot t) ^ 3 := by fin_cases t <;> rfl

private theorem raw_modEq {n r p : ℤ} (h : n ≡ r [ZMOD p]) (i : Fin 8) :
    rawRoot n i ≡ rawRoot r i [ZMOD p] := by
  fin_cases i <;> simp only [rawRoot] <;>
    exact (((h.pow 2).mul_left _).add (h.mul_left _)).add_right _

private theorem ellipse_modEq {n r p : ℤ} (h : n ≡ r [ZMOD p]) (i j : I) :
    ellipse n i j ≡ ellipse r i j [ZMOD p] := by
  fin_cases i <;> fin_cases j <;> simp only [ellipse] <;>
    first
      | exact (raw_modEq h _).pow 3
      | exact (((raw_modEq h _).pow 3).add ((raw_modEq h _).pow 3)).sub ((raw_modEq h _).pow 3)

private theorem numerator_modEq {n r p : ℤ} (h : n ≡ r [ZMOD p]) (i j : I) :
    numerator (ellipse n) i j ≡ numerator (ellipse r) i j [ZMOD p] := by
  unfold numerator gaps
  exact (((ellipse_modEq h _ _).sub (ellipse_modEq h _ _)).mul
    ((ellipse_modEq h _ _).sub (ellipse_modEq h _ _))).mul
    (((ellipse_modEq h _ _).sub (ellipse_modEq h _ _)).mul
    ((ellipse_modEq h _ _).sub (ellipse_modEq h _ _)))

theorem samples : ∀ t : I,
    (∀ i j, (prime t : ℤ) ∣ ellipse (residue t) i j ↔ i = 0 ∧ j = t) ∧
    (∀ i j, ¬ (prime t : ℤ) ∣ numerator (ellipse (residue t)) i j) ∧
    (¬ (prime t : ℤ) ∣ 3 * cubeResidue t ^ 2) ∧
    ((cubeResidue t)^3 ≡ ellipse (residue t) 2 2 [ZMOD (prime t : ℤ)]) := by
  decide +kernel

private def transversal (F : Grid) (reverse : Bool) (shift : I) :=
  ∏ i, F i (if reverse then shift - i else shift + i)

/-- Every within-parity difference of cube scores is a unit at the
primes retaining a denominator, even when a score contains the nonunit root. -/
theorem score_samples : ∀ (t : I) (reverse : Bool),
    Function.Injective (fun shift : I =>
      transversal (ellipse (residue t)) reverse shift % (prime t : ℤ)) := by
  decide +kernel

theorem local_ninth {n : ℤ} (t : I) (hn : n ≡ residue t [ZMOD (prime t : ℤ)]) :
    let : Fact (prime t).Prime := ⟨prime_fact t⟩
    ∃ x : ℤ_[prime t], x ^ 3 = (ellipse n 2 2 : ℤ_[prime t]) := by
  let : Fact (prime t).Prime := ⟨prime_fact t⟩
  obtain ⟨_, _, unit, h⟩ := samples t
  exact SixGapSharpness.cube_of_mod_p unit ((h.trans (ellipse_modEq hn 2 2).symm).symm.dvd)

/-- The archived obstruction in the residue class of the ellipse parameter
`-1`. It also applies after homogenization in this residue chart. -/
theorem ellipse_minus_one_mod31 :
    ∀ x : ZMod 31, x ^ 3 ≠ ((ellipse (-1) 2 2 : ℤ) : ZMod 31) := by
  decide +kernel

theorem ninth_non_rational {n : ℤ} (h : n ≡ -1 [ZMOD 31]) :
    ¬ ∃ x : ℚ, (ellipse n 2 2 : ℚ) = x ^ 3 := by
  apply OMA.WitnessTripleContact.not_rat_cube_of_zmod (p := 31)
  have eq := (ZMod.intCast_eq_intCast_iff _ _ 31).mpr (ellipse_modEq h 2 2)
  rw [eq]
  exact ellipse_minus_one_mod31

private def quad (a b c n : ℤ) := a*n^2 + b*n + c

private theorem quadratic_lift (a b c p r inv : ℤ)
    (base : p ∣ quad a b c r) (inverse : inv*(2*a*r+b) ≡ 1 [ZMOD p])
    (k : ℕ) : ∃ n : ℤ, n ≡ r [ZMOD p] ∧ p^(k+1) ∣ quad a b c n := by
  induction k with
  | zero => exact ⟨r, Int.ModEq.rfl, by simpa using base⟩
  | succ k ih =>
    obtain ⟨n, hn, hd⟩ := ih
    let f := quad a b c n
    have hp : p ∣ f := (dvd_pow_self p (by omega : k+1 ≠ 0)).trans hd
    have step : n - inv*f ≡ n [ZMOD p] := by
      simpa only [sub_zero] using (hp.mul_left inv).modEq_zero_int.sub_left n
    have deriv : inv*(2*a*n+b) ≡ 1 [ZMOD p] :=
      (((hn.mul_left (2*a)).add_right b).mul_left inv).trans inverse
    have factor : p ∣ 1 - inv*(2*a*n+b) + a*inv^2*f :=
      dvd_add deriv.dvd (hp.mul_left _)
    refine ⟨n-inv*f, step.trans hn, ?_⟩
    rw [show quad a b c (n-inv*f) = f*(1-inv*(2*a*n+b)+a*inv^2*f) by
      dsimp [f, quad]; ring, pow_succ]
    exact mul_dvd_mul hd factor

private theorem top_lift (t : I) (k : ℕ) : ∃ n : ℤ,
    n ≡ residue t [ZMOD (prime t : ℤ)] ∧
      (prime t : ℤ)^(k+1) ∣ rawRoot n (topRoot t) := by
  fin_cases t
  · exact quadratic_lift 26048 26048 (-21904) 17 1 10 (by decide) (by decide) k
  · exact quadratic_lift 103452 80364 (-12321) 11 6 2 (by decide) (by decide) k
  · exact quadratic_lift 181596 414252 220335 53 4 24 (by decide) (by decide) k

private theorem glue {m n : ℤ} (cop : IsCoprime m n) (a b : ℤ) :
    ∃ z, z ≡ a [ZMOD m] ∧ z ≡ b [ZMOD n] := by
  obtain ⟨x, y, h⟩ := cop
  refine ⟨a + m*(x*(b-a)), Int.modEq_iff_dvd.mpr ⟨-(x*(b-a)), by ring⟩, ?_⟩
  exact Int.modEq_iff_dvd.mpr ⟨y*(b-a), by linear_combination -(b-a)*h⟩

private theorem simultaneous_residues (k : ℕ) :
    ∃ n : ℤ, 100 ≤ n ∧ n ≡ -1 [ZMOD 31] ∧
      ∀ t : I, n ≡ residue t [ZMOD (prime t : ℤ)] ∧
        (prime t : ℤ)^(k+1) ∣ rawRoot n (topRoot t) := by
  obtain ⟨a, ha, da⟩ := top_lift 0 k
  obtain ⟨b, hb, db⟩ := top_lift 1 k
  obtain ⟨c, hc, dc⟩ := top_lift 2 k
  let x : ℤ := 17^(k+1)
  let y : ℤ := 11^(k+1)
  let z : ℤ := 53^(k+1)
  have cop (a b : ℤ) (h : Int.gcd a b = 1) : IsCoprime a b :=
    Int.isCoprime_iff_gcd_eq_one.mpr h
  have hxy : IsCoprime x y := (cop 17 11 (by decide)).pow
  have hxz : IsCoprime x z := (cop 17 53 (by decide)).pow
  have hyz : IsCoprime y z := (cop 11 53 (by decide)).pow
  have h31 : IsCoprime (x*y*z) 31 :=
    ((cop 17 31 (by decide)).pow_left.mul_left (cop 11 31 (by decide)).pow_left).mul_left
      (cop 53 31 (by decide)).pow_left
  obtain ⟨u, ua, ub⟩ := glue hxy a b
  obtain ⟨v, vu, vc⟩ := glue (hxz.mul_left hyz) u c
  obtain ⟨w, wv, w31⟩ := glue h31 v (-1)
  let M := x*y*z*31
  let n := w + M * (|100-w|+1)
  have hM : 1 ≤ M := by
    have : 0 < M := by dsimp [M,x,y,z]; positivity
    omega
  have bound : 100 ≤ n := by
    have step := mul_le_mul_of_nonneg_right hM (show 0 ≤ |100-w|+1 by positivity)
    dsimp [n]
    nlinarith only [step, le_abs_self (100-w)]
  have nw : n ≡ w [ZMOD M] := Int.modEq_iff_dvd.mpr ⟨-(|100-w|+1), by dsimp [n]; ring⟩
  have nv := (nw.of_dvd (dvd_mul_right (x*y*z) 31)).trans wv
  have nu := (nv.of_dvd (dvd_mul_right (x*y) z)).trans vu
  have na := (nu.of_dvd (dvd_mul_right x y)).trans ua
  have nb := (nu.of_dvd (dvd_mul_left y x)).trans ub
  have nc := (nv.of_dvd (dvd_mul_left z (x*y))).trans vc
  refine ⟨n, bound, (nw.of_dvd (dvd_mul_left 31 (x*y*z))).trans w31, ?_⟩
  intro t
  have transfer {s : ℤ} (h : n ≡ s [ZMOD (prime t : ℤ)^(k+1)])
      (hr : s ≡ residue t [ZMOD (prime t : ℤ)])
      (hd : (prime t : ℤ)^(k+1) ∣ rawRoot s (topRoot t)) :
      n ≡ residue t [ZMOD (prime t : ℤ)] ∧
        (prime t : ℤ)^(k+1) ∣ rawRoot n (topRoot t) :=
    ⟨(h.of_dvd (dvd_pow_self _ (by omega))).trans hr,
      Int.modEq_zero_iff_dvd.mp ((raw_modEq h _).trans hd.modEq_zero_int)⟩
  fin_cases t
  · exact transfer na ha da
  · exact transfer nb hb db
  · exact transfer nc hc dc

theorem retained_at_every_pivot {n : ℤ} (hn : 100 ≤ n) {k : ℕ}
    (res : ∀ t : I, n ≡ residue t [ZMOD (prime t : ℤ)] ∧
      (prime t : ℤ)^(k+1) ∣ rawRoot n (topRoot t)) (i j : I) :
    ∃ t : I, (prime t : ℤ)^(3*(k+1)) ∣ ((parameter (ellipse n) i j).den : ℤ) := by
  obtain ⟨t, arm⟩ := top_arm (ellipse n) i j
  let : Fact (prime t).Prime := ⟨prime_fact t⟩
  obtain ⟨hmod, hd⟩ := res t
  have hnum : ¬ (prime t : ℤ) ∣ numerator (ellipse n) i j := by
    intro d
    exact (samples t).2.1 i j (Int.modEq_zero_iff_dvd.mp
      ((numerator_modEq hmod i j).symm.trans d.modEq_zero_int))
  have hden := (arms_pos (positive hn) i j).ne'
  have hd' := pow_dvd_pow_of_dvd hd 3
  rw [← pow_mul, Nat.mul_comm, ← col_cube] at hd'
  exact ⟨t, prime_power_retained hnum hden (hd'.trans arm)⟩

/-- In the same eight-cube table, every reduced denominator grows beyond
any given bound. All three witnessing primes admit a ninth local root. -/
theorem simultaneous_escape (k : ℕ) :
    ∃ n : ℤ, 100 ≤ n ∧ n ≡ -1 [ZMOD 31] ∧
      (∀ t : I, n ≡ residue t [ZMOD (prime t : ℤ)]) ∧
      ∀ i j, ∃ t : I, (prime t : ℤ)^(3*(k+1)) ∣ ((parameter (ellipse n) i j).den : ℤ) := by
  obtain ⟨n, hn, h31, h⟩ := simultaneous_residues k
  exact ⟨n, hn, h31, fun t => (h t).1, retained_at_every_pivot hn h⟩

#print axioms additive
#print axioms positive
#print axioms distinct
#print axioms samples
#print axioms score_samples
#print axioms local_ninth
#print axioms ellipse_minus_one_mod31
#print axioms ninth_non_rational
#print axioms retained_at_every_pivot
#print axioms simultaneous_escape

end OMA.SemiMagicCubes.WholeSquarePivotDenominatorEscape
