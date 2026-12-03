import SixGapSharpness

/-!
# Common split-prime collisions on both axes

Independent cube-root branches form a product of three-point sets.  Separating the
three coefficients in each coordinate detects divisibility of every reduced coefficient.
The homogeneous degree bound below applies also to auxiliary polynomials other than minors.
-/

namespace OMA.SemiMagicCubes.CrossAxisDeterminants

open Polynomial

section Separation
variable {R : Type*} [CommRing R]

/-- Evaluation of a polynomial of separate degree at most two at the independent phases.
The coefficients may already include arbitrary branch units from the untwisted roots. -/
def orbitEval (z : R) : (n : ℕ) → ((Fin n → Fin 3) → R) → (Fin n → Fin 3) → R
  | 0, c, _ => c Fin.elim0
  | n+1, c, e =>
    let v := ![1, z, z^2] (e 0)
    orbitEval z n (fun a => c (Fin.cons 0 a)) (Fin.tail e) +
      v * orbitEval z n (fun a => c (Fin.cons 1 a)) (Fin.tail e) +
      v^2 * orbitEval z n (fun a => c (Fin.cons 2 a)) (Fin.tail e)

private theorem separate {z a b c d : R} (hz : z^2 + z + 1 = 0) (h3 : IsUnit (3 : R))
    (h0 : d ∣ a+b+c) (h1 : d ∣ a+z*b+z^2*c) (h2 : d ∣ a+z^2*b+z*c) :
    d ∣ a ∧ d ∣ b ∧ d ∣ c := by
  have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
  have hz4 : z^4 = z := by linear_combination z*hz3
  have proj (v w q : R) (he : a+b+c + v*(a+z*b+z^2*c) + w*(a+z^2*b+z*c) = 3*q) :
      d ∣ q := by
    exact h3.dvd_mul_left.mp (he ▸ dvd_add (dvd_add h0 (dvd_mul_of_dvd_right h1 v))
      (dvd_mul_of_dvd_right h2 w))
  refine ⟨proj 1 1 a (by linear_combination (b+c)*hz), proj (z^2) z b ?_,
    proj z (z^2) c ?_⟩
  · linear_combination a*hz + 2*b*hz3 + c*hz4 + c*hz
  · linear_combination a*hz + 2*c*hz3 + b*hz4 + b*hz

/-- A common divisor on all branches divides every coefficient of the reduced expansion. -/
theorem orbit_dvd_iff {z d : R} (hz : z^2 + z + 1 = 0) (h3 : IsUnit (3 : R))
    (n : ℕ) (c : (Fin n → Fin 3) → R) :
    (∀ e, d ∣ orbitEval z n c e) ↔ ∀ a, d ∣ c a := by
  induction n with
  | zero =>
    simp [orbitEval, Subsingleton.elim (α := Fin 0 → Fin 3) _ Fin.elim0]
  | succ n ih =>
    constructor
    · intro h a
      have hh (t : Fin n → Fin 3) := fun j : Fin 3 => h (Fin.cons j t)
      let f (j : Fin 3) t := orbitEval z n (fun s => c (Fin.cons j s)) t
      have comp (t) : d ∣ f 0 t ∧ d ∣ f 1 t ∧ d ∣ f 2 t := by
        have h4 : (z^2)^2 = z := by linear_combination (z^2-z)*hz
        apply separate hz h3
        · simpa [f, orbitEval] using hh t 0
        · simpa [f, orbitEval] using hh t 1
        · simpa [f, orbitEval, h4] using hh t 2
      have each (j : Fin 3) : ∀ t, d ∣ f j t := by
        intro t
        fin_cases j
        exacts [(comp t).1, (comp t).2.1, (comp t).2.2]
      simpa using (ih _).mp (each (a 0)) (Fin.tail a)
    · intro h e
      have part (j : Fin 3) := (ih _).mpr (fun s => h (Fin.cons j s)) (Fin.tail e)
      exact dvd_add (dvd_add (part 0) (dvd_mul_of_dvd_right (part 1) _))
        (dvd_mul_of_dvd_right (part 2) _)

end Separation

section Height
variable {K : Type*} [Field K] [CharZero K]

/-- If all branches vanish to order m, a nonzero reduced coefficient polynomial must
have degree at least m.  Units may vary freely with the character. -/
theorem coefficient_degree {n m : ℕ} {z : PowerSeries K} (hz : z^2+z+1=0)
    (q : (Fin n → Fin 3) → K[X]) (u : (Fin n → Fin 3) → (PowerSeries K)ˣ)
    (h : ∀ e, PowerSeries.X^m ∣ orbitEval z n (fun a => (q a : PowerSeries K) * u a) e)
    (a : Fin n → Fin 3) (ha : q a ≠ 0) : m ≤ (q a).natDegree := by
  have h3 : IsUnit (3 : PowerSeries K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3:K) ≠ 0)).map (PowerSeries.C (R := K))
  have hd := (orbit_dvd_iff hz h3 n _).mp h a
  have hs := (u a).isUnit.dvd_mul_right.mp hd
  by_contra! hlt
  exact Polynomial.leadingCoeff_ne_zero.mpr ha (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_coe]; exact PowerSeries.X_pow_dvd_iff.mp hs _ hlt)

/-- A polynomial of root degree d gives coefficients of degree ≤ (d−weight)/3 on an
affine cube-value ray. Every surviving character satisfies 3m+weight ≤ d. -/
theorem root_degree_barrier {n m d : ℕ} {z : PowerSeries K} (hz : z^2+z+1=0)
    (q : (Fin n → Fin 3) → K[X]) (u : (Fin n → Fin 3) → (PowerSeries K)ˣ)
    (budget : ∀ a, q a ≠ 0 → 3 * (q a).natDegree + (∑ i, (a i).val) ≤ d)
    (h : ∀ e, PowerSeries.X^m ∣ orbitEval z n (fun a => (q a : PowerSeries K) * u a) e)
    (a : Fin n → Fin 3) (ha : q a ≠ 0) : 3*m + (∑ i, (a i).val) ≤ d := by
  have := coefficient_degree hz q u h a ha
  have := budget a ha
  omega

end Height

#print axioms orbit_dvd_iff
#print axioms coefficient_degree
#print axioms root_degree_barrier

/-! ## An explicit positive additive family and its local roots -/

def offset (i j : Fin 3) : ℤ := ![0,1,3] i + ![0,5,9] j

def values (k : ℕ) (i j : Fin 3) : ℤ := 1 + 9 * 13^(k+1) * offset i j

/-- All six axial gaps have depth exactly k+1 at 13. -/
theorem value_grid (k : ℕ) :
    SixGapSharpness.IsAdditive (values k) ∧ (∀ i j, 0 < values k i j) ∧
    (∀ i j i' j', values k i j = values k i' j' → i=i' ∧ j=j') ∧
    (∀ i, StrictMono (values k i)) ∧ (∀ j, StrictMono (fun i => values k i j)) ∧
    (∀ i j : Fin 3, i < j →
      padicValInt 13 (values k j 0 - values k i 0) = k+1 ∧
      padicValInt 13 (values k 0 j - values k 0 i) = k+1) := by
  have hp : (0:ℤ) < 9 * 13^(k+1) := by positivity
  have ord (a b c d : Fin 3) (h : offset a b < offset c d) : values k a b < values k c d := by
    exact add_lt_add_right (mul_lt_mul_of_pos_left h hp) _
  have gap (a b c d : Fin 3) (h : ¬ (13:ℤ) ∣ 9*(offset a b-offset c d)) :
      padicValInt 13 (values k a b-values k c d) = k+1 := by
    have eq : values k a b-values k c d = 13^(k+1) * (9*(offset a b-offset c d)) := by
      unfold values; ring
    rw [eq]
    apply SixGapSharpness.padicValInt_eq (dvd_mul_right _ _)
    rw [pow_succ]
    exact fun hdiv => h ((mul_dvd_mul_iff_left (by positivity : (13:ℤ)^(k+1) ≠ 0)).mp hdiv)
  refine ⟨fun i j => by simp [values, offset]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hn : 0 ≤ offset i j := by revert i j; decide
    unfold values; positivity
  · intro i j i' j' he
    have he' : offset i j = offset i' j' := by
      exact mul_left_cancel₀ (ne_of_gt hp) (add_left_cancel he)
    exact (by decide : ∀ i j i' j', offset i j = offset i' j' → i=i' ∧ j=j') _ _ _ _ he'
  · intro i a b hab
    exact ord _ _ _ _ ((by decide : ∀ i a b, a < b → offset i a < offset i b) _ _ _ hab)
  · intro j a b hab
    exact ord _ _ _ _ ((by decide : ∀ j a b, a < b → offset a j < offset b j) _ _ _ hab)
  · intro i j hij
    exact ⟨gap _ _ _ _ ((by decide : ∀ i j : Fin 3, i < j →
      ¬ (13:ℤ) ∣ 9*(offset j 0-offset i 0)) _ _ hij),
      gap _ _ _ _ ((by decide : ∀ i j : Fin 3, i < j →
      ¬ (13:ℤ) ∣ 9*(offset 0 j-offset 0 i)) _ _ hij)⟩

private theorem lift_residue {u a : ℤ} (ha : ¬ (13:ℤ) ∣ 3*a^2) (hu : (13:ℤ) ∣ a^3-u) :
    ∃ x : ℤ_[13], x^3 = u ∧ PadicInt.toZMod x = (a : ZMod 13) := by
  let F : Polynomial ℤ_[13] := X^3-C (u:ℤ_[13])
  have hf (w : ℤ_[13]) : F.aeval w = w^3-u := by simp [F]
  have hf' (w : ℤ_[13]) : F.derivative.aeval w = 3*w^2 := by simp [F]; left; norm_num
  have hu' := (PadicInt.norm_int_lt_one_iff_dvd (p := 13) (a^3-u)).mpr hu
  have ha' := SixGapSharpness.norm_int_eq_one (p := 13) ha
  push_cast at ha' hu'
  obtain ⟨x, hx, hx', -, -⟩ := hensels_lemma (F := F) (a := (a:ℤ_[13])) (by
    rw [hf, hf', ha', one_pow]; exact hu')
  rw [hf, sub_eq_zero] at hx
  rw [hf', ha', PadicInt.norm_lt_one_iff_dvd] at hx'
  obtain ⟨v,hv⟩ := hx'
  have hm := congrArg (PadicInt.toZMod (p := 13)) hv
  refine ⟨x, hx, ?_⟩
  have hp0 : PadicInt.toZMod (13 : ℤ_[13]) = 0 := by
    change PadicInt.toZMod ((13:ℕ) : ℤ_[13]) = 0
    rw [map_natCast]; decide
  simpa [map_sub, map_mul, hp0, sub_eq_zero] using hm

/-- Independently prescribed branches, at every depth, over the same nine integer values. -/
theorem local_orbit (k : ℕ) (e : Fin 3 → Fin 3 → Fin 3) :
    ∃ x : Fin 3 → Fin 3 → ℤ_[13], ∀ i j, (x i j)^3 = values k i j ∧
      PadicInt.toZMod (x i j) = (3 : ZMod 13)^(e i j).val := by
  let w (a : Fin 3) : ℤ := 3^a.val
  have ex (i j : Fin 3) := lift_residue (u := values k i j) (a := w (e i j))
    ((by decide : ∀ a, ¬ (13:ℤ) ∣ 3*(w a)^2) _) (by
      have hh := (by decide : ∀ a, (13:ℤ) ∣ (w a)^3-1) (e i j)
      obtain ⟨t, ht⟩ := hh
      exact ⟨t-9*13^k*offset i j, by unfold values; rw [pow_succ]; linear_combination ht⟩)
  choose x hx hv using ex
  exact ⟨x, fun i j => ⟨hx i j, by simpa [w] using hv i j⟩⟩

/-- Determinant of a normalized phase array with interior [[a,b],[c,d]]. -/
def minor {R : Type*} [CommRing R] (a b c d : R) : R := (a-1)*(d-1)-(b-1)*(c-1)

theorem normalized_det {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.det (!![1,1,1; 1,a,b; 1,c,d] : Matrix (Fin 3) (Fin 3) R) = minor a b c d := by
  simp [Matrix.det_fin_three, minor]; ring

/-- This rank-two array survives every separate choice of power 1 or 2 in the nine cells. -/
theorem independent_switches (s : Fin 3 → Fin 3 → Bool) :
    let m : Matrix (Fin 3) (Fin 3) (ZMod 13) := !![1,1,1; 1,1,3; 1,3,1]
    Matrix.det (Matrix.of fun i j => (m i j)^(if s i j then 2 else 1)) ≠ 0 := by
  simp [Matrix.det_fin_three]
  split <;> split <;> decide

abbrev Phase := Fin 3 × Fin 3 × Fin 3 × Fin 3

def rankTwo (e : Phase) : Bool := e.1*e.2.2.2 ≠ e.2.1*e.2.2.1

def rowSwitch (e : Phase) (s t : Bool) : ZMod 13 :=
  let v (k : Fin 3) (b : Bool) := ((3 : ZMod 13)^k.val)^(if b then 2 else 1)
  minor (v e.1 s) (v e.2.1 s) (v e.2.2.1 t) (v e.2.2.2 t)

/-- All 48 rank-two normalized patterns survive all row and column switches at 13. -/
theorem rank_two_census :
    (Finset.univ.filter (fun e => rankTwo e = true)).card = 48 ∧
    ∀ e : Phase, rankTwo e → ∀ s t, rowSwitch e s t ≠ 0 ∧
      rowSwitch (e.1,e.2.2.1,e.2.1,e.2.2.2) s t ≠ 0 := by decide +kernel

#print axioms value_grid
#print axioms local_orbit
#print axioms normalized_det
#print axioms independent_switches
#print axioms rank_two_census

/-! ## Taylor certificate for the complete orbit of determinant twists -/

/-- Integer Taylor coefficients of (1+9T)^(1/3) through order six. -/
def rootJet : Fin 7 → ℤ := ![1,3,-9,45,-270,1782,-12474]

def rootApprox {R : Type*} [CommRing R] (t : R) : R :=
  1+3*t-9*t^2+45*t^3-270*t^4+1782*t^5-12474*t^6

theorem cube_jet {R : Type*} [CommRing R] (t : R) :
    t^7 ∣ rootApprox t ^ 3 - (1+9*t) := by
  refine ⟨-272646*t^0 + 408969*t^1 + -954261*t^2 + 0*t^3 + 32791878*t^4 + -426294414*t^5 + 4328527896*t^6 + -15503196852*t^7 + 62675317188*t^8 + -244871006688*t^9 + 831841213896*t^10 + -1940962832424*t^11, ?_⟩
  unfold rootApprox
  ring

/-- The six lexicographic permutations pick these three offsets. -/
def permOffsets : Fin 6 → Fin 3 → ℤ :=
  ![![0,6,12], ![0,10,8], ![5,1,12], ![5,10,3], ![9,1,8], ![9,6,3]]

private def entryCoeff (s : ℤ) (n : ℕ) : ℤ := rootJet (Fin.ofNat 7 n) * s^n

/-- Ordinary coefficient convolution in the product of three approximants. -/
def convolution (v : Fin 3 → ℤ) (n : Fin 7) : ℤ :=
  ((List.range (n.val+1)).map fun i =>
    ((List.range (n.val-i+1)).map fun j =>
      entryCoeff (v 0) i * entryCoeff (v 1) j * entryCoeff (v 2) (n.val-i-j)).sum).sum

def permutationJet : Fin 6 → Fin 7 → ℤ := ![![1, 54, -972, 52488, -3779136, 306110016, -26325461376],
  ![1, 54, -756, 29160, -1516320, 91958976, -6128078976],
  ![1, 54, -837, 52488, -3928581, 321265926, -27632248551],
  ![1, 54, -351, 21870, -1461645, 102784626, -7499492001],
  ![1, 54, -513, 20412, -971757, 52159950, -3037395267],
  ![1, 54, -243, 13122, -767637, 47829690, -3123278757]]

theorem permutation_jet_correct :
    ∀ j n, permutationJet j n = convolution (permOffsets j) n := by decide +kernel

/-- Exponents of the permutation terms, in the same order as permOffsets. -/
def termPhase (e : Phase) : Fin 6 → Fin 3 :=
  let (a,b,c,d) := e
  ![a+d,b+c,d,b,c,a]

private def signedJet (e : Phase) (n : Fin 7) (weights : Fin 3 → ℤ) : ℤ :=
  let v (i : Fin 6) := weights (termPhase e i) * permutationJet i n
  v 0 - v 1 - v 2 + v 3 + v 4 - v 5

/-- The two integer coordinates in 1,ζ of the twisted determinant coefficient. -/
def jet (e : Phase) (n : Fin 7) : ℤ × ℤ :=
  (signedJet e n ![1,0,-1], signedJet e n ![0,1,-1])

def twistOrder (e : Phase) : ℕ :=
  if e=0 then 6 else if jet e 0 = (0,0) then 2 else 0

/-- All smaller coefficients are exactly zero in ℤ[ζ], and the first coefficient is a
unit at the prime above 13 defined by ζ ≡ 3. -/
theorem first_jet : ∀ (e : Phase) (n : Fin 7),
    (n.val < twistOrder e → jet e n = (0,0)) ∧
    (n.val = twistOrder e → ((jet e n).1 + 3*(jet e n).2) % 13 ≠ 0) := by decide +kernel

theorem orbit_spectrum :
    (Finset.univ.filter (fun e => twistOrder e = 0)).card = 50 ∧
    (Finset.univ.filter (fun e => twistOrder e = 2)).card = 30 ∧
    (Finset.univ.filter (fun e => twistOrder e = 6)).card = 1 ∧
    (∑ e : Phase, twistOrder e) = 66 := by decide +kernel

/-- No weighted selection of ordinary twists improves on the average simultaneous depth
of the full product.  The adversary chooses a *single* phase for the whole product. -/
theorem twist_minimax (w : Phase → ℕ) :
    ∃ b : Phase, 81 * (∑ e : Phase, w e * twistOrder (b+e)) ≤ 66 * ∑ e, w e := by
  have shift (e : Phase) : (∑ b : Phase, twistOrder (b+e)) = 66 := by
    exact (Equiv.sum_comp (Equiv.addRight e) twistOrder).trans orbit_spectrum.2.2.2
  have total : (∑ b : Phase, ∑ e : Phase, w e * twistOrder (b+e)) = 66 * ∑ e, w e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum, shift, mul_comm]
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset Phase))
    Finset.univ_nonempty (fun b _ => h b)
  have nc : Fintype.card Phase = 81 := by decide
  simp only [Finset.sum_const, Finset.card_univ, nc, nsmul_eq_mul] at hlt
  rw [← Finset.mul_sum, total] at hlt
  exact lt_irrefl _ hlt

#print axioms cube_jet
#print axioms permutation_jet_correct
#print axioms first_jet
#print axioms orbit_spectrum
#print axioms twist_minimax

/-- One local grid at each depth defeats every entrywise switching rule simultaneously. -/
theorem switched_local_units (k : ℕ) : ∃ x : Matrix (Fin 3) (Fin 3) ℤ_[13],
    (∀ i j, (x i j)^3 = values k i j) ∧ ∀ s : Fin 3 → Fin 3 → Bool,
      IsUnit (Matrix.det (Matrix.of fun i j => (x i j)^(if s i j then 2 else 1))) := by
  let e : Matrix (Fin 3) (Fin 3) (Fin 3) := !![0,0,0; 0,0,1; 0,1,0]
  obtain ⟨x,hx⟩ := local_orbit k e
  refine ⟨x, fun i j => (hx i j).1, fun s => ?_⟩
  let m : Matrix (Fin 3) (Fin 3) (ZMod 13) := !![1,1,1; 1,1,3; 1,3,1]
  have hv (i j) : PadicInt.toZMod (x i j) = m i j := by
    rw [(hx i j).2]
    fin_cases i <;> fin_cases j <;> norm_num [e,m]
  let M := Matrix.of fun i j => (x i j)^(if s i j then 2 else 1)
  have he : PadicInt.toZMod.mapMatrix M =
      Matrix.of (fun i j => (m i j)^(if s i j then 2 else 1)) := by
    ext i j
    cases hs : s i j <;> simp [M, RingHom.mapMatrix_apply, hs, hv]
  by_contra hn
  change ¬ IsUnit M.det at hn
  have hmem : M.det ∈ IsLocalRing.maximalIdeal ℤ_[13] := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, RingHom.map_det, he] at hmem
  exact independent_switches s hmem

#print axioms switched_local_units

/-- A coefficient after reducing each exponent modulo 3.  At a fixed remainder a,
the monomials in this finite sum have exponents 3bᵢ+aᵢ. -/
noncomputable def reducedPiece {K I : Type*} [CommRing K] {n : ℕ} (s : Finset I)
    (c : I → K) (l : Fin n → K[X]) (b : I → Fin n → ℕ) : K[X] :=
  ∑ j ∈ s, C (c j) * ∏ i, (l i)^(b j i)

/-- The root-degree budget follows from the original monomials on any affine cube-value
ray, including rays satisfying all four additive rectangle relations. -/
theorem reduced_degree_budget {K I : Type*} [CommRing K] [Nontrivial K] {n d : ℕ} (s : Finset I)
    (c : I → K) (l : Fin n → K[X]) (b : I → Fin n → ℕ) (a : Fin n → Fin 3)
    (hl : ∀ i, (l i).natDegree ≤ 1)
    (hd : ∀ j ∈ s, (∑ i, (3*b j i + (a i).val)) ≤ d)
    (hne : reducedPiece s c l b ≠ 0) :
    3*(reducedPiece s c l b).natDegree + (∑ i, (a i).val) ≤ d := by
  classical
  have hw (j) (hj : j ∈ s) : 3*(∑ i, b j i) + (∑ i, (a i).val) ≤ d := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using hd j hj
  obtain ⟨j,hj⟩ : s.Nonempty := by
    by_contra! h
    simp [reducedPiece,h] at hne
  have hw0 := hw j hj
  have hb : (reducedPiece s c l b).natDegree ≤ (d-(∑ i, (a i).val))/3 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have term : (∏ i, (l i)^(b k i)).natDegree ≤ ∑ i, b k i := by
      refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (b k i) (hl i))
    have cx := Polynomial.natDegree_mul_le (p := C (c k)) (q := ∏ i, (l i)^(b k i))
    simp only [Polynomial.natDegree_C,zero_add] at cx
    have := hw k hk
    omega
  omega

#print axioms reduced_degree_budget
section Equality
variable {K : Type*} [Field K] [CharZero K]

/-- At the threshold d=3m the only nonzero character has all exponents zero, and its
coefficient polynomial is exactly a constant times T^m. -/
theorem degree_equality {n m : ℕ} {z : PowerSeries K} (hz : z^2+z+1=0)
    (q : (Fin n → Fin 3) → K[X]) (u : (Fin n → Fin 3) → (PowerSeries K)ˣ)
    (budget : ∀ a, q a ≠ 0 → 3 * (q a).natDegree + (∑ i, (a i).val) ≤ 3*m)
    (h : ∀ e, PowerSeries.X^m ∣ orbitEval z n (fun a => (q a : PowerSeries K) * u a) e)
    (a : Fin n → Fin 3) (ha : q a ≠ 0) :
    (∀ i, a i=0) ∧ q a = C ((q a).coeff m) * X^m := by
  have hb := root_degree_barrier hz q u budget h a ha
  have hb' := budget a ha
  have h3 : IsUnit (3 : PowerSeries K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3:K) ≠ 0)).map
      (PowerSeries.C (R := K))
  have hs := (u a).isUnit.dvd_mul_right.mp ((orbit_dvd_iff hz h3 n _).mp h a)
  constructor
  · intro j
    have le := Finset.single_le_sum (f := fun i => (a i).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    apply Fin.ext
    change (a j).val = 0
    omega
  · rw [Polynomial.C_mul_X_pow_eq_monomial]
    ext i
    rw [Polynomial.coeff_monomial]
    split_ifs with hi
    · congr 1; omega
    · rcases lt_or_gt_of_ne (Ne.symm hi) with hi'|hi'
      · rw [← Polynomial.coeff_coe]; exact PowerSeries.X_pow_dvd_iff.mp hs _ hi'
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Full uniform credit of g copies of all six gaps costs ≥18g in root degree. -/
theorem no_uniform_gap_descent {n d g : ℕ} {z : PowerSeries K} (hz : z^2+z+1=0)
    (q : (Fin n → Fin 3) → K[X]) (u : (Fin n → Fin 3) → (PowerSeries K)ˣ)
    (budget : ∀ a, q a ≠ 0 → 3 * (q a).natDegree + (∑ i, (a i).val) ≤ d)
    (hn : ∃ a, q a ≠ 0) (hd : d < 18*g) :
    ∃ e, ¬ PowerSeries.X^(6*g) ∣ orbitEval z n (fun a => (q a : PowerSeries K) * u a) e := by
  by_contra! h
  obtain ⟨a,ha⟩ := hn
  have := root_degree_barrier hz q u budget h a ha
  omega
end Equality

#print axioms degree_equality
#print axioms no_uniform_gap_descent
/-- Divisibility at arbitrarily deep integer points of the p-adic ray already forces
polynomial divisibility. This excludes relying on a residue coincidence at one prime. -/
theorem integer_ray_dvd {p : ℕ} [hp : Fact p.Prime] (m : ℕ) (f : ℤ[X])
    (h : ∀ k : ℕ, ((p:ℤ)^(k+1))^m ∣ f.eval ((p:ℤ)^(k+1))) : X^m ∣ f := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have h0 (k : ℕ) : (p:ℤ)^(k+1) ∣ f.eval 0 := by
      have ha := (dvd_pow_self ((p:ℤ)^(k+1)) (Nat.succ_ne_zero m)).trans (h k)
      have hb := Polynomial.sub_dvd_eval_sub ((p:ℤ)^(k+1)) 0 f
      simp only [sub_zero] at hb
      simpa using dvd_sub ha hb
    have hz : f.eval 0 = 0 := by
      by_contra hn
      have hv := (padicValInt_dvd_iff (p := p) (padicValInt p (f.eval 0)+1) (f.eval 0)).mp (h0 _)
      rcases hv with hf|hv <;> omega
    obtain ⟨g,hg⟩ := (Polynomial.X_dvd_iff (f := f)).mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
    have hd : X^m ∣ g := ih _ (by
      intro k
      have hh := h k
      rw [hg, Polynomial.eval_mul, Polynomial.eval_X, pow_succ'] at hh
      apply (mul_dvd_mul_iff_left (by exact pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero) :
        (p:ℤ)^(k+1) ≠ 0)).mp hh)
    rw [hg, pow_succ']
    exact mul_dvd_mul_left _ hd

/-- All-depth arithmetic counterpart of the formal-series bound. It needs only one split
prime, and the units can change independently with the depth. -/
theorem local_degree_barrier {p n m d : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : z^2+z+1=0) (h3 : IsUnit (3 : ℤ_[p]))
    (q : (Fin n → Fin 3) → ℤ[X]) (u : ℕ → (Fin n → Fin 3) → (ℤ_[p])ˣ)
    (budget : ∀ a, q a ≠ 0 → 3 * (q a).natDegree + (∑ i, (a i).val) ≤ d)
    (h : ∀ k e, ((p:ℤ_[p])^(k+1))^m ∣ orbitEval z n
      (fun a => (((q a).eval ((p:ℤ)^(k+1)) : ℤ) : ℤ_[p]) * u k a) e)
    (a : Fin n → Fin 3) (ha : q a ≠ 0) : 3*m+(∑ i,(a i).val) ≤ d := by
  have hd : X^m ∣ q a := integer_ray_dvd m _ (by
    intro k
    have hh := (u k a).isUnit.dvd_mul_right.mp ((orbit_dvd_iff hz h3 n _).mp (h k) a)
    rw [← pow_mul] at hh ⊢
    exact (PadicInt.pow_p_dvd_int_iff _ _).mp hh)
  have he := Polynomial.natDegree_le_of_dvd hd ha
  rw [Polynomial.natDegree_X_pow] at he
  have := budget a ha
  omega

#print axioms integer_ray_dvd
#print axioms local_degree_barrier

/-- The order table evaluates genuine determinant jets over any ring in which T⁷=0. -/
def jetValue {R : Type*} [CommRing R] (f : Fin 7 → ℤ) (t : R) : R :=
  (f 0:R) + (f 1:R)*t + (f 2:R)*t^2 + (f 3:R)*t^3 + (f 4:R)*t^4 +
    (f 5:R)*t^5 + (f 6:R)*t^6

private theorem product_jet {R : Type*} [CommRing R] (t : R) (ht : t^7=0) (j : Fin 6) :
    rootApprox (t * (permOffsets j 0 : R)) * rootApprox (t * (permOffsets j 1 : R)) *
      rootApprox (t * (permOffsets j 2 : R)) = jetValue (permutationJet j) t := by
  have high (n : ℕ) (hn : 7 ≤ n) : t^n = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, ht, zero_mul]
  fin_cases j <;> simp only [permOffsets, permutationJet, rootApprox, jetValue] <;>
    norm_num <;> ring_nf <;> simp (disch := decide) [high] <;> ring

private def phaseValue {R : Type*} [CommRing R] (z : R) : Fin 3 → R := ![1,z,z^2]

private def termSum {R : Type*} [CommRing R] (z : R) (e : Phase) (v : Fin 6 → R) : R :=
  let b (i : Fin 6) := phaseValue z (termPhase e i) * v i
  b 0-b 1-b 2+b 3+b 4-b 5

private theorem termSum_add {R : Type*} [CommRing R] (z : R) (e : Phase) (u v : Fin 6 → R) :
    termSum z e (fun i => u i+v i) = termSum z e u + termSum z e v := by
  unfold termSum; ring

private theorem termSum_smul {R : Type*} [CommRing R] (z : R) (e : Phase) (v : Fin 6 → R) (r : R) :
    termSum z e (fun i => v i*r) = termSum z e v * r := by unfold termSum; ring

private theorem termSum_int {R : Type*} [CommRing R] (z : R) (hz : z^2+z+1=0) (e : Phase)
    (n : Fin 7) : termSum z e (fun i => ((permutationJet i n : ℤ):R)) =
      ((jet e n).1:R)+((jet e n).2:R)*z := by
  have h (i : Fin 3) : phaseValue z i =
      ((![(1:ℤ),0,-1] i : ℤ):R)+((![0,(1:ℤ),-1] i : ℤ):R)*z := by
    fin_cases i <;> simp [phaseValue]
    linear_combination hz
  simp only [termSum, jet, signedJet, h]
  push_cast
  ring

/-- Signed permutation expansion of the normalized twisted determinant for entries
approximated by rootApprox(t·s). The two jet coordinates are its Taylor coefficients
through degree six, including after reduction in characteristic 13. -/
theorem determinant_jet {R : Type*} [CommRing R] (t z : R) (ht : t^7=0) (hz : z^2+z+1=0)
    (e : Phase) :
    termSum z e (fun j => rootApprox (t * (permOffsets j 0 : R)) *
      rootApprox (t * (permOffsets j 1 : R)) * rootApprox (t * (permOffsets j 2 : R))) =
      jetValue (fun i => (jet e i).1) t + jetValue (fun i => (jet e i).2) t * z := by
  simp_rw [product_jet t ht]
  unfold jetValue
  simp only [termSum_add, termSum_smul, termSum_int z hz]
  ring

#print axioms determinant_jet
/-- The normalized twist applied directly to a matrix of roots. -/
def twistedDet {R : Type*} [CommRing R] (z : R) (e : Phase) (x : Matrix (Fin 3) (Fin 3) R) : R :=
  let (a,b,c,d) := e
  Matrix.det !![x 0 0, x 0 1, x 0 2;
    x 1 0, phaseValue z a * x 1 1, phaseValue z b * x 1 2;
    x 2 0, phaseValue z c * x 2 1, phaseValue z d * x 2 2]

private theorem matrix_terms {R : Type*} [CommRing R] (z : R) (hz : z^2+z+1=0) (e : Phase)
    (x : Matrix (Fin 3) (Fin 3) R) :
    twistedDet z e x = termSum z e
      ![x 0 0*x 1 1*x 2 2, x 0 0*x 1 2*x 2 1, x 0 1*x 1 0*x 2 2,
        x 0 1*x 1 2*x 2 0, x 0 2*x 1 0*x 2 1, x 0 2*x 1 1*x 2 0] := by
  have prod (i j : Fin 3) : phaseValue z (i+j) = phaseValue z i * phaseValue z j := by
    fin_cases i <;> fin_cases j
    all_goals first
      | change (1:R)=1*1; ring
      | change z=1*z; ring
      | change z^2=1*z^2; ring
      | change z=z*1; ring
      | change z^2=z*z; ring
      | change (1:R)=z*z^2; linear_combination -(z-1)*hz
      | change z^2=z^2*1; ring
      | change (1:R)=z^2*z; linear_combination -(z-1)*hz
      | change z=z^2*z^2; linear_combination -(z^2-z)*hz
  rcases e with ⟨a,b,c,d⟩
  simp [twistedDet, Matrix.det_fin_three, termSum, termPhase, Matrix.cons_val, prod]
  ring

/-- The finite jet table is the actual determinant matrix evaluated modulo T⁷. -/
theorem matrix_jet {R : Type*} [CommRing R] (t z : R) (ht : t^7=0) (hz : z^2+z+1=0)
    (e : Phase) :
    twistedDet z e (Matrix.of fun i j => rootApprox (t * (offset i j:R))) =
      jetValue (fun i => (jet e i).1) t + jetValue (fun i => (jet e i).2) t * z := by
  rw [matrix_terms z hz]
  convert determinant_jet t z ht hz e using 2
  funext j
  fin_cases j <;> rfl

#print axioms matrix_jet
private theorem map_phaseValue {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R)
    (i : Fin 3) : f (phaseValue z i) = phaseValue (f z) i := by
  fin_cases i <;> simp [phaseValue]

private theorem map_twistedDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (e : Phase) (x : Matrix (Fin 3) (Fin 3) R) :
    f (twistedDet z e x) = twistedDet (f z) e (x.map f) := by
  rcases e with ⟨a,b,c,d⟩
  simp [twistedDet,Matrix.det_fin_three,Matrix.cons_val,map_phaseValue]

/-- The order table approximates the determinant of actual cube roots modulo t⁷.
The quadratic cofactor is a unit whenever the exact and approximate roots both reduce
to 1 in a residue field of characteristic different from 3. -/
theorem lifted_matrix_jet {R : Type*} [CommRing R] (t z : R) (hz : z^2+z+1=0)
    (e : Phase) (x : Matrix (Fin 3) (Fin 3) R)
    (hx : ∀ i j, (x i j)^3 = 1+9*(t*(offset i j:R)))
    (hu : ∀ i j, let a := rootApprox (t*(offset i j:R))
      IsUnit (a^2 + a*x i j + (x i j)^2)) :
    t^7 ∣ twistedDet z e x -
      (jetValue (fun i => (jet e i).1) t + jetValue (fun i => (jet e i).2) t*z) := by
  let I : Ideal R := Ideal.span {t^7}
  let f := Ideal.Quotient.mk I
  have ht : (f t)^7 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have he (i j) : f (x i j) = rootApprox (f t * (offset i j : R ⧸ I)) := by
    let a := rootApprox (t*(offset i j:R))
    have hh := (dvd_mul_right (t^7) ((offset i j:R)^7)).trans
      ((mul_pow t (offset i j:R) 7) ▸ cube_jet (t*(offset i j:R)))
    have eq : a^3-(1+9*(t*(offset i j:R))) =
        (a-x i j)*(a^2+a*x i j+(x i j)^2) := by rw [← hx i j]; ring
    change t^7 ∣ a^3-_ at hh
    rw [eq] at hh
    have hh' := (hu i j).dvd_mul_right.mp hh
    have hz' : f (a-x i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr hh')
    rw [map_sub,sub_eq_zero] at hz'
    rw [← hz']
    simp [a,rootApprox,map_ofNat]
  have hmat : x.map f = Matrix.of (fun i j => rootApprox (f t * (offset i j : R ⧸ I))) :=
    Matrix.ext he
  have hz' : (f z)^2+f z+1=0 := by simpa using congrArg f hz
  have hzero : f (twistedDet z e x -
      (jetValue (fun i => (jet e i).1) t + jetValue (fun i => (jet e i).2) t*z)) = 0 := by
    rw [map_sub,sub_eq_zero,map_twistedDet,hmat,matrix_jet _ _ ht hz']
    simp [jetValue]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

#print axioms lifted_matrix_jet
/-- Exact first term after specialization to a local ring with residue map to F₁₃.
The error t⁷ can be arbitrary. -/
theorem exact_local_order {R : Type*} [CommRing R] (f : R →+* ZMod 13)
    (units : ∀ a : R, f a ≠ 0 → IsUnit a) (t z D : R) (ft : f t=0) (fz : f z=3)
    (e : Phase) (h : t^7 ∣ D -
      (jetValue (fun i => (jet e i).1) t + jetValue (fun i => (jet e i).2) t*z)) :
    ∃ v : R, IsUnit v ∧ D = t^(twistOrder e)*v := by
  let c (i : Fin 7) : R := ((jet e i).1 : R)+((jet e i).2 : R)*z
  let m := twistOrder e
  have hm : m < 7 := by unfold m twistOrder; split_ifs <;> decide
  let j : Fin 7 := ⟨m,hm⟩
  have fc : f (c j) ≠ 0 := by
    have hh := (first_jet e j).2 rfl
    have hn : ¬ (13:ℤ) ∣ (jet e j).1 + 3*(jet e j).2 := by omega
    have hh' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).not.mpr hn
    simpa [c,fz,mul_comm] using hh'
  let tail := ∑ i : Fin 7, c i * t^(i.val-m)
  have he : jetValue (fun i => (jet e i).1) t + jetValue (fun i => (jet e i).2) t*z =
      t^m * tail := by
    calc
      _ = ∑ i : Fin 7, c i*t^i.val := by simp [jetValue,c,Fin.sum_univ_succ]; ring
      _ = _ := by
        rw [show t^m*tail = ∑ i : Fin 7,t^m*(c i*t^(i.val-m)) by unfold tail; rw [Finset.mul_sum]]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val < m
        · have hz := (first_jet e i).1 hi
          simp [c,hz]
        · have hp : t^m*t^(i.val-m) = t^i.val := by rw [←pow_add]; congr 1; omega
          rw [← hp]; ring
  have ht0 : f tail = f (c j) := by
    unfold tail
    rw [map_sum,Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hij
      rcases lt_or_gt_of_ne (show i.val ≠ m from fun h' => hij (Fin.ext h')) with hi|hi
      · simp [c,(first_jet e i).1 hi]
      · simp [ft,show i.val-m ≠ 0 by omega]
    · simp
  obtain ⟨w, hw⟩ := h
  let v := tail + t^(7-m)*w
  refine ⟨v, units v (by simpa [v, ft, show 7-m ≠ 0 by omega, ht0] using fc), ?_⟩
  have hp : t^m*t^(7-m) = t^7 := by rw [←pow_add]; congr 1; omega
  rw [he] at hw
  change D = t^m * (tail+t^(7-m)*w)
  rw [mul_add, ← mul_assoc, hp]; linear_combination hw

#print axioms exact_local_order

/-- Exact precision of the complete twist product on actual 13-adic roots of our fixed
positive additive value grid, at every positive collision depth. -/
theorem full_product_precision (k : ℕ) :
    ∃ (z : ℤ_[13]) (x : Matrix (Fin 3) (Fin 3) ℤ_[13]) (v : ℤ_[13]),
      z^2+z+1=0 ∧ PadicInt.toZMod z=3 ∧ (∀ i j, (x i j)^3=values k i j) ∧ IsUnit v ∧
      (∏ e : Phase, twistedDet z e x) = 13^((k+1)*66)*v := by
  let f := PadicInt.toZMod (p := 13)
  have units (a : ℤ_[13]) (ha : f a ≠ 0) : IsUnit a := by
    by_contra hn
    have hh : a ∈ IsLocalRing.maximalIdeal ℤ_[13] := hn
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker] at hh
    exact ha hh
  obtain ⟨z,hz3,hz⟩ := lift_residue (u := 1) (a := 3) (by decide) (by decide)
  norm_num at hz3 hz
  have zz : z ≠ 1 := by intro hh; rw [hh,map_one] at hz; exact (by decide : (1:ZMod 13) ≠ 3) hz
  have zrel : z^2+z+1=0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination hz3)).resolve_left
    exact sub_ne_zero.mpr zz
  obtain ⟨x,hx⟩ := local_orbit k (fun _ _ => 0)
  let t : ℤ_[13] := 13^(k+1)
  have fp : f 13=0 := by change f ((13:ℕ):ℤ_[13])=0; rw [map_natCast]; decide
  have ft : f t = 0 := by simp [t,fp,map_pow]
  have hr (i j) : f (x i j)=1 := by simpa [f] using (hx i j).2
  have val (i j) : x i j ^ 3 = 1+9*(t*(offset i j:ℤ_[13])) := by
    rw [(hx i j).1]; simp [values,t]; ring
  have cofactor (i j) : let a := rootApprox (t*(offset i j:ℤ_[13]))
                        IsUnit (a^2+a*x i j+(x i j)^2) := by
    apply units
    simp [rootApprox,map_ofNat,ft,hr]
    decide
  have h (e : Phase) := exact_local_order f units t z (twistedDet z e x) ft hz e
    (lifted_matrix_jet t z zrel e x val cofactor)
  choose u hu he using h
  refine ⟨z,x,∏ e, u e,zrel,hz,fun i j => (hx i j).1,?_,?_⟩
  · exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun e _ => hu e)
  · simp_rw [he]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,orbit_spectrum.2.2.2]
    rw [← pow_mul]

#print axioms full_product_precision
/-- Scaling all positive real roots by A forces the homogeneous upper bound
|P|≤C Δᵍ/aᵛ to satisfy d+v ≤18g, already for A≥1. -/
theorem real_scale_budget {d g v : ℕ} {C : ℝ}
    (h : ∀ A : ℝ, 1 ≤ A → A^(d+v) ≤ C*A^(18*g)) : d+v ≤ 18*g := by
  by_contra! hlt
  let A := |C|+2
  have ha : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg C]
  have ha' : 0 < A := by linarith
  have hc : C < A := by dsimp [A]; linarith [le_abs_self C]
  have hh := h A ha
  have hl : A^(18*g)*A ≤ A^(d+v) := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ ha hlt
  nlinarith [mul_lt_mul_of_pos_right hc (by positivity : 0<A^(18*g))]

/-- A nonzero auxiliary polynomial cannot have full six-gap credit at every depth and
every branch of one split prime together with any homogeneous archimedean power saving. -/
theorem incompatible_local_and_real_bounds {p n m d v : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : z^2+z+1=0) (h3 : IsUnit (3 : ℤ_[p]))
    (q : (Fin n → Fin 3) → ℤ[X]) (u : ℕ → (Fin n → Fin 3) → (ℤ_[p])ˣ)
    (budget : ∀ a, q a ≠ 0 → 3 * (q a).natDegree + (∑ i, (a i).val) ≤ d)
    (hn : ∃ a, q a ≠ 0)
    (loc : ∀ k e, ((p:ℤ_[p])^(k+1))^(6*m) ∣ orbitEval z n
      (fun a => (((q a).eval ((p:ℤ)^(k+1)) : ℤ) : ℤ_[p]) * u k a) e)
    {C : ℝ} (arch : ∀ A : ℝ, 1 ≤ A → A^(d+v) ≤ C*A^(18*m)) : v=0 := by
  obtain ⟨a,ha⟩ := hn
  have := local_degree_barrier hz h3 q u budget loc a ha
  have := real_scale_budget arch
  omega

#print axioms real_scale_budget
#print axioms incompatible_local_and_real_bounds
/-- Reinsert the two removed column phases (s,t) before switching rows. After the
switch, subtracting the first row's exponents normalizes the resulting determinant. -/
def rawRowSwitch (e : Phase) (s t : Fin 3) (h i j : Bool) : ZMod 13 :=
  let pow' (b : Bool) : Fin 3 := if b then 2 else 1
  let v (k g : Fin 3) (b : Bool) :=
    (3 : ZMod 13) ^ (pow' b*k+(pow' b-pow' h)*g).val
  minor (v e.1 s i) (v e.2.1 t i) (v e.2.2.1 s j) (v e.2.2.2 t j)

def safeGauges (e : Phase) : ℕ :=
  (Finset.univ.filter (fun g : Fin 3 × Fin 3 =>
    ∀ h i j : Bool, rawRowSwitch e g.1 g.2 h i j ≠ 0)).card

/-- Count all raw arrays, retaining both pairs of relative gauges and the three choices
of corner phase. Exactly 2268 of 3⁹ have unit determinant for every row or column switch. -/
theorem raw_switch_census :
    (∑ e : Phase, safeGauges e) = 192 ∧
    (∑ e ∈ Finset.univ.filter (fun e => rankTwo e = true), safeGauges e) = 180 ∧
    3 * (∑ e : Phase, safeGauges e * safeGauges (e.1,e.2.2.1,e.2.1,e.2.2.2)) = 2268 := by
  decide +kernel

#print axioms raw_switch_census
end OMA.SemiMagicCubes.CrossAxisDeterminants
