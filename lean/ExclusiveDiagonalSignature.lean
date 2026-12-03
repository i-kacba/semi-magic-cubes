import ExclusiveDiagonalSieve

/-! # Local cube-class signatures of the scale-133 rows

A third row has steps `b-a = h·A·P₀³`, `c-b = h·B·P₁³` and `c-a = h·C·P₂³`, with
`(A, B, C)` one of the 44 `ExclusiveDiagonalSieve.classes`. At a prime `l ≡ 1 (mod 3)`, write
a positive integer as `l^j·u` with `l ∤ u`. Its cube class in `ℚ_l^*/ℚ_l^*³` is the pair
`(j mod 3, u^((l-1)/3) mod l)` (`HasSig`). The class of `(A:B:C)` is that of the three root
differences, up to the common class of `h` (`combine`).

`sig_diff` reads the class of a difference `y - x` off the residues of `x, y` modulo `l`.
- A difference prime to `l` has class `(0, d^((l-1)/3))`, where `d` is its residue.
- Otherwise the identity `(y-x)(x²+xy+y²) = g·w³` determines it. Its norm factor is
  `≡ 3x² ≢ 0`, so the class is that of `g / (3x²)`.

This covers every residue class of `(a, b, c, w)`, including `l ∣ w` (the chart at infinity) and
the bad primes 7 and 19 that divide all three gaps. `rowCheck` enumerates all residues (cube roots by table) and
certifies the finite list of possible signature triples. Three primes 7, 19 and 67 leave exactly
the seven classes `seven` (`seven_of_data`). -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalSignature

open ExclusiveDiagonalSieve

/- ## Cube classes at a prime -/

/-- Exponent of the cubic character modulo `l`. -/
def ex (l : ℕ) : ℕ := (l - 1) / 3

/-- `n = l^j·u` with `l ∤ u`, `j ≡ k (mod 3)` and `u^((l-1)/3) ≡ c (mod l)`. -/
def HasSig (l n k c : ℕ) : Prop :=
  ∃ j u, n = l ^ j * u ∧ ¬ l ∣ u ∧ j % 3 = k ∧ u ^ ex l % l = c

/-- A prime `l ≡ 1 (mod 3)`. -/
structure Good (l : ℕ) : Prop where
  prime : l.Prime
  three : 3 * ex l = l - 1
  ne3 : ¬ l ∣ 3

theorem fermat {l u : ℕ} (hl : l.Prime) (hu : ¬ l ∣ u) : u ^ (l - 1) % l = 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have h0 : (u : ZMod l) ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff u l).mp h)
  have h1 : ((u ^ (l - 1) : ℕ) : ZMod l) = ((1 : ℕ) : ZMod l) := by
    push_cast
    exact ZMod.pow_card_sub_one_eq_one h0
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hl.one_lt] at h1
  exact h1

theorem sig_lt {l n k c : ℕ} (hl : 0 < l) (h : HasSig l n k c) : k < 3 ∧ c < l := by
  obtain ⟨j, u, -, -, rfl, rfl⟩ := h
  exact ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ hl⟩

theorem val_eq {l j u : ℕ} (hl : l.Prime) (hu : ¬ l ∣ u) : padicValNat l (l ^ j * u) = j := by
  have : Fact l.Prime := ⟨hl⟩
  have u0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero l)
  rw [padicValNat.mul (pow_ne_zero _ hl.ne_zero) u0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hu, add_zero]

theorem sig_unique {l n k c k' c' : ℕ} (hl : l.Prime) (h : HasSig l n k c)
    (h' : HasSig l n k' c') : k = k' ∧ c = c' := by
  obtain ⟨j, u, hn, hu, rfl, rfl⟩ := h
  obtain ⟨j', u', hn', hu', rfl, rfl⟩ := h'
  have e1 : padicValNat l n = j := by rw [hn]; exact val_eq hl hu
  have e2 : padicValNat l n = j' := by rw [hn']; exact val_eq hl hu'
  obtain rfl : j = j' := e1.symm.trans e2
  obtain rfl : u = u' := Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos j) (hn.symm.trans hn')
  exact ⟨rfl, rfl⟩

theorem sig_exists {l n : ℕ} (hl : l.Prime) (hn : 0 < n) : ∃ k c, HasSig l n k c := by
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l hl.ne_one
  exact ⟨j % 3, u ^ ex l % l, j, u, rfl, hu, rfl, rfl⟩

theorem sig_mul {l m n k c k' c' : ℕ} (hl : l.Prime) (h : HasSig l m k c)
    (h' : HasSig l n k' c') : HasSig l (m * n) ((k + k') % 3) (c * c' % l) := by
  obtain ⟨j, u, rfl, hu, rfl, rfl⟩ := h
  obtain ⟨j', u', rfl, hu', rfl, rfl⟩ := h'
  refine ⟨j + j', u * u', by ring, fun d => ?_, Nat.add_mod j j' 3, ?_⟩
  · rcases (Nat.Prime.dvd_mul hl).mp d with d | d
    · exact hu d
    · exact hu' d
  · rw [mul_pow, Nat.mul_mod (u ^ ex l) (u' ^ ex l) l]

theorem sig_unit {l n : ℕ} (hn : ¬ l ∣ n) : HasSig l n 0 (n ^ ex l % l) :=
  ⟨0, n, by simp, hn, rfl, rfl⟩

theorem sig_cube {l P : ℕ} (g : Good l) (hP : 0 < P) : HasSig l (P ^ 3) 0 1 := by
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hP.ne' l g.prime.ne_one
  refine ⟨3 * j, u ^ 3, by ring, fun d => hu (g.prime.dvd_of_dvd_pow d), by omega, ?_⟩
  rw [← pow_mul, g.three]
  exact fermat g.prime hu

/-- Combining with the common class of the scale `h`. -/
def combine (l : ℕ) (s x : ℕ × ℕ) : ℕ × ℕ := ((s.1 + x.1) % 3, s.2 * x.2 % l)

theorem sig_scale {l h X P kh ch kX cX : ℕ} (g : Good l) (sh : HasSig l h kh ch)
    (sX : HasSig l X kX cX) (hP : 0 < P) :
    HasSig l (h * (X * P ^ 3)) (combine l (kh, ch) (kX, cX)).1 (combine l (kh, ch) (kX, cX)).2 := by
  have lpos := g.prime.pos
  obtain ⟨kl, cl⟩ := sig_lt lpos sX
  have := sig_mul g.prime sh (sig_mul g.prime sX (sig_cube g hP))
  rwa [Nat.add_zero, Nat.mod_eq_of_lt kl, Nat.mul_one, Nat.mod_eq_of_lt cl] at this

/- ## The class of a root difference -/

/-- The class of `y - x` from the residues of `x, y` and the class `(gk, gc)` of the gap. -/
def diffSig (l gk gc x y : ℕ) : ℕ × ℕ :=
  if (y % l + l - x % l) % l = 0 then (gk, gc * (3 * (x % l) ^ 2) ^ (2 * ex l) % l)
  else (0, ((y % l + l - x % l) % l) ^ ex l % l)

theorem diffSig_mod (l gk gc x y : ℕ) : diffSig l gk gc (x % l) (y % l) = diffSig l gk gc x y := by
  simp only [diffSig, Nat.mod_mod]

theorem cast_res {l x y : ℕ} (hxy : x ≤ y) (hl : 0 < l) :
    (((y % l + l - x % l) % l : ℕ) : ZMod l) = ((y - x : ℕ) : ZMod l) := by
  have hx := Nat.mod_lt x hl
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hxy]
  ring

theorem sig_diff {l x y g w gk gc : ℕ} (gd : Good l) (hxy : x < y) (hw : 0 < w)
    (eq : y ^ 3 = x ^ 3 + g * w ^ 3) (hg : HasSig l g gk gc) (nd : ¬ (l ∣ x ∧ l ∣ y)) :
    HasSig l (y - x) (diffSig l gk gc x y).1 (diffSig l gk gc x y).2 := by
  have hl := gd.prime
  have : Fact l.Prime := ⟨hl⟩
  have lpos := hl.pos
  have hcast := cast_res hxy.le lpos
  unfold diffSig
  split_ifs with hz
  · dsimp only
    have hd : l ∣ y - x := by
      rw [← ZMod.natCast_eq_zero_iff, ← hcast, hz, Nat.cast_zero]
    have hxy' : (x : ZMod l) = y := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub hxy.le, sub_eq_zero] at h0
      exact h0.symm
    have hx0 : (x : ZMod l) ≠ 0 := fun h0 => nd ⟨(ZMod.natCast_eq_zero_iff _ _).mp h0,
      (ZMod.natCast_eq_zero_iff _ _).mp (hxy' ▸ h0)⟩
    have hNz : ((x ^ 2 + x * y + y ^ 2 : ℕ) : ZMod l) = 3 * (x : ZMod l) ^ 2 := by
      push_cast
      rw [← hxy']
      ring
    have hN : ¬ l ∣ x ^ 2 + x * y + y ^ 2 := by
      intro h
      rw [← ZMod.natCast_eq_zero_iff, hNz] at h
      rcases mul_eq_zero.mp h with h | h
      · exact gd.ne3 ((ZMod.natCast_eq_zero_iff 3 l).mp (by exact_mod_cast h))
      · exact hx0 (pow_eq_zero_iff (by norm_num) |>.mp h)
    have key : (y - x) * (x ^ 2 + x * y + y ^ 2) = g * w ^ 3 := by
      have h1 : (y - x) * (x ^ 2 + x * y + y ^ 2) + x ^ 3 = y ^ 3 := by
        zify [hxy.le]
        ring
      exact Nat.add_right_cancel (h1.trans (eq.trans (Nat.add_comm _ _)))
    obtain ⟨k, c, hk⟩ := sig_exists hl (Nat.sub_pos_of_lt hxy)
    have s1 := sig_mul hl hk (sig_unit hN)
    rw [key] at s1
    obtain ⟨ek, ec⟩ := sig_unique hl s1 (sig_mul hl hg (sig_cube gd hw))
    obtain ⟨kl, cl⟩ := sig_lt lpos hk
    obtain ⟨gkl, gcl⟩ := sig_lt lpos hg
    rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt kl, Nat.mod_eq_of_lt gkl] at ek
    subst ek
    have ecz : ((c * ((x ^ 2 + x * y + y ^ 2) ^ ex l % l) % l : ℕ) : ZMod l) =
        ((gc * 1 % l : ℕ) : ZMod l) := by rw [ec]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, mul_one] at ecz
    rw [hNz] at ecz
    have hF : (3 * (x : ZMod l) ^ 2) ^ (3 * ex l) = 1 := by
      rw [gd.three]
      exact ZMod.pow_card_sub_one_eq_one (by rw [← hNz]; exact fun h0 => hN ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    have hc : (c : ZMod l) = ((gc * (3 * (x % l) ^ 2) ^ (2 * ex l) : ℕ) : ZMod l) := by
      push_cast [ZMod.natCast_mod]
      calc (c : ZMod l) = c * (3 * (x : ZMod l) ^ 2) ^ (3 * ex l) := by rw [hF, mul_one]
        _ = (c * (3 * (x : ZMod l) ^ 2) ^ ex l) * (3 * (x : ZMod l) ^ 2) ^ (2 * ex l) := by ring
        _ = gc * (3 * (x : ZMod l) ^ 2) ^ (2 * ex l) := by rw [ecz]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt cl] at hc
    rw [← hc]
    exact hk
  · dsimp only
    have hd : ¬ l ∣ y - x := by
      intro h
      apply hz
      have h0 : (((y % l + l - x % l) % l : ℕ) : ZMod l) = 0 := by
        rw [hcast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) (Nat.mod_lt _ lpos)
    have hm : (y % l + l - x % l) % l = (y - x) % l := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
      rwa [Nat.mod_mod] at this
    rw [hm, ← Nat.pow_mod]
    exact sig_unit hd

theorem cube_dvd {l x y g w : ℕ} (hl : l.Prime) (eq : y ^ 3 = x ^ 3 + g * w ^ 3)
    (hw : ¬ l ∣ w) (hx : l ∣ x) (hy : l ∣ y) : l ^ 3 ∣ g := by
  have h1 : l ^ 3 ∣ g * w ^ 3 := by
    have := Nat.dvd_sub (pow_dvd_pow_of_dvd hy 3) (pow_dvd_pow_of_dvd hx 3)
    rwa [eq, Nat.add_sub_cancel_left] at this
  exact (Nat.Coprime.pow 3 3 ((Nat.Prime.coprime_iff_not_dvd hl).mpr hw)).dvd_of_dvd_mul_right h1

/- ## Certified enumeration -/

/-- `n = l^j·u` by repeated division, with fuel. -/
def splitPow (l : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | f + 1, n => if n % l = 0 then ((splitPow l f (n / l)).1 + 1, (splitPow l f (n / l)).2) else (0, n)

theorem split_eq (l : ℕ) : ∀ f n, n = l ^ (splitPow l f n).1 * (splitPow l f n).2
  | 0, n => by simp [splitPow]
  | f + 1, n => by
    unfold splitPow
    split_ifs with h
    · dsimp only
      have ih := split_eq l f (n / l)
      calc n = l * (n / l) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
        _ = l * (l ^ (splitPow l f (n / l)).1 * (splitPow l f (n / l)).2) := by rw [← ih]
        _ = _ := by ring
    · simp

/-- The class of an explicit number, valid when `sigOK` holds. -/
def sigN (l n : ℕ) : ℕ × ℕ := ((splitPow l 4 n).1 % 3, (splitPow l 4 n).2 ^ ex l % l)

def sigOK (l n : ℕ) : Bool := (splitPow l 4 n).2 % l != 0

theorem sigN_spec {l n : ℕ} (h : sigOK l n = true) : HasSig l n (sigN l n).1 (sigN l n).2 :=
  ⟨_, _, split_eq l 4 n, fun d => by simp [sigOK, Nat.mod_eq_zero_of_dvd d] at h, rfl, rfl⟩

/-- The cube roots modulo `l` of each residue `v < l`. -/
def cubeRoots (l : ℕ) : List (List ℕ) :=
  (List.range l).map fun v => (List.range l).filter fun b => b ^ 3 % l == v

theorem mem_cubeRoots {l b v : ℕ} (hb : b < l) (hv : b ^ 3 % l = v) :
    b ∈ (cubeRoots l).getD v [] := by
  have hvl : v < l := hv ▸ Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem?_getD, cubeRoots, List.getElem?_map, List.getElem?_range hvl]
  simp [hb, hv]

/-- A residue tuple of a row, with the classes of its three differences. -/
def okTuple (l : ℕ) (al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) (a w b c : ℕ) : Bool :=
  !(decide (¬ (a = 0 ∧ w = 0) ∧ ¬ (a = 0 ∧ b = 0) ∧ ¬ (b = 0 ∧ c = 0) ∧ ¬ (a = 0 ∧ c = 0))) ||
    al.contains (diffSig l (sigN l 152551).1 (sigN l 152551).2 a b,
      diffSig l (sigN l 8575441).1 (sigN l 8575441).2 b c,
      diffSig l (sigN l 8727992).1 (sigN l 8727992).2 a c)

/-- All residues `a, w < l`, and the cube roots `b, c` of `a³ + H w³` and `a³ + K w³`. -/
def rowCheck (l : ℕ) (al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  (List.range l).all fun a => (List.range l).all fun w =>
    ((cubeRoots l).getD ((a ^ 3 + 152551 * w ^ 3) % l) []).all fun b =>
      ((cubeRoots l).getD ((a ^ 3 + 8727992 * w ^ 3) % l) []).all fun c => okTuple l al a w b c

theorem rowCheck_spec {l : ℕ} {al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))} (h : rowCheck l al = true)
    {a w b c : ℕ} (ha : a < l) (hw : w < l) (hb : b < l) (hc : c < l) (haw : ¬ (a = 0 ∧ w = 0))
    (eb : b ^ 3 % l = (a ^ 3 + 152551 * w ^ 3) % l) (ec : c ^ 3 % l = (a ^ 3 + 8727992 * w ^ 3) % l)
    (nab : ¬ (a = 0 ∧ b = 0)) (nbc : ¬ (b = 0 ∧ c = 0)) (nac : ¬ (a = 0 ∧ c = 0)) :
    (diffSig l (sigN l 152551).1 (sigN l 152551).2 a b,
      diffSig l (sigN l 8575441).1 (sigN l 8575441).2 b c,
      diffSig l (sigN l 8727992).1 (sigN l 8727992).2 a c) ∈ al := by
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 w (List.mem_range.mpr hw)
  have h3 := List.all_eq_true.mp h2 b (mem_cubeRoots hb eb)
  have h4 := List.all_eq_true.mp h3 c (mem_cubeRoots hc ec)
  rw [okTuple, decide_eq_true ⟨haw, nab, nbc, nac⟩, Bool.not_true, Bool.false_or] at h4
  exact List.contains_iff_mem.mp h4

def muCheck (l : ℕ) (mu : List ℕ) : Bool :=
  (List.range l).all fun x => x == 0 || mu.contains (x ^ ex l % l)

theorem mu_mem {l n k c : ℕ} {mu : List ℕ} (hmu : muCheck l mu = true) (hl : 0 < l)
    (h : HasSig l n k c) : c ∈ mu := by
  obtain ⟨j, u, -, hu, -, rfl⟩ := h
  have hu0 : u % l ≠ 0 := fun h0 => hu (Nat.dvd_of_mod_eq_zero h0)
  have := List.all_eq_true.mp hmu (u % l) (List.mem_range.mpr (Nat.mod_lt _ hl))
  simp only [Bool.or_eq_true, beq_iff_eq, hu0, false_or] at this
  rw [Nat.pow_mod]
  exact List.contains_iff_mem.mp this

/- ## The local test for one prime -/

/-- The class triple of `(A, B, C)` is a row signature triple after a common shift. -/
def Passes (l : ℕ) (mu : List ℕ) (al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) (A B C : ℕ) : Prop :=
  ∃ k < 3, ∃ c ∈ mu, ∃ T ∈ al, ∀ kA cA kB cB kC cC : ℕ,
    HasSig l A kA cA → HasSig l B kB cB → HasSig l C kC cC →
      combine l (k, c) (kA, cA) = T.1 ∧ combine l (k, c) (kB, cB) = T.2.1 ∧
        combine l (k, c) (kC, cC) = T.2.2

def passesB (l : ℕ) (mu : List ℕ) (al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) (t : ℕ × ℕ × ℕ) : Bool :=
  (List.range 3).any fun k => mu.any fun c => al.any fun T =>
    combine l (k, c) (sigN l t.1) == T.1 && combine l (k, c) (sigN l t.2.1) == T.2.1 &&
      combine l (k, c) (sigN l t.2.2) == T.2.2

theorem passesB_of {l A B C : ℕ} {mu : List ℕ} {al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))}
    (oA : sigOK l A = true) (oB : sigOK l B = true) (oC : sigOK l C = true)
    (h : Passes l mu al A B C) : passesB l mu al (A, B, C) = true := by
  obtain ⟨k, hk, c, hc, T, hT, hp⟩ := h
  obtain ⟨e1, e2, e3⟩ := hp _ _ _ _ _ _ (sigN_spec oA) (sigN_spec oB) (sigN_spec oC)
  simp only [passesB, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  exact ⟨k, hk, c, hc, T, hT, ⟨e1, e2⟩, e3⟩

/-- Every primitive row with the scale-133 gaps passes the local test at a good prime `l`. -/
theorem passes_of_data {l a b c w h A B C P0 P1 P2 : ℕ} {mu : List ℕ}
    {al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))} (gd : Good l)
    (o0 : sigOK l 152551 = true) (o1 : sigOK l 8575441 = true) (o2 : sigOK l 8727992 = true)
    (n0 : ¬ l ^ 3 ∣ 152551) (n1 : ¬ l ^ 3 ∣ 8575441) (n2 : ¬ l ^ 3 ∣ 8727992)
    (hrow : rowCheck l al = true) (hmu : muCheck l mu = true)
    (hab : a < b) (hbc : b < c) (hw : 0 < w) (cop : a.Coprime w)
    (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3) (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3)
    (hh : 0 < h) (q0 : 0 < P0) (q1 : 0 < P1) (q2 : 0 < P2)
    (e0 : b - a = h * (A * P0 ^ 3)) (e1 : c - b = h * (B * P1 ^ 3))
    (e2 : c - a = h * (C * P2 ^ 3)) : Passes l mu al A B C := by
  have hl := gd.prime
  have lpos := hl.pos
  have hcb : c ^ 3 = b ^ 3 + 8575441 * w ^ 3 := by rw [hc, hb]; ring
  have copl : ¬ (l ∣ a ∧ l ∣ w) := fun ⟨x, y⟩ => by
    have d := Nat.dvd_gcd x y
    rw [cop.gcd_eq_one] at d
    exact hl.not_dvd_one d
  have nab : ¬ (l ∣ a ∧ l ∣ b) := fun ⟨x, y⟩ => by
    by_cases hlw : l ∣ w
    · exact copl ⟨x, hlw⟩
    · exact n0 (cube_dvd hl hb hlw x y)
  have nac : ¬ (l ∣ a ∧ l ∣ c) := fun ⟨x, y⟩ => by
    by_cases hlw : l ∣ w
    · exact copl ⟨x, hlw⟩
    · exact n2 (cube_dvd hl hc hlw x y)
  have nbc : ¬ (l ∣ b ∧ l ∣ c) := fun ⟨x, y⟩ => by
    by_cases hlw : l ∣ w
    · have d := Nat.dvd_sub (dvd_pow x (by norm_num : (3 : ℕ) ≠ 0))
        (dvd_mul_of_dvd_right (dvd_pow hlw (by norm_num : (3 : ℕ) ≠ 0)) 152551)
      rw [hb, Nat.add_sub_cancel] at d
      exact copl ⟨hl.dvd_of_dvd_pow d, hlw⟩
    · exact n1 (cube_dvd hl hcb hlw x y)
  have sAB := sig_diff gd hab hw hb (sigN_spec o0) nab
  have sBC := sig_diff gd hbc hw hcb (sigN_spec o1) nbc
  have sAC := sig_diff gd (hab.trans hbc) hw hc (sigN_spec o2) nac
  -- the residue tuple of the row
  have mm := fun x => Nat.mod_modEq x l
  have eb : (b % l) ^ 3 % l = ((a % l) ^ 3 + 152551 * (w % l) ^ 3) % l := by
    calc (b % l) ^ 3 ≡ b ^ 3 [MOD l] := (mm b).pow 3
      _ = a ^ 3 + 152551 * w ^ 3 := hb
      _ ≡ (a % l) ^ 3 + 152551 * (w % l) ^ 3 [MOD l] :=
        (((mm a).pow 3).add (((mm w).pow 3).mul_left 152551)).symm
  have ec : (c % l) ^ 3 % l = ((a % l) ^ 3 + 8727992 * (w % l) ^ 3) % l := by
    calc (c % l) ^ 3 ≡ c ^ 3 [MOD l] := (mm c).pow 3
      _ = a ^ 3 + 8727992 * w ^ 3 := hc
      _ ≡ (a % l) ^ 3 + 8727992 * (w % l) ^ 3 [MOD l] :=
        (((mm a).pow 3).add (((mm w).pow 3).mul_left 8727992)).symm
  have r0 := fun {x y : ℕ} (hxy : ¬ (l ∣ x ∧ l ∣ y)) =>
    fun (h0 : x % l = 0 ∧ y % l = 0) => hxy ⟨Nat.dvd_of_mod_eq_zero h0.1, Nat.dvd_of_mod_eq_zero h0.2⟩
  have hT := rowCheck_spec hrow (Nat.mod_lt a lpos) (Nat.mod_lt w lpos) (Nat.mod_lt b lpos)
    (Nat.mod_lt c lpos) (r0 copl) eb ec (r0 nab) (r0 nbc) (r0 nac)
  rw [diffSig_mod, diffSig_mod, diffSig_mod] at hT
  obtain ⟨kh, ch, sh⟩ := sig_exists hl hh
  refine ⟨kh, (sig_lt lpos sh).1, ch, mu_mem hmu lpos sh, _, hT, ?_⟩
  intro kA cA kB cB kC cC sA sB sC
  have tA := sig_scale gd sh sA q0
  have tB := sig_scale gd sh sB q1
  have tC := sig_scale gd sh sC q2
  rw [← e0] at tA
  rw [← e1] at tB
  rw [← e2] at tC
  obtain ⟨uA1, uA2⟩ := sig_unique hl tA sAB
  obtain ⟨uB1, uB2⟩ := sig_unique hl tB sBC
  obtain ⟨uC1, uC2⟩ := sig_unique hl tC sAC
  exact ⟨Prod.ext uA1 uA2, Prod.ext uB1 uB2, Prod.ext uC1 uC2⟩

/- ## Certificates for 7, 19 and 67 -/

/-- Signature triples of the three root differences of every row, modulo 7. -/
def allowed7 : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := [
    ((0, 1), (0, 1), (1, 1)),
    ((0, 1), (0, 1), (1, 2)),
    ((0, 1), (0, 2), (0, 4)),
    ((0, 1), (0, 4), (0, 2)),
    ((0, 1), (2, 1), (0, 1)),
    ((0, 1), (2, 2), (0, 1)),
    ((0, 2), (0, 1), (0, 4)),
    ((0, 2), (0, 2), (1, 2)),
    ((0, 2), (0, 2), (1, 4)),
    ((0, 2), (0, 4), (0, 1)),
    ((0, 2), (2, 2), (0, 2)),
    ((0, 2), (2, 4), (0, 2)),
    ((0, 4), (0, 1), (0, 2)),
    ((0, 4), (0, 2), (0, 1)),
    ((0, 4), (0, 4), (1, 1)),
    ((0, 4), (0, 4), (1, 4)),
    ((0, 4), (2, 1), (0, 4)),
    ((0, 4), (2, 4), (0, 4)),
    ((1, 1), (0, 1), (0, 1)),
    ((1, 1), (0, 4), (0, 4)),
    ((1, 1), (2, 1), (1, 1)),
    ((1, 2), (0, 1), (0, 1)),
    ((1, 2), (0, 2), (0, 2)),
    ((1, 2), (2, 2), (1, 2)),
    ((1, 4), (0, 2), (0, 2)),
    ((1, 4), (0, 4), (0, 4)),
    ((1, 4), (2, 4), (1, 4))]

def mu7 : List ℕ := [1, 2, 4]

def gaps7 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := ((1, 4), (2, 4), (1, 4))

/-- Signature triples of the three root differences of every row, modulo 19. -/
def allowed19 : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := [
    ((0, 1), (0, 1), (0, 1)),
    ((0, 1), (0, 1), (1, 7)),
    ((0, 1), (1, 11), (0, 1)),
    ((0, 7), (0, 7), (0, 7)),
    ((0, 7), (0, 7), (1, 11)),
    ((0, 7), (1, 1), (0, 7)),
    ((0, 11), (0, 11), (0, 11)),
    ((0, 11), (0, 11), (1, 1)),
    ((0, 11), (1, 7), (0, 11)),
    ((1, 1), (0, 1), (0, 1)),
    ((1, 1), (1, 11), (1, 7)),
    ((1, 7), (0, 7), (0, 7)),
    ((1, 7), (1, 1), (1, 11)),
    ((1, 11), (0, 11), (0, 11)),
    ((1, 11), (1, 7), (1, 1))]

def mu19 : List ℕ := [1, 7, 11]

def gaps19 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := ((1, 1), (1, 11), (1, 7))

/-- Signature triples of the three root differences of every row, modulo 67. -/
def allowed67 : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := [
    ((0, 1), (0, 1), (0, 1)),
    ((0, 1), (0, 1), (0, 37)),
    ((0, 1), (0, 29), (0, 1)),
    ((0, 1), (0, 29), (0, 29)),
    ((0, 1), (0, 29), (0, 37)),
    ((0, 1), (0, 37), (0, 29)),
    ((0, 1), (0, 37), (0, 37)),
    ((0, 29), (0, 1), (0, 1)),
    ((0, 29), (0, 1), (0, 37)),
    ((0, 29), (0, 29), (0, 1)),
    ((0, 29), (0, 29), (0, 29)),
    ((0, 29), (0, 37), (0, 1)),
    ((0, 29), (0, 37), (0, 29)),
    ((0, 29), (0, 37), (0, 37)),
    ((0, 37), (0, 1), (0, 1)),
    ((0, 37), (0, 1), (0, 29)),
    ((0, 37), (0, 1), (0, 37)),
    ((0, 37), (0, 29), (0, 1)),
    ((0, 37), (0, 29), (0, 29)),
    ((0, 37), (0, 37), (0, 29)),
    ((0, 37), (0, 37), (0, 37))]

def mu67 : List ℕ := [1, 29, 37]

def gaps67 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := ((0, 1), (0, 37), (0, 29))

/-- The seven classes left by the signatures at 7, 19 and 67. -/
def seven : List (ℕ × ℕ × ℕ) :=
  [(1, 151, 26), (7, 1, 8), (1, 7, 8), (31, 151, 182), (37, 1, 38), (4921, 1, 8), (1147, 64477, 65624)]

theorem good7 : Good 7 := ⟨by norm_num, by decide, by decide⟩
theorem good19 : Good 19 := ⟨by norm_num, by decide, by decide⟩
theorem good67 : Good 67 := ⟨by norm_num, by decide, by decide⟩

theorem row7 : rowCheck 7 allowed7 = true := by decide +kernel
theorem row19 : rowCheck 19 allowed19 = true := by decide +kernel
theorem row67 : rowCheck 67 allowed67 = true := by decide +kernel

theorem mus : muCheck 7 mu7 = true ∧ muCheck 19 mu19 = true ∧ muCheck 67 mu67 = true := by
  decide +kernel

theorem gapsOK : ∀ l ∈ [7, 19, 67], sigOK l 152551 = true ∧ sigOK l 8575441 = true ∧
    sigOK l 8727992 = true ∧ ¬ l ^ 3 ∣ 152551 ∧ ¬ l ^ 3 ∣ 8575441 ∧ ¬ l ^ 3 ∣ 8727992 := by
  decide +kernel

/-- The three local tests leave exactly the seven classes among the 44. -/
theorem final : classes.all (fun t =>
    sigOK 7 t.1 && sigOK 7 t.2.1 && sigOK 7 t.2.2 && sigOK 19 t.1 && sigOK 19 t.2.1 &&
      sigOK 19 t.2.2 && sigOK 67 t.1 && sigOK 67 t.2.1 && sigOK 67 t.2.2 &&
      (!(passesB 7 mu7 allowed7 t && passesB 19 mu19 allowed19 t && passesB 67 mu67 allowed67 t) ||
        seven.contains t)) = true := by
  decide +kernel

/-- For integers forming a primitive scale-133 row with exclusive decomposition
`b-a = h·A·P₀³`, `c-b = h·B·P₁³`, `c-a = h·C·P₂³` and `(A, B, C)` among the 44 classes,
`(A, B, C)` is one of the seven classes. -/
theorem seven_of_data {a b c w h A B C P0 P1 P2 : ℕ} (hcl : (A, B, C) ∈ classes)
    (hab : a < b) (hbc : b < c) (hw : 0 < w) (cop : a.Coprime w)
    (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3) (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3)
    (hh : 0 < h) (q0 : 0 < P0) (q1 : 0 < P1) (q2 : 0 < P2)
    (e0 : b - a = h * (A * P0 ^ 3)) (e1 : c - b = h * (B * P1 ^ 3))
    (e2 : c - a = h * (C * P2 ^ 3)) : (A, B, C) ∈ seven := by
  obtain ⟨a7, b7, c7, d7, e7, f7⟩ := gapsOK 7 (by decide)
  obtain ⟨a19, b19, c19, d19, e19, f19⟩ := gapsOK 19 (by decide)
  obtain ⟨a67, b67, c67, d67, e67, f67⟩ := gapsOK 67 (by decide)
  have p7 : Passes 7 mu7 allowed7 A B C := passes_of_data good7 a7 b7 c7 d7 e7 f7 row7 mus.1
    hab hbc hw cop hb hc hh q0 q1 q2 e0 e1 e2
  have p19 : Passes 19 mu19 allowed19 A B C := passes_of_data good19 a19 b19 c19 d19 e19 f19 row19
    mus.2.1 hab hbc hw cop hb hc hh q0 q1 q2 e0 e1 e2
  have p67 : Passes 67 mu67 allowed67 A B C := passes_of_data good67 a67 b67 c67 d67 e67 f67 row67
    mus.2.2 hab hbc hw cop hb hc hh q0 q1 q2 e0 e1 e2
  have fin := List.all_eq_true.mp final _ hcl
  simp only [Bool.and_eq_true] at fin
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, hf⟩ := fin
  rw [passesB_of s1 s2 s3 p7, passesB_of s4 s5 s6 p19, passesB_of s7 s8 s9 p67] at hf
  exact List.contains_iff_mem.mp (by simpa using hf)

end OMA.SemiMagicCubes.ExclusiveDiagonalSignature

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSignature.row67
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSignature.final
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSignature.seven_of_data
