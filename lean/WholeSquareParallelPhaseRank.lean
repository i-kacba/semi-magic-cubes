import SingleSplitRow

/-! Eisenstein phases for parallel presentations of one cube gap. -/
namespace OMA.SemiMagicCubes.WholeSquareParallelPhaseRank

open ResearchClaims
abbrev I := Fin 3

def word {K : Type*} [Ring K] (z a b : K) := b - z * a

def phase {K : Type*} [Field K] (z a b : K) := word z a b / word (z^2) a b

def cut {K : Type*} [Ring K] (z x : K) := x * (x + z)

theorem word_norm {R : Type*} [CommRing R] {z : R} (hz : z^2 + z + 1 = 0) (a b : R) :
    word z a b * word (z^2) a b = a^2 + a*b + b^2 := by
  unfold word
  linear_combination (z*a^2-a*b-a^2)*hz

theorem gap_factor {R : Type*} [CommRing R] {z : R} (hz : z^2 + z + 1 = 0) (a b : R) :
    (b-a)*word z a b*word (z^2) a b = b^3-a^3 := by
  rw [mul_assoc, word_norm hz]
  ring

theorem cut_identity {K : Type*} [Field K] {z a b : K} (hz : z^2 + z + 1 = 0)
    (hn : word (z^2) a b ≠ 0) : cut z (phase z a b) * word (z^2) a b^3 =
      -z^2 * (b^3-a^3) := by
  have shift : word z a b + z*word (z^2) a b = -z^2*(b-a) := by
    unfold word
    linear_combination (b-z*a)*hz
  have h₁ : phase z a b * word (z^2) a b = word z a b := div_mul_cancel₀ _ hn
  have h₂ : (phase z a b+z)*word (z^2) a b = -z^2*(b-a) := by
    rw [add_mul,h₁,shift]
  unfold cut
  rw [show phase z a b * (phase z a b+z) * word (z^2) a b^3 =
      (phase z a b * word (z^2) a b) * ((phase z a b+z) * word (z^2) a b) *
        word (z^2) a b by ring, h₁, h₂, ← gap_factor hz a b]
  ring

theorem parallel_cut {K : Type*} [Field K] {z a b c d : K} (hz : z^2 + z + 1 = 0)
    (ha : word (z^2) a b ≠ 0) (hc : word (z^2) c d ≠ 0)
    (hgap : b^3-a^3 = d^3-c^3) :
    cut z (phase z a b) = (word (z^2) c d / word (z^2) a b)^3 * cut z (phase z c d) := by
  rw [div_pow, div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero _ ha)).mpr
  rw [cut_identity hz ha, mul_comm (word (z^2) c d^3), cut_identity hz hc, hgap]

theorem grid_parallel_cut {K : Type*} [Field K] {z : K} {g : I → I → K}
    (hz : z^2 + z + 1 = 0)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    (i k j l : I) (hi : word (z^2) (g i j) (g i l) ≠ 0)
    (hk : word (z^2) (g k j) (g k l) ≠ 0) :
    cut z (phase z (g i j) (g i l)) =
      (word (z^2) (g k j) (g k l) / word (z^2) (g i j) (g i l))^3 *
        cut z (phase z (g k j) (g k l)) := by
  apply parallel_cut hz hi hk
  linear_combination hadd i l - hadd i j - hadd k l + hadd k j

theorem grid_transposed_cut {K : Type*} [Field K] {z : K} {g : I → I → K}
    (hz : z^2 + z + 1 = 0)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    (i k j l : I) (hj : word (z^2) (g i j) (g k j) ≠ 0)
    (hl : word (z^2) (g i l) (g k l) ≠ 0) :
    cut z (phase z (g i j) (g k j)) =
      (word (z^2) (g i l) (g k l) / word (z^2) (g i j) (g k j))^3 *
        cut z (phase z (g i l) (g k l)) := by
  exact grid_parallel_cut (g:=fun x y => g y x) hz
    (fun x y => by rw [hadd y x,add_comm]) j l i k hj hl

theorem double_phase_cut {K : Type*} [Field K] {z u v w ξ : K}
    (h : cut z u = w^3 * cut z v) (hv : v = ξ*u^2) (hu : u ≠ 0) :
    u+z = w^3 * (ξ*u*(ξ*u^2+z)) := by
  subst v
  unfold cut at h
  apply mul_left_cancel₀ hu
  linear_combination h

theorem exceptional_double_phase {K : Type*} [Field K] {z u w : K}
    (hz : z^2+z+1=0) (h : u+z = w^3*((-z^2)*u*((-z^2)*u^2+z)))
    (hu : u+z ≠ 0) : 1 = w^3*z*u*(u-z) := by
  have e : (-z^2)*((-z^2)*u^2+z) = z*(u-z)*(u+z) := by
    linear_combination (u^2*z*(z-1))*hz
  have hh : u+z = w^3*u*((-z^2)*((-z^2)*u^2+z)) := by linear_combination h
  rw [e] at hh
  apply mul_right_cancel₀ hu
  linear_combination hh

private theorem nz_words {K : Type*} [Field K] [CharZero K] {z : K} (hz : z^2+z+1=0)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    word z (a : K) (b : K) ≠ 0 ∧ word (z^2) (a : K) (b : K) ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [word_norm hz]
  exact_mod_cast (show a^2+a*b+b^2 ≠ 0 by positivity)

theorem opposite_sixth_slope {K : Type*} [Field K] [CharZero K] {z : K}
    (hz : z^2+z+1=0) {a b c d : ℚ} (ha : 0<a) (hab : a<b) (hc : 0<c) (hcd : c<d)
    (e : (phase z (a : K) (b : K) * phase z (c : K) (d : K))^6 = 1) :
    b*d = a*d+b*c+2*a*c := by
  let s := b*d-a*c
  let t := a*d+b*c+a*c
  have h₁ : word z (t : K) (s : K) = word z (a : K) (b : K) * word z (c : K) (d : K) := by
    simp [word,s,t]
    linear_combination -(a : K)*(c : K)*hz
  have h₂ : (s : K)+(t : K)+(t : K)*z =
      word (z^2) (a : K) (b : K)*word (z^2) (c : K) (d : K) := by
    have zz : z^2 = -1-z := by linear_combination hz
    simp [word,s,t,zz]
    linear_combination -(a : K)*(c : K)*hz
  have lhs : phase z (a : K) (b : K) * phase z (c : K) (d : K) *
      ((s : K)+(t : K)+(t : K)*z) = word z (t : K) (s : K) := by
    rw [h₂, h₁, phase, phase, div_mul_div_comm,
      div_mul_cancel₀ _ (mul_ne_zero (nz_words hz ha (ha.trans hab)).2
        (nz_words hz hc (hc.trans hcd)).2)]
  have he : ((s : K)-(t : K)*z)^6=((s : K)+(t : K)+(t : K)*z)^6 := by
    calc
      _ = word z (t : K) (s : K)^6 := by unfold word; ring
      _ = _ := by rw [← lhs, mul_pow, e, one_mul]
  have hs : 0 < s := by
    dsimp [s]
    nlinarith [mul_pos (sub_pos.mpr hab) (hc.trans hcd), mul_pos ha (sub_pos.mpr hcd)]
  have hb := ha.trans hab
  have hd := hc.trans hcd
  have ht : 0 < t := by dsimp [t]; positivity
  rcases SingleSplitRow.sixth_lines z hz he with h|h|h|h|h|h <;> dsimp [s,t] at * <;> linarith

theorem opposite_steps {R : Type*} [CommRing R] [IsDomain R] {a b c d : R}
    (ht : b-a ≠ 0) (hq : a^2+a*b+b^2 ≠ 0) (hgap : b^3-a^3 = d^3-c^3)
    (h : b*d = a*d+b*c+2*a*c) : (d-c)^3 = 3*a^2*(b-a) := by
  have e : d*(b-a)=c*(b+2*a) := by linear_combination h
  have f : (b-a)*(d-c)=3*a*c := by linear_combination h
  have ht₄ : (b-a)^4=9*a*c^3 := by
    apply mul_right_cancel₀ hq
    have c3 := congrArg (fun x : R => x^3) e
    linear_combination c3 + (b-a)^3*hgap
  have f3 := congrArg (fun x : R => x^3) f
  apply mul_right_cancel₀ (pow_ne_zero 3 ht)
  linear_combination f3 - 3*a^2*ht₄

theorem opposite_forces_nine {a b c d : ℤ} (ha : 0<a) (hab : a<b)
    (hg : b^3-a^3=d^3-c^3) (h : b*d=a*d+b*c+2*a*c) : (9:ℤ) ∣ b^3-a^3 := by
  have hp : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have hb : 0 < b := ha.trans hab
  have eq := opposite_steps (sub_ne_zero.mpr hab.ne')
    (show a^2+a*b+b^2 ≠ 0 by positivity) hg h
  have div : (3:ℤ) ∣ d-c := by
    apply hp.dvd_of_dvd_pow (n:=3)
    rw [eq, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := div
  rw [hg]
  refine ⟨c^2*k+3*c*k^2+3*k^3, ?_⟩
  have hd : d=c+3*k := by omega
  rw [hd]
  ring

def dot {R : Type*} [CommRing R] (u v : I → R) : R := u 0*v 0+u 1*v 1+u 2*v 2

def cross {R : Type*} [CommRing R] (u v : I → R) : I → R :=
  ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]

private def digit (r : I → I) : I → ℤ := fun i => (r i).val - 1

def Short (w : I → ℤ) : Prop :=
  (∀ i, |w i| ≤ 1) ∨ (∃ i, |w i| = 2 ∧ ∀ j, j ≠ i → |w j| = 1)

private theorem coded_menu (r s : I → I) :
    Short (cross (digit r) (digit s)) ∨
    ((∀ i, cross (digit r) (digit s) i % 2 = 0) ∧
      (∀ i, |cross (digit r) (digit s) i / 2| ≤ 1)) := by
  unfold Short
  revert r s
  decide +kernel

private theorem digit_repr {u : I → ℤ} (h : ∀ i, |u i| ≤ 1) : ∃ r, digit r = u := by
  let r (i : I) : I := ⟨(u i + 1).toNat, by
    have h' := abs_le.mp (h i)
    omega⟩
  exact ⟨r, funext fun i => by have h' := abs_le.mp (h i); simp [r,digit]; omega⟩

/-- The selected independent rows determine all relations up to scaling. The
integer cofactor can be made short even when two of its entries are even. -/
theorem endpoint_menu {u v : I → ℤ} (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hne : cross u v ≠ 0) {P : (I → ℤ) → Prop}
    (hdet : ∀ r, P r → dot r (cross u v) = 0) :
    ∃ w : I → ℤ, w ≠ 0 ∧ Short w ∧ ∀ r, P r → dot r w = 0 := by
  obtain ⟨r,rfl⟩ := digit_repr hu
  obtain ⟨s,rfl⟩ := digit_repr hv
  rcases coded_menu r s with h | ⟨he,h⟩
  · exact ⟨_,hne,h,hdet⟩
  · let w : I → ℤ := fun i => cross (digit r) (digit s) i / 2
    have hw (i : I) : 2*w i = cross (digit r) (digit s) i := by
      have := he i
      dsimp [w]
      omega
    refine ⟨w, ?_, Or.inl h, ?_⟩
    · intro eq
      apply hne
      funext i
      rw [← hw i, eq]
      simp
    · intro x hx
      have e := hdet x hx
      unfold dot at e ⊢
      rw [← hw 0, ← hw 1, ← hw 2] at e
      linarith

/-- A rank-two model with an interior depth has only the displayed kernel line. -/
theorem interior_kernel (n : ℤ) (w : I → ℤ) :
    dot (![1,0,0] : I → ℤ) w = 0 ∧ dot (![0,n,-1] : I → ℤ) w = 0 ↔
      w = ![0,w 1,n*w 1] := by
  constructor
  · intro ⟨h0,h1⟩
    simp [dot] at h0 h1
    funext i
    fin_cases i <;> simp_all
    linarith
  · intro h
    simp [dot, show w 0 = 0 by simpa using congrFun h 0,
      show w 2 = n*w 1 by simpa using congrFun h 2]

def squarefreeA : I → ℕ := ![2,9,33]
def squarefreeB : I → ℕ := ![15,16,34]
def primes : I → ℕ := ![7,13,37]
def roots : I → ℕ := ![2,3,10]
def rows {R : Type*} [Ring R] : I → I → R := ![![-1,0,-1], ![0,-1,1], ![-1,1,1]]

theorem squarefree_readout :
    Squarefree (3367:ℕ) ∧ (∀ j, squarefreeB j^3-squarefreeA j^3=3367) ∧
    ∀ i j, (primes i).Prime ∧ (roots i^2+roots i+1) % primes i=0 ∧
      squarefreeA j % primes i≠0 ∧
      squarefreeB j % primes i =
        (squarefreeA j * (if rows (R:=ℤ) i j=0 then 1 else
          if rows (R:=ℤ) i j=1 then roots i else roots i^2)) % primes i := by
  have sq : Squarefree (3367:ℕ) := by
    rw [show (3367:ℕ)=7*13*37 by decide]
    exact (Nat.squarefree_mul (by decide : (7*13:ℕ).Coprime 37)).2
      ⟨(Nat.squarefree_mul (by decide : (7:ℕ).Coprime 13)).2
        ⟨(by decide : Nat.Prime 7).squarefree,(by decide : Nat.Prime 13).squarefree⟩,
        (by decide : Nat.Prime 37).squarefree⟩
  exact ⟨sq, by decide +kernel, by decide +kernel⟩

theorem squarefree_rank_test :
    dot (rows (R:=ℚ) 0) (cross (rows 1) (rows 2)) = 3 ∧
    cross (rows (R:=ZMod 3) 0) (rows 1) ≠ 0 ∧
    (∀ i, dot (rows (R:=ZMod 3) i) ![2,1,1] = 0) := by
  constructor
  · decide +kernel
  · constructor
    · intro h
      have e := congrFun h 2
      simp [cross,rows] at e
    · decide +kernel

def interiorA : I → ℕ := ![119,222,378]
def interiorB : I → ℕ := ![168,241,385]
def contents : I → ℕ := ![7,1,7]
def depths : I → ℕ := ![0,4,1]

theorem interior_readout :
    (∀ j, interiorB j^3-interiorA j^3=3056473) ∧
    (∀ j, (interiorA j).gcd (interiorB j)=contents j) ∧
    (∀ j, let a := interiorA j / contents j; let b := interiorB j / contents j
      a % 7 ≠ 0 ∧ b % 7 = (a * (![1,2,4] : I → ℕ) j)%7 ∧
      7^depths j ∣ a^2+a*b+b^2 ∧ ¬ 7^(depths j+1) ∣ a^2+a*b+b^2) := by
  decide +kernel

def interiorRows {R : Type*} [Ring R] : I → I → R := ![![0,4,-1], ![1,0,1], ![1,-1,-1]]

/-- The nonbinary example has a full-rank matrix even though its squarefree
part omits the prime responsible for the interior depth. -/
theorem interior_full_readout :
    3056473 = (7^2:ℕ)^2*(19*67) ∧ Squarefree (19*67:ℕ) ∧
    ((7^4:ℕ)*19*67) % 19^2 ≠ 0 ∧ ((7^4:ℕ)*19*67) % 67^2 ≠ 0 ∧
    (∀ i : Fin 2, ∀ j : I,
      let p := (![19,67] : Fin 2 → ℕ) i
      let z := (![7,29] : Fin 2 → ℕ) i
      let v := interiorRows (R:=ℤ) (i.succ) j
      p.Prime ∧ (z^2+z+1)%p=0 ∧ interiorA j%p≠0 ∧
        interiorB j%p=(interiorA j*(if v=0 then 1 else if v=1 then z else z^2))%p) ∧
    dot (interiorRows (R:=ℚ) 0) (cross (interiorRows 1) (interiorRows 2)) = 9 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide +kernel, by decide +kernel⟩
  exact (Nat.squarefree_mul (by decide : (19:ℕ).Coprime 67)).2
    ⟨(by decide : Nat.Prime 19).squarefree,(by decide : Nat.Prime 67).squarefree⟩

def quad (a s : ℕ) := s^2+3*a*s+3*a^2

private theorem norm_common_prime {p a s : ℕ} (hp : p.Prime) (cop : a.Coprime s)
    (hs : p ∣ s) (hn : p ∣ quad a s) : p = 3 := by
  have ha : ¬ p ∣ a := by
    intro h
    have d := Nat.dvd_gcd h hs
    rw [cop.gcd_eq_one] at d
    exact hp.not_dvd_one d
  have h₀ : p ∣ s^2+3*a*s :=
    dvd_add (dvd_pow hs (by decide)) (dvd_mul_of_dvd_right hs _)
  have h₁ : p ∣ 3*a^2 := (Nat.dvd_add_iff_right h₀).mpr (show p ∣ _ from hn)
  rcases hp.dvd_mul.mp h₁ with d | d
  · exact ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) hp.ne_one).mp d).symm
  · exact (ha (hp.dvd_of_dvd_pow d)).elim

private theorem three_dvd_norm {a s : ℕ} (h : 3 ∣ quad a s) : 3 ∣ s := by
  have h₁ : 3 ∣ 3*a*s+3*a^2 := dvd_add
    (by rw [mul_assoc]; exact dvd_mul_right _ _)
    (dvd_mul_right _ _)
  have h₂ : 3 ∣ s^2 := (Nat.dvd_add_iff_left h₁).mpr (by
    simpa [quad,add_assoc] using h)
  exact (by decide : Nat.Prime 3).dvd_of_dvd_pow h₂

private theorem primitive_norm {a s : ℕ} (cop : a.Coprime s) (h : 3 ∣ s) :
    ∃ n, quad a s = 3*n ∧ ¬3 ∣ n ∧ s.Coprime n := by
  obtain ⟨k,hk⟩ := h
  let n := 3*k^2+3*a*k+a^2
  have e : quad a s = 3*n := by rw [hk]; unfold quad n; ring
  have nd : ¬3 ∣ n := by
    intro hn
    have h₀ : 3 ∣ 3*k^2+3*a*k :=
      dvd_add (dvd_mul_right _ _) (by rw [mul_assoc]; exact dvd_mul_right _ _)
    have h₁ : 3 ∣ a^2 := (Nat.dvd_add_iff_right h₀).mpr (show 3 ∣ _ from hn)
    have ha := (by decide : Nat.Prime 3).dvd_of_dvd_pow h₁
    have d := Nat.dvd_gcd ha (show 3 ∣ s from ⟨k,hk⟩)
    rw [cop.gcd_eq_one] at d
    omega
  refine ⟨n,e,nd,Nat.coprime_of_dvd ?_⟩
  intro p hp ps pn
  have pe := norm_common_prime hp cop ps (e ▸ dvd_mul_of_dvd_right pn 3)
  exact nd (pe ▸ pn)

private theorem norm_setup {D : ℕ} {a s : I → ℕ} (cop : ∀ i, (a i).Coprime (s i))
    (eq : ∀ i, D=s i*quad (a i) (s i)) :
    ∃ ε : ℕ, ∃ n : I → ℕ, 0 < ε ∧ ε ≤ 3 ∧
      (∀ i, quad (a i) (s i) = ε*n i ∧ (s i).Coprime (n i) ∧ ε ∣ s i) := by
  by_cases h : 3 ∣ D
  · have hs (i : I) : 3 ∣ s i := by
      have hh := h
      rw [eq i] at hh
      rcases (by decide : Nat.Prime 3).dvd_mul.mp hh with d | d
      · exact d
      · exact three_dvd_norm d
    choose n hn using fun i => primitive_norm (cop i) (hs i)
    exact ⟨3,n,by decide,by decide,fun i => ⟨(hn i).1,(hn i).2.2,hs i⟩⟩
  · refine ⟨1,fun i => quad (a i) (s i),by decide,by decide,fun i => ⟨by simp,?_,one_dvd _⟩⟩
    apply Nat.coprime_of_dvd
    intro p hp ps pq
    have pe := norm_common_prime hp (cop i) ps pq
    apply h
    rw [eq i]
    exact dvd_mul_of_dvd_left (pe ▸ ps) _

/-- Two unitary divisors of one integer which have the same prime support are equal. -/
private theorem same_support {M s t u v : ℕ} (h₁ : M=s*u) (h₂ : M=t*v)
    (hcu : s.Coprime u) (hcv : t.Coprime v)
    (h : ∀ p, Nat.Prime p → (p ∣ u ↔ p ∣ v)) : u = v := by
  have huv : u.Coprime t := by
    apply Nat.coprime_of_dvd
    intro p hp pu pt
    have e := Nat.dvd_gcd pt ((h p hp).mp pu)
    rw [hcv.gcd_eq_one] at e
    exact hp.not_dvd_one e
  have hvu : v.Coprime s := by
    apply Nat.coprime_of_dvd
    intro p hp pv ps
    have e := Nat.dvd_gcd ps ((h p hp).mpr pv)
    rw [hcu.gcd_eq_one] at e
    exact hp.not_dvd_one e
  apply Nat.dvd_antisymm
  · apply huv.dvd_of_dvd_mul_left
    rw [← h₂,h₁]
    exact dvd_mul_left _ _
  · apply hvu.dvd_of_dvd_mul_left
    rw [← h₁,h₂]
    exact dvd_mul_left _ _

private theorem all_even_impossible {D : ℕ} {s n : I → ℕ}
    (hs : ∀ i, 0 < s i) (hstep : ∀ i, s i ^ 3 < D)
    (hcover : ∀ i, D ∣ (s 0*s 1*s 2) * n i)
    (h : ∀ p, Nat.Prime p → p ∣ n 0 → p ∣ n 1 → ¬ p ∣ n 2) : False := by
  let P := s 0*s 1*s 2
  have hg : (Nat.gcd (n 0) (n 1)).Coprime (n 2) := by
    apply Nat.coprime_of_dvd
    intro p hp u
    exact h p hp (u.trans (Nat.gcd_dvd_left _ _)) (u.trans (Nat.gcd_dvd_right _ _))
  have hd := Nat.dvd_gcd (Nat.dvd_gcd (hcover 0) (hcover 1)) (hcover 2)
  change D ∣ Nat.gcd (Nat.gcd (P*n 0) (P*n 1)) (P*n 2) at hd
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hg.gcd_eq_one, mul_one] at hd
  have hpos : 0 < P := Nat.mul_pos (Nat.mul_pos (hs 0) (hs 1)) (hs 2)
  have hu : D ≤ P := Nat.le_of_dvd hpos hd
  have e : D^3 ≤ P^3 := Nat.pow_le_pow_left hu _
  have g : P^3 < D^3 := by
    calc
      P^3 = s 0^3*s 1^3*s 2^3 := by dsimp [P]; ring
      _ < D*D*D := by gcongr <;> exact hstep _
      _ = D^3 := by ring
  exact (not_lt_of_ge e) g

/-- The arithmetic of primitive parallel presentations supplies the three
support tests for full column rank modulo two. -/
theorem primitive_support {D : ℕ} {a s : I → ℕ}
    (ha : ∀ i, 0 < a i) (hs : ∀ i, 0 < s i)
    (hinj : Function.Injective a) (cop : ∀ i, (a i).Coprime (s i))
    (eq : ∀ i, D=s i*quad (a i) (s i)) :
    ∃ ε : ℕ, ∃ n : I → ℕ,
      (∀ i, quad (a i) (s i)=ε*n i) ∧
      (∀ i, ∃ p, Nat.Prime p ∧ p ∣ n i) ∧
      (∀ i j, i ≠ j → ¬ ∀ p, Nat.Prime p → (p ∣ n i ↔ p ∣ n j)) ∧
      ¬ (∀ p, Nat.Prime p → p ∣ n 0 → p ∣ n 1 → ¬p ∣ n 2) := by
  obtain ⟨ε,n,he0,he3,hn⟩ := norm_setup cop eq
  have norm (i : I) : D= ε*(s i*n i) := by rw [eq i,(hn i).1]; ring
  have hreduce (i : I) : s 0*n 0=s i*n i := by
    exact Nat.eq_of_mul_eq_mul_left he0 ((norm 0).symm.trans (norm i))
  have hq7 (i : I) : 7 ≤ quad (a i) (s i) := by
    have al : 1 ≤ a i := ha i
    have sl : 1 ≤ s i := hs i
    change quad 1 1 ≤ _
    unfold quad
    gcongr
  have hstep (i : I) : s i^3<D := by
    rw [eq i, pow_succ, mul_comm (s i^2)]
    apply Nat.mul_lt_mul_of_pos_left ?_ (hs i)
    unfold quad
    nlinarith [ha i, hs i]
  refine ⟨ε,n,fun i => (hn i).1,?_,?_,?_⟩
  · intro i
    apply Nat.exists_prime_and_dvd
    intro e
    have t := hq7 i
    rw [(hn i).1,e,mul_one] at t
    omega
  · intro i j ne h
    have en := same_support (hreduce i) (hreduce j) (hn i).2.1 (hn j).2.1 h
    have hp : 0 < n j := by
      have hh := hq7 j
      rw [(hn j).1] at hh
      exact Nat.pos_of_ne_zero (fun e => by simp [e] at hh)
    have es : s i=s j := Nat.eq_of_mul_eq_mul_right hp
      (by rw [← en, ← hreduce i, hreduce j, en])
    apply ne
    apply hinj
    have e : quad (a i) (s j)=quad (a j) (s j) := by
      rw [← es, (hn i).1,en,es,(hn j).1]
    have mono : StrictMono (fun x : ℕ => quad x (s j)) := by
      intro x y le
      change quad x (s j) < quad y (s j)
      unfold quad
      gcongr
      exact hs j
    exact mono.injective e
  · apply all_even_impossible hs hstep
    intro i
    fin_cases i
    · obtain ⟨k,hk⟩ := (hn 1).2.2
      refine ⟨k*s 2,?_⟩
      change s 0*s 1*s 2*n 0 = _
      rw [norm 0,hk]
      ring
    · obtain ⟨k,hk⟩ := (hn 0).2.2
      refine ⟨k*s 2,?_⟩
      change s 0*s 1*s 2*n 1 = _
      rw [norm 1,hk]
      ring
    · obtain ⟨k,hk⟩ := (hn 0).2.2
      refine ⟨k*s 1,?_⟩
      change s 0*s 1*s 2*n 2 = _
      rw [norm 2,hk]
      ring

theorem cubefree_primitive_step {a s : ℕ}
    (cf : ∀ p, Nat.Prime p → ¬ p^3 ∣ s*quad a s) : a.Coprime s := by
  apply Nat.coprime_of_dvd
  intro p hp pa ps
  have pq : p^2 ∣ quad a s := dvd_add
    (dvd_add (pow_dvd_pow_of_dvd ps 2)
      (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (by
        simpa [pow_two] using mul_dvd_mul pa ps) 3))
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pa 2) 3)
  apply cf p hp
  rw [show p^3=p*p^2 by ring]
  exact mul_dvd_mul ps pq

theorem squarefree_primitive_step {a s : ℕ} (sq : Squarefree (s*quad a s)) : a.Coprime s := by
  apply Nat.coprime_of_dvd
  intro p hp pa ps
  have pq : p ∣ quad a s := dvd_add
    (dvd_add (dvd_pow ps (by decide)) (dvd_mul_of_dvd_right ps _))
    (dvd_mul_of_dvd_right (dvd_pow pa (by decide)) _)
  exact (Nat.squarefree_iff_prime_squarefree.mp sq p hp)
    (by simpa [pow_two] using mul_dvd_mul ps pq)

/-- The three arithmetic support tests exhaust the nonzero binary kernels. -/
theorem binary_support_rank {n : I → ℕ}
    (hne : ∀ i, ∃ p, Nat.Prime p ∧ p ∣ n i)
    (hdiff : ∀ i j, i ≠ j → ¬ ∀ p, Nat.Prime p → (p ∣ n i ↔ p ∣ n j))
    (hall : ¬ (∀ p, Nat.Prime p → p ∣ n 0 → p ∣ n 1 → ¬p ∣ n 2))
    (w : I → ZMod 2)
    (h : ∀ p, Nat.Prime p → dot (fun i => if p ∣ n i then 1 else 0) w = 0) :
    w = 0 := by
  have e01 : (0:I) ≠ 1 := by decide
  have e02 : (0:I) ≠ 2 := by decide
  have e12 : (1:I) ≠ 2 := by decide
  have single {i : I} (hw : ∀ p, Nat.Prime p → (if p ∣ n i then (1:ZMod 2) else 0) = 0) :
      False := by
    obtain ⟨p,hp,hn⟩ := hne i
    exact (by decide : (1:ZMod 2) ≠ 0) (by simpa [hn] using hw p hp)
  have pair {i j : I} (ne : i ≠ j)
      (hw : ∀ p, Nat.Prime p →
        (if p ∣ n i then (1:ZMod 2) else 0)+(if p ∣ n j then 1 else 0)=0) : False := by
    apply hdiff i j ne
    intro p hp
    have e := hw p hp
    by_cases hi : p ∣ n i <;> by_cases hj : p ∣ n j <;> simp_all
  have triple (hw : ∀ p, Nat.Prime p →
      (if p ∣ n 0 then (1:ZMod 2) else 0)+(if p ∣ n 1 then 1 else 0)+
        (if p ∣ n 2 then 1 else 0)=0) : False := by
    apply hall
    intro p hp h0 h1 h2
    exact (by decide : (1:ZMod 2)+1+1 ≠ 0) (by simpa [h0,h1,h2] using hw p hp)
  have digit (x : ZMod 2) : x=0 ∨ x=1 := by revert x; decide +kernel
  rcases digit (w 0) with z0|o0 <;> rcases digit (w 1) with z1|o1 <;> rcases digit (w 2) with z2|o2
  · funext i
    fin_cases i <;> assumption
  · exact (single (i:=2) (fun p hp => by simpa [dot,z0,z1,o2] using h p hp)).elim
  · exact (single (i:=1) (fun p hp => by simpa [dot,z0,o1,z2] using h p hp)).elim
  · exact (pair e12 (fun p hp => by simpa [dot,z0,o1,o2] using h p hp)).elim
  · exact (single (i:=0) (fun p hp => by simpa [dot,o0,z1,z2] using h p hp)).elim
  · exact (pair e02 (fun p hp => by simpa [dot,o0,z1,o2] using h p hp)).elim
  · exact (pair e01 (fun p hp => by simpa [dot,o0,o1,z2] using h p hp)).elim
  · exact (triple (fun p hp => by simpa [dot,o0,o1,o2] using h p hp)).elim

theorem primitive_binary_rank {D : ℕ} {a s : I → ℕ}
    (ha : ∀ i, 0 < a i) (hs : ∀ i, 0 < s i)
    (hinj : Function.Injective a) (cop : ∀ i, (a i).Coprime (s i))
    (eq : ∀ i, D=s i*quad (a i) (s i)) :
    ∃ ε : ℕ, ∃ n : I → ℕ, (∀ i, quad (a i) (s i)=ε*n i) ∧
      ∀ w : I → ZMod 2,
        (∀ p, Nat.Prime p → dot (fun i => if p ∣ n i then 1 else 0) w = 0) → w = 0 := by
  obtain ⟨ε,n,he,hne,hdiff,hall⟩ := primitive_support ha hs hinj cop eq
  exact ⟨ε,n,he,binary_support_rank hne hdiff hall⟩

theorem opposite_param {a b c d : ℚ} (ha : 0 < a) (hb : a < b)
    (hg : b^3-a^3=d^3-c^3) (h : b*d=a*d+b*c+2*a*c) :
    let r := (d-c)/(3*a)
    b=a*(1+9*r^3) ∧ c=9*a*r^4 ∧ d=3*a*r+9*a*r^4 := by
  have bpos := ha.trans hb
  have eq := opposite_steps (sub_ne_zero.mpr hb.ne')
    (show a^2+a*b+b^2 ≠ 0 by positivity) hg h
  let r := (d-c)/(3*a)
  have e : d-c=3*a*r := by
    dsimp [r]
    field_simp
  have e' : b-a=9*a*r^3 := by
    rw [e] at eq
    apply mul_left_cancel₀ (show 3*a^2 ≠ 0 by positivity)
    linear_combination -eq
  have ec : c=9*a*r^4 := by
    have ep : (b-a)*(d-c)=3*a*c := by linear_combination h
    rw [e,e'] at ep
    apply mul_left_cancel₀ (show 3*a ≠ 0 by positivity)
    linear_combination -ep
  change b=a*(1+9*r^3) ∧ c=9*a*r^4 ∧ d=3*a*r+9*a*r^4
  exact ⟨by linarith,ec,by linarith⟩

#print axioms cubefree_primitive_step
#print axioms squarefree_primitive_step
#print axioms binary_support_rank
#print axioms primitive_binary_rank
#print axioms opposite_param

#print axioms primitive_support

#print axioms word_norm
#print axioms gap_factor
#print axioms cut_identity
#print axioms parallel_cut
#print axioms grid_parallel_cut
#print axioms grid_transposed_cut
#print axioms double_phase_cut
#print axioms exceptional_double_phase
#print axioms opposite_sixth_slope
#print axioms opposite_steps
#print axioms opposite_forces_nine
#print axioms endpoint_menu
#print axioms interior_kernel
#print axioms squarefree_readout
#print axioms squarefree_rank_test
#print axioms interior_readout
#print axioms interior_full_readout

end OMA.SemiMagicCubes.WholeSquareParallelPhaseRank
