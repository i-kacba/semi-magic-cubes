import WholeSquareParallelPhaseRank
import WholeSquareNonneutralGrid
import RowPrimePatternControl
import PrimitiveRootGrid

/-! Exact rank transfer and the content charged by a parallel phase relation. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialPhaseDefect

open WholeSquareParallelPhaseRank

private theorem scalar_cycle {R : Type*} [CommRing R] (p q u : I → R) :
    dot q (cross p u) = -dot u (cross p q) := by
  simp [dot,cross,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ring

private theorem transverse (r : I → ZMod 2) (hr : r ≠ 0) :
    ∃ s : I → ZMod 2, cross r s ≠ 0 := by
  revert r
  decide +kernel

/-- A trivial binary kernel gives an odd maximal minor, even with an infinite
row index type. Only those three rows enter the rational rank proof. -/
theorem binary_minor {P : Type*} (M : P → I → ℤ)
    (h : ∀ w : I → ZMod 2, (∀ p, dot (fun i => (M p i : ZMod 2)) w = 0) → w = 0) :
    ∃ p q r : P, ((dot (M r) (cross (M p) (M q)) : ℤ) : ZMod 2) ≠ 0 := by
  classical
  let A (p : P) (i : I) := (M p i : ZMod 2)
  have first : ∃ p, A p ≠ 0 := by
    by_contra nf
    push Not at nf
    have e := h (![1,0,0] : I → ZMod 2) (fun p => by
      change dot (A p) _ = 0
      rw [nf p]
      simp [dot])
    exact (by decide : (1:ZMod 2) ≠ 0) (congrFun e 0)
  obtain ⟨p,hp⟩ := first
  obtain ⟨u,hu⟩ := transverse (A p) hp
  have second : ∃ q, cross (A p) (A q) ≠ 0 := by
    by_contra ns
    push Not at ns
    apply hu
    apply h
    intro q
    change dot (A q) (cross (A p) u) = 0
    rw [scalar_cycle,ns q]
    simp [dot]
  obtain ⟨q,hq⟩ := second
  have third : ∃ r, dot (A r) (cross (A p) (A q)) ≠ 0 := by
    by_contra nt
    push Not at nt
    exact hq (h _ nt)
  obtain ⟨r,hr⟩ := third
  exact ⟨p,q,r,by simpa [dot,cross,A,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using hr⟩

private theorem determinant_eliminates {K : Type*} [Field K] {a b c w : I → K}
    (hd : dot c (cross a b) ≠ 0) (ha : dot a w = 0) (hb : dot b w = 0)
    (hc : dot c w = 0) : w = 0 := by
  funext i
  have eq : dot c (cross a b) * w i =
      cross b c i * dot a w + cross c a i * dot b w + cross a b i * dot c w := by
    fin_cases i <;>
      simp [dot,cross,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [ha,hb,hc] at eq
  exact (mul_eq_zero.mp (by simpa using eq)).resolve_left hd

/-- The asserted column rank is for the original valuation rows. The
nonzero depths used to rescale them need not agree across primes. -/
theorem rank_of_normalized_support {P : Type*} (M V : P → I → ℤ) (e : P → ℤ)
    (he : ∀ p, e p ≠ 0) (hV : ∀ p i, V p i = e p * M p i)
    (h : ∀ w : I → ZMod 2, (∀ p, dot (fun i => (M p i : ZMod 2)) w = 0) → w = 0)
    (w : I → ℚ) (hw : ∀ p, dot (fun i => (V p i : ℚ)) w = 0) : w = 0 := by
  obtain ⟨p,q,r,hdet⟩ := binary_minor M h
  have hp (t : P) : dot (fun i => (M t i : ℚ)) w = 0 := by
    have hh := hw t
    unfold dot at hh ⊢
    simp only [hV,Int.cast_mul] at hh
    have en : (e t : ℚ) ≠ 0 := by exact_mod_cast he t
    have ep : (e t : ℚ) * ((M t 0 : ℚ)*w 0+(M t 1 : ℚ)*w 1+(M t 2 : ℚ)*w 2) = 0 := by
      linear_combination hh
    exact (mul_eq_zero.mp ep).resolve_left en
  have hi : dot (M r) (cross (M p) (M q)) ≠ 0 := by
    intro hzero
    exact hdet (by rw [hzero,Int.cast_zero])
  have hr : dot (fun i => (M r i : ℚ)) (cross (fun i => (M p i : ℚ)) (fun i => (M q i : ℚ))) ≠ 0 := by
    have h : (↑(dot (M r) (cross (M p) (M q))) : ℚ) ≠ 0 := by exact_mod_cast hi
    simpa [dot,cross,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using h
  exact determinant_eliminates hr (hp p) (hp q) (hp r)

/-- Exact split-prime readout with the individual content already removed.
Here the valuation receives the three nonzero factors of the reduced gap. -/
theorem split_binary_row {R k : Type*} [CommRing R] [Field k] [DecidableEq k]
    (red : R →+* k) (v : R → ℤ) (unit : ∀ x, red x ≠ 0 → v x = 0)
    (z a b : R) (z1 : red z ≠ 1) (z2 : red z ^ 2 ≠ 1) (z12 : red z ≠ red z ^ 2)
    (primitive : red a ≠ 0 ∨ red b ≠ 0)
    (e : ℤ) (he : v (b-a)+v (b-z*a)+v (b-z^2*a) = e) :
    ∃ d : ℤ, v (b-z*a)-v (b-z^2*a) = e*d ∧
      (d : ZMod 2) = if red ((b-z*a)*(b-z^2*a))=0 then 1 else 0 := by
  have h := WholeSquareNonneutral.normalized_phase red v unit z a b z1 z2 z12 primitive
  dsimp only at h
  rw [he] at h
  by_cases h1 : red b=red z*red a
  · exact ⟨1,by simpa [h1] using h, by simp [h1,map_mul,map_sub,map_pow]⟩
  · by_cases h2 : red b=red z^2*red a
    · rw [if_neg h1, if_pos h2] at h
      exact ⟨-1,by simpa using h, by simp [h2,map_mul,map_sub,map_pow]⟩
    · rw [if_neg h1, if_neg h2] at h
      have nz : red ((b-z*a)*(b-z^2*a)) ≠ 0 := by
        simp only [map_mul,map_sub,map_pow]
        exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
      exact ⟨0,by simpa using h,by rw [if_neg nz]; rfl⟩

/-- Restoring an individual p-power changes the cube-gap depth by three
times its exponent and leaves the phase valuation unchanged. -/
theorem restore_split_row {K : Type*} [Field K] (v : K → ℤ)
    (vm : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v (x*y)=v x+v y)
    {z a b c : K} (hc : c ≠ 0) (hn : word z a b ≠ 0) (hd : word (z^2) a b ≠ 0)
    (hg : b^3-a^3 ≠ 0) :
    v (word z (c*a) (c*b))-v (word (z^2) (c*a) (c*b)) =
      v (word z a b)-v (word (z^2) a b) ∧
    v ((c*b)^3-(c*a)^3)=3*v c+v (b^3-a^3) := by
  constructor
  · have eq (z' : K) : word z' (c*a) (c*b) = c*word z' a b := by unfold word; ring
    rw [eq,eq,vm hc hn,vm hc hd]
    ring
  · rw [show (c*b)^3-(c*a)^3=(c*c*c)*(b^3-a^3) by ring,
      vm (mul_ne_zero (mul_ne_zero hc hc) hc) hg,vm (mul_ne_zero hc hc) hc,vm hc hc]
    ring

/-- A common pair content leaves all three phases and their shared gap
available on the same integral normalization. -/
theorem common_scale {K : Type*} [Field K] (z c a b : K) (hc : c ≠ 0) :
    phase z (c*a) (c*b) = phase z a b ∧
      (c*b)^3-(c*a)^3 = c^3*(b^3-a^3) := by
  constructor
  · have eq (w : K) : word w (c*a) (c*b) = c*word w a b := by unfold word; ring
    simp only [phase,eq]
    by_cases hn : word (z^2) a b = 0
    · simp [hn]
    · field_simp
  · ring

def contentCharge (w m : I → ℤ) : ℤ := 3 * dot (fun i => |w i|+1) m

def normOrder (e : ℤ) (m σ : I → ℤ) (i : I) : ℤ :=
  if σ i = 0 then 2*m i else e-m i

private theorem charge_ge {w m : I → ℤ} (hm : ∀ i, 0 ≤ m i) :
    3*(m 0+m 1+m 2) ≤ contentCharge w m := by
  have h (i : I) : 0 ≤ |w i| * m i := mul_nonneg (abs_nonneg _) (hm i)
  unfold contentCharge dot
  linarith [h 0,h 1,h 2]

/-- At a prime where the signed endpoints fail to cancel, the original
gap depth is paid by the individual contents with explicit coefficients. -/
theorem gap_paid {e : ℤ} {w m σ : I → ℤ} (he : 0 ≤ e)
    (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, |σ i| ≤ 1) (hne : dot σ w ≠ 0)
    (rel : dot (fun i => (e-3*m i)*σ i) w = 0) :
    e ≤ contentCharge w m := by
  have eq : e*dot σ w = 3*dot (fun i => m i*σ i) w := by
    unfold dot at *
    linear_combination rel
  have term (i : I) : |m i*σ i*w i| ≤ |w i| * m i := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hm i)]
    calc
      _ ≤ (m i*1)*|w i| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs i) (hm i)) (abs_nonneg _)
      _ = _ := by ring
  have tot : |dot (fun i => m i*σ i) w| ≤ dot (fun i => |w i|) m := by
    unfold dot
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (term 0) (term 1))) (term 2))
  have eq' := congrArg abs eq
  rw [abs_mul,abs_of_nonneg he,abs_mul,abs_of_nonneg (by decide : 0 ≤ (3:ℤ))] at eq'
  have one : 1 ≤ |dot σ w| := by have := abs_pos.mpr hne; omega
  have nd : 0 ≤ m 0+m 1+m 2 := by linarith [hm 0,hm 1,hm 2]
  unfold contentCharge dot at *
  linarith [mul_le_mul_of_nonneg_left one he]

private theorem parity_term {s w : ℤ} (hs : |s| ≤ 1) :
    (s*w)%2 = (if s=0 then 0 else w)%2 := by
  have e := abs_le.mp hs
  have cases : s = -1 ∨ s=0 ∨ s=1 := by omega
  rcases cases with h|h|h <;> simp [h]

/-- Odd kernel support charges the common norm, including at a row with an
inactive normalized factor. -/
theorem odd_common_norm_charge {e : ℤ} {w m σ : I → ℤ} (he : 0 ≤ e)
    (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, |σ i| ≤ 1) (odd : (w 0+w 1+w 2)%2 = 1)
    (rel : dot (fun i => (e-3*m i)*σ i) w = 0) :
    ∃ i, normOrder e m σ i ≤ contentCharge w m := by
  by_cases zero : ∃ i, σ i=0
  · obtain ⟨i,hi⟩ := zero
    refine ⟨i,?_⟩
    rw [normOrder,if_pos hi]
    have := charge_ge (w:=w) hm
    fin_cases i <;> dsimp <;> linarith [hm 0,hm 1,hm 2]
  · push Not at zero
    have nz : dot σ w ≠ 0 := by
      have h (i : I) : (σ i*w i)%2 = w i%2 := by
        simpa only [if_neg (zero i)] using parity_term (w:=w i) (hs i)
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      unfold dot
      omega
    exact ⟨0, by
      rw [normOrder,if_neg (zero _)]
      linarith [gap_paid he hm hs nz rel,hm 0]⟩

/-- When just two coefficients are odd, charge the quotient of their norms. -/
theorem even_norm_ratio_charge {e : ℤ} {w m σ : I → ℤ} (he : ∀ i, 3*m i ≤ e)
    (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, |σ i| ≤ 1)
    (o0 : w 0 % 2 = 1) (o1 : w 1 % 2 = 1) (o2 : w 2 % 2 = 0)
    (rel : dot (fun i => (e-3*m i)*σ i) w = 0) :
    |normOrder e m σ 0 - normOrder e m σ 1| ≤ contentCharge w m := by
  have hcharge := charge_ge (w:=w) hm
  have bound (i : I) : 0 ≤ normOrder e m σ i ∧ normOrder e m σ i ≤ e := by
    unfold normOrder
    split <;> constructor <;> linarith [he i,hm i]
  have pay (hn : dot σ w ≠ 0) : |normOrder e m σ 0 - normOrder e m σ 1| ≤ contentCharge w m := by
    apply abs_le.mpr
    have e0 : 0 ≤ e := by linarith [he 0,hm 0]
    constructor <;> linarith [ (bound 0).1,(bound 0).2,(bound 1).1,(bound 1).2,gap_paid e0 hm hs hn rel]
  have p0 := parity_term (w:=w 0) (hs 0)
  have p1 := parity_term (w:=w 1) (hs 1)
  have p2 := parity_term (w:=w 2) (hs 2)
  have acc (i : I) (x : ℤ) (hx : x % 2=0) :
      (if σ i=0 then 0 else x)%2=0 := by split <;> omega
  have pp := acc 2 (w 2) o2
  by_cases s0 : σ 0=0 <;> by_cases s1 : σ 1=0
  · rw [normOrder,normOrder,if_pos s0,if_pos s1]
    exact abs_le.mpr ⟨by linarith [hm 0,hm 1,hm 2],by linarith [hm 0,hm 1,hm 2]⟩
  · apply pay
    simp only [if_pos s0, if_neg s1] at p0 p1
    unfold dot
    omega
  · apply pay
    simp only [if_neg s0, if_pos s1] at p0 p1
    unfold dot
    omega
  · rw [normOrder,normOrder,if_neg s0,if_neg s1]
    exact abs_le.mpr ⟨by linarith [hm 0,hm 1,hm 2],by linarith [hm 0,hm 1,hm 2]⟩

/-- Two local rows with unequal depths have a common kernel and can both
occur with all three presentations in the same orientation. -/
theorem two_depth_rows (n : ℚ) (w : I → ℚ) :
    dot (![2,-n,-n] : I → ℚ) w = 0 ∧ dot (![1,-n,0] : I → ℚ) w = 0 ↔
      w = ![n*w 1,w 1,w 1] ∨ (n = 0 ∧ w 0 = 0) := by
  constructor
  · rintro ⟨a,b⟩
    simp [dot] at a b
    by_cases hn : n=0
    · exact Or.inr ⟨hn,by simpa [hn] using b⟩
    · left
      have en : n*(w 1-w 2)=0 := by linear_combination a-2*b
      have ee : w 1=w 2 := sub_eq_zero.mp ((mul_eq_zero.mp en).resolve_left hn)
      funext i
      fin_cases i <;> simp_all
      linarith
  · rintro (h|⟨h,k⟩)
    · have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp [dot] at h0 h2 ⊢
      rw [h0,h2]
      constructor <;> ring
    · simp [dot,h,k]

private theorem padic_unit_order {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}
    (ha : PadicInt.toZMod a ≠ 0) : (a : ℚ_[p]).valuation = 0 := by
  have a0 : a ≠ 0 := by intro h; exact ha (by simp [h])
  rw [PadicInt.valuation_coe]
  suffices a.valuation = 0 by simp [this]
  by_contra hn
  have dv := (PadicInt.mem_span_pow_iff_le_valuation a a0 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at dv
  apply ha
  rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

/-- The row of actual p-adic valuations of Eisenstein phases and the
binary row of quadratic-norm supports agree after normalization. -/
theorem padic_split_valuation {p : ℕ} [Fact p.Prime]
    {z a b : ℤ_[p]} (hz : z^2+z+1=0)
    (z1 : PadicInt.toZMod z ≠ 1) (z2 : PadicInt.toZMod z ^ 2 ≠ 1)
    (z12 : PadicInt.toZMod z ≠ PadicInt.toZMod z ^ 2)
    (primitive : PadicInt.toZMod a ≠ 0 ∨ PadicInt.toZMod b ≠ 0)
    (hg : (b : ℚ_[p])^3-(a : ℚ_[p])^3 ≠ 0) :
    ∃ d : ℤ, (phase (z : ℚ_[p]) (a : ℚ_[p]) (b : ℚ_[p])).valuation =
        ((b : ℚ_[p])^3-(a : ℚ_[p])^3).valuation*d ∧
      (d : ZMod 2) = if PadicInt.toZMod (a^2+a*b+b^2)=0 then 1 else 0 := by
  let v (x : ℤ_[p]) := (x : ℚ_[p]).valuation
  have hz' : (z : ℚ_[p])^2+(z : ℚ_[p])+1=0 := by
    simpa only [PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_one,PadicInt.coe_zero]
      using congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
  have pf := gap_factor hz' (a : ℚ_[p]) (b : ℚ_[p])
  have nz : ((b : ℚ_[p])-(a : ℚ_[p]))*word (z : ℚ_[p]) a b * word ((z : ℚ_[p])^2) a b ≠ 0 :=
    pf ▸ hg
  have n0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).1).1
  have n1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).1).2
  have n2 := (mul_ne_zero_iff.mp nz).2
  have e : v (b-a)+v (b-z*a)+v (b-z^2*a) = ((b : ℚ_[p])^3-(a : ℚ_[p])^3).valuation := by
    have vv := congrArg Padic.valuation pf
    rw [Padic.valuation_mul (mul_ne_zero n0 n1) n2,Padic.valuation_mul n0 n1] at vv
    exact vv
  obtain ⟨d,h,dig⟩ := split_binary_row PadicInt.toZMod v (fun _ => padic_unit_order)
    z a b z1 z2 z12 primitive _ e
  have ww : (b-z*a)*(b-z^2*a)=a^2+a*b+b^2 := word_norm hz a b
  rw [ww] at dig
  refine ⟨d, ?_,dig⟩
  rw [phase,div_eq_mul_inv,Padic.valuation_mul n1 (inv_ne_zero n2),Padic.valuation_inv,← sub_eq_add_neg]
  exact h

/-- Exact GCD identity for the three unscaled norms. -/
theorem gap_lcm_gcd {D : ℕ} {s q : I → ℕ} (h : ∀ i, s i*q i=D)
    (pos : ∀ i, 0 < s i) :
    Nat.lcm (Nat.lcm (s 0) (s 1)) (s 2) * Nat.gcd (Nat.gcd (q 0) (q 1)) (q 2) = D := by
  have pair {x y a b : ℕ} (hx : x*a=D) (hy : y*b=D) (xp : 0 < x) (yp : 0 < y) :
      Nat.lcm x y * Nat.gcd a b = D := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos xp yp)
    have e : x*y*Nat.gcd a b = D*Nat.gcd x y := by
      rw [← Nat.gcd_mul_left]
      have ea : x*y*a=D*y := by rw [← hx]; ring
      have eb : x*y*b=D*x := by rw [← hy]; ring
      rw [ea,eb,Nat.gcd_mul_left,Nat.gcd_comm y x]
    calc
      x*y*(Nat.lcm x y * Nat.gcd a b) = (x*y*Nat.gcd a b)*Nat.lcm x y := by ring
      _ = x*y*D := by rw [e, mul_assoc,Nat.gcd_mul_lcm]; ring
  exact pair (pair (h 0) (h 1) (pos 0) (pos 1)) (h 2)
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pos 0).ne' (pos 1).ne')) (pos 2)

def DoubleZero {R : Type*} [Zero R] (g : I → I → R) (j k : I) : Prop :=
  ∃ i, g i j = 0 ∧ g i k = 0

/-- The marked pairs at one prime are closed under triangle completion. -/
theorem content_triangle {R : Type*} [AddCommGroup R] {g : I → I → R}
    (add : ∀ i k j l, g i j + g k l = g i l + g k j)
    {j k l : I} (a : DoubleZero g j k) (b : DoubleZero g k l) :
    DoubleZero g j l := by
  obtain ⟨i,ij,ik⟩ := a
  obtain ⟨r,rk,rl⟩ := b
  refine ⟨i,ij,?_⟩
  have h := add i r k l
  simpa [ik,rk,rl] using h.symm

/-- One prime cannot mark all six gaps of a primitive additive table. -/
theorem no_common_prime_cover {R : Type*} [AddCommGroup R] {g : I → I → R}
    (add : ∀ i k j l, g i j + g k l = g i l + g k j)
    (primitive : ∃ i j, g i j ≠ 0)
    (H₁ : DoubleZero g 0 1) (H₂ : DoubleZero g 0 2)
    (V₁ : DoubleZero (fun i j => g j i) 0 1)
    (V₂ : DoubleZero (fun i j => g j i) 0 2) : False := by
  have R' {j k : I} (h : DoubleZero g j k) (i : I) : g i j=g i k := by
    obtain ⟨r,a,b⟩ := h
    simpa [a,b] using add i r j k
  have C' {j k : I} (h : DoubleZero (fun i j => g j i) j k) (i : I) : g j i=g k i := by
    obtain ⟨r,a,b⟩ := h
    simpa [a,b] using add j k i r
  have R (i j : I) : g i 0=g i j := by
    fin_cases j
    · rfl
    · exact R' H₁ i
    · exact R' H₂ i
  have C (i : I) : g 0 0=g i 0 := by
    fin_cases i
    · rfl
    · exact C' V₁ 0
    · exact C' V₂ 0
  obtain ⟨i,j,h⟩ := primitive
  obtain ⟨r,hr,_⟩ := H₁
  exact h ((R i j).symm.trans ((C i).symm.trans ((C r).trans hr)))

private def stripPicks : I → I × I := ![(0,1),(1,2),(0,2)]

private def markedCells (M : I → I → Bool) : ℕ :=
  ∑ i : I, ∑ j : I, (M i j).toNat

private def markedEdges (M : I → I → Bool) : ℕ :=
  ∑ i : I, ∑ j : I,
    ((M i (stripPicks j).1 && M i (stripPicks j).2).toNat +
      (M (stripPicks j).1 i && M (stripPicks j).2 i).toNat)

/-- The density of axial edges in a proper additive zero mask is at most 3/2. -/
theorem mask_density (M : I → I → Bool)
    (openCell : ∃ i j, M i j = false)
    (close : ∀ i j k l, M i j = true → M k j = true → M k l = true → M i l = true) :
    2*markedEdges M ≤ 3*markedCells M := by
  revert M
  decide +kernel

/-- At every positive prime-power threshold the shared endpoints form such
a mask. Cubic additivity propagates through the fourth corner. -/
theorem content_mask_density {g : I → I → ℕ} (a : ∀ i j k l, g i j^3+g k l^3=g i l^3+g k j^3)
    {d : ℕ} (openCell : ∃ i j, ¬d ∣ g i j) :
    let M (i j : I) := decide (d ∣ g i j)
    2*markedEdges M ≤ 3*markedCells M := by
  dsimp only
  apply mask_density
  · obtain ⟨i,j,h⟩ := openCell
    exact ⟨i,j,decide_eq_false h⟩
  · intro i j k l ij kj kl
    apply decide_eq_true
    have ij' := pow_dvd_pow_of_dvd (of_decide_eq_true ij) 3
    have kj' := pow_dvd_pow_of_dvd (of_decide_eq_true kj) 3
    have kl' := pow_dvd_pow_of_dvd (of_decide_eq_true kl) 3
    have h := dvd_add ij' kl'
    rw [a i j k l] at h
    exact (Nat.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp ((Nat.dvd_add_iff_left kj').mpr h)

/-- Local cube roots with a prescribed split unit phase after division by
the common root content of the line. This also applies to the transposed
table and to any CRT approximation with the displayed reduced residues. -/
theorem lift_content_strip {p : ℕ} [Fact p.Prime] (h3 : (3 : ZMod p) ≠ 0)
    (A : I → I → ℤ) (ρ : I → I → ZMod p) (hρ : ∀ i j, ρ i j ≠ 0)
    (eq : ∀ i j, (A i j : ZMod p)=(ρ i j)^3) (m : I → ℕ) :
    ∃ x : I → I → ℤ_[p], ∀ i j, PadicInt.toZMod (x i j)=ρ i j ∧
      (((p : ℤ_[p])^(m i)) * x i j)^3 =
         (p : ℤ_[p])^(3*m i) * (A i j : ℤ_[p]) := by
  have cell (i j : I) : ∃ x : ℤ_[p], x^3=(A i j : ℤ_[p]) ∧ PadicInt.toZMod x=ρ i j := by
    let r : ℤ := (ρ i j).val
    have rc : (r : ZMod p) = ρ i j := by simp [r]
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near (p := p) (u := A i j) (A := r)
      (by push_cast; rw [rc]; exact mul_ne_zero h3 (pow_ne_zero 2 (hρ i j)))
      (by push_cast; rw [rc,eq,sub_self])
    exact ⟨x,hx,hr.trans rc⟩
  choose x hx using cell
  refine ⟨x,fun i j => ⟨(hx i j).2,?_⟩⟩
  rw [mul_pow,← pow_mul, mul_comm (m i) 3,(hx i j).1]

/-- At a split prime the two exact local strips use opposite unit phases
and fit the gap and content depths prescribed in the rank-two example. -/
theorem biaxial_profile_depths {K n : ℤ} (h : K % 3 = 2) :
    ∃ m₁ m₂ : ℤ, K*n-3*m₁=2*n ∧ 3*K*n-3*m₂=3*n ∧
      (∀ w : I → ℚ,
        dot (![2,-(K:ℚ),-(K:ℚ)] : I → ℚ) w = 0 ∧
        dot (![1,-(K:ℚ),0] : I → ℚ) w = 0 ↔
        w = ![(K:ℚ)*w 1,w 1,w 1] ∨ (K=0 ∧ w 0=0)) := by
  refine ⟨((K-2)/3)*n,(K-1)*n,?_,by ring,?_⟩
  · have e : K-2=3*((K-2)/3) := by omega
    linear_combination n*e
  · intro w
    simpa using two_depth_rows (K:ℚ) w

def controlPrimes : Fin 4 → ℕ := ![223,373,421,661]

/-- At these four places the unit offsets on both axes admit split cube
roots. This fixes a concrete finite set for the CRT construction. -/
theorem control_places :
    Function.Injective controlPrimes ∧ ∀ i : Fin 4,
      let p := controlPrimes i
      let z := (![39,88,20,296] : Fin 4 → ℕ) i
      let x := (![17,84,15,21] : Fin 4 → ℕ) i
      let y := (![90,152,73,417] : Fin 4 → ℕ) i
      p.Prime ∧ 13 < p ∧ (z^2+z+1)%p=0 ∧ z%p≠1 ∧ x^3%p=7 ∧ y^3%p=13 := by
  decide +kernel

/-- All six physical differences retain the exact two fixed gap triples
under independent integral cube scalings. -/
def controlledValues (t γ δ : ℤ) (i j : I) : ℤ :=
  t+δ*(![0,13,104] : I → ℤ) i+γ*(![0,7,56] : I → ℤ) j

theorem control_exact_gaps (t γ δ : ℤ) :
    (∀ i j : I, controlledValues t γ δ i (stripPicks j).2 -
      controlledValues t γ δ i (stripPicks j).1 =
      γ*(![7,49,56] : I → ℤ) j) ∧
    (∀ i j : I, controlledValues t γ δ (stripPicks j).2 i -
      controlledValues t γ δ (stripPicks j).1 i =
      δ*(![13,91,104] : I → ℤ) j) := by
  constructor <;> intro i j <;> fin_cases j <;>
    simp [controlledValues,stripPicks] <;> ring

#print axioms control_places
#print axioms control_exact_gaps

#print axioms mask_density
#print axioms content_mask_density
#print axioms lift_content_strip
#print axioms biaxial_profile_depths

/-- A direct kernel test for a matrix of actual valuations indexed by the
split primes in the norm supports. The pointwise input is provided by
the p-adic readout when the presentation is primitive. -/
theorem rank_of_primitive_phase_rows {n : I → ℕ}
    (hne : ∀ i, ∃ p, Nat.Prime p ∧ p ∣ n i)
    (hdiff : ∀ i j, i ≠ j → ¬ ∀ p, Nat.Prime p → (p ∣ n i ↔ p ∣ n j))
    (hall : ¬ (∀ p, Nat.Prime p → p ∣ n 0 → p ∣ n 1 → ¬p ∣ n 2))
    (e : ℕ → ℤ) (V : ℕ → I → ℤ)
    (reading : ∀ p, Nat.Prime p → (∃ i, p ∣ n i) →
      e p ≠ 0 ∧ ∀ i, ∃ d : ℤ, V p i=e p*d ∧ (d : ZMod 2) = if p ∣ n i then 1 else 0)
    (w : I → ℚ) (hw : ∀ p, Nat.Prime p → dot (fun i => (V p i : ℚ)) w = 0) : w = 0 := by
  let P := {p : ℕ // p.Prime ∧ ∃ i, p ∣ n i}
  have localRead (p : P) := reading p.1 p.2.1 p.2.2
  choose M hM using fun p : P => (localRead p).2
  have binary (u : I → ZMod 2) (hu : ∀ q : P, dot (fun i => (M q i : ZMod 2)) u = 0) : u=0 := by
    apply binary_support_rank hne hdiff hall u
    intro p hp
    by_cases h : ∃ i, p ∣ n i
    · let q : P := ⟨p,hp,h⟩
      have ee : (fun i => (M q i : ZMod 2)) = (fun i => if p ∣ n i then 1 else 0) :=
        funext fun i => (hM q i).2
      simpa only [ee] using hu q
    · push Not at h
      simp only [if_neg (h _)]
      simp [dot]
  exact rank_of_normalized_support M (fun (p : P) => V p.1) (fun p => e p.1)
    (fun p => (localRead p).1) (fun p i => (hM p i).1) binary w (fun p => hw p.1 p.2.1)

theorem norm_gcd_divides_of_orders {Q : I → ℕ} {U : ℕ}
    (Qn : ∀ i, Q i ≠ 0) (Un : U ≠ 0)
    (h : ∀ p, Nat.Prime p → ∃ i, (Q i).factorization p ≤ U.factorization p) :
    Nat.gcd (Nat.gcd (Q 0) (Q 1)) (Q 2) ∣ U := by
  let G := Nat.gcd (Nat.gcd (Q 0) (Q 1)) (Q 2)
  have gd (i : I) : G ∣ Q i := by
    fin_cases i
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have gne : G ≠ 0 := fun h => Qn 0 (Nat.zero_dvd.mp (h ▸ gd 0))
  apply (Nat.factorization_le_iff_dvd gne Un).mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨i,hi⟩ := h p hp
    exact (((Nat.factorization_le_iff_dvd gne (Qn i)).mpr (gd i)) p).trans hi
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem reduced_ratio_divides_of_orders {x y U : ℕ} (xn : x ≠ 0) (yn : y ≠ 0) (Un : U ≠ 0)
    (h : ∀ p, Nat.Prime p →
      |(x.factorization p : ℤ)-(y.factorization p : ℤ)| ≤ (U.factorization p : ℤ)) :
    (x/x.gcd y)*(y/x.gcd y) ∣ U := by
  have dx := Nat.gcd_dvd_left x y
  have dy := Nat.gcd_dvd_right x y
  have ax : x/x.gcd y ≠ 0 := by
    intro e
    have hh := Nat.div_mul_cancel dx
    rw [e,zero_mul] at hh
    exact xn hh.symm
  have ay : y/x.gcd y ≠ 0 := by
    intro e
    have hh := Nat.div_mul_cancel dy
    rw [e,zero_mul] at hh
    exact yn hh.symm
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero ax ay) Un).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul ax ay,Finsupp.add_apply,Nat.factorization_div dx,
      Nat.factorization_div dy,Nat.factorization_gcd xn yn,Finsupp.tsub_apply,Finsupp.tsub_apply,
      Finsupp.inf_apply]
    have e := abs_le.mp (h p hp)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- For integral primitive endpoints, the residue readout is the support
of the rational norm with its factor at three removed. -/
theorem primitive_pair_valuation {p a b n ε : ℕ} [hp : Fact p.Prime] {z : ℤ_[p]}
    (p3 : p ≠ 3) (hab : a < b) (cop : a.Coprime b)
    (ε3 : ε=1 ∨ ε=3) (norm : a^2+a*b+b^2=ε*n)
    (hz : z^2+z+1=0) (z1 : PadicInt.toZMod z ≠ 1) (z2 : PadicInt.toZMod z^2 ≠ 1)
    (z12 : PadicInt.toZMod z ≠ PadicInt.toZMod z^2) :
    ∃ d : ℤ, (phase (z : ℚ_[p]) (a : ℚ_[p]) (b : ℚ_[p])).valuation =
      ((b : ℚ_[p])^3-(a : ℚ_[p])^3).valuation*d ∧
        (d : ZMod 2) = if p ∣ n then 1 else 0 := by
  have prim : PadicInt.toZMod (a : ℤ_[p]) ≠ 0 ∨ PadicInt.toZMod (b : ℤ_[p]) ≠ 0 := by
    by_contra bad
    push Not at bad
    have da : p ∣ a := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [map_natCast] using bad.1
    have db : p ∣ b := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [map_natCast] using bad.2
    have eg := Nat.dvd_gcd da db
    rw [cop.gcd_eq_one] at eg
    exact hp.out.not_dvd_one eg
  have d0 : (b : ℚ_[p])^3-(a : ℚ_[p])^3 ≠ 0 := by
    intro h
    have eq : b^3=a^3 := by exact_mod_cast sub_eq_zero.mp h
    exact (Nat.pow_lt_pow_left hab (by decide : (3:ℕ) ≠ 0)).ne eq.symm
  obtain ⟨d,hd,pr⟩ := padic_split_valuation hz z1 z2 z12 prim (by simpa only [PadicInt.coe_natCast] using d0)
  have read : PadicInt.toZMod ((a : ℤ_[p])^2+(a : ℤ_[p])*(b : ℤ_[p])+(b : ℤ_[p])^2) = 0 ↔ p ∣ n := by
    have rz : PadicInt.toZMod ((a : ℤ_[p])^2+(a : ℤ_[p])*(b : ℤ_[p])+(b : ℤ_[p])^2) =
        ((ε*n : ℕ):ZMod p) := by
      simpa only [map_add,map_pow,map_mul,map_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
        using congrArg (fun x : ℕ => (x : ZMod p)) norm
    rw [rz,ZMod.natCast_eq_zero_iff]
    have noeps : ¬p ∣ ε := by
      rcases ε3 with ea|eb
      · rw [ea]
        exact hp.out.not_dvd_one
      · rw [eb]
        intro e
        exact p3 ((Nat.prime_three.dvd_iff_eq hp.out.ne_one).mp e).symm
    exact ⟨fun h => (hp.out.dvd_mul.mp h).resolve_left noeps, fun h => dvd_mul_of_dvd_right h _⟩
  refine ⟨d,by simpa only [PadicInt.coe_natCast] using hd,?_⟩
  rw [pr]
  by_cases divides : p ∣ n
  · rw [if_pos (read.mpr divides),if_pos divides]
  · rw [if_neg (fun h => divides (read.mp h)),if_neg divides]

#print axioms primitive_pair_valuation

#print axioms rank_of_primitive_phase_rows
#print axioms norm_gcd_divides_of_orders
#print axioms reduced_ratio_divides_of_orders

#print axioms padic_split_valuation
#print axioms gap_lcm_gcd
#print axioms content_triangle
#print axioms no_common_prime_cover

#print axioms binary_minor
#print axioms rank_of_normalized_support
#print axioms split_binary_row
#print axioms restore_split_row
#print axioms common_scale
#print axioms gap_paid
#print axioms odd_common_norm_charge
#print axioms even_norm_ratio_charge
#print axioms two_depth_rows

/-- Product of the gcds on the nine horizontal and nine vertical pairs.
The three pairs on a line are \(01,12,02\). -/
def axialContentProduct (g : I → I → ℕ) : ℕ :=
  (∏ i : I, ∏ j : I, (g i (stripPicks j).1).gcd (g i (stripPicks j).2)) *
  (∏ i : I, ∏ j : I, (g (stripPicks j).1 i).gcd (g (stripPicks j).2 i))

def cellRootProduct (g : I → I → ℕ) : ℕ := ∏ i : I, ∏ j : I, g i j

private def layer (p n k : ℕ) : ℕ := if p^(k+1) ∣ n then 1 else 0

private theorem sum_layers {p n L : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hL : n.factorization p ≤ L) :
    ∑ k ∈ Finset.range L, layer p n k = n.factorization p := by
  unfold layer
  have t (k : ℕ) : p^(k+1) ∣ n ↔ k<n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn).trans Nat.succ_le_iff
  simp_rw [t]
  rw [← Finset.sum_filter]
  have f : (Finset.range L).filter (fun k => k<n.factorization p) =
      Finset.range (n.factorization p) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨lt_of_lt_of_le h hL,h⟩⟩
  rw [f]
  simp

private theorem sum_layers_table {p L : ℕ} (hp : p.Prime) {f : I → I → ℕ}
    (hn : ∀ i j, f i j ≠ 0) (hL : ∀ i j, (f i j).factorization p ≤ L) :
    (∑ k ∈ Finset.range L, ∑ i : I, ∑ j : I, layer p (f i j) k) =
      ∑ i : I, ∑ j : I, (f i j).factorization p := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => sum_layers hp (hn i j) (hL i j))

private theorem factorization_table {p : ℕ} {f : I → I → ℕ}
    (hn : ∀ i j, f i j ≠ 0) :
    (∏ i : I, ∏ j : I, f i j).factorization p =
      ∑ i : I, ∑ j : I, (f i j).factorization p := by
  rw [Nat.factorization_prod_apply (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hn i j))]
  exact Finset.sum_congr rfl (fun i _ => Nat.factorization_prod_apply (fun j _ => hn i j))

private theorem layer_gcd (p a b k : ℕ) :
    ((decide (p^(k+1) ∣ a) && decide (p^(k+1) ∣ b))).toNat =
      layer p (a.gcd b) k := by
  by_cases ha : p^(k+1) ∣ a <;> by_cases hb : p^(k+1) ∣ b <;>
    simp [layer,Nat.dvd_gcd_iff,ha,hb]

/-- Every positive primitive additive cube table satisfies the global
content divisibility, with all prime powers and both axes retained. -/
theorem axial_content_product_dvd {g : I → I → ℕ}
    (pos : ∀ i j, 0 < g i j)
    (add : ∀ i j k l, g i j^3+g k l^3=g i l^3+g k j^3)
    (prim : ∀ p : ℕ, p.Prime → ¬ ∀ i j, p ∣ g i j) :
    axialContentProduct g^2 ∣ cellRootProduct g^3 := by
  classical
  let H (i j : I) := (g i (stripPicks j).1).gcd (g i (stripPicks j).2)
  let V (i j : I) := (g (stripPicks j).1 i).gcd (g (stripPicks j).2 i)
  have gn (i j : I) : g i j ≠ 0 := (pos i j).ne'
  have hn (i j : I) : H i j ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (pos i (stripPicks j).1)).ne'
  have vn (i j : I) : V i j ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (pos (stripPicks j).1 i)).ne'
  have prodn {f : I → I → ℕ} (nz : ∀ i j, f i j ≠ 0) :
      ∏ i : I, ∏ j : I, f i j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => nz i j))
  have an : axialContentProduct g ≠ 0 := mul_ne_zero (prodn hn) (prodn vn)
  have cn : cellRootProduct g ≠ 0 := prodn gn
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ an) (pow_ne_zero _ cn)).mp
  intro p
  by_cases pp : p.Prime
  · let L := ∑ i : I, ∑ j : I, (g i j).factorization p
    have leL (i j : I) : (g i j).factorization p ≤ L :=
      (Finset.single_le_sum (f:=fun a : I => (g i a).factorization p)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f:=fun a : I => ∑ b : I, (g a b).factorization p)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hL (i j : I) : (H i j).factorization p ≤ L :=
      (((Nat.factorization_le_iff_dvd (hn i j) (gn i (stripPicks j).1)).mpr
        (Nat.gcd_dvd_left _ _)) p).trans (leL i (stripPicks j).1)
    have vL (i j : I) : (V i j).factorization p ≤ L :=
      (((Nat.factorization_le_iff_dvd (vn i j) (gn (stripPicks j).1 i)).mpr
        (Nat.gcd_dvd_left _ _)) p).trans (leL (stripPicks j).1 i)
    have read (k : ℕ) :
        2*((∑ i : I, ∑ j : I, layer p (H i j) k)+(∑ i : I, ∑ j : I, layer p (V i j) k)) ≤
          3*(∑ i : I, ∑ j : I, layer p (g i j) k) := by
      have openCell : ∃ i j, ¬p^(k+1) ∣ g i j := by
        by_contra! h
        apply prim p pp
        intro i j
        exact (dvd_pow (dvd_refl p) (by omega : k+1 ≠ 0)).trans (h i j)
      have bound := content_mask_density add openCell
      dsimp only [markedEdges,markedCells] at bound
      have cell (i j : I) : (decide (p^(k+1) ∣ g i j)).toNat = layer p (g i j) k := by
        by_cases div : p^(k+1) ∣ g i j <;> simp [layer,div]
      simp only [layer_gcd,cell,Finset.sum_add_distrib] at bound
      exact bound
    have total := Finset.sum_le_sum (s:=Finset.range L) (fun k _ => read k)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_layers_table pp hn hL, sum_layers_table pp vn vL, sum_layers_table pp gn leL] at total
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,axialContentProduct,cellRootProduct,
      Nat.factorization_mul (prodn hn) (prodn vn),Finsupp.add_apply,
      factorization_table hn,factorization_table vn,factorization_table gn]
    exact total
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

/-- The divisibility in the standard primitive semimagic-cube grid type. -/
theorem sorted_grid_axial_content_product {g : ResearchClaims.Grid ℤ}
    (hg : ResearchClaims.SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    axialContentProduct (fun i j => (g i j).toNat)^2 ∣
      cellRootProduct (fun i j => (g i j).toNat)^3 := by
  have gcast (i j : I) : ((g i j).toNat : ℤ) = g i j :=
    Int.toNat_of_nonneg (hg.2.1 i j).le
  apply axial_content_product_dvd
  · intro i j
    have ph := hg.2.1 i j
    omega
  · intro i j k l
    have hi := hg.2.2.2.2
    exact_mod_cast (show (((g i j).toNat : ℤ)^3 + ((g k l).toNat : ℤ)^3) =
        ((g i l).toNat : ℤ)^3 + ((g k j).toNat : ℤ)^3 by
      simp only [gcast]
      linear_combination hi i j + hi k l - hi i l - hi k j)
  · intro p pp h
    apply prim p pp
    intro i j
    have hh : (p : ℤ) ∣ ((g i j).toNat : ℤ) := by exact_mod_cast h i j
    simpa only [gcast] using hh

/-- Once an archimedean lift forces zero total coefficient and zero angle
sum, a nonzero relation must match the ratio of adjacent angle differences. -/
theorem angle_cancellation_ratio {a b c : ℝ} (ab : b < a) (bc : c < b)
    {w : I → ℤ} (hw : w ≠ 0) (h0 : w 0+w 1+w 2=0)
    (h : (w 0 : ℝ)*a+(w 1 : ℝ)*b+(w 2 : ℝ)*c=0) :
    w 0 ≠ 0 ∧ 0 < (w 2 : ℝ)/(w 0 : ℝ) ∧
      (a-b)/(b-c) = (w 2 : ℝ)/(w 0 : ℝ) := by
  have total : (w 0 : ℝ)+(w 1 : ℝ)+(w 2 : ℝ)=0 := by exact_mod_cast h0
  have pair : (w 0 : ℝ)*(a-b)=(w 2 : ℝ)*(b-c) := by linear_combination h-b*total
  have first : w 0 ≠ 0 := by
    intro z
    have hh := pair
    rw [z,Int.cast_zero,zero_mul,eq_comm] at hh
    have ez := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr bc.ne')
    have last : w 2 = 0 := by exact_mod_cast ez
    have middle : w 1 = 0 := by omega
    apply hw
    funext i
    fin_cases i <;> assumption
  have ratio : (a-b)/(b-c) = (w 2 : ℝ)/(w 0 : ℝ) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr bc.ne') (by exact_mod_cast first : (w 0 : ℝ) ≠ 0)]
    linear_combination pair
  exact ⟨first, ratio ▸ div_pos (sub_pos.mpr ab) (sub_pos.mpr bc), ratio⟩

#print axioms angle_cancellation_ratio

#print axioms axial_content_product_dvd
#print axioms sorted_grid_axial_content_product

end OMA.SemiMagicCubes.WholeSquareBiaxialPhaseDefect
