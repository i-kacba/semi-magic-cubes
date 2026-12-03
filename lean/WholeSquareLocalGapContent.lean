import PrimitiveGapContent
import MixedGapObstruction
import SpreadHeight

/-! Divisibility after removing the content of each rectangle separately. -/
namespace OMA.SemiMagicCubes.WholeSquareLocalGapContent

structure Corners where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Corners

def content (x : Corners) : ℤ := Int.gcd (Int.gcd x.a x.b : ℤ) (Int.gcd x.c x.d : ℤ)
def reduced (x : Corners) : Corners :=
  ⟨x.a/x.content,x.b/x.content,x.c/x.content,x.d/x.content⟩
def mixed (x : Corners) := x.b+x.c-x.a-x.d
def additive (x : Corners) : Prop := x.a^3+x.d^3=x.b^3+x.c^3
def horizontal (x : Corners) := x.b^3-x.a^3
def vertical (x : Corners) := x.c^3-x.a^3
def gapGcd (x : Corners) := Int.gcd x.horizontal x.vertical
def inertPrimes (x : Corners) := x.gapGcd.primeFactors.filter (fun p => p%3=2)

/-- The full inert part of the gcd of the two gaps on x. Use on x.reduced. -/
def inertPart (x : Corners) : ℤ := ∏ p ∈ x.inertPrimes, (p:ℤ)^padicValInt p (x.gapGcd:ℤ)

/-- At common inert primes, keep both valuations, even when they differ. -/
def inertProduct (x : Corners) : ℤ :=
  ∏ p ∈ x.inertPrimes, (p:ℤ)^(padicValInt p x.horizontal + padicValInt p x.vertical)

def charge (x : Corners) := x.content*x.reduced.inertPart^2

private theorem scale (x : Corners) :
    x.content*x.reduced.a=x.a ∧ x.content*x.reduced.b=x.b ∧
    x.content*x.reduced.c=x.c ∧ x.content*x.reduced.d=x.d := by
  have ab : x.content ∣ (Int.gcd x.a x.b : ℤ) := Int.gcd_dvd_left _ _
  have cd : x.content ∣ (Int.gcd x.c x.d : ℤ) := Int.gcd_dvd_right _ _
  have cancel {z : ℤ} (h : x.content ∣ z) : x.content*(z/x.content)=z := by
    rw [mul_comm,Int.ediv_mul_cancel h]
  exact ⟨cancel (ab.trans (Int.gcd_dvd_left _ _)),cancel (ab.trans (Int.gcd_dvd_right _ _)),
    cancel (cd.trans (Int.gcd_dvd_left _ _)),cancel (cd.trans (Int.gcd_dvd_right _ _))⟩

theorem content_pos {x : Corners} (ha : 0 < x.a) : 0 < x.content := by
  have ab := Int.gcd_pos_of_ne_zero_left x.b ha.ne'
  have nz : (Int.gcd x.a x.b : ℤ) ≠ 0 := by exact_mod_cast ab.ne'
  unfold content
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (Int.gcd x.c x.d : ℤ) nz

private theorem primitive {x : Corners} (ha : 0 < x.a) {p : ℕ} (hp : p.Prime) :
    ¬ ((p:ℤ) ∣ x.reduced.a ∧ (p:ℤ) ∣ x.reduced.b ∧
       (p:ℤ) ∣ x.reduced.c ∧ (p:ℤ) ∣ x.reduced.d) := by
  rintro ⟨a,b,c,d⟩
  obtain ⟨sa,sb,sc,sd⟩ := x.scale
  have lift {z y : ℤ} (eq : x.content*y=z) (h : (p:ℤ) ∣ y) : x.content*p ∣ z :=
    eq ▸ mul_dvd_mul_left x.content h
  have dv : x.content*p ∣ x.content := Int.dvd_coe_gcd
    (Int.dvd_coe_gcd (lift sa a) (lift sb b)) (Int.dvd_coe_gcd (lift sc c) (lift sd d))
  have bound := Int.le_of_dvd (content_pos ha) dv
  have h1 : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  nlinarith only [bound,mul_pos (content_pos ha) (sub_pos.mpr h1)]

private theorem reduced_additive {x : Corners} (ha : 0 < x.a) (h : x.additive) :
    x.reduced.additive := by
  obtain ⟨sa,sb,sc,sd⟩ := x.scale
  unfold additive at h ⊢
  apply mul_left_cancel₀ (pow_ne_zero 3 (content_pos ha).ne') (b:=x.reduced.a^3+x.reduced.d^3)
  rw [mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow,←mul_pow,sa,sb,sc,sd]
  exact h

private theorem inert_local {x : Corners} (ha : 0 < x.a) (h : x.additive)
    {p : ℕ} (mem : p ∈ x.reduced.inertPrimes) :
    ¬ (p:ℤ) ∣ x.reduced.a ∧ ¬ (p:ℤ) ∣ x.reduced.d := by
  let y := x.reduced
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
  have pg := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp mem).1
  have pg' : (p:ℤ) ∣ (y.gapGcd:ℤ) := by exact_mod_cast pg
  have H := pg'.trans (Int.gcd_dvd_left y.horizontal y.vertical)
  have V := pg'.trans (Int.gcd_dvd_right y.horizontal y.vertical)
  have rect : y.a^3+y.d^3=y.b^3+y.c^3 := reduced_additive ha h
  have D : (p:ℤ) ∣ y.d^3-y.a^3 := by
    rw [show y.d^3-y.a^3=y.horizontal+y.vertical by
      unfold horizontal vertical; linarith only [rect]]
    exact dvd_add H V
  have fromBase (a : (p:ℤ) ∣ y.a) {z : ℤ} (gap : (p:ℤ) ∣ z^3-y.a^3) : (p:ℤ) ∣ z :=
    RationalGapDenominator.prime_dvd_of_dvd_cube hp (by
      simpa using dvd_add gap (dvd_pow a (by decide : 3 ≠ 0)))
  have ua : ¬ (p:ℤ) ∣ y.a := fun a => primitive ha hp
    ⟨a,fromBase a H,fromBase a V,fromBase a D⟩
  change ¬ (p:ℤ) ∣ y.a ∧ ¬ (p:ℤ) ∣ y.d
  exact ⟨ua,fun d => ua (RationalGapDenominator.prime_dvd_of_dvd_cube hp (by
    simpa using dvd_sub (dvd_pow d (by decide : 3 ≠ 0)) D))⟩

private theorem combine {x : Corners} (ha : 0 < x.a) (h : x.additive) (e f : ℕ → ℕ)
    (hor : ∀ p ∈ x.reduced.inertPrimes, (p:ℤ)^e p ∣ x.reduced.horizontal)
    (ver : ∀ p ∈ x.reduced.inertPrimes, (p:ℤ)^f p ∣ x.reduced.vertical) :
    (∏ p ∈ x.reduced.inertPrimes, (p:ℤ)^(e p + f p)) ∣ x.reduced.mixed := by
  have prime {p : ℕ} (mem : p ∈ x.reduced.inertPrimes) :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
  apply Finset.prod_dvd_of_coprime
  · intro p pm q qm ne
    exact ((Nat.coprime_primes (prime pm) (prime qm)).mpr ne).isCoprime.pow
  · intro p pm
    let : Fact p.Prime := ⟨prime pm⟩
    obtain ⟨ua,ud⟩ := inert_local ha h pm
    exact MixedGapObstruction.mixed_dvd (Finset.mem_filter.mp pm).2
      (reduced_additive ha h) ua ud (hor p pm) (ver p pm)

private theorem scale_dvd {x : Corners} {v : ℤ} (h : v ∣ x.reduced.mixed) :
    x.content*v ∣ x.mixed := by
  obtain ⟨sa,sb,sc,sd⟩ := x.scale
  have eq : x.content*x.reduced.mixed=x.mixed := by
    unfold mixed; linear_combination sb+sc-sa-sd
  exact eq ▸ mul_dvd_mul_left x.content h

theorem charge_dvd {x : Corners} (ha : 0 < x.a) (h : x.additive) : x.charge ∣ x.mixed := by
  apply scale_dvd
  let e (p : ℕ) := padicValInt p (x.reduced.gapGcd:ℤ)
  have pd (p : ℕ) : (p:ℤ)^e p ∣ (x.reduced.gapGcd:ℤ) := padicValInt_dvd _
  have dv := combine ha h e e (fun p _ => (pd p).trans (Int.gcd_dvd_left _ _))
    (fun p _ => (pd p).trans (Int.gcd_dvd_right _ _))
  simpa only [inertPart,←Finset.prod_pow,←pow_mul,←two_mul,mul_comm 2] using dv

/-- An unequal pair of valuations contributes its sum. Also retain the
universal factor six of the reduced integer rectangle. -/
theorem full_dvd {x : Corners} (ha : 0 < x.a) (h : x.additive) :
    x.content * lcm 6 x.reduced.inertProduct ∣ x.mixed := by
  apply scale_dvd
  apply lcm_dvd (six_dvd_mixed_difference _ _ _ _ (reduced_additive ha h))
  apply combine ha h <;> intro p pm <;> exact padicValInt_dvd _

/-- Each factor in the inert part is positive, including the empty product. -/
theorem inertPart_pos (x : Corners) : 0 < x.inertPart := by
  apply Finset.prod_pos
  intro p pm
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp pm).1
  exact pow_pos (by exact_mod_cast hp.pos) _

/-- Both divisors bound the positive mixed difference of any ordered rectangle. -/
theorem local_bounds {x : Corners} (ha : 0 < x.a) (hb : x.a < x.b) (hc : x.a < x.c)
    (h : x.additive) :
    x.charge ≤ x.mixed ∧ x.content * lcm 6 x.reduced.inertProduct ≤ x.mixed := by
  have pos := mixed_difference_pos _ _ _ _ ha hb hc h
  exact ⟨Int.le_of_dvd pos (charge_dvd ha h), Int.le_of_dvd pos (full_dvd ha h)⟩

end Corners

open ResearchClaims

/-- Corners in the order northwest, northeast, southwest, southeast. -/
def box {ι κ : Type*} (g : ι → κ → ℤ) (i k : ι) (j l : κ) : Corners :=
  ⟨g i j, g i l, g k j, g k l⟩

/-- All three row pairs crossed with all three column pairs. The gcd is local,
so no hypothesis of primitivity of the nine roots is necessary. -/
theorem grid_rectangle {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    let x := box g i k j l
    0 < x.content ∧ 0 < x.reduced.inertPart ∧
    x.charge ∣ x.mixed ∧ x.charge ≤ x.mixed ∧
    x.content * lcm 6 x.reduced.inertProduct ∣ x.mixed ∧
    x.content * lcm 6 x.reduced.inertProduct ≤ x.mixed := by
  have h : (box g i k j l).additive := by
    change g i j^3 + g k l^3 = g i l^3 + g k j^3
    linarith only [AxialSearch.rectangle hg i k j l]
  have ha : 0 < (box g i k j l).a := hg.2.1 i j
  have bounds := Corners.local_bounds ha (hg.2.2.1 i hjl) (hg.2.2.2.1 j hik) h
  exact ⟨Corners.content_pos ha, Corners.inertPart_pos _, Corners.charge_dvd ha h, bounds.1,
    Corners.full_dvd ha h, bounds.2⟩

private theorem sum_steps (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The identity on an arbitrary rectangular subdivision, with no cube or order hypothesis. -/
theorem telescope (g : ℕ → ℕ → ℤ) (n t : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range t, (box g i (i+1) j (j+1)).mixed =
    (box g 0 n 0 t).mixed := by
  let v (i j : ℕ) := g (i+1) j - g i j
  have row (i : ℕ) :
      ∑ j ∈ Finset.range t, (box g i (i+1) j (j+1)).mixed = v i 0 - v i t := by
    rw [← sum_steps (v i) t]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [v,box,Corners.mixed]
    ring
  simp_rw [row]
  let h (i : ℕ) := g i t - g i 0
  calc
    _ = ∑ i ∈ Finset.range n, (h i - h (i+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [h,v]
      ring
    _ = _ := by rw [sum_steps]; dsimp [h,box,Corners.mixed]; ring

/-- Any subdivision of any outer rectangle of the sorted grid. The two sums
use, respectively, the squared inert part and the two separate valuations. -/
theorem partition_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (u v : ℕ → Fin 3)
    (n t : ℕ) (hu : ∀ i < n, u i < u (i+1)) (hv : ∀ j < t, v j < v (j+1))
    (hu' : u 0 < u n) (hv' : v 0 < v t) :
    let cell i j := box g (u i) (u (i+1)) (v j) (v (j+1))
    let outer := box g (u 0) (u n) (v 0) (v t)
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range t, (cell i j).charge) ≤ outer.mixed ∧
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range t,
      (cell i j).content * lcm 6 (cell i j).reduced.inertProduct) ≤ outer.mixed ∧
    outer.mixed < min (outer.b - outer.a) (outer.c - outer.a) := by
  dsimp only
  have bound (w : Corners → ℤ)
      (hw : ∀ i < n, ∀ j < t, w (box g (u i) (u (i+1)) (v j) (v (j+1))) ≤
        (box g (u i) (u (i+1)) (v j) (v (j+1))).mixed) :
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range t,
        w (box g (u i) (u (i+1)) (v j) (v (j+1)))) ≤
        (box g (u 0) (u n) (v 0) (v t)).mixed := by
    apply le_trans _ (telescope (fun i j => g (u i) (v j)) n t).le
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hw i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  refine ⟨bound Corners.charge (fun i hi j hj => (grid_rectangle hg (hu i hi) (hv j hj)).2.2.2.1),
    bound (fun x => x.content * lcm 6 x.reduced.inertProduct)
      (fun i hi j hj => (grid_rectangle hg (hu i hi) (hv j hj)).2.2.2.2.2), ?_⟩
  have hrow : g (u n) (v 0) < g (u n) (v t) := hg.2.2.1 (u n) hv'
  have hcol : g (u 0) (v t) < g (u n) (v t) := hg.2.2.2.1 (v t) hu'
  dsimp [Corners.mixed,box]
  exact lt_min (by omega) (by omega)

/-- The four elementary squares have four independently computed gcds. -/
theorem four_local_charges {g : Grid ℤ} (hg : SortedRootGrid g) :
    (box g 0 1 0 1).charge + (box g 0 1 1 2).charge +
    (box g 1 2 0 1).charge + (box g 1 2 1 2).charge <
    min (g 0 2 - g 0 0) (g 2 0 - g 0 0) := by
  let idx (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  have inc : ∀ i < 2, idx i < idx (i+1) := by
    intro i hi
    interval_cases i <;> decide
  have h := partition_bounds hg idx idx 2 2 inc inc (by decide) (by decide)
  simpa [idx, Finset.sum_range_succ, add_assoc, box] using h.1.trans_lt h.2.2

#print axioms Corners.charge_dvd
#print axioms Corners.full_dvd
#print axioms grid_rectangle
#print axioms telescope
#print axioms partition_bounds
#print axioms four_local_charges

end OMA.SemiMagicCubes.WholeSquareLocalGapContent
