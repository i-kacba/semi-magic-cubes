import WholeSquareRootPhaseDimensionDifferences
import DeterminantCredit
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! Combine all compatible prime-power readings, including the ramified loss. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPhaseDimension

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi)
open WholeSquareRectangleDefectShape (gapGcd)

def rectangleDifference (g : Grid ℤ) (e : Cell) :=
  g (lo e.1) (hi e.2) * g (hi e.1) (lo e.2) -
  g (lo e.1) (lo e.2) * g (hi e.1) (hi e.2)

def transversalDifference (g : Grid ℤ) := rotatedProduct g - diagonalProduct g

def differenceProduct (g : Grid ℤ) :=
  (transversalDifference g)^2 * ∏ e : Cell, rectangleDifference g e

private theorem offset_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (i j : Fin 3) : (L : ℤ) ∣ g i j^3-g 0 0^3 := by
  apply dvd_neg.mp
  rw [neg_sub]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp
  simpa only [Int.cast_pow] using common_cube hg hL i j

theorem rectangle_ramified_credit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (e : Cell)
    (hphase : (rectangleDifference g e : ZMod L)=0) :
    (L : ℤ)^2 ∣ 3*rectangleDifference g e := by
  let i := lo e.1
  let k := hi e.1
  let j := lo e.2
  let l := hi e.2
  have eq : g i l^3+g k j^3=g i j^3+g k l^3 := by
    linarith only [hg.1.2.2.2.2 i j, hg.1.2.2.2.2 i l, hg.1.2.2.2.2 k j, hg.1.2.2.2.2 k l]
  have hc := rectangle_cube_gap (offset_dvd hg.1 hL i l) (offset_dvd hg.1 hL k j)
    (offset_dvd hg.1 hL i j) (offset_dvd hg.1 hL k l) eq
  exact lift_product_gap_ramified ((root_coprime hg hL i j).mul_right (root_coprime hg hL k l))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hphase) hc

theorem transversal_ramified_credit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (hphase : (transversalDifference g : ZMod L)=0) :
    (L : ℤ)^2 ∣ 3*transversalDifference g := by
  have o := offset_dvd hg.1 hL
  have hc := transversal_cube_gap (o 0 1) (o 1 2) (o 2 0) (o 0 0) (o 1 1) (o 2 2) (by
    linarith only [hg.1.2.2.2.2 0 1, hg.1.2.2.2.2 1 2, hg.1.2.2.2.2 2 0,
      hg.1.2.2.2.2 1 1, hg.1.2.2.2.2 2 2])
  have hQ := ((root_coprime hg hL 0 0).mul_right (root_coprime hg hL 1 1)).mul_right
    (root_coprime hg hL 2 2)
  exact lift_product_gap_ramified hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hphase) hc

/-- Only the rectangle and the fixed transversal readings of a local cyclic
phase chart are needed to concentrate its fourth power in one integer. -/
theorem local_fourth_credit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (f : Grid (ZMod 3))
    (hr : ∀ e, rectZero f e → (rectangleDifference g e : ZMod L)=0)
    (ht : diagonalPhase f = rotatedPhase f → (transversalDifference g : ZMod L)=0) :
    (L : ℤ)^4 ∣ 9*differenceProduct g := by
  rcases rectangles_or_transversal f with hc | ⟨_, ht'⟩
  · obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (show 1 < (rectZeros f).card by omega)
    have ca := rectangle_ramified_credit hg hL a (hr a (Finset.mem_filter.mp ha).2)
    have cb := rectangle_ramified_credit hg hL b (hr b (Finset.mem_filter.mp hb).2)
    have base : (L : ℤ)^4 ∣ 9*(rectangleDifference g a * rectangleDifference g b) := by
      rw [show (L : ℤ)^4 = (L : ℤ)^2*(L : ℤ)^2 by ring,
        show 9*(rectangleDifference g a * rectangleDifference g b) =
          (3*rectangleDifference g a)*(3*rectangleDifference g b) by ring]
      exact mul_dvd_mul ca cb
    have product := Finset.prod_dvd_prod_of_subset ({a,b} : Finset Cell) Finset.univ
      (rectangleDifference g) (Finset.subset_univ _)
    rw [Finset.prod_pair ne] at product
    apply base.trans
    unfold differenceProduct
    have h := mul_dvd_mul_left (9 * transversalDifference g ^ 2) product
    have scale : 9*(rectangleDifference g a * rectangleDifference g b) ∣
        (9 * transversalDifference g^2)*(rectangleDifference g a * rectangleDifference g b) := by
      rw [show (9 * transversalDifference g^2)*(rectangleDifference g a * rectangleDifference g b) =
        transversalDifference g^2*(9*(rectangleDifference g a * rectangleDifference g b)) by ring]
      exact dvd_mul_left _ _
    rw [← mul_assoc (9 : ℤ) (transversalDifference g^2)]
    exact scale.trans h
  · have base := pow_dvd_pow_of_dvd (transversal_ramified_credit hg hL (ht ht')) 2
    have h : (L : ℤ)^4 ∣ 9*transversalDifference g^2 := by
      rw [show (L : ℤ)^4 = ((L : ℤ)^2)^2 by ring,
        show 9*transversalDifference g^2 = (3*transversalDifference g)^2 by ring]
      exact base
    apply h.trans
    unfold differenceProduct
    rw [← mul_assoc]
    exact dvd_mul_right _ _

/-- Primewise phase charts with possibly different patterns give one
divisibility statement for their entire product. -/
theorem prime_cover {g : Grid ℤ} (hg : g ∈ candidates) {S : Finset ℕ}
    (prime : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ)
    (hL : ∀ p ∈ S, ((p ^ e p : ℕ) : ℤ) ∣ gapGcd g)
    (charts : ∀ p ∈ S, ∃ f : Grid (ZMod 3),
      (∀ a, rectZero f a → (rectangleDifference g a : ZMod (p^e p))=0) ∧
      (diagonalPhase f = rotatedPhase f → (transversalDifference g : ZMod (p^e p))=0)) :
    (∏ p ∈ S, (p : ℤ)^e p)^4 ∣ 9*differenceProduct g := by
  rw [← Finset.prod_pow]
  simp_rw [← pow_mul]
  apply DeterminantCredit.combine_primes (fun p => e p * 4) prime
  intro p hp
  obtain ⟨f,hr,ht⟩ := charts p hp
  simpa only [Nat.cast_pow, pow_mul] using local_fourth_credit hg (hL p hp) f hr ht


private theorem readings_of_chart {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (f : Grid (ZMod 3))
    (decode : Multiplicative (ZMod 3) →* (ZMod L)ˣ)
    (valid : ∀ i j, decode (Multiplicative.ofAdd (f i j)) = residuePhase hg hL (i,j)) :
    (∀ e, rectZero f e → (rectangleDifference g e : ZMod L)=0) ∧
    (diagonalPhase f = rotatedPhase f → (transversalDifference g : ZMod L)=0) := by
  let value (a : ZMod 3) : ZMod L := ↑(decode (Multiplicative.ofAdd a))
  let m : ZMod L := g 0 0
  have cell (i j : Fin 3) : (g i j : ZMod L) = value (f i j)*m := by
    have e : decode (Multiplicative.ofAdd (f i j)) * rootUnit hg hL (0,0) =
        rootUnit hg hL (i,j) := by
      rw [valid, residuePhase, div_mul_cancel]
    simpa only [Units.val_mul, coe_rootUnit] using
      (congrArg (fun u : (ZMod L)ˣ => (u : ZMod L)) e).symm
  have add (a b : ZMod 3) : value (a+b) = value a * value b := by
    change (↑(decode (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) : ZMod L) = _
    rw [map_mul, Units.val_mul]
  constructor
  · intro e h
    have hv := congrArg value h
    change value (_ + _) = value (_ + _) at hv
    simp only [add] at hv
    simp only [rectangleDifference, Int.cast_sub, Int.cast_mul, cell]
    linear_combination -m^2*hv
  · intro h
    have hv := congrArg value h
    change value (f 0 0+f 1 1+f 2 2) = value (f 0 1+f 1 2+f 2 0) at hv
    simp only [add] at hv
    simp only [transversalDifference, diagonalProduct, rotatedProduct, Int.cast_sub,
      Int.cast_mul, cell]
    linear_combination -m^3*hv

private theorem cyclic_phase_group {g : Grid ℤ} (hg : g ∈ candidates) {p n : ℕ}
    (hp : p.Prime) (hL : ((p^n : ℕ) : ℤ) ∣ gapGcd g) : IsCyclic (phaseGroup hg hL) := by
  by_cases hp2 : p = 2
  · subst p
    have hcard : ∃ j, Nat.card (ZMod (2^n))ˣ = 2^j := by
      let : NeZero (2^n) := ⟨pow_ne_zero _ (by decide)⟩
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      cases n with
      | zero => exact ⟨0, by simp⟩
      | succ k => exact ⟨k, by rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp⟩
    obtain ⟨j,hj⟩ := hcard
    have trivial (u : phaseGroup hg hL) : u=1 := by
      apply Subtype.ext
      change u.val=1
      have h := (orderOf_dvd_iff_pow_eq_one).mpr (show u.val^3=1 from
        congrArg Subtype.val (phaseGroup_cube hg hL u))
      have d := orderOf_dvd_natCard u.val
      rw [hj] at d
      have cop : Nat.Coprime 3 (2^j) := (show Nat.Coprime 3 2 by decide).pow_right _
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop h d)
    let : Subsingleton (phaseGroup hg hL) := ⟨fun u v => (trivial u).trans (trivial v).symm⟩
    infer_instance
  · let : IsCyclic (ZMod (p^n))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 n
    infer_instance

/-- All prime-power reductions have a ternary chart, including the trivial
two-power chart and the ramified three-power chart. -/
theorem prime_power_chart {g : Grid ℤ} (hg : g ∈ candidates) {p n : ℕ}
    (hp : p.Prime) (hL : ((p^n : ℕ) : ℤ) ∣ gapGcd g) :
    ∃ (f : Grid (ZMod 3)) (decode : Multiplicative (ZMod 3) →* (ZMod (p^n))ˣ),
      ∀ i j, decode (Multiplicative.ofAdd (f i j)) = residuePhase hg hL (i,j) := by
  let : IsCyclic (phaseGroup hg hL) := cyclic_phase_group hg hp hL
  let H := phaseGroup hg hL
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := H)
  have hc : Nat.card H ∣ 3 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hw]
    exact orderOf_dvd_iff_pow_eq_one.mpr (phaseGroup_cube hg hL w)
  let cast := ZMod.castHom hc (ZMod (Nat.card H))
  let iso := zmodCyclicMulEquiv (inferInstance : IsCyclic H)
  let lift : Multiplicative (ZMod 3) →* H :=
    iso.toMonoidHom.comp cast.toAddMonoidHom.toMultiplicative
  have surj : Function.Surjective lift := iso.surjective.comp (ZMod.castHom_surjective hc)
  let element (i j : Fin 3) : H :=
    ⟨residuePhase hg hL (i,j), Subgroup.subset_closure (Set.mem_range_self (i,j))⟩
  choose v hv using fun i j => surj (element i j)
  exact ⟨fun i j => (v i j).toAdd, (phaseGroup hg hL).subtype.comp lift,
    fun i j => congrArg Subtype.val (hv i j)⟩

/-- The budget applies to every positive common divisor, at any phase rank. -/
theorem common_divisor_credit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hpos : L ≠ 0) (hL : (L : ℤ) ∣ gapGcd g) :
    (L : ℤ)^4 ∣ 9*differenceProduct g := by
  have parts (p : ℕ) : ((p^L.factorization p : ℕ) : ℤ) ∣ gapGcd g :=
    (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd L p)).trans hL
  have hc := prime_cover hg (S := L.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    L.factorization (fun p _ => parts p) (by
      intro p hp
      obtain ⟨f, decode, valid⟩ := prime_power_chart hg (Nat.prime_of_mem_primeFactors hp) (parts p)
      exact ⟨f, readings_of_chart hg (parts p) f decode valid⟩)
  have prod : (∏ p ∈ L.primeFactors, (p : ℤ)^L.factorization p) = (L : ℤ) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hpos)
  rwa [prod] at hc


private def rectangleStep (g : Grid ℤ) (i k j l : Fin 3) :=
  g i l * g k j - g i j * g k l

private def cubeWidth (g : Grid ℤ) := g 2 2^3-g 0 0^3

private def productScale (g : Grid ℤ) := 3*g 0 0^4

private theorem bounds {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g 0 0 ≤ g i j ∧ g i j ≤ g 2 2 :=
  ⟨((hg.2.2.2.1 0).monotone (by omega)).trans ((hg.2.2.1 i).monotone (by omega)),
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))⟩

private theorem rectangle_width {g : Grid ℤ} (hg : SortedRootGrid g) {i k j l : Fin 3}
    (hik : i < k) (hjl : j < l) :
    0 < rectangleStep g i k j l ∧
      productScale g * rectangleStep g i k j l ≤ cubeWidth g^2 := by
  let a := g i j
  let b := g i l
  let c := g k j
  let d := g k l
  let m := g 0 0
  let P := b*c
  let Q := a*d
  let N := P^2+P*Q+Q^2
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have mpos : 0 < m := hg.2.1 0 0
  have Pmin : m^2 ≤ P := by
    rw [pow_two]
    exact mul_le_mul (bounds hg i l).1 (bounds hg k j).1 mpos.le (hg.2.1 i l).le
  have Qmin : m^2 ≤ Q := by
    rw [pow_two]
    exact mul_le_mul (bounds hg i j).1 (bounds hg k l).1 mpos.le (hg.2.1 i j).le
  have pp : 0 ≤ P := (sq_nonneg m).trans Pmin
  have qp : 0 ≤ Q := (sq_nonneg m).trans Qmin
  have nn : productScale g ≤ N := by
    have q₁ := mul_le_mul Pmin Pmin (sq_nonneg m) pp
    have q₂ := mul_le_mul Pmin Qmin (sq_nonneg m) pp
    have q₃ := mul_le_mul Qmin Qmin (sq_nonneg m) qp
    dsimp [productScale, N]
    change 3*m^4 ≤ P^2+P*Q+Q^2
    nlinarith only [q₁,q₂,q₃]
  have np : 0 < N := by
    apply lt_of_lt_of_le _ nn
    change 0 < 3*m^4
    positivity
  have rect : a^3+d^3=b^3+c^3 := by
    dsimp [a,b,c,d]
    linarith only [hg.2.2.2.2 i j, hg.2.2.2.2 i l, hg.2.2.2.2 k j, hg.2.2.2.2 k l]
  have eq : (P-Q)*N=(b^3-a^3)*(c^3-a^3) := by
    dsimp [N,P,Q]
    linear_combination -a^3*rect
  have pb : 0 < b^3-a^3 := sub_pos.mpr (mono (hg.2.2.1 i hjl))
  have pc : 0 < c^3-a^3 := sub_pos.mpr (mono (hg.2.2.2.1 j hik))
  have dpos : 0 < P-Q := by
    apply (mul_pos_iff_of_pos_right np).mp
    rw [eq]
    exact mul_pos pb pc
  refine ⟨dpos, ?_⟩
  have bw : b^3-a^3 ≤ cubeWidth g :=
    sub_le_sub (mono.monotone (bounds hg i l).2) (mono.monotone (bounds hg i j).1)
  have cw : c^3-a^3 ≤ cubeWidth g :=
    sub_le_sub (mono.monotone (bounds hg k j).2) (mono.monotone (bounds hg i j).1)
  change productScale g * (P-Q) ≤ cubeWidth g^2
  calc
    _ ≤ N*(P-Q) := mul_le_mul_of_nonneg_right nn dpos.le
    _ = _ := mul_comm _ _ |>.trans eq
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul bw cw pc.le (pb.le.trans bw)

private theorem all_rect_width {g : Grid ℤ} (hg : SortedRootGrid g) (e : Cell) :
    0 < rectangleDifference g e ∧
      productScale g * rectangleDifference g e ≤ cubeWidth g^2 := by
  have order (i : Fin 3) : lo i < hi i := by fin_cases i <;> decide
  exact rectangle_width hg (order e.1) (order e.2)

private theorem transversal_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    productScale g * transversalDifference g ≤ 2*g 2 2 * cubeWidth g^2 := by
  have h₁ := rectangle_width hg (i:=0) (k:=1) (j:=0) (l:=1) (by decide) (by decide)
  have h₂ := rectangle_width hg (i:=1) (k:=2) (j:=0) (l:=2) (by decide) (by decide)
  let B := productScale g
  let W := cubeWidth g^2
  calc
    B * transversalDifference g =
        g 2 2 * (B * rectangleStep g 0 1 0 1) + g 0 1 * (B * rectangleStep g 1 2 0 2) := by
      unfold transversalDifference rotatedProduct diagonalProduct rectangleStep
      ring
    _ ≤ g 2 2 * W + g 0 1 * W :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.2 (hg.2.1 2 2).le)
        (mul_le_mul_of_nonneg_left h₂.2 (hg.2.1 0 1).le)
    _ ≤ 2 * g 2 2 * W := by
      have h := mul_le_mul_of_nonneg_right (bounds hg 0 1).2 (sq_nonneg (cubeWidth g))
      change g 0 1 * W ≤ g 2 2 * W at h
      linarith only [h, show 2*g 2 2*W = (g 2 2*W)+(g 2 2*W) by ring]

/-- Every gap modulus obeys a height bound that is useful when the nine roots
lie in a short interval. -/
theorem width_bound {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hpos : L ≠ 0) (hL : (L : ℤ) ∣ gapGcd g) :
    (3*g 0 0^4)^11 * (L : ℤ)^4 ≤ 36*(g 2 2)^2*(g 2 2^3-g 0 0^3)^22 := by
  let B := productScale g
  let C := cubeWidth g
  let T := transversalDifference g
  have Bpos : 0 < B := by
    dsimp [B,productScale]
    have h := hg.1.2.1 0 0
    positivity
  have Tpos : 0 < T := sub_pos.mpr (transversal_strict hg.1)
  have rpos (e : Cell) := (all_rect_width hg.1 e).1
  have prodpos : 0 < ∏ e : Cell, rectangleDifference g e :=
    Finset.prod_pos (fun e _ => rpos e)
  have dpos : 0 < 9*differenceProduct g := by
    change 0 < 9*(T^2*(∏ e : Cell, rectangleDifference g e))
    positivity
  have hd := Int.le_of_dvd dpos (common_divisor_credit hg hpos hL)
  have rbound : (∏ e : Cell, B*rectangleDifference g e) ≤ (C^2)^9 := by
    have h := Finset.prod_le_prod
      (s := (Finset.univ : Finset Cell))
      (fun e _ => (mul_pos Bpos (rpos e)).le)
      (fun e _ => (all_rect_width hg.1 e).2)
    have count : (Finset.univ : Finset Cell).card = 9 := by decide
    simpa only [Finset.prod_const, count] using h
  have tbound : (B*T)^2 ≤ (2*g 2 2*C^2)^2 :=
    pow_le_pow_left₀ (mul_pos Bpos Tpos).le (transversal_width hg.1) _
  have pr : B^11*differenceProduct g = (B*T)^2*(∏ e : Cell, B*rectangleDifference g e) := by
    rw [Finset.prod_mul_distrib]
    have count : (Finset.univ : Finset Cell).card = 9 := by decide
    rw [Finset.prod_const, count]
    change B^11*(T^2*(∏ e : Cell, rectangleDifference g e)) =
      (B*T)^2*(B^9*(∏ e : Cell, rectangleDifference g e))
    ring
  change B^11 * (L : ℤ)^4 ≤ 36*(g 2 2)^2*C^22
  calc
    _ ≤ B^11*(9*differenceProduct g) := mul_le_mul_of_nonneg_left hd (pow_nonneg Bpos.le _)
    _ = 9*((B*T)^2*(∏ e : Cell, B*rectangleDifference g e)) := by rw [← pr]; ring
    _ ≤ 9*((2*g 2 2*C^2)^2*(C^2)^9) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul tbound rbound (Finset.prod_nonneg fun e _ => (mul_pos Bpos (rpos e)).le)
        (sq_nonneg _)
    _ = _ := by ring

#print axioms width_bound

#print axioms prime_power_chart
#print axioms common_divisor_credit

#print axioms rectangle_ramified_credit
#print axioms transversal_ramified_credit
#print axioms local_fourth_credit
#print axioms prime_cover

end OMA.SemiMagicCubes.WholeSquareRootPhaseDimension

