import WholeSquareHeronGlobalMenu

/-! Effective height cutoffs from differences of two actual Heron traces. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTraceGapHeight

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScale (ZTable)
open WholeSquareUnitaryScaleLocal (pair trace)
open WholeSquareRarityCornerProduct (Physical height height_attained root_square_lt_product product)
open WholeSquareHeronGlobalMenu (Square)

def gap (g : ZTable) (r c : I) : ℤ :=
  pair g r (first c)^3 - pair g r (second c)^3

/-- The order on trace labels reverses the order on their omitted columns. -/
theorem twice_gap (g : ZTable) (r c : I) :
    2 * gap g r c = trace (fun i j => g i j^3) r (third (second c)) -
      trace (fun i j => g i j^3) r (third (first c)) := by
  fin_cases c <;> simp [gap,trace,pair,first,second,third] <;> ring

private theorem three_terms (f : I → ℤ) (r : I) :
    f (first r) + f (second r) + f (third r) = ∑ i, f i := by
  rw [Fin.sum_univ_three]
  fin_cases r <;> simp [first,second,third] <;> ring

private theorem cube_mono : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem pair_envelope {m a b : ℤ} (ha : m ≤ a) (hb : m ≤ b) :
    m^3 * (a^3+b^3) ≤ (a*b)^3 + m^6 := by
  have t := mul_nonneg (sub_nonneg.mpr (cube_mono.monotone ha))
    (sub_nonneg.mpr (cube_mono.monotone hb))
  nlinarith only [t]

/-- Every rectangle covers the height after weighting by a lower bound on
the nine roots. The proof uses the complementary cell and the height row. -/
theorem weighted_height_cube {g : ZTable} {S m : ℤ} (h : Physical g S)
    (mp : 0 < m) (lower : ∀ i j, m ≤ g i j) (r c : I) :
    (m * height g)^3 < pair g r (first c)^3 + pair g r (second c)^3 := by
  let v (i j : I) := g i j ^ 3
  have rows (i : I) := (three_terms (v i) c).trans (h.rows i)
  have col := (three_terms (fun i => v i (third c)) r).trans (h.cols (third c))
  have corners : S + v (third r) (third c) =
      v (first r) (first c) + v (second r) (first c) +
      (v (first r) (second c) + v (second r) (second c)) := by
    linarith only [rows (first r),rows (second r),col]
  have low (i j : I) : m^3 ≤ v i j := cube_mono.monotone (lower i j)
  obtain ⟨i,j,hij⟩ := height_attained g
  have hi : height g^3 + 2*m^3 ≤ S := by
    rw [hij]
    have row := h.rows i
    rw [Fin.sum_univ_three] at row
    fin_cases j <;> dsimp [v] at low ⊢ <;> linarith only [row,low i 0,low i 1,low i 2]
  have cover : height g^3 + 3*m^3 ≤
      v (first r) (first c) + v (second r) (first c) +
      (v (first r) (second c) + v (second r) (second c)) := by
    linarith only [hi,corners,low (third r) (third c)]
  have scale := mul_le_mul_of_nonneg_left cover (pow_nonneg mp.le 3)
  dsimp [v] at scale
  unfold pair
  nlinarith only [scale,pow_pos mp 6,
    pair_envelope (lower (first r) (first c)) (lower (second r) (first c)),
    pair_envelope (lower (first r) (second c)) (lower (second r) (second c))]

/-- Both lower bounds retain the actual root-product spacing, even when
the two products coincide. -/
theorem gap_budgets {g : ZTable} {S m : ℤ} (h : Physical g S)
    (mp : 0 < m) (lower : ∀ i j, m ≤ g i j) (r c : I) :
    let b := pair g r (first c)
    let e := pair g r (second c)
    let q := b^2 + b*e + e^2
    (m * height g)^2 < q ∧ 3*(height g)^2+(b-e)^2 < q ∧
      |gap g r c| = |b-e| * q := by
  let b := pair g r (first c)
  let e := pair g r (second c)
  let q := b^2 + b*e + e^2
  change (m * height g)^2 < q ∧ 3*(height g)^2+(b-e)^2 < q ∧ _ = |b-e| * q
  have bp : 0 < b := mul_pos (h.pos _ _) (h.pos _ _)
  have ep : 0 < e := mul_pos (h.pos _ _) (h.pos _ _)
  have qp : 0 ≤ q := by dsimp [q]; positivity
  have zpos : 0 < height g := by obtain ⟨i,j,hi⟩ := height_attained g; rw [hi]; exact h.pos _ _
  have env : (m*height g)^3 < b^3+e^3 := weighted_height_cube h mp lower r c
  have env2 := pow_lt_pow_left₀ env (pow_nonneg (mul_pos mp zpos).le 3) (by decide : (2:ℕ) ≠ 0)
  have norm : (b^3+e^3)^2 ≤ q^3 := by
    dsimp [q]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have zrect : height g^2 < b*e := by
    obtain ⟨i,j,hi⟩ := height_attained g
    rw [hi]
    simpa only [product,b,e,pair,mul_assoc,mul_left_comm,mul_comm] using root_square_lt_product h i j r c
  refine ⟨cube_mono.lt_iff_lt.mp ?_, ?_, ?_⟩
  · have eq : ((m*height g)^2)^3 = ((m*height g)^3)^2 := by ring
    rw [eq]
    exact env2.trans_le norm
  · dsimp [q]
    nlinarith only [zrect]
  · have eq : gap g r c = (b-e)*q := by change b^3-e^3=(b-e)*(b^2+b*e+e^2); ring
    rw [eq,abs_mul,abs_of_nonneg qp]

theorem nonzero_gap_height {g : ZTable} {S m : ℤ} (h : Physical g S)
    (mp : 0 < m) (lower : ∀ i j, m ≤ g i j) (r c : I) (nz : gap g r c ≠ 0) :
    max ((m*height g)^2) (3*height g^2+
      (pair g r (first c)-pair g r (second c))^2) < |gap g r c| := by
  obtain ⟨a,b,t⟩ := gap_budgets h mp lower r c
  have d : 1 ≤ |pair g r (first c) - pair g r (second c)| := by
    have d0 : pair g r (first c) - pair g r (second c) ≠ 0 := by
      intro eq
      apply nz
      unfold gap
      rw [sub_eq_zero.mp eq,sub_self]
    have := abs_pos.mpr d0
    omega
  rw [t]
  exact (max_lt a b).trans_le (le_mul_of_one_le_left (le_trans (sq_nonneg _) a.le) d)

/-- For each chosen column pair, at least one of the three row pairs
has a nonzero signed gap. Positivity and distinct cells suffice. -/
theorem exists_nonzero_gap {g : ZTable} {S : ℤ} (h : Physical g S) (c : I) :
    ∃ r, gap g r c ≠ 0 := by
  by_contra! hz
  let j := first c
  let k := second c
  have pe (r : I) : pair g r j = pair g r k := cube_mono.injective (sub_eq_zero.mp (hz r))
  have h01 : g 0 j*g 1 j=g 0 k*g 1 k := pe 0
  have h02 : g 0 j*g 2 j=g 0 k*g 2 k := pe 1
  have h12 : g 1 j*g 2 j=g 1 k*g 2 k := pe 2
  have p := congrArg₂ (·*·) h01 h02
  have eq : g 0 j^2*(g 1 j*g 2 j)=g 0 k^2*(g 1 k*g 2 k) := by
    simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using p
  rw [h12] at eq
  have sq := mul_right_cancel₀ (mul_pos (h.pos 1 k) (h.pos 2 k)).ne' eq
  have roots : g 0 j = g 0 k := by
    have z : (g 0 j-g 0 k)*(g 0 j+g 0 k)=0 := by nlinarith only [sq]
    rcases mul_eq_zero.mp z with e|e
    · exact sub_eq_zero.mp e
    · linarith only [h.pos 0 j,h.pos 0 k,e]
  have ij := (h.distinct roots).2
  have ne : first c ≠ second c := by fin_cases c <;> decide
  exact ne ij

/-- An absolute cap on one nonzero gap per primitive grid yields an
effective integer bound for every entry, without a field or rank hypothesis. -/
theorem root_cutoff (g : Square) {K : ℕ} (covered : ∃ r c,
    gap g.val r c ≠ 0 ∧ |gap g.val r c| ≤ (K : ℤ)) (i j : I) :
    3*(g.val i j).toNat^2 < K := by
  obtain ⟨S,h⟩ := g.property.2
  obtain ⟨r,c,nz,cap⟩ := covered
  have key := nonzero_gap_height h (m:=1) (by decide) (fun i j => h.pos i j) r c nz
  have e := (le_max_right _ _).trans_lt key
  have bound := e.trans_le cap
  have small := pow_le_pow_left₀ (h.pos i j).le (WholeSquareRarityCornerProduct.root_le_height _ i j) 2
  have pos := sq_nonneg (pair g.val r (first c)-pair g.val r (second c))
  have goal : 3*(g.val i j)^2 < (K : ℤ) := by linarith only [small,pos,bound]
  zify
  simpa only [Int.toNat_of_nonneg (h.pos i j).le] using goal

theorem root_sqrt_cutoff (g : Square) {K : ℕ} (covered : ∃ r c,
    gap g.val r c ≠ 0 ∧ |gap g.val r c| ≤ (K : ℤ)) (i j : I) :
    (g.val i j).toNat ≤ ((K-1)/3).sqrt := by
  have t := root_cutoff g covered i j
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  omega

/-- Equivalence with an adaptive one-gap cap. The reverse implication uses
only the finite box of integer roots, with no external finiteness input. -/
theorem finite_iff_one_gap :
    Finite Square ↔ ∃ K : ℕ, ∀ g : Square, ∃ r c,
      gap g.val r c ≠ 0 ∧ |gap g.val r c| ≤ (K : ℤ) := by
  classical
  constructor
  · intro hf
    let _ := Fintype.ofFinite Square
    let F (g : Square) : ℕ := Finset.univ.sup (fun r : I => (gap g.val r 0).natAbs)
    refine ⟨Finset.univ.sup F,fun g => ?_⟩
    obtain ⟨_,h⟩ := g.property.2
    obtain ⟨r,nz⟩ := exists_nonzero_gap h 0
    refine ⟨r,0,nz,?_⟩
    have e : (gap g.val r 0).natAbs ≤ F g :=
      Finset.le_sup (f:=fun r : I => (gap g.val r 0).natAbs) (Finset.mem_univ r)
    have t := e.trans (Finset.le_sup (f:=F) (Finset.mem_univ g))
    rw [← Int.natCast_natAbs]
    exact_mod_cast t
  · rintro ⟨K,cap⟩
    have bound (g : Square) (i j : I) : (g.val i j).toNat < K := by
      have h := root_cutoff g (cap g) i j
      nlinarith only [h,Nat.le_mul_self (g.val i j).toNat]
    let code (g : Square) (i j : I) : Fin K := ⟨(g.val i j).toNat,bound g i j⟩
    apply Finite.of_injective code
    intro g h eq
    obtain ⟨_,gp⟩ := g.property.2
    obtain ⟨_,hp⟩ := h.property.2
    apply Subtype.ext
    funext i j
    have e : (g.val i j).toNat = (h.val i j).toNat :=
      congrArg Fin.val (congrFun (congrFun eq i) j)
    have := gp.pos i j
    have := hp.pos i j
    omega

#print axioms finite_iff_one_gap
#print axioms twice_gap
#print axioms weighted_height_cube
#print axioms gap_budgets
#print axioms exists_nonzero_gap
#print axioms nonzero_gap_height
#print axioms root_cutoff
#print axioms root_sqrt_cutoff

end OMA.SemiMagicCubes.WholeSquareHeronTraceGapHeight

