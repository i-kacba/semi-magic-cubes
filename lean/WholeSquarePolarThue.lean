import WholeSquareTransversalWidths
import WholeSquareExactPolar
import WholeSquarePolarCrossCode
import ThreeRationalTranslates

/-! Effective completion from a marked primitive line and a small normalized transversal. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarThue

open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquarePhysicalScale
open WholeSquareArrangementCross WholeSquareSingleLineHeight WholeSquareAdaptiveLineRadical
open WholeSquareTransversalWidths WholeSquarePolarHeight WholeSquareExactPolar
open WholeSquareTwoShiftEffectivity

theorem row_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    0 < (rowRoot g i j : ℤ) := by
  let L := rowLine hg i
  have p := hg.2.1 i j
  change 0<g L.r j at p
  rw [L.eq] at p
  exact pos_of_mul_pos_right p L.pos.le

theorem row_mono {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    StrictMono (fun j => (rowRoot g i j : ℤ)) := by
  let L := rowLine hg i
  intro j l h
  have p := hg.2.2.1 i h
  change g L.r j < g L.r l at p
  rwa [L.eq,L.eq,mul_lt_mul_iff_right₀ L.pos] at p

def numerator {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : I) :=
  (root g (rowLine hg i).d k j).num

def denominator {g : Grid ℤ} (hg : SortedRootGrid g) (i k : I) :=
  width g (rowLine hg i).d k

private theorem denominator_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i k : I) :
    0 < denominator hg i k := (root g _ k 0).den_pos

private theorem numerator_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : I) :
    0 < numerator hg i k j :=
  Rat.num_pos.mpr (div_pos (by exact_mod_cast hg.2.1 k j) (by exact_mod_cast (rowLine hg i).pos))

/-- The numerators of a translated row are a common multiple of its primitive roots.
The multiplier and denominator are the reduced ratio of the two row contents. -/
theorem row_fraction {g : Grid ℤ} (hg : SortedRootGrid g) (i k : I) :
    ∃ s : ℕ, 0<s ∧ s.Coprime (denominator hg i k) ∧
      rowScale g i = (rowScale g i).gcd (rowScale g k) * denominator hg i k ∧
      rowScale g k = (rowScale g i).gcd (rowScale g k) * s ∧
      ∀ j, numerator hg i k j = (s:ℤ)*rowRoot g k j := by
  let L := rowLine hg i
  let w := denominator hg i k
  let n := numerator hg i k
  have wp : 0 < (w:ℤ) := by exact_mod_cast denominator_pos hg i k
  obtain ⟨q,_,dq⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (g k 0) L.pos.ne'
  change L.d = q*(w:ℤ) at dq
  have qp : 0<q := pos_of_mul_pos_left (dq ▸ L.pos) wp.le
  have cell (j : I) : g k j = q*n j := by
    have e := raw_step hg L k j
    change g k j*(w:ℤ) = L.d*n j at e
    rw [dq] at e
    apply mul_right_cancel₀ wp.ne'
    linear_combination e
  let s := lineContent (fun j => (n j).natAbs)
  have s0 : s ∣ (n 0).natAbs := Nat.gcd_dvd_left ..
  have sp : 0<s := Nat.pos_of_dvd_of_pos s0 (Int.natAbs_pos.mpr (numerator_pos hg i k 0).ne')
  have sc : s.Coprime w := (root g L.d k 0).reduced.coprime_dvd_left s0
  have a : rowScale g i = q.natAbs*w := by
    have e := congrArg Int.natAbs dq
    change (↑(rowScale g i) : ℤ).natAbs = (q*(w:ℤ)).natAbs at e
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using e
  have b : rowScale g k = q.natAbs*s := by
    change Nat.gcd (g k 0).natAbs (Nat.gcd (g k 1).natAbs (g k 2).natAbs) = _
    simp only [cell,Int.natAbs_mul,Nat.gcd_mul_left]
    rfl
  have c : (rowScale g i).gcd (rowScale g k) = q.natAbs := by
    rw [a,b,Nat.gcd_mul_left,sc.symm.gcd_eq_one,mul_one]
  refine ⟨s,sp,sc,c ▸ a,c ▸ b,fun j => ?_⟩
  let M := rowLine hg k
  have e := (M.eq j).symm.trans (cell j)
  change (rowScale g k:ℤ)*(rowRoot g k j:ℤ)=q*n j at e
  rw [b,Nat.cast_mul,Int.natAbs_of_nonneg qp.le,mul_assoc] at e
  exact (mul_left_cancel₀ qp.ne' e).symm

theorem numerator_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : I) :
    (numerator hg i k l)^3-(numerator hg i k j)^3 =
    ((rowRoot g i l:ℤ)^3-(rowRoot g i j:ℤ)^3)*(denominator hg i k:ℤ)^3 := by
  let L := rowLine hg i
  let w := denominator hg i k
  have recover (t : I) : root g L.d k t*(w:ℚ) = (numerator hg i k t:ℚ) := by
    have e := Rat.mul_den_eq_num (root g L.d k t)
    rw [same_width hg L] at e
    exact e
  apply Int.cast_injective (α:=ℚ)
  push_cast
  change _=((L.a l:ℚ)^3-(L.a j:ℚ)^3)*(w:ℚ)^3
  rw [←recover l,←recover j,mul_pow,mul_pow,←sub_mul]
  congr 1
  have a := cubed_gap hg L k l
  have b := cubed_gap hg L k j
  push_cast at a b
  linear_combination a-b

theorem multiplier_le {g : Grid ℤ} (hg : SortedRootGrid g) (i k : I)
    {s : ℕ} (co : s.Coprime (denominator hg i k))
    (fac : ∀ j, numerator hg i k j = (s:ℤ)*rowRoot g k j) :
    s ≤ rowHeight g i := by
  let A := (rowHeight g i:ℤ)^3-(rowRoot g i 0:ℤ)^3
  have ap : 0 < A := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
    (row_mono hg i (by decide : (0:I)<2)))
  have gap := numerator_gap hg i k 0 2
  rw [fac 2,fac 0,mul_pow,mul_pow,←mul_sub] at gap
  have h : (s:ℤ)^3 ∣ A*(denominator hg i k:ℤ)^3 := ⟨_,gap.symm⟩
  have is : IsCoprime (s:ℤ) (denominator hg i k:ℤ) := co.isCoprime
  have sd := (is.pow_left (m:=3)).pow_right.dvd_of_dvd_mul_right h
  have le := Int.le_of_dvd ap sd
  have top : A ≤ (rowHeight g i:ℤ)^3 :=
    sub_le_self _ (pow_nonneg (row_pos hg i 0).le 3)
  exact_mod_cast (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp (le.trans top)

private theorem crossing_pos {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i j : I) : 0 < crossGcd g i j := by
  have h := cell_factors hg pr i j
  exact Nat.pos_of_mul_pos_left (h ▸ Int.natAbs_pos.mpr (hg.2.1 i j).ne')

private theorem crossing_le_transversal {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (σ : Equiv.Perm I) (k : I) : (crossGcd g k (σ k):ℤ) ≤ normalized g σ := by
  have sp : ∀ i, 0 < (shared hg i:ℤ) := fun i =>
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (root g _ _ 0).den_pos)
  have tp : ∀ j, 0 < (shared (AxialSearch.transpose_grid hg) j:ℤ) := by
    intro j
    apply Nat.cast_pos.mpr
    apply Nat.gcd_pos_of_pos_left
    exact Rat.den_pos _
  have pp : 0 < sharedProduct hg :=
    mul_pos (Finset.prod_pos (fun i _ => sp i)) (Finset.prod_pos (fun j _ => tp j))
  rw [transversal_exact hg pr σ]
  have cp (i : I) : 0 < (crossGcd g i (σ i):ℤ) := by exact_mod_cast crossing_pos hg pr i (σ i)
  have prodp : 0 < ∏ i, (crossGcd g i (σ i):ℤ) := Finset.prod_pos (fun i _ => cp i)
  have d : (crossGcd g k (σ k):ℤ) ∣ ∏ i, (crossGcd g i (σ i):ℤ) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  exact Int.le_of_dvd (mul_pos pp prodp) (d.trans (dvd_mul_left _ _))

/-- Only one residual factor per translated row is used. -/
theorem numerator_bound {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i k j : I) {X K : ℕ} (hx : rowHeight g i ≤ X) (hc : crossGcd g k j ≤ K) :
    numerator hg i k j ≤ (X:ℤ)^2*K := by
  obtain ⟨s,_,co,_,_,fac⟩ := row_fraction hg i k
  have hs := (multiplier_le hg i k co fac).trans hx
  have he := (column_content_le_height hg pr i j).trans hx
  rw [fac j,(cell_reconstruction hg pr k j).2.1]
  change _ ≤ (X:ℤ)^2*K
  rw [Nat.cast_mul]
  exact_mod_cast (show s*(colScale g j*crossGcd g k j)≤ X^2*K by
    rw [pow_two,mul_assoc]
    exact Nat.mul_le_mul hs (Nat.mul_le_mul he hc))

/-- Positive-index marked numerators give an elementary bound by using the root to their left. -/
theorem width_of_nonfirst_numerator {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : I) (hj : j ≠ 0) :
    (denominator hg i k:ℤ) < numerator hg i k j := by
  have j0 : (0:I)<j := Fin.pos_iff_ne_zero.mpr hj
  let A := (rowRoot g i j:ℤ)^3-(rowRoot g i 0:ℤ)^3
  have ap : 0<A := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (row_mono hg i j0))
  have step := numerator_gap hg i k 0 j
  have wp : 0 ≤ (denominator hg i k:ℤ) := by positivity
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
  calc
    _ ≤ A*(denominator hg i k:ℤ)^3 := le_mul_of_one_le_left (pow_nonneg wp 3) (by omega)
    _ < _ := by
      rw [←step]
      exact sub_lt_self _ (pow_pos (numerator_pos hg i k 0) 3)

/-- A certified effective bound for the positive denominator in a binomial cubic Thue equation.
The function is an explicit input. No rational-point finiteness input is used. -/
def ThueBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (D M : ℕ) (u v m : ℤ), 0 < D → (∀ d : ℤ, d^3 ≠ (D:ℤ)) → 0 < v →
    0 < m → m ≤ (M:ℤ) → u^3-(D:ℤ)*v^3 = m^3 → v ≤ (B D M:ℤ)

/-- Integer majorant for Bugeaud–Győry, Theorem 3, equation (3.3), at degree three. -/
def bugeaudGyoryBound (D M : ℕ) : ℕ :=
  3^(3^108 * (max 3 D)^9 * (3*max 3 M))

private theorem noncube_gap {a b : ℤ} (ap : 0<a) (ab : a<b) (d : ℤ) :
    d^3 ≠ b^3-a^3 := by
  intro e
  have dp : 0<d := by
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [zero_pow (by decide : (3:ℕ)≠0),e]
    exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) ab)
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) (a:ℚ) (d:ℚ) (b:ℚ)
    (by exact_mod_cast ap.ne') (by exact_mod_cast dp.ne') (by exact_mod_cast (ap.trans ab).ne')
    (by exact_mod_cast (show a^3+d^3=b^3 by linarith))

def thueMenuBound (B : ℕ → ℕ → ℕ) (X K : ℕ) : ℕ :=
  max (X^2*K) ((Finset.range (X^3+1)).sup (fun D => B D (X^2*K)))

theorem width_of_crossing {B : ℕ → ℕ → ℕ} (thue : ThueBound B)
    {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i k j : I) {X K : ℕ} (hx : rowHeight g i ≤ X) (hc : crossGcd g k j ≤ K) :
    denominator hg i k ≤ thueMenuBound B X K := by
  have h := numerator_bound hg pr i k j hx hc
  by_cases hj : j=0
  · subst j
    let A := (rowHeight g i:ℤ)^3-(rowRoot g i 0:ℤ)^3
    have ab : (rowRoot g i 0:ℤ)<rowHeight g i := row_mono hg i (by decide : (0:I)<2)
    have ap : 0 < A := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) ab)
    have a_cast : (A.toNat:ℤ)=A := Int.toNat_of_nonneg ap.le
    have cap : A ≤ (X:ℤ)^3 :=
      (sub_le_self _ (pow_nonneg (row_pos hg i 0).le 3)).trans
        (pow_le_pow_left₀ (row_pos hg i 2).le (by exact_mod_cast hx) 3)
    have menu : A.toNat ∈ Finset.range (X^3+1) := by
      apply Finset.mem_range.mpr
      have bb : A.toNat ≤ X^3 := by exact_mod_cast (a_cast ▸ cap : (A.toNat:ℤ)≤(X:ℤ)^3)
      omega
    have e : (numerator hg i k 2)^3-(A.toNat:ℤ)*(denominator hg i k:ℤ)^3 =
        (numerator hg i k 0)^3 := by
      rw [a_cast]
      linear_combination numerator_gap hg i k 0 2
    have bound := thue A.toNat (X^2*K) _ _ _ (by exact_mod_cast (a_cast ▸ ap : (0:ℤ)<A.toNat))
      (by rw [a_cast]; exact noncube_gap (row_pos hg i 0) ab)
      (by exact_mod_cast denominator_pos hg i k) (numerator_pos hg i k 0) (by exact_mod_cast h) e
    exact (Int.ofNat_le.mp bound).trans
      ((Finset.le_sup (f:=fun D => B D (X^2*K)) menu).trans (le_max_right ..))
  · have w := (width_of_nonfirst_numerator hg i k j hj).le.trans h
    exact (show denominator hg i k ≤ X^2*K by exact_mod_cast w).trans (le_max_left ..)

private theorem height_of_widths {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i : I) {X S : ℕ} (hx : rowHeight g i ≤ X)
    (hl : denominator hg i (leftCol i) ≤ S) (hr : denominator hg i (rightCol i) ≤ S) :
    g 2 2 < (X:ℤ)^2*S^3 := by
  have ht (k : I) (h : denominator hg i k ≤ S) :
      (start g (rowLine hg i).d k).den ≤ S^3 := by
    rw [start,Rat.den_pow]
    exact Nat.pow_le_pow_left h 3
  have cap : (rowLine hg i).a 2 ≤ (X:ℤ) := Int.ofNat_le.mpr hx
  exact height_of_two_start_denominators hg pr (rowLine hg i) cap
    (ht _ hl) (ht _ hr)

/-- Each translated row needs one bounded residual. The columns may coincide. -/
theorem height_of_crossings {B : ℕ → ℕ → ℕ} (thue : ThueBound B)
    {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i : I) {X K : ℕ}
    (hx : rowHeight g i ≤ X) (cap : ∀ k, k≠i → ∃ j, crossGcd g k j ≤ K) :
    g 2 2 < (X:ℤ)^2*(thueMenuBound B X K:ℤ)^3 := by
  have w (k : I) (h : k≠i) : denominator hg i k ≤ thueMenuBound B X K := by
    obtain ⟨j,hj⟩ := cap k h
    exact width_of_crossing thue hg pr i k j hx hj
  exact height_of_widths hg pr i hx (w _ (by fin_cases i <;> decide))
    (w _ (by fin_cases i <;> decide))

theorem height_of_transversal {B : ℕ → ℕ → ℕ} (thue : ThueBound B)
    {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i : I) (σ : Equiv.Perm I) {X K : ℕ}
    (hx : rowHeight g i ≤ X) (hk : normalized g σ ≤ K) :
    g 2 2 < (X:ℤ)^2*(thueMenuBound B X K:ℤ)^3 := by
  exact height_of_crossings thue hg pr i hx
    (fun k _ => ⟨σ k,Int.ofNat_le.mp ((crossing_le_transversal hg pr σ k).trans hk)⟩)

/-- Pair both translated rows with a nonfirst column to avoid the Thue step. -/
theorem elementary_height_of_transversal {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i : I) (σ : Equiv.Perm I) {X K : ℕ} (h0 : σ i=0)
    (hx : rowHeight g i ≤ X) (hk : normalized g σ ≤ K) :
    g 2 2 < (X:ℤ)^2*((X:ℤ)^2*K)^3 := by
  have width_cap (k : I) (ki : k≠i) : denominator hg i k ≤ X^2*K := by
    have sj : σ k≠0 := by
      intro e
      exact ki (σ.injective (e.trans h0.symm))
    have cap : crossGcd g k (σ k) ≤ K :=
      Int.ofNat_le.mp ((crossing_le_transversal hg pr σ k).trans hk)
    have w := (width_of_nonfirst_numerator hg i k (σ k) sj).le.trans
      (numerator_bound hg pr i k (σ k) hx cap)
    exact_mod_cast w
  have l : leftCol i ≠ i := by fin_cases i <;> decide
  have r : rightCol i ≠ i := by fin_cases i <;> decide
  exact_mod_cast height_of_widths hg pr i hx (width_cap _ l) (width_cap _ r)

#print axioms row_fraction
#print axioms numerator_gap
#print axioms multiplier_le
#print axioms numerator_bound
#print axioms width_of_nonfirst_numerator
#print axioms width_of_crossing
#print axioms height_of_crossings
#print axioms height_of_transversal
#print axioms elementary_height_of_transversal

end OMA.SemiMagicCubes.WholeSquarePolarThue
