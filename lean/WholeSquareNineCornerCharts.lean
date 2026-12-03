import WholeSquareEllipticDenominatorGcd
import WholeSquareRectangleCoprime

/-! The nine overlapping corner normalizations of one primitive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareNineCornerCharts

open ResearchClaims PrimitiveRoots
open WholeSquareLocalGapContent (Corners)
open WholeSquareEllipticDenominatorGcd (center_den_lcms center_gcd_product)

open scoped BigOperators

abbrev I := Fin 3

def pairIndex (i : I) : I := ![2,1,0] i

def left (i : I) : I := (indexPair (pairIndex i)).1

def right (i : I) : I := (indexPair (pairIndex i)).2

private theorem pair_cover (i x : I) : x ≠ i ↔ x = left i ∨ x = right i := by
  fin_cases i <;> fin_cases x <;> decide

private theorem left_ne (i : I) : left i ≠ i := (pair_cover i _).mpr (Or.inl rfl)
private theorem right_ne (i : I) : right i ≠ i := (pair_cover i _).mpr (Or.inr rfl)

private theorem pairIndex_inj : Function.Injective pairIndex := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def scale (g : Grid ℤ) (i j : I) : ℕ :=
  (g (left i) (left j)).natAbs.gcd ((g (left i) (right j)).natAbs.gcd
    ((g (right i) (left j)).natAbs.gcd (g (right i) (right j)).natAbs))

theorem scale_dvd_iff (g : Grid ℤ) (i j : I) (d : ℕ) :
    d ∣ scale g i j ↔ ∀ r c, r ≠ i → c ≠ j → (d:ℤ) ∣ g r c := by
  simp only [scale,Nat.dvd_gcd_iff,←Int.ofNat_dvd_left]
  constructor
  · rintro ⟨a,b,c,d⟩ r s hr hs
    rcases (pair_cover i r).mp hr with h|h <;> subst r <;>
      rcases (pair_cover j s).mp hs with h|h <;> subst s
    · exact a
    · exact b
    · exact c
    · exact d
  · intro h
    exact ⟨h _ _ (left_ne i) (left_ne j),h _ _ (left_ne i) (right_ne j),
      h _ _ (right_ne i) (left_ne j),h _ _ (right_ne i) (right_ne j)⟩

private theorem same_content (g : Grid ℤ) (i j : I) :
    ((scale g i j : ℕ):ℤ) =
      (WholeSquareRectangleCoprime.corners g (pairIndex i) (pairIndex j)).content := by
  simp [scale,WholeSquareRectangleCoprime.corners,WholeSquareLocalGapContent.box,
    Corners.content,left,right,Int.gcd,Nat.gcd_assoc]

theorem scale_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) : 0 < scale g i j := by
  have h := WholeSquareLocalGapContent.Corners.content_pos
    (x:=WholeSquareRectangleCoprime.corners g (pairIndex i) (pairIndex j))
    (hg.2.1 (left i) (left j))
  rw [←same_content] at h
  exact_mod_cast h

def rowBand (g : Grid ℤ) (i : I) : ℕ :=
  (scale g i 0).gcd ((scale g i 1).gcd (scale g i 2))

def colBand (g : Grid ℤ) (j : I) : ℕ :=
  rowBand (fun r c => g c r) j

theorem rowBand_iff (g : Grid ℤ) (i : I) (d : ℕ) :
    d ∣ rowBand g i ↔ ∀ r c, r ≠ i → (d:ℤ) ∣ g r c := by
  simp only [rowBand,Nat.dvd_gcd_iff,scale_dvd_iff]
  constructor
  · rintro ⟨a,b,_⟩ r c hr
    by_cases h : c = 0
    · subst c
      exact b r 0 hr (by decide)
    · exact a r c hr h
  · intro h
    exact ⟨fun r c hr _ => h r c hr,fun r c hr _ => h r c hr,
      fun r c hr _ => h r c hr⟩

theorem colBand_iff (g : Grid ℤ) (j : I) (d : ℕ) :
    d ∣ colBand g j ↔ ∀ r c, c ≠ j → (d:ℤ) ∣ g r c := by
  rw [colBand,rowBand_iff]
  exact ⟨fun h r c hr => h c r hr,fun h r c hr => h c r hr⟩

/-- Two distinct charts on one row share exactly the content of both
complete complementary rows. This works at every prime power. -/
theorem row_intersection (g : Grid ℤ) (i : I) {j l : I} (ne : j ≠ l) :
    (scale g i j).gcd (scale g i l) = rowBand g i := by
  apply Nat.dvd_antisymm
  · apply (rowBand_iff ..).mpr
    intro r c hr
    by_cases hc : c = j
    · exact (scale_dvd_iff ..).mp (Nat.gcd_dvd_right ..) r c hr (fun cl => ne (hc.symm.trans cl))
    · exact (scale_dvd_iff ..).mp (Nat.gcd_dvd_left ..) r c hr hc
  · apply Nat.dvd_gcd <;> apply (scale_dvd_iff ..).mpr <;>
      intro r c hr _ <;> exact (rowBand_iff ..).mp (dvd_refl _) r c hr

private theorem scale_transpose (g : Grid ℤ) (i j : I) :
    scale (fun r c => g c r) j i = scale g i j := by
  simp only [scale,Nat.gcd_left_comm]

theorem col_intersection (g : Grid ℤ) {i k : I} (j : I) (ne : i ≠ k) :
    (scale g i j).gcd (scale g k j) = colBand g j := by
  simpa only [scale_transpose,colBand] using row_intersection (fun r c => g c r) j ne

theorem crossing {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {i k j l : I} (ik : i ≠ k) (jl : j ≠ l) :
    Nat.Coprime (scale g i j) (scale g k l) := by
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  have a : (p:ℤ) ∣ ((scale g i j:ℕ):ℤ) := by exact_mod_cast h₁
  have b : (p:ℤ) ∣ ((scale g k l:ℕ):ℤ) := by exact_mod_cast h₂
  rw [same_content] at a b
  have co := WholeSquareRectangleCoprime.crossing_coprime hg prim
    (fun h => ik (pairIndex_inj h)) (fun h => jl (pairIndex_inj h))
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (co.isUnit_of_dvd' a b)

private theorem transport {g : Grid ℤ} (hg : SortedRootGrid g)
    {r s c d : I} {m : ℤ} (a : m ∣ g r c) (b : m ∣ g s c) (e : m ∣ g s d) :
    m ∣ g r d := by
  apply (Int.pow_dvd_pow_iff (show (3:ℕ) ≠ 0 by decide)).mp
  rw [show g r d^3=g r c^3+g s d^3-g s c^3 by
    linarith only [AxialSearch.rectangle hg r s c d]]
  exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd a _) (pow_dvd_pow_of_dvd e _))
    (pow_dvd_pow_of_dvd b _)

theorem side_col_factor {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) {c : I} (hc : c ≠ j) :
    (scale g i j).gcd (g i c).natAbs = colBand g j := by
  apply Nat.dvd_antisymm
  · let m := (scale g i j).gcd (g i c).natAbs
    have d : (m:ℤ) ∣ g i c := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right ..)
    have h := (scale_dvd_iff g i j m).mp (Nat.gcd_dvd_left ..)
    apply (colBand_iff ..).mpr
    intro r s hs
    by_cases hr : r = i
    · subst r
      exact transport hg d (h (left i) c (left_ne i) hc) (h (left i) s (left_ne i) hs)
    · exact h r s hr hs
  · have h := (colBand_iff g j _).mp (dvd_refl (colBand g j))
    exact Nat.dvd_gcd ((scale_dvd_iff ..).mpr (fun r s _ hs => h r s hs))
      (Int.ofNat_dvd_left.mp (h i c hc))

theorem side_row_factor {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) {r : I} (hr : r ≠ i) :
    (scale g i j).gcd (g r j).natAbs = rowBand g i := by
  simpa only [scale_transpose,colBand] using side_col_factor (AxialSearch.transpose_grid hg) j i hr

def normalized (g : Grid ℤ) (i j r c : I) : ℚ := (g r c : ℚ) / (scale g i j : ℚ)

def P (g : Grid ℤ) (i j : I) : ℕ := (normalized g i j i (left j)).den
def Q (g : Grid ℤ) (i j : I) : ℕ := (normalized g i j (left i) j).den
def R (g : Grid ℤ) (i j : I) : ℕ := (normalized g i j i j).den
def overlap (g : Grid ℤ) (i j : I) : ℕ := (P g i j).gcd (Q g i j)

private theorem den_eq {g : Grid ℤ} (hg : SortedRootGrid g) (i j r c : I) :
    (normalized g i j r c).den = scale g i j / (scale g i j).gcd (g r c).natAbs := by
  unfold normalized
  rw [←Int.cast_natCast,←Rat.divInt_eq_div,Rat.den_divInt]
  simp [(scale_pos hg i j).ne',Int.gcd,Nat.gcd_comm]

theorem side_denominators {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    P g i j = scale g i j / colBand g j ∧ Q g i j = scale g i j / rowBand g i := by
  exact ⟨(den_eq hg i j i (left j)).trans (by rw [side_col_factor hg i j (left_ne j)]),
    (den_eq hg i j (left i) j).trans (by rw [side_row_factor hg i j (left_ne i)])⟩

private theorem bands_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    Nat.Coprime (rowBand g i) (colBand g j) := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  have h := (rowBand_iff g i p).mp a
  have k := (colBand_iff g j p).mp b
  apply prim p hp
  intro r c
  by_cases hr : r = i
  · subst r
    exact transport hg (k i (left j) (left_ne j)) (k (left i) (left j) (left_ne j))
      (h (left i) c (left_ne i))
  · exact h r c hr

theorem scale_overlap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    (P g i j).lcm (Q g i j) = scale g i j ∧
    rowBand g i * colBand g j * overlap g i j = scale g i j := by
  have rd : rowBand g i ∣ scale g i j :=
    (scale_dvd_iff ..).mpr fun r c hr _ => (rowBand_iff ..).mp (dvd_refl _) r c hr
  have cd : colBand g j ∣ scale g i j :=
    (scale_dvd_iff ..).mpr fun r c _ hc => (colBand_iff ..).mp (dvd_refl _) r c hc
  obtain ⟨p,q⟩ := side_denominators hg i j
  have co := bands_coprime hg prim i j
  have lc : (P g i j).lcm (Q g i j) = scale g i j := by
    rw [p,q,Nat.div_lcm_eq_div_gcd cd rd,Nat.gcd_comm,co.gcd_eq_one,Nat.div_one]
  refine ⟨lc,?_⟩
  have aux := WholeSquareCenterSlopeFilter.overlap_cost (scale_pos hg i j) lc.symm
    (show P g i j * colBand g j = scale g i j by rw [p,Nat.div_mul_cancel cd])
    (show Q g i j * rowBand g i = scale g i j by rw [q,Nat.div_mul_cancel rd])
  calc
    rowBand g i * colBand g j * overlap g i j =
      (P g i j).gcd (Q g i j) * (colBand g j * rowBand g i) := by
        unfold overlap
        ac_rfl
    _ = _ := aux

/-- A band and any root on the omitted row are coprime. -/
theorem row_center_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : Nat.Coprime (rowBand g i) (g i j).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  have h := (rowBand_iff g i p).mp a
  apply prim p hp
  intro r c
  by_cases hr : r = i
  · subst r
    exact transport hg (Int.ofNat_dvd_left.mpr b) (h (left i) j (left_ne i))
      (h (left i) c (left_ne i))
  · exact h r c hr

theorem col_center_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : Nat.Coprime (colBand g j) (g i j).natAbs :=
  row_center_coprime (AxialSearch.transpose_grid hg) (fun p hp hc => prim p hp (fun i j => hc j i)) j i

def centerFactor (g : Grid ℤ) (i j : I) : ℕ := (scale g i j).gcd (g i j).natAbs

/-- Cancellation against the center's numerator is private to one chart,
even from primes that appear in a band of other charts. -/
theorem center_private {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {i j k l : I} (ne : i ≠ k ∨ j ≠ l) :
    Nat.Coprime (centerFactor g i j) (scale g k l) := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  change p ∣ (scale g i j).gcd (g i j).natAbs at a
  obtain ⟨s,e⟩ := Nat.dvd_gcd_iff.mp a
  by_cases ik : i = k
  · subst k
    have jl : j ≠ l := ne.resolve_left (by simp)
    have h := Nat.dvd_gcd s b
    rw [row_intersection g i jl] at h
    exact hp.not_dvd_one ((row_center_coprime hg prim i j).gcd_eq_one ▸ Nat.dvd_gcd h e)
  · by_cases jl : j = l
    · subst l
      have h := Nat.dvd_gcd s b
      rw [col_intersection g j ik] at h
      exact hp.not_dvd_one ((col_center_coprime hg prim i j).gcd_eq_one ▸ Nat.dvd_gcd h e)
    · exact hp.not_dvd_one ((crossing hg prim ik jl).gcd_eq_one ▸ Nat.dvd_gcd s b)

private theorem cancel_prime {p u : ℕ} (hp : p.Prime) (up : 0 < u)
    (e : u*p ∣ u) : False := by
  have h : p ∣ 1 := (Nat.mul_dvd_mul_iff_left up).mp (by rwa [mul_one])
  exact hp.not_dvd_one h

/-- After removing the two bands, the nine remaining overlaps are pairwise coprime. -/
theorem overlaps_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {i j k l : I} (ne : i ≠ k ∨ j ≠ l) :
    Nat.Coprime (overlap g i j) (overlap g k l) := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  have r (i j : I) : rowBand g i * colBand g j * overlap g i j = scale g i j :=
    (scale_overlap hg prim i j).2
  have sd {i j : I} (h : p ∣ overlap g i j) : p ∣ scale g i j := by
    rw [←r i j]
    exact h.trans (dvd_mul_left _ _)
  have rd {i j : I} (h : p ∣ overlap g i j) : rowBand g i*p ∣ scale g i j := by
    rw [←r i j,mul_assoc]
    exact mul_dvd_mul_left _ (h.trans (dvd_mul_left _ _))
  have cd {i j : I} (h : p ∣ overlap g i j) : colBand g j*p ∣ scale g i j := by
    rw [←r i j,mul_comm (rowBand g i),mul_assoc]
    exact mul_dvd_mul_left _ (h.trans (dvd_mul_left _ _))
  by_cases ik : i = k
  · subst k
    have jl : j ≠ l := ne.resolve_left (by simp)
    have h := Nat.dvd_gcd (rd a) (rd b)
    rw [row_intersection g i jl] at h
    have pos : 0 < rowBand g i := by
      rw [←row_intersection g i jl]
      exact Nat.gcd_pos_of_pos_left _ (scale_pos hg i j)
    exact cancel_prime hp pos h
  · by_cases jl : j = l
    · subst l
      have h := Nat.dvd_gcd (cd a) (cd b)
      rw [col_intersection g j ik] at h
      have pos : 0 < colBand g j := by
        rw [←col_intersection g j ik]
        exact Nat.gcd_pos_of_pos_left _ (scale_pos hg i j)
      exact cancel_prime hp pos h
    · exact hp.not_dvd_one ((crossing hg prim ik jl).gcd_eq_one ▸ Nat.dvd_gcd (sd a) (sd b))

private theorem center_relation {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    ∃ a : ℤ, (normalized g i j i j)^3 =
      (normalized g i j i (left j))^3+(normalized g i j (left i) j)^3-(a:ℚ) := by
  let L := scale g i j
  have Ln : (L:ℚ) ≠ 0 := by exact_mod_cast (scale_pos hg i j).ne'
  obtain ⟨A,hA⟩ := (scale_dvd_iff g i j L).mp (dvd_refl _) (left i) (left j)
    (left_ne i) (left_ne j)
  have a : normalized g i j (left i) (left j) = (A:ℚ) := by
    unfold normalized
    change (g (left i) (left j):ℚ)/(L:ℚ)=_
    rw [hA,Int.cast_mul,Int.cast_natCast,mul_comm]
    exact mul_div_cancel_right₀ _ Ln
  refine ⟨A^3,?_⟩
  rw [Int.cast_pow,←a]
  unfold normalized
  simp only [div_pow,←add_div,←sub_div]
  congr 1
  exact_mod_cast (show g i j^3=g i (left j)^3+g (left i) j^3-g (left i) (left j)^3 by
    linarith only [AxialSearch.rectangle hg i (left i) j (left j)])

/-- Apply the exact center identity in each of the nine corner charts. -/
theorem chart_gcd_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    let p := P g i j
    let q := Q g i j
    let r := R g i j
    p.lcm r = scale g i j ∧ q.lcm r = scale g i j ∧
    p.gcd q * p.gcd r * q.gcd r = scale g i j * (p.gcd (q.gcd r))^2 := by
  obtain ⟨a,h⟩ := center_relation hg i j
  have ⟨f,s⟩ := center_den_lcms h
  have m := center_gcd_product h
  change (P g i j).lcm (Q g i j) = (P g i j).lcm (R g i j) at f
  change (P g i j).lcm (Q g i j) = (Q g i j).lcm (R g i j) at s
  change (P g i j).gcd (Q g i j) * (P g i j).gcd (R g i j) * (Q g i j).gcd (R g i j) =
    (P g i j).lcm (Q g i j) * ((P g i j).gcd ((Q g i j).gcd (R g i j)))^2 at m
  rw [(scale_overlap hg prim i j).1] at f s m
  exact ⟨f.symm,s.symm,m⟩

/-- The factor absorbed by the center is a divisor of the private
side overlap. Multiplying it back into the gcd product gives the exact
same identity in every chart. -/
theorem center_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    let w := centerFactor g i j
    let p := P g i j
    let q := Q g i j
    let r := R g i j
    w ∣ overlap g i j ∧
      (p.gcd q * p.gcd r * q.gcd r)*w^2 =
        scale g i j * (overlap g i j)^2 := by
  let w := centerFactor g i j
  let B := rowBand g i * colBand g j
  let G := overlap g i j
  have wL : w ∣ scale g i j := Nat.gcd_dvd_left ..
  have wz : w ∣ (g i j).natAbs := Nat.gcd_dvd_right ..
  have co : Nat.Coprime w B :=
    ((row_center_coprime hg prim i j).symm.coprime_dvd_left wz).mul_right
      ((col_center_coprime hg prim i j).symm.coprime_dvd_left wz)
  have esc : B*G = scale g i j := (scale_overlap hg prim i j).2
  have d : w ∣ G := co.dvd_of_dvd_mul_left (by rwa [esc])
  obtain ⟨x,hx⟩ := d
  have wp : 0 < w := Nat.gcd_pos_of_pos_left _ (scale_pos hg i j)
  have er : R g i j = B*x := by
    change (normalized g i j i j).den = _
    rw [den_eq hg]
    change scale g i j / w = _
    have e : B*x*w = scale g i j := by
      rw [←esc,hx]
      ring
    exact Nat.eq_of_mul_eq_mul_right wp ((Nat.div_mul_cancel wL).trans e.symm)
  have gd : G.gcd (R g i j) = x := by
    rw [hx,er,Nat.gcd_mul_right,co.gcd_eq_one,one_mul]
  have eg := (chart_gcd_product hg prim i j).2.2
  change _ ∧ ((P g i j).gcd (Q g i j)*(P g i j).gcd (R g i j)*
      (Q g i j).gcd (R g i j))*w^2 = scale g i j*G^2
  refine ⟨⟨x,hx⟩,?_⟩
  rw [eg,←Nat.gcd_assoc]
  change scale g i j * (G.gcd (R g i j))^2 * w^2 = _
  rw [gd,hx]
  ring

def cornerHeight (g : Grid ℤ) (i j : I) : ℕ :=
  max (max (g (left i) (left j)).natAbs (g (left i) (right j)).natAbs)
    (max (g (right i) (left j)).natAbs (g (right i) (right j)).natAbs)

def normalizedHeight (g : Grid ℤ) (i j : I) : ℕ := cornerHeight g i j / scale g i j

/-- Clearing a chart restores its raw corner height. -/
theorem height_restore (g : Grid ℤ) (i j : I) :
    normalizedHeight g i j * scale g i j = cornerHeight g i j := by
  apply Nat.div_mul_cancel
  have d := (scale_dvd_iff g i j _).mp (dvd_refl _)
  have a := Int.ofNat_dvd_left.mp (d _ _ (left_ne i) (left_ne j))
  have b := Int.ofNat_dvd_left.mp (d _ _ (left_ne i) (right_ne j))
  have c := Int.ofNat_dvd_left.mp (d _ _ (right_ne i) (left_ne j))
  have e := Int.ofNat_dvd_left.mp (d _ _ (right_ne i) (right_ne j))
  have both {m x y : ℕ} (u : m ∣ x) (v : m ∣ y) : m ∣ max x y := by
    rcases le_total x y with h|h
    · simpa only [max_eq_right h] using v
    · simpa only [max_eq_left h] using u
  exact both (both a b) (both c e)

private def raise (g : Grid ℤ) (n : ℕ) : Grid ℤ := fun i j => g i j ^ n

private theorem scale_raise (g : Grid ℤ) (n : ℕ) (i j : I) :
    scale (raise g n) i j = scale g i j ^ n := by
  simp only [raise,scale,Int.natAbs_pow,Nat.pow_gcd_pow]

private theorem den_raise (g : Grid ℤ) (n : ℕ) (i j r c : I) :
    (normalized (raise g n) i j r c).den = (normalized g i j r c).den ^ n := by
  rw [←Rat.den_pow]
  congr 1
  simp [normalized,raise,scale_raise,div_pow]

private def base : Grid ℤ :=
  ![![462,546,858],![770,910,1430],![1155,1365,2145]]

private def u : I → ℕ := ![5,3,2]
private def v : I → ℕ := ![13,11,7]

private theorem base_charts : ∀ i j,
    scale base i j = u i * v j ∧ P base i j = u i ∧ Q base i j = v j ∧
      R base i j = u i * v j ∧ Nat.Coprime (u i) (v j) := by decide +kernel

/-- A positive, strictly ordered array of nine distinct integer cube
roots with all nine arithmetic chart identities and zero side overlap
(common denominator one). The rectangle cube equations are relaxed. -/
def control (n : ℕ) : Grid ℤ := raise base n

theorem control_charts (n : ℕ) (i j : I) :
    let p := P (control n) i j
    let q := Q (control n) i j
    let r := R (control n) i j
    scale (control n) i j = (u i * v j)^n ∧ p.gcd q = 1 ∧
    r = p*q ∧ p.lcm q = r ∧ p.lcm r = r ∧ q.lcm r = r ∧
    p.gcd q * p.gcd r * q.gcd r = scale (control n) i j := by
  obtain ⟨hl,hp,hq,hr,co⟩ := base_charts i j
  change _ ∧ (P (control n) i j).gcd (Q (control n) i j) = 1 ∧ _
  have ep : P (control n) i j = (u i)^n :=
    (den_raise base n i j i (left j)).trans (congrArg (· ^ n) hp)
  have eq : Q (control n) i j = (v j)^n :=
    (den_raise base n i j (left i) j).trans (congrArg (· ^ n) hq)
  have er : R (control n) i j = (u i * v j)^n :=
    (den_raise base n i j i j).trans (congrArg (· ^ n) hr)
  have el : scale (control n) i j = (u i * v j)^n := by
    rw [control,scale_raise,hl]
  rw [ep,eq,er,el,mul_pow]
  let a := (u i)^n
  let b := (v j)^n
  have gd : a.gcd b = 1 := (co.pow n n).gcd_eq_one
  have ad : a ∣ a*b := dvd_mul_right _ _
  have bd : b ∣ a*b := dvd_mul_left _ _
  have lc : a.lcm b = a*b := by simpa only [gd,one_mul] using Nat.gcd_mul_lcm a b
  change a*b = a*b ∧ a.gcd b = 1 ∧ a*b = a*b ∧ a.lcm b = a*b ∧
    a.lcm (a*b) = a*b ∧ b.lcm (a*b) = a*b ∧
    a.gcd b * a.gcd (a*b) * b.gcd (a*b) = a*b
  exact ⟨rfl,gd,rfl,lc,Nat.lcm_eq_right ad,Nat.lcm_eq_right bd,by
    rw [gd,Nat.gcd_eq_left ad,Nat.gcd_eq_left bd,one_mul]⟩

theorem control_order {n : ℕ} (hn : 0 < n) :
    (control n).Injective2 ∧ (∀ i j, 0 < control n i j) ∧
      (∀ i, StrictMono (control n i)) ∧ (∀ j, StrictMono (fun i => control n i j)) := by
  have pos : ∀ i j, 0 < base i j := by decide +kernel
  have inj : ∀ i j k l : I, base i j = base k l → i = k ∧ j = l := by decide +kernel
  have hor : ∀ i j k : I, j < k → base i j < base i k := by decide +kernel
  have ver : ∀ j i k : I, i < k → base i j < base k j := by decide +kernel
  have lt {a b : ℤ} (ha : 0 < a) (ab : a < b) : a^n < b^n :=
    pow_lt_pow_left₀ ab ha.le hn.ne'
  refine ⟨?_,fun i j => pow_pos (pos i j) _,fun i j k jk => lt (pos i j) (hor i j k jk),
    fun j i k ik => lt (pos i j) (ver j i k ik)⟩
  intro i k j l e
  apply inj i j k l
  change base i j ^ n = base k l ^ n at e
  rcases lt_trichotomy (base i j) (base k l) with h|h|h
  · exact False.elim ((lt (pos i j) h).ne e)
  · exact h
  · exact False.elim ((lt (pos k l) h).ne e.symm)

theorem control_height (n : ℕ) (i j : I) :
    2^n ≤ scale (control n) i j ∧ 7^n ≤ normalizedHeight (control n) i j ∧
      462^n ≤ normalizedHeight (control n) i j * scale (control n) i j := by
  have small : ∀ i j, 2 ≤ u i * v j := by decide +kernel
  have large : ∀ i j, 7*(u i*v j) ≤ 462 := by decide +kernel
  have root : ∀ i j, 462 ≤ (base i j).natAbs := by decide +kernel
  have s : scale (control n) i j = (u i * v j)^n := (control_charts n i j).1
  have t : 462^n ≤ cornerHeight (control n) i j := by
    have d := Nat.pow_le_pow_left (root (left i) (left j)) n
    have e : (base (left i) (left j)).natAbs^n ≤ cornerHeight (control n) i j := by
      rw [←Int.natAbs_pow]
      exact (le_max_left _ _).trans (le_max_left _ _)
    exact d.trans e
  have pos : 0 < scale (control n) i j := by
    rw [s]
    exact pow_pos (by have := small i j; omega) _
  refine ⟨by rw [s]; exact Nat.pow_le_pow_left (small i j) n,?_,by rwa [height_restore]⟩
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [s,←mul_pow]
  exact (Nat.pow_le_pow_left (large i j) n).trans t

/-- The arithmetic control fails even the upper-left additive cube rectangle. -/
theorem control_missing_rectangle {n : ℕ} (hn : 0 < n) :
    (control n 0 0)^3+(control n 1 1)^3 ≠ (control n 0 1)^3+(control n 1 0)^3 := by
  have U : ((6:ℤ)^n)^3 < ((10:ℤ)^n)^3 :=
    pow_lt_pow_left₀ (pow_lt_pow_left₀ (by decide) (by decide) hn.ne') (by positivity) (by decide)
  have V : ((77:ℤ)^n)^3 < ((91:ℤ)^n)^3 :=
    pow_lt_pow_left₀ (pow_lt_pow_left₀ (by decide) (by decide) hn.ne') (by positivity) (by decide)
  have pos := mul_pos (sub_pos.mpr U) (sub_pos.mpr V)
  change ((462:ℤ)^n)^3 + ((910:ℤ)^n)^3 ≠ ((546:ℤ)^n)^3 + ((770:ℤ)^n)^3
  rw [show (462:ℤ)=6*77 by decide,show (910:ℤ)=10*91 by decide,
    show (546:ℤ)=6*91 by decide,show (770:ℤ)=10*77 by decide]
  simp only [mul_pow]
  exact ne_of_gt (by nlinarith only [pos])

theorem control_primitive (n : ℕ) : Primitive (control n) := by
  intro p hp a
  have b : p ∣ scale (control n) 0 0 := (scale_dvd_iff ..).mpr (fun i j _ _ => a i j)
  have c : p ∣ scale (control n) 1 1 := (scale_dvd_iff ..).mpr (fun i j _ _ => a i j)
  rw [(control_charts n 0 0).1] at b
  rw [(control_charts n 1 1).1] at c
  have co : Nat.Coprime (u 0*v 0) (u 1*v 1) := by decide
  exact hp.not_dvd_one ((co.pow n n).gcd_eq_one ▸ Nat.dvd_gcd b c)

/-- Translating every root by a multiple of one within-corner difference
in each chart preserves all nine scales and all reduced denominators. -/
theorem translate_charts (g : Grid ℤ) (t : ℤ)
    (divs : ∀ i j, g (left i) (left j)-g (left i) (right j) ∣ t) (i j : I)
    (pos : 0 < scale g i j) :
    let g' : Grid ℤ := fun r c => g r c+t
    scale g' i j = scale g i j ∧
      ∀ r c, (normalized g' i j r c).den = (normalized g i j r c).den := by
  let g' : Grid ℤ := fun r c => g r c+t
  have shift_dvd (k : ℕ) (h : ∀ r c, r ≠ i → c ≠ j → (k:ℤ) ∣ g r c) :
      (k:ℤ) ∣ t :=
    (dvd_sub (h _ _ (left_ne i) (left_ne j)) (h _ _ (left_ne i) (right_ne j))).trans (divs i j)
  have old := (scale_dvd_iff g i j _).mp (dvd_refl _)
  have hd := shift_dvd _ old
  have ht : scale g' i j = scale g i j := by
    apply Nat.dvd_antisymm
    · have h := (scale_dvd_iff g' i j _).mp (dvd_refl _)
      have dd := dvd_sub (h _ _ (left_ne i) (left_ne j)) (h _ _ (left_ne i) (right_ne j))
      have d' : (scale g' i j:ℤ) ∣ t := by
        apply Dvd.dvd.trans _ (divs i j)
        simpa [g'] using dd
      apply (scale_dvd_iff ..).mpr
      intro r c hr hc
      simpa [g'] using dvd_sub (h r c hr hc) d'
    · apply (scale_dvd_iff ..).mpr
      exact fun r c hr hc => dvd_add (old r c hr hc) hd
  refine ⟨ht,fun r c => ?_⟩
  obtain ⟨m,hm⟩ := hd
  have hn : (scale g i j:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq : normalized g' i j r c = normalized g i j r c+(m:ℚ) := by
    unfold normalized
    rw [ht]
    change ((g r c+t:ℤ):ℚ)/(scale g i j:ℚ)=_
    rw [hm,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,
      mul_comm (scale g i j:ℚ),mul_div_cancel_right₀ _ hn]
  rw [eq,Rat.add_intCast_den]

/-- Every arithmetic datum of the nine charts can remain fixed while all
nine normalized corner heights grow. The omitted condition is exact
additivity of the cubes. -/
theorem control_fixed_charts {n : ℕ} (hn : 0 < n) :
    ∃ D : ℤ, 0 < D ∧ ∀ k : ℕ, let g : Grid ℤ := fun r c => control n r c+(k:ℤ)*D
      ∀ i j, scale g i j = scale (control n) i j ∧
        P g i j = P (control n) i j ∧ Q g i j = Q (control n) i j ∧
        R g i j = R (control n) i j ∧ k ≤ normalizedHeight g i j := by
  let a (i j : I) := control n (left i) (right j)-control n (left i) (left j)
  have idx (j : I) : left j < right j := by fin_cases j <;> decide
  have ap (i j : I) : 0 < a i j := sub_pos.mpr ((control_order hn).2.2.1 (left i) (idx j))
  let D := ∏ i : I, ∏ j : I, a i j
  have Dp : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ap i j
  refine ⟨D,Dp,?_⟩
  intro k
  dsimp only
  intro i j
  have each (r c : I) : a r c ∣ D :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
  have divides (r c : I) :
      control n (left r) (left c)-control n (left r) (right c) ∣ (k:ℤ)*D := by
    rw [show control n (left r) (left c)-control n (left r) (right c) = -a r c by
      unfold a; ring]
    obtain ⟨z,hz⟩ := (each r c).trans (dvd_mul_left D (k:ℤ))
    exact ⟨-z,by simpa only [neg_mul_neg] using hz⟩
  have scpos : 0 < scale (control n) i j :=
    lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) n) (control_height n i j).1
  obtain ⟨he,hden⟩ := translate_charts (control n) ((k:ℤ)*D) divides i j scpos
  refine ⟨he,hden i (left j),hden (left i) j,hden i j,?_⟩
  rw [normalizedHeight,he]
  apply (Nat.le_div_iff_mul_le scpos).mpr
  have dd : (scale (control n) i j : ℤ) ∣ D := by
    have d := (scale_dvd_iff (control n) i j _).mp (dvd_refl _)
    exact (dvd_sub (d _ _ (left_ne i) (right_ne j)) (d _ _ (left_ne i) (left_ne j))).trans (each i j)
  have le := Int.le_of_dvd Dp dd
  have rootpos := (control_order hn).2.1 (left i) (left j)
  have ine : (k:ℤ)*(scale (control n) i j:ℤ) ≤
      control n (left i) (left j)+(k:ℤ)*D :=
    (mul_le_mul_of_nonneg_left le (Int.natCast_nonneg k)).trans (by omega)
  have ne0 : 0 ≤ control n (left i) (left j)+(k:ℤ)*D :=
    add_nonneg rootpos.le (mul_nonneg (Int.natCast_nonneg k) Dp.le)
  have fin : k * scale (control n) i j ≤
      (control n (left i) (left j)+(k:ℤ)*D).natAbs := by
    exact_mod_cast (show ((k*scale (control n) i j:ℕ):ℤ) ≤
      ((control n (left i) (left j)+(k:ℤ)*D).natAbs:ℤ) by
        rwa [Int.natAbs_of_nonneg ne0,Nat.cast_mul])
  exact fin.trans ((le_max_left _ _).trans (le_max_left _ _))

#print axioms scale_dvd_iff
#print axioms scale_pos
#print axioms rowBand_iff
#print axioms colBand_iff
#print axioms row_intersection
#print axioms col_intersection
#print axioms crossing
#print axioms side_col_factor
#print axioms side_row_factor
#print axioms side_denominators
#print axioms scale_overlap
#print axioms row_center_coprime
#print axioms col_center_coprime
#print axioms center_private
#print axioms overlaps_coprime
#print axioms chart_gcd_product
#print axioms center_budget
#print axioms height_restore
#print axioms control_charts
#print axioms control_order
#print axioms control_height
#print axioms control_missing_rectangle
#print axioms control_primitive
#print axioms translate_charts
#print axioms control_fixed_charts

end OMA.SemiMagicCubes.WholeSquareNineCornerCharts
