import WholeSquareFixedSectionTransfer
import WholeSquareRectangleGapLocal
import WholeSquareTwoRectangleLines

/-! Scale comparisons and the two-card fourth-power cofactor criterion. -/
namespace OMA.SemiMagicCubes.WholeSquareSecondRectangleCofactor

open ResearchClaims PrimitiveRoots WholeSquarePrimitiveFiniteness
open scoped BigOperators
open WholeSquareNineCornerCharts (left right scale scale_pos scale_dvd_iff
  normalizedHeight cornerHeight height_restore rowBand colBand)
open WholeSquareRectangleGapClasses (D M direct indirect left_lt_right reduced_gap)

abbrev I := Fin 3
abbrev Cell := I × I

private theorem kept : ∀ i r : I, r ≠ i → r = left i ∨ r = right i := by decide
private theorem common : ∀ i k : I, ∃ r : I, r ≠ i ∧ r ≠ k := by decide

private theorem corner_div (g : Grid ℤ) {i j r c : I} (hr : r ≠ i) (hc : c ≠ j) :
    scale g i j ∣ (g r c).natAbs :=
  Int.ofNat_dvd_left.mp ((scale_dvd_iff g i j _).mp dvd_rfl _ _ hr hc)

private theorem corner_le (g : Grid ℤ) {i j r c : I} (hr : r ≠ i) (hc : c ≠ j) :
    (g r c).natAbs ≤ cornerHeight g i j := by
  rcases kept i r hr with h|h <;> rcases kept j c hc with k|k <;> rw [h,k]
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The coprime relative scales divide the opposite normalized common
root. With two common roots they divide their normalized gcd. -/
theorem shared_root_gcd {s t a b u v : ℕ} (sp : 0 < s)
    (x : s*a = t*u) (y : s*b = t*v) :
    let d := s.gcd t
    (s/d)*a = (t/d)*u ∧ (s/d)*b = (t/d)*v ∧
      t/d ∣ a.gcd b ∧ s/d ∣ u.gcd v ∧
      (s/d)*(a.gcd b) = (t/d)*(u.gcd v) := by
  dsimp only
  let d := s.gcd t
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ sp
  have ds : s/d*d=s := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have dt : t/d*d=t := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have rel {z w : ℕ} (eq : s*z=t*w) : (s/d)*z=(t/d)*w := by
    apply (Nat.mul_left_cancel_iff dp).mp
    calc d*(s/d*z) = s*z := by rw [←mul_assoc,mul_comm d (s/d),ds]
      _ = t*w := eq
      _ = d*(t/d*w) := by rw [←mul_assoc,mul_comm d (t/d),dt]
  have ex := rel x
  have ey := rel y
  have co : Nat.Coprime (s/d) (t/d) := Nat.coprime_div_gcd_div_gcd dp
  have dvd {z w : ℕ} (eq : s/d*z=t/d*w) : t/d ∣ z :=
    co.symm.dvd_of_dvd_mul_left (eq ▸ (dvd_mul_right (t/d) w))
  have dvd' {z w : ℕ} (eq : s/d*z=t/d*w) : s/d ∣ w :=
    co.dvd_of_dvd_mul_left (eq ▸ (dvd_mul_right (s/d) z))
  refine ⟨ex,ey,Nat.dvd_gcd (dvd ex) (dvd ey),
    Nat.dvd_gcd (dvd' ex) (dvd' ey),?_⟩
  rw [←Nat.gcd_mul_left,←Nat.gcd_mul_left,ex,ey]

/-- Every retained root is bounded by the maximum of the two cleared
shape heights after extracting their common scale. -/
def pairWidth (g : Grid ℤ) (x y : Cell) : ℕ :=
  let s := scale g x.1 x.2
  let t := scale g y.1 y.2
  let d := s.gcd t
  max ((s/d)*normalizedHeight g x.1 x.2) ((t/d)*normalizedHeight g y.1 y.2)

private theorem retained_cap (g : Grid ℤ) (x y : Cell) {r c : I}
    (mem : (r ≠ x.1 ∧ c ≠ x.2) ∨ (r ≠ y.1 ∧ c ≠ y.2)) :
    (g r c).natAbs ≤ (scale g x.1 x.2).gcd (scale g y.1 y.2)*pairWidth g x y := by
  let s := scale g x.1 x.2
  let t := scale g y.1 y.2
  let d := s.gcd t
  have ds : d*(s/d)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have dt : d*(t/d)=t := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  rcases mem with ⟨hr,hc⟩|⟨hr,hc⟩
  · have h := corner_le g hr hc
    rw [←height_restore] at h
    apply h.trans
    unfold pairWidth
    have le := Nat.mul_le_mul_left d (le_max_left
      (s/d*normalizedHeight g x.1 x.2) (t/d*normalizedHeight g y.1 y.2))
    rw [←mul_assoc,ds] at le
    simpa only [s,mul_comm (scale g x.1 x.2)] using le
  · have h := corner_le g hr hc
    rw [←height_restore] at h
    apply h.trans
    unfold pairWidth
    have le := Nat.mul_le_mul_left d (le_max_right
      (s/d*normalizedHeight g x.1 x.2) (t/d*normalizedHeight g y.1 y.2))
    rw [←mul_assoc,dt] at le
    simpa only [t,mul_comm (scale g y.1 y.2)] using le

theorem pairWidth_le {g : Grid ℤ} (hg : SortedRootGrid g) (x y : Cell) :
    pairWidth g x y ≤ normalizedHeight g x.1 x.2 * normalizedHeight g y.1 y.2 := by
  obtain ⟨r,rx,ry⟩ := common x.1 y.1
  obtain ⟨c,cx,cy⟩ := common x.2 y.2
  let s := scale g x.1 x.2
  let t := scale g y.1 y.2
  let z := (g r c).natAbs
  obtain ⟨a,ha⟩ : s ∣ z := corner_div g rx cx
  obtain ⟨b,hb⟩ : t ∣ z := corner_div g ry cy
  have zp : 0 < z := Int.natAbs_pos.mpr (hg.2.1 r c).ne'
  have ap : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ zp)
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ zp)
  have ae : a ≤ normalizedHeight g x.1 x.2 := by
    have ac := corner_le g rx cx
    rw [←height_restore] at ac
    change z ≤ normalizedHeight g x.1 x.2 * s at ac
    exact (Nat.mul_le_mul_left_iff (scale_pos hg x.1 x.2)).mp (by
      rw [ha] at ac; simpa only [mul_comm] using ac)
  have be : b ≤ normalizedHeight g y.1 y.2 := by
    have ac := corner_le g ry cy
    rw [←height_restore] at ac
    change z ≤ normalizedHeight g y.1 y.2 * t at ac
    exact (Nat.mul_le_mul_left_iff (scale_pos hg y.1 y.2)).mp (by
      rw [hb] at ac; simpa only [mul_comm] using ac)
  have eq := ha.symm.trans hb
  obtain ⟨_,_,da,db,_⟩ := shared_root_gcd (scale_pos hg x.1 x.2) eq eq
  rw [Nat.gcd_self] at da db
  apply max_le
  · simpa only [mul_comm] using Nat.mul_le_mul_right (normalizedHeight g x.1 x.2)
      ((Nat.le_of_dvd bp db).trans be)
  · exact Nat.mul_le_mul_right (normalizedHeight g y.1 y.2) ((Nat.le_of_dvd ap da).trans ae)

private theorem full_axes_height {g : Grid ℤ} (hg : SortedRootGrid g) {A : ℕ} {r c : I}
    (hr : ∀ j, (g r j).natAbs ≤ A) (hc : ∀ i, (g i c).natAbs ≤ A) :
    g 2 2 ^ 3 < 2*(A:ℤ)^3 := by
  have row : g r 2 ≤ (A:ℤ) := by
    have e : ((g r 2).natAbs:ℤ) ≤ (A:ℤ) := by exact_mod_cast hr 2
    simpa only [Int.natAbs_of_nonneg (hg.2.1 r 2).le] using e
  have col : g 2 c ≤ (A:ℤ) := by
    have e : ((g 2 c).natAbs:ℤ) ≤ (A:ℤ) := by exact_mod_cast hc 2
    simpa only [Int.natAbs_of_nonneg (hg.2.1 2 c).le] using e
  have cube : StrictMono (fun u : ℤ => u^3) := Odd.strictMono_pow (by decide)
  linarith only [AxialSearch.rectangle hg r 2 c 2,cube.monotone row,cube.monotone col,
    pow_pos (hg.2.1 r c) 3]

/-- Two crossing shapes give an effective bound on every root, with the
exact common-corner budget replacing a bound on four rational ratios. -/
theorem crossing_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    {x y : Cell} (ik : x.1 ≠ y.1) (jl : x.2 ≠ y.2) :
    g 2 2 ^ 3 < 2*(pairWidth g x y:ℤ)^3 := by
  obtain ⟨r,rx,ry⟩ := common x.1 y.1
  obtain ⟨c,cx,cy⟩ := common x.2 y.2
  have d : (scale g x.1 x.2).gcd (scale g y.1 y.2) = 1 :=
    (WholeSquareNineCornerCharts.crossing hg pr ik jl).gcd_eq_one
  apply full_axes_height hg (r:=r) (c:=c)
  · intro j
    have mem : (r ≠ x.1 ∧ j ≠ x.2) ∨ (r ≠ y.1 ∧ j ≠ y.2) := by
      by_cases e : j = x.2
      · exact Or.inr ⟨ry,e ▸ jl⟩
      · exact Or.inl ⟨rx,e⟩
    simpa only [d,one_mul] using retained_cap g x y mem
  · intro i
    have mem : (i ≠ x.1 ∧ c ≠ x.2) ∨ (i ≠ y.1 ∧ c ≠ y.2) := by
      by_cases e : i=x.1
      · exact Or.inr ⟨e ▸ ik,cy⟩
      · exact Or.inl ⟨e,cx⟩
    simpa only [d,one_mul] using retained_cap g x y mem

private theorem row_gap_height {g : Grid ℤ} (hg : SortedRootGrid g) (r : I) {A : ℕ}
    (e : (g r 2).natAbs ≤ A) : g 2 2 ^ 2 < (A:ℤ)^3 := by
  have c : g r 2 ≤ (A:ℤ) := by
    have ea : ((g r 2).natAbs:ℤ) ≤ (A:ℤ) := by exact_mod_cast e
    simpa only [Int.natAbs_of_nonneg (hg.2.1 r 2).le] using ea
  have hc := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone c
  have sq := AxialSearch.square_lt_cube_gap (hg.2.1 2 1) ((hg.2.2.1 2) (by decide : (1:I) < 2))
  linarith only [hc,sq,AxialSearch.rectangle hg r 2 1 2,pow_pos (hg.2.1 r 1) 3]

/-- For aligned cards the whole remaining row or column is bounded once
the shared band scale is supplied, even if the band omits the largest root. -/
theorem aligned_cutoff {g : Grid ℤ} (hg : SortedRootGrid g)
    {x y : Cell} (ne : x ≠ y) (aligned : x.1=y.1 ∨ x.2=y.2) :
    let d := (scale g x.1 x.2).gcd (scale g y.1 y.2)
    g 2 2 ^ 2 < ((d*pairWidth g x y:ℕ):ℤ)^3 := by
  dsimp only
  rcases aligned with ri|cj
  · obtain ⟨r,rx,ry⟩ := common x.1 y.1
    have jl : x.2 ≠ y.2 := fun e => ne (Prod.ext ri e)
    apply row_gap_height hg r
    by_cases e : (2:I)=x.2
    · exact retained_cap g x y (r:=r) (c:=2) (Or.inr ⟨ry,e ▸ jl⟩)
    · exact retained_cap g x y (r:=r) (c:=2) (Or.inl ⟨rx,e⟩)
  · obtain ⟨r,rx,ry⟩ := common x.2 y.2
    have ik : x.1 ≠ y.1 := fun e => ne (Prod.ext e cj)
    apply row_gap_height (AxialSearch.transpose_grid hg) r
    by_cases e : (2:I)=x.1
    · exact retained_cap g x y (r:=2) (c:=r) (Or.inr ⟨e ▸ ik,ry⟩)
    · exact retained_cap g x y (r:=2) (c:=r) (Or.inl ⟨e,rx⟩)

/-- An aligned strip and one bounded omitted root give a monic Thue box.
The scale s here is the shared band gcd, and a,b are kept primitive roots. -/
theorem aligned_monic_box {T : ℕ → ℕ → ℕ} (thue : WholeSquarePolarThue.ThueBound T)
    {s a b X Y : ℤ} {B R : ℕ} (sp : 0 < s) (ap : 0 < a) (ab : a < b)
    (Xp : 0 < X) (XB : X ≤ (B:ℤ)) (bR : b ≤ (R:ℤ))
    (eq : Y^3-X^3=(b^3-a^3)*s^3) :
    s ≤ (WholeSquareFixedSectionTransfer.coefficientCap T R B:ℤ) := by
  have ep : X^3+(s*b)^3=(s*a)^3+Y^3 := by linear_combination -eq
  have h := WholeSquareFixedSectionTransfer.one_denominator_box thue
    (h:=s) (H:=1) (C:=1) (D:=R) sp (by decide) Xp XB ap
    (by simpa only [mul_one] using ab) (by decide)
    (by simpa only [mul_one] using bR) (by simp) ep
  simpa only [one_mul] using h

/-- Renormalizing two labelled cards of the same projective grid
and clearing denominators cannot give a smaller primitive grid. -/
theorem rechart_no_descent {g h : Grid ℤ} (hg : g ∈ candidates) (hh : h ∈ candidates)
    (x y : Cell) {q : ℚ} (qn : q ≠ 0) (chart : ∀ i j,
      WholeSquareNineCornerCharts.normalized g x.1 x.2 i j =
      q*WholeSquareNineCornerCharts.normalized h y.1 y.2 i j) : g=h := by
  apply WholeSquareProjectiveUniform.normalize_inj hg hh
  funext i j
  have sx : (scale g x.1 x.2:ℚ) ≠ 0 := by exact_mod_cast (scale_pos hg.1 x.1 x.2).ne'
  have sy : (scale h y.1 y.2:ℚ) ≠ 0 := by exact_mod_cast (scale_pos hh.1 y.1 y.2).ne'
  have e := congrArg₂ (· / ·) (chart i j) (chart 0 0)
  rw [mul_div_mul_left _ _ qn] at e
  simpa only [WholeSquareNineCornerCharts.normalized,WholeSquareProjectiveUniform.normalize,
    div_div_div_cancel_right₀ sx,div_div_div_cancel_right₀ sy] using e

/-- The factor left common to two row-aligned cards is the entire
reduced denominator of each omitted root in band units. -/
theorem row_aligned_denominator {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i j l c : I) (jl : j ≠ l) :
    let d := (scale g i j).gcd (scale g i l)
    ((g i c:ℚ)/(d:ℚ)).den=d := by
  dsimp only
  let d := (scale g i j).gcd (scale g i l)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (scale_pos hg i j)
  have cop : Nat.Coprime d (g i c).natAbs := by
    dsimp only [d]
    rw [WholeSquareNineCornerCharts.row_intersection g i jl]
    exact WholeSquareNineCornerCharts.row_center_coprime hg pr i c
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast dp.ne'
  rw [←Int.cast_natCast,←Rat.divInt_eq_div,Rat.den_divInt,if_neg dn]
  simp only [Int.gcd,Int.natAbs_natCast]
  change d/(d.gcd (g i c).natAbs)=d
  rw [cop.gcd_eq_one,Nat.div_one]

private theorem kept_ne (m : I) : left m ≠ m ∧ right m ≠ m := by
  fin_cases m <;> decide

/-- Two supplied aligned shapes bound all three primitive shapes on
their common band. This still leaves the entire omitted row unmarked. -/
theorem row_aligned_third_shape {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j l m : I) (jl : j ≠ l) :
    normalizedHeight g i m ≤ pairWidth g (i,j) (i,l) := by
  let d := (scale g i j).gcd (scale g i l)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (scale_pos hg i j)
  have de : d=rowBand g i := WholeSquareNineCornerCharts.row_intersection g i jl
  have ds : d∣scale g i m := by
    rw [de]
    exact (scale_dvd_iff g i m _).mpr (fun r c hr _ =>
      (WholeSquareNineCornerCharts.rowBand_iff g i _).mp dvd_rfl r c hr)
  have raw (r c : I) (hr : r ≠ i) :
      (g r c).natAbs ≤ d*pairWidth g (i,j) (i,l) := by
    apply retained_cap g (i,j) (i,l)
    by_cases e : c=j
    · exact Or.inr ⟨hr,e ▸ jl⟩
    · exact Or.inl ⟨hr,e⟩
  have bound : cornerHeight g i m ≤ d*pairWidth g (i,j) (i,l) :=
    max_le (max_le (raw _ _ (kept_ne i).1) (raw _ _ (kept_ne i).1))
      (max_le (raw _ _ (kept_ne i).2) (raw _ _ (kept_ne i).2))
  have small : d*normalizedHeight g i m ≤ d*pairWidth g (i,j) (i,l) := by
    calc d*normalizedHeight g i m ≤ scale g i m*normalizedHeight g i m :=
          Nat.mul_le_mul_right _ (Nat.le_of_dvd (scale_pos hg i m) ds)
      _ = cornerHeight g i m := (mul_comm _ _).trans (height_restore g i m)
      _ ≤ _ := bound
  exact (Nat.mul_le_mul_left_iff dp).mp small

/-- Bounded primitive shape height bounds the cofactor without bounding
the physical scale of the card. -/
theorem reduced_gap_le_shape {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    D g i j ≤ normalizedHeight g i j ^ 6 := by
  let s := scale g i j
  let A := normalizedHeight g i j
  let a := (direct g i j).natAbs
  let b := (indirect g i j).natAbs
  let m := M g i j
  have s2a : s^2∣a := by
    simpa only [a,direct,Int.natAbs_mul,pow_two] using
      mul_dvd_mul (corner_div g (kept_ne i).1 (kept_ne j).1)
        (corner_div g (kept_ne i).2 (kept_ne j).2)
  have s2b : s^2∣b := by
    simpa only [b,indirect,Int.natAbs_mul,pow_two] using
      mul_dvd_mul (corner_div g (kept_ne i).1 (kept_ne j).2)
        (corner_div g (kept_ne i).2 (kept_ne j).1)
  have ap : 0 < a := Int.natAbs_pos.mpr (mul_pos (hg.2.1 ..) (hg.2.1 ..)).ne'
  have mm : s^2 ≤ m := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ap) (Nat.dvd_gcd s2a s2b)
  have B : b ≤ (A*s)^2 := by
    have e₁ := corner_le g (kept_ne i).1 (kept_ne j).2
    have e₂ := corner_le g (kept_ne i).2 (kept_ne j).1
    rw [←height_restore] at e₁ e₂
    simpa only [b,indirect,Int.natAbs_mul,pow_two] using Nat.mul_le_mul e₁ e₂
  have le : b/m ≤ A^2 := by
    apply (Nat.mul_le_mul_right_iff (pow_pos (scale_pos hg i j) 2)).mp
    calc b/m*s^2 ≤ (b/m)*m := Nat.mul_le_mul_left _ mm
      _ = b := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
      _ ≤ A^2*s^2 := B.trans_eq (mul_pow ..)
  calc D g i j ≤ (b/m)^3 := Nat.sub_le ..
    _ ≤ (A^2)^3 := Nat.pow_le_pow_left le 3
    _ = _ := by rw [←pow_mul]

open WholeSquarePairedRectangleMenus (Perm rectangleIn crossRatio)
open WholeSquareProjectiveSectionSupport (ratioMenu)
open WholeSquareIdentityPowers (quarticParameter DarmonGranville)

private theorem ordered_card : ∀ i : I, ∃ ρ : Perm,
    ρ 0=left i ∧ ρ 1=right i ∧ ρ 2=i := by decide

/-- A fourth-power decomposition of the positive reduced difference,
with coefficient at most B. The least such coefficient is the cofactor. -/
def CofactorAtMost (g : Grid ℤ) (B : ℕ) (x : Cell) : Prop :=
  ∃ c w : ℕ, 0 < c ∧ c ≤ B ∧ D g x.1 x.2=c*w^4

/-- The sublevel set of the second order statistic, counting cards
with multiplicity even when their cofactors agree exactly. -/
def SecondAtMost (g : Grid ℤ) (B : ℕ) : Prop :=
  ∃ x y : Cell, x ≠ y ∧ CofactorAtMost g B x ∧ CofactorAtMost g B y

theorem certificate_hits_menu {g : Grid ℤ} (hg : SortedRootGrid g)
    {B : ℕ} {x : Cell} (cap : CofactorAtMost g B x) :
    rectangleIn (ratioMenu B) g x.1 x.2 := by
  let i := x.1
  let j := x.2
  let a := direct g i j
  let b := indirect g i j
  let m := M g i j
  let u := a.natAbs/m
  let v := b.natAbs/m
  let t : ℚ := (b:ℚ)/a
  have ap : 0 < a := mul_pos (hg.2.1 ..) (hg.2.1 ..)
  have bp : 0 < b := mul_pos (hg.2.1 ..) (hg.2.1 ..)
  have mp : 0 < m := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ap.ne')
  have dp : 0 < v^3-u^3 := (reduced_gap hg i j).1
  have uv : u < v := by
    by_contra! h
    exact dp.ne' (Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 3))
  have am : u*m=a.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have bm : v*m=b.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have ab : a < b := by
    have e := Nat.mul_lt_mul_of_pos_right uv mp
    rw [am,bm] at e
    have e' : (a.natAbs:ℤ) < (b.natAbs:ℤ) := by exact_mod_cast e
    simpa only [Int.natAbs_of_nonneg ap.le,Int.natAbs_of_nonneg bp.le] using e'
  have t1 : 1 < t := by
    have aQ : (0:ℚ) < a := by exact_mod_cast ap
    rw [show t=(b:ℚ)/a from rfl,lt_div_iff₀ aQ,one_mul]
    exact_mod_cast ab
  have td : t.den=u := by
    dsimp only [t]
    rw [←Rat.divInt_eq_div,Rat.den_divInt,if_neg ap.ne']
    rfl
  have tn : t.num=(v:ℤ) := by
    dsimp only [t]
    rw [←Rat.divInt_eq_div,Rat.num_divInt,Int.sign_eq_one_of_pos ap,one_mul]
    change b/(m:ℤ)=(v:ℤ)
    apply Int.ediv_eq_of_eq_mul_right (show (m:ℤ)≠0 by exact_mod_cast mp.ne')
    simpa only [Nat.cast_mul,Int.natAbs_of_nonneg bp.le,mul_comm (v:ℤ) (m:ℤ)] using
      congrArg (fun z : ℕ => (z:ℤ)) bm.symm
  obtain ⟨co,w,cp,cB,df⟩ := cap
  have diff : t.num^3-(t.den:ℤ)^3=(co:ℤ)*(w:ℤ)^4 := by
    rw [td,tn,←Nat.cast_pow,←Nat.cast_pow,←Int.natCast_sub (Nat.pow_le_pow_left uv.le 3)]
    change (D g x.1 x.2:ℤ)=_
    exact_mod_cast df
  have mem : t⁻¹ ∈ ratioMenu B :=
    ⟨t,Set.mem_iUnion₂.mpr ⟨co,⟨by omega,cB⟩,t1,⟨w,diff⟩⟩,rfl⟩
  obtain ⟨ρ,r0,r1,r2⟩ := ordered_card i
  obtain ⟨κ,k0,k1,k2⟩ := ordered_card j
  refine ⟨ρ,κ,r2,k2,t⁻¹,⟨mem,?_⟩,Or.inl ?_⟩
  · have tp : 0 < t := zero_lt_one.trans t1
    exact ⟨inv_pos.mpr tp, (inv_lt_one₀ tp).mpr t1⟩
  · simp only [crossRatio,r0,r1,k0,k1,←Int.cast_mul]
    change (a:ℚ)/b = ((b:ℚ)/a)⁻¹
    rw [inv_div]

theorem finite_second_sublevel (DG : DarmonGranville)
    (F : WholeSquareCanonicalFibres.FibreFinite)
    (sh : WholeSquareProjectiveUniform.ShiftFiniteness) (B : ℕ) :
    {g ∈ candidates | SecondAtMost g B}.Finite := by
  apply (WholeSquareTwoRectangleLines.finite_two_distinct (T:=ratioMenu B)
    F sh (WholeSquareProjectiveSectionSupport.finite_ratio_menu DG B)).subset
  rintro g ⟨hg,x,y,ne,hx,hy⟩
  exact ⟨hg,x,y,ne,certificate_hits_menu hg.1 hx,certificate_hits_menu hg.1 hy⟩

/-- Even an ineffective uniform bound for the second statistic would
settle finiteness of the entire primitive problem under the known inputs. -/
theorem finite_iff_uniform_second (DG : DarmonGranville)
    (F : WholeSquareCanonicalFibres.FibreFinite)
    (sh : WholeSquareProjectiveUniform.ShiftFiniteness) :
    candidates.Finite ↔ ∃ B, ∀ g ∈ candidates, SecondAtMost g B := by
  constructor
  · intro fin
    classical
    let B := fin.toFinset.sup (fun g => Finset.univ.sup (fun x : Cell => D g x.1 x.2))
    refine ⟨B,fun g hg => ⟨(0,0),(0,1),by decide,?_,?_⟩⟩
    all_goals
      apply (show ∀ x : Cell, CofactorAtMost g B x from fun x =>
        ⟨D g x.1 x.2,1,(reduced_gap hg.1 ..).1,
          (Finset.le_sup (f:=fun y : Cell => D g y.1 y.2) (Finset.mem_univ x)).trans
            (Finset.le_sup (f:=fun v => Finset.univ.sup (fun y : Cell => D v y.1 y.2))
              (fin.mem_toFinset.mpr hg)),by simp⟩)
  · rintro ⟨B,cap⟩
    exact (finite_second_sublevel DG F sh B).subset (fun g hg => ⟨hg,cap g hg⟩)

/-- In every matching, all but one of the three coefficients exceed B
if the second smallest of the nine exceeds B. The exact product keeps
the opposite-product gcds as well as the actual fourth-power factors. -/
theorem second_matching_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (σ : Equiv.Perm I) {B A : ℕ} (co w : I → ℕ)
    (cp : ∀ i, 0 < co i) (lo : ∀ i, A ≤ co i)
    (eq : ∀ i, D g i (σ i)=co i*(w i)^4) (high : ¬SecondAtMost g B) :
    A*(B+1)^2*((∏ i, M g i (σ i))^3*(∏ i, w i)^4) ≤
      WholeSquareRectangleGapClasses.delta g := by
  have one {i j : I} (ij : i ≠ j) (a : co i ≤ B) (b : co j ≤ B) : False :=
    high ⟨(i,σ i),(j,σ j),fun e => ij (congrArg Prod.fst e),
      ⟨co i,w i,cp i,a,eq i⟩,⟨co j,w j,cp j,b,eq j⟩⟩
  have pair {i j k : I} (h : ¬co i ≤ B) (h' : ¬co j ≤ B) :
      A*(B+1)^2 ≤ co k*(co i*co j) := by
    rw [pow_two]
    exact Nat.mul_le_mul (lo k) (Nat.mul_le_mul (by omega) (by omega))
  have sub : A*(B+1)^2 ≤ ∏ i, co i := by
    rw [Fin.prod_univ_three]
    by_cases h0 : co 0 ≤ B
    · simpa only [mul_assoc] using pair (k:=0)
        (fun h => one (by decide : (0:I) ≠ 1) h0 h)
        (fun h => one (by decide : (0:I) ≠ 2) h0 h)
    by_cases h1 : co 1 ≤ B
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using
        pair (k:=1) h0 (fun h => one (by decide : (1:I) ≠ 2) h1 h)
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using pair (k:=2) h0 h1
  have product := WholeSquareRectangleGapClasses.transversal_product hg σ
  have ef : (∏ i, D g i (σ i)) = (∏ i, co i)*(∏ i, w i)^4 := by
    simp only [eq,Finset.prod_mul_distrib,Finset.prod_pow]
  rw [ef] at product
  calc
    _ ≤ (∏ i, co i)*((∏ i, M g i (σ i))^3*(∏ i, w i)^4) :=
      Nat.mul_le_mul_right _ sub
    _ = _ := by rw [←product]; ring

open WholeSquareRectangleGapLocal (secondParameter secondRows secondCols values axisGap six)

/-- The single-clean-card local pattern defeats the second statistic,
even with a true fourth power at the first card and in the six-gap product. -/
theorem local_second_obstruction {p : ℕ} [Fact p.Prime] (hp : 7 < p) :
    let t := secondParameter p
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3=(values (secondRows t) (secondCols t) i j:ℤ_[p])) ∧
      (∀ i j, IsUnit (g i j)) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧ g.Injective2 ∧
      six (secondRows t) (secondCols t)=(8*t^2*(p+1))^4 ∧
      axisGap (secondRows t) 0*axisGap (secondCols t) 0=(2*t)^4 ∧
      (∀ (i j : I), (i,j) ≠ ((0,0):Cell) → ∀ c w : ℤ,
        axisGap (secondRows t) i*axisGap (secondCols t) j=c*w^4 → (p:ℤ)^2 ∣ c) := by
  dsimp only
  obtain ⟨g,cub,unit,add,inj,val⟩ := WholeSquareRectangleGapLocal.second_local hp
  refine ⟨g,cub,unit,add,inj,WholeSquareRectangleGapLocal.second_six_power _,
    WholeSquareRectangleGapLocal.second_mark_power _,?_⟩
  intro i j ne c w eq
  have depth : padicValInt p (c*w^4)=2 ∨ padicValInt p (c*w^4)=3 := by
    rw [←eq,val i j]
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
  have nz : c*w^4 ≠ 0 := by
    intro z
    rw [z] at depth
    norm_num at depth
  have cn := (mul_ne_zero_iff.mp nz).1
  have wn : w ≠ 0 := fun h => nz (by simp [h])
  rw [padicValInt.mul cn (pow_ne_zero _ wn),WholeSquareBlackboard.padicValInt_pow wn] at depth
  exact (padicValInt_dvd_iff (p:=p) 2 c).mpr (Or.inr (by omega))

#print axioms shared_root_gcd
#print axioms pairWidth_le
#print axioms crossing_cutoff
#print axioms aligned_cutoff
#print axioms aligned_monic_box
#print axioms rechart_no_descent
#print axioms row_aligned_denominator
#print axioms row_aligned_third_shape
#print axioms reduced_gap_le_shape
#print axioms certificate_hits_menu
#print axioms finite_second_sublevel
#print axioms finite_iff_uniform_second
#print axioms second_matching_budget
#print axioms local_second_obstruction

end OMA.SemiMagicCubes.WholeSquareSecondRectangleCofactor
