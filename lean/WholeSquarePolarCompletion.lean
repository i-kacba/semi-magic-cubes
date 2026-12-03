import WholeSquarePolarThue

/-! Exact polar menus for bounded transversals, and the scope of overlap-only bounds. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarCompletion

open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquarePhysicalScale
open WholeSquareArrangementCross WholeSquareSingleLineHeight WholeSquareAdaptiveLineRadical
open WholeSquareTransversalWidths WholeSquarePolarHeight WholeSquareExactPolar
open WholeSquarePolarThue WholeSquarePolarCrossCode

private theorem shared_dvd_width {g : Grid ℤ} (hg : SortedRootGrid g) (i k : I) (h : k≠i) :
    shared hg i ∣ denominator hg i k := by
  have cases : k=leftCol i ∨ k=rightCol i := by
    fin_cases i <;> fin_cases k <;> simp_all [leftCol,rightCol]
  rcases cases with rfl|rfl
  · exact Nat.gcd_dvd_left ..
  · exact Nat.gcd_dvd_right ..

/-- The overlap at any other row divides the numerator of its content
ratio relative to the marked row. -/
theorem other_shared_le_marked_height {g : Grid ℤ} (hg : SortedRootGrid g) (i k : I) (h : i≠k) :
    shared hg k ≤ rowHeight g i := by
  obtain ⟨s,sp,sc,_,bk,fac⟩ := row_fraction hg i k
  obtain ⟨_,_,_,ak,_,_⟩ := row_fraction hg k i
  have gcdp : 0 < (rowScale g i).gcd (rowScale g k) :=
    Nat.gcd_pos_of_pos_left _ (Nat.cast_pos.mp (rowLine hg i).pos)
  rw [Nat.gcd_comm (rowScale g k) (rowScale g i)] at ak
  have same : denominator hg k i = s :=
    Nat.eq_of_mul_eq_mul_left gcdp (ak.symm.trans bk)
  exact (Nat.le_of_dvd sp (same ▸ shared_dvd_width hg k i h)).trans (multiplier_le hg i k sc fac)

private theorem shared_le_content {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    shared hg i ≤ rowScale g i := by
  let L := rowLine hg i
  have hd : (denominator hg i (leftCol i):ℤ) ∣ L.d := by
    change ((root g L.d (leftCol i) 0).den:ℤ) ∣ L.d
    unfold root
    rw [←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have pos : 0 < rowScale g i := Nat.cast_pos.mp L.pos
  exact Nat.le_of_dvd pos ((shared_dvd_width hg i (leftCol i)
    (by fin_cases i <;> decide)).trans (Int.natCast_dvd.mp hd))

theorem shared_bound_of_one {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i : I) {O : ℕ} (ov : shared hg i ≤ O) :
    (∀ k, shared hg k ≤ max O (rowHeight g i)) ∧
    ∀ j, shared (AxialSearch.transpose_grid hg) j ≤ rowHeight g i := by
  refine ⟨?_,fun j => (shared_le_content (AxialSearch.transpose_grid hg) j).trans
    (column_content_le_height hg pr i j)⟩
  intro k
  by_cases h : i=k
  · subst k
    exact ov.trans (le_max_left ..)
  · exact (other_shared_le_marked_height hg i k h).trans (le_max_right ..)

/-- The width of any supplied second row already bounds the marked overlap. -/
theorem shared_bound_of_supplied_width {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    {i k : I} (h : k≠i) :
    (∀ r, shared hg r ≤ max (denominator hg i k) (rowHeight g i)) ∧
    ∀ j, shared (AxialSearch.transpose_grid hg) j ≤ rowHeight g i :=
  shared_bound_of_one hg pr i (Nat.le_of_dvd ((root g _ _ 0).den_pos) (shared_dvd_width hg i k h))

def triple (u : I → ℕ) : Triple := ⟨u 0,u 1,u 2⟩
def toLine (a : Triple) : I → ℕ := ![a.x.toNat,a.y.toNat,a.z.toNat]

private theorem triple_toLine {a : Triple} (ap : PositiveSorted a) : triple (toLine a)=a := by
  refine Triple.ext ?_ ?_ ?_
  · exact Int.toNat_of_nonneg ap.1.le
  · exact Int.toNat_of_nonneg (ap.1.trans ap.2.1).le
  · exact Int.toNat_of_nonneg (ap.1.trans (ap.2.1.trans ap.2.2)).le

private theorem toLine_triple (u : I → ℕ) : toLine (triple u)=u := by
  funext j
  fin_cases j <;> simp [toLine,triple]

private theorem row_primitive {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    lineContent (rowRoot g i)=1 := by
  let L := rowLine hg i
  have p : 0<rowScale g i := Nat.cast_pos.mp L.pos
  have a (k : I) : (g i k).natAbs=rowScale g i*rowRoot g i k := by
    have e := congrArg Int.natAbs (L.eq k)
    change (g i k).natAbs = ((rowScale g i:ℤ)*(rowRoot g i k:ℤ)).natAbs at e
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using e
  apply Nat.eq_of_mul_eq_mul_left p
  conv_rhs => rw [mul_one]
  change _ = Nat.gcd (g i 0).natAbs (Nat.gcd (g i 1).natAbs (g i 2).natAbs)
  rw [a 0,a 1,a 2,Nat.gcd_mul_left,Nat.gcd_mul_left]
  rfl

private theorem polar_last_scale {s : ℤ} (sp : 0 < s) (a : Triple) :
    (reducedPolar (WholeSquareExactPolar.scale s a)).z = (reducedPolar a).z := by
  have h : raw (WholeSquareExactPolar.scale s a) = WholeSquareExactPolar.scale (s^2) (raw a) := by
    ext <;> dsimp [raw,WholeSquareExactPolar.scale,WholeSquareReverseRowConjugate.polar] <;> ring
  unfold reducedPolar
  rw [h]
  have e : gcd3 (WholeSquareExactPolar.scale (s^2) (raw a)) = s^2*gcd3 (raw a) := by
    simp [gcd3,WholeSquareExactPolar.scale,WholeSquarePolarHeight.content,Int.natAbs_mul,Nat.gcd_mul_left]
  change (s^2*(raw a).z)/gcd3 (WholeSquareExactPolar.scale (s^2) (raw a)) = (raw a).z/gcd3 (raw a)
  rw [e]
  exact Int.mul_ediv_mul_of_pos _ _ (sq_pos_of_pos sp)

theorem row_mem_lineTable {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) (V : ℤ) :
    triple (rowRoot g i) ∈ lineTable V ↔ lineLast g i ≤ V := by
  let L := rowLine hg i
  let a := triple (rowRoot g i)
  have phy : (⟨g i 0,g i 1,g i 2⟩ : Triple) = WholeSquareExactPolar.scale L.d a :=
    Triple.ext (L.eq 0) (L.eq 1) (L.eq 2)
  have pol : lineLast g i = (reducedPolar a).z := by
    change (reducedPolar (⟨g i 0,g i 1,g i 2⟩ : Triple)).z = _
    rw [phy,polar_last_scale L.pos]
  have ap : PositiveSorted a := ⟨row_pos hg i 0, row_mono hg i (by decide : (0:I)<1),
    row_mono hg i (by decide : (1:I)<2)⟩
  have ag : gcd3 a=1 := by
    have h : gcd3 a = (lineContent (rowRoot g i):ℤ) := by
      simp only [a,gcd3,WholeSquarePolarHeight.content,triple,Int.natAbs_natCast]
      rfl
    rw [h,row_primitive hg i,Nat.cast_one]
  rw [mem_lineTable,pol]
  exact ⟨fun h => h.2.2,fun h => ⟨ap,ag,h⟩⟩

private theorem row_height_of_polar {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) {V : ℕ}
    (cap : lineLast g i ≤ V) : rowHeight g i ≤ 3*V^2 := by
  have h := inverse_height (hg.2.1 i 0) (hg.2.2.1 i (by decide : (0:I)<1))
    (hg.2.2.1 i (by decide : (1:I)<2))
  have p : 0<lineLast g i := h.1
  let L := rowLine hg i
  have e : g i 2 / content (g i 0) (g i 1) (g i 2) = (rowHeight g i:ℤ) := by
    change g L.r 2 / L.d = _
    rw [L.eq,mul_comm,Int.mul_ediv_cancel _ L.pos.ne']
    rfl
  rw [e] at h
  have b := h.2.2.1.trans_lt (h.2.2.2.1.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le cap 2) (by decide : (0:ℤ)≤3)))
  exact_mod_cast b.le

theorem height_of_polar_and_transversal {B : ℕ → ℕ → ℕ} (thue : ThueBound B)
    {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    {V K : ℕ} (small : ∃ (i : I) (σ : Equiv.Perm I), lineLast g i ≤ V ∧ normalized g σ ≤ K) :
    g 2 2 < (3*(V:ℤ)^2)^2*(thueMenuBound B (3*V^2) K:ℤ)^3 := by
  obtain ⟨i,σ,v,k⟩ := small
  have h := height_of_transversal thue hg pr i σ (row_height_of_polar hg i v) k
  push_cast at h
  exact h

theorem normalized_transpose {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (σ : Equiv.Perm I) : normalized (fun i j => g j i) σ.symm = normalized g σ := by
  let ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => pr p hp (fun i j => all j i)
  rw [transversal_exact ht pt σ.symm,transversal_exact hg pr σ]
  have sh : sharedProduct ht = sharedProduct hg := by
    unfold sharedProduct
    exact mul_comm _ _
  rw [sh]
  congr 1
  have p := Equiv.prod_comp σ (fun j => (crossGcd (fun a b => g b a) j (σ.symm j):ℤ))
  rw [←p]
  apply Finset.prod_congr rfl
  intro i _
  rw [σ.symm_apply_apply]
  change (Nat.gcd (colRoot g i (σ i)) (rowRoot g i (σ i)):ℤ) = crossGcd g i (σ i)
  rw [Nat.gcd_comm]
  rfl

/-- The marked line can be chosen on either axis and the matching on the original grid. -/
theorem height_of_any_polar_and_transversal {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (thue : ThueBound bugeaudGyoryBound) {V K : ℕ}
    (small : ∃ i, lineLast g i ≤ V ∨ lineLast (fun a b => g b a) i ≤ V)
    (score : ∃ σ : Equiv.Perm I, normalized g σ ≤ K) :
    g 2 2 < (3*(V:ℤ)^2)^2*(thueMenuBound bugeaudGyoryBound (3*V^2) K:ℤ)^3 := by
  obtain ⟨i,hi|hi⟩ := small
  all_goals obtain ⟨σ,hs⟩ := score
  · exact height_of_polar_and_transversal thue hg pr ⟨i,σ,hi,hs⟩
  · have pt : Primitive (fun i j => g j i) := fun p hp all => pr p hp (fun i j => all j i)
    exact height_of_polar_and_transversal thue (AxialSearch.transpose_grid hg) pt
      ⟨i,σ.symm,hi,(normalized_transpose hg pr σ).le.trans hs⟩

theorem crossed_polar_height {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i j : I) :
    g 2 2 < 9*((lineLast g i)^2)*((lineLast (fun a b => g b a) j)^2) := by
  have h := cell_factors hg pr i j
  have p : 0<crossGcd g i j :=
    Nat.pos_of_mul_pos_left (h ▸ Int.natAbs_pos.mpr (hg.2.1 i j).ne')
  have e := mul_le_mul_of_nonneg_left (show (1:ℤ)≤crossGcd g i j by exact_mod_cast p)
    (hg.2.1 2 2).le
  rw [mul_one] at e
  exact (e.trans_lt (crossing hg pr i j)).trans_eq (by ring)

theorem crossed_polar_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    (i j : I) {V W : ℤ} (v : lineLast g i ≤ V) (w : lineLast (fun a b => g b a) j ≤ W) :
    g 2 2 < 9*V^2*W^2 := by
  have pos {a : Grid ℤ} (ha : SortedRootGrid a) (r : I) : 0 < lineLast a r :=
    (inverse_height (ha.2.1 r 0) (ha.2.2.1 r (by decide : (0:I)<1))
      (ha.2.2.1 r (by decide : (1:I)<2))).1
  have hv := pow_le_pow_left₀ (pos hg i).le v 2
  have hw := pow_le_pow_left₀ (pos (AxialSearch.transpose_grid hg) j).le w 2
  exact (crossed_polar_height hg pr i j).trans_le
    (mul_le_mul (mul_le_mul_of_nonneg_left hv (by decide)) hw (sq_nonneg _) (by positivity))

private theorem data_of_menu {V : ℤ} {a : Triple} (h : a ∈ lineTable V) :
    (∀ j, 0<toLine a j) ∧ StrictMono (toLine a) ∧ lineContent (toLine a)=1 := by
  obtain ⟨ord,gcd,_⟩ := (mem_lineTable V a).mp h
  have eq := triple_toLine ord
  have e0 : ((toLine a 0 : ℕ):ℤ)=a.x := congrArg Triple.x eq
  have e1 : ((toLine a 1 : ℕ):ℤ)=a.y := congrArg Triple.y eq
  have e2 : ((toLine a 2 : ℕ):ℤ)=a.z := congrArg Triple.z eq
  refine ⟨?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact Int.natCast_pos.mp (e0 ▸ ord.1)
    · exact Int.natCast_pos.mp (e1 ▸ ord.1.trans ord.2.1)
    · exact Int.natCast_pos.mp (e2 ▸ ord.1.trans (ord.2.1.trans ord.2.2))
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    · exact Int.ofNat_lt.mp (e0 ▸ e1 ▸ ord.2.1)
    · exact Int.ofNat_lt.mp (e1 ▸ e2 ▸ ord.2.2)
  · have g1 := congrArg gcd3 eq
    rw [gcd] at g1
    change gcd3 (triple (toLine a)) = 1 at g1
    simp only [gcd3,WholeSquarePolarHeight.content,triple,Int.natAbs_natCast] at g1
    exact_mod_cast g1

/-- Two bounded polar coordinates give an exact finite search by the four
integer cube tests. Both positions may be chosen separately for each grid. -/
theorem exact_polar_cross_search (V W : ℤ) :
    (∃ (g : Grid ℤ), SortedRootGrid g ∧ Primitive g ∧
      ∃ i j, lineLast g i ≤ V ∧ lineLast (fun a b => g b a) j ≤ W) ↔
    ∃ (i j : I) (a b : Triple), a ∈ lineTable V ∧ b ∈ lineTable W ∧
      ∀ k l, k≠i → l≠j → ∃ z : ℤ, 0<z ∧ z^3=crossCode (toLine a) (toLine b) i j k l := by
  constructor
  · rintro ⟨g,hg,pr,i,j,vi,vj⟩
    let ht := AxialSearch.transpose_grid hg
    refine ⟨i,j,triple (rowRoot g i),triple (rowRoot (fun a b => g b a) j),
      (row_mem_lineTable hg i V).mpr vi,(row_mem_lineTable ht j W).mpr vj,?_⟩
    intro k l _ _
    refine ⟨g k l,hg.2.1 k l,?_⟩
    rw [toLine_triple,toLine_triple]
    exact crossCode_eq hg pr i j k l
  · rintro ⟨i,j,a,b,ha,hb,test⟩
    obtain ⟨ap,as_,ag⟩ := data_of_menu ha
    obtain ⟨bp,bs,bg⟩ := data_of_menu hb
    obtain ⟨g,hg,pr,hr,hc⟩ := (normalized_cross_extension_iff i j (toLine a) (toLine b)
      ap bp as_ bs ag bg).mpr test
    have hc' : rowRoot (fun a b => g b a) j=toLine b := hc
    exact ⟨g,hg,pr,i,j,
      (row_mem_lineTable hg i V).mp (by rwa [hr,triple_toLine ((mem_lineTable V a).mp ha).1]),
      (row_mem_lineTable (AxialSearch.transpose_grid hg) j W).mp
        (by rwa [hc',triple_toLine ((mem_lineTable W b).mp hb).1])⟩

#print axioms other_shared_le_marked_height
#print axioms shared_bound_of_one
#print axioms shared_bound_of_supplied_width
#print axioms row_mem_lineTable
#print axioms height_of_polar_and_transversal
#print axioms normalized_transpose
#print axioms height_of_any_polar_and_transversal
#print axioms crossed_polar_height
#print axioms crossed_polar_cutoff
#print axioms exact_polar_cross_search

end OMA.SemiMagicCubes.WholeSquarePolarCompletion
