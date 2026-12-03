import WholeSquareCornerMixedClass
import WholeSquareSecondRectangleCofactor

/-! Transfer between physical gap products and the fixed-corner parameters. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerMixedGrid

open ResearchClaims WholeSquareCornerRatioLine WholeSquareCornerRatioGrid
open WholeSquareCornerMixedClass WholeSquarePrimitiveFiniteness
open WholeSquareNineCornerCharts (left right)
open WholeSquareCanonicalFibres (FibreFinite ordered_rectangle)
open WholeSquareProjectiveSectionSupport (ratioMenu finite_ratio_menu)

def signedGap {R : Type} [Sub R] (f : I → R) (i : I) := f (right i)-f (left i)

def rawMixed (g : Grid ℤ) (e f : Perm) (i j : I) : ℚ :=
  signedGap (fun k => (g (e k) (f 0):ℚ)^3) i *
  signedGap (fun l => (g (e 0) (f l):ℚ)^3) j

theorem raw_mixed_values {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i j : I) :
    rawMixed g e f i j =
      ((g (e 0) (f 0):ℚ)^2)^3 *
      mixed 1 (H (known g e f)) (V (known g e f)) (unknown g e f) i j := by
  let a := (g (e 0) (f 0):ℚ)
  have ap : (g (e 0) (f 0):ℚ)≠0 := by exact_mod_cast (hg.2.1 (e 0) (f 0)).ne'
  have an : a≠0 := ap
  let s := known g e f
  let p := unknown g e f
  have row (k : I) : (norm g e f k 0)^3=(![1,1+V s,p.1] : I → ℚ) k := by
    fin_cases k
    · simp [WholeSquareCornerRatioGrid.norm,ap]
    · simp [s,V,known]
    · rfl
  have col (k : I) : (norm g e f 0 k)^3=(![1,1+H s,p.2] : I → ℚ) k := by
    fin_cases k
    · simp [WholeSquareCornerRatioGrid.norm,ap]
    · simp [s,H,known]
    · rfl
  have rv : rowGap 1 (V s) p.1 i =
      signedGap (fun k => (norm g e f k 0)^3) i := by
    dsimp only [signedGap]
    rw [row (right i),row (left i)]
    fin_cases i <;> first | rfl | simp [rowGap,left,right,WholeSquareNineCornerCharts.pairIndex,indexPair]
  have cv : colGap 1 (H s) p.2 j =
      signedGap (fun k => (norm g e f 0 k)^3) j := by
    dsimp only [signedGap]
    rw [col (right j),col (left j)]
    fin_cases j <;> first | rfl | simp [colGap,left,right,WholeSquareNineCornerCharts.pairIndex,indexPair]
  change rawMixed g e f i j = (a^2)^3*mixed 1 (H s) (V s) p i j
  rw [mixed,rv,cv]
  simp only [rawMixed,signedGap,WholeSquareCornerRatioGrid.norm,div_pow,←sub_div]
  field_simp [ap,an]
  ring

theorem physical_class_iff {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i j : I) (d : ℚ) :
    HasClass d (rawMixed g e f i j) ↔
      HasClass d (mixed 1 (H (known g e f)) (V (known g e f)) (unknown g e f) i j) := by
  rw [raw_mixed_values hg]
  exact class_mul_cube _ _ _ (pow_ne_zero _ (by exact_mod_cast (hg.2.1 (e 0) (f 0)).ne'))

/-- Products computed using either direction of a pair have the same cube class. -/
theorem signed_product_class (d a b : ℚ) :
    (HasClass d ((-a)*b) ↔ HasClass d (a*b)) ∧
    (HasClass d (a*(-b)) ↔ HasClass d (a*b)) := by
  simp only [neg_mul,mul_neg,class_neg,and_self]

private theorem pair_under_permutation : ∀ (e : Perm) (i : I),
    (e (left i)=left (e i) ∧ e (right i)=right (e i)) ∨
    (e (left i)=right (e i) ∧ e (right i)=left (e i)) := by decide

private theorem row_difference {g : Grid ℤ} (hg : SortedRootGrid g) (e : Perm) (i c : I) :
    let m : ℚ := WholeSquareRectangleGapClasses.V g (e i)
    signedGap (fun k => (g (e k) c:ℚ)^3) i=m ∨ signedGap (fun k => (g (e k) c:ℚ)^3) i= -m := by
  have h := AxialSearch.rectangle hg (e (right i)) (e (left i)) c 0
  have hq : (g (e (right i)) c:ℚ)^3+(g (e (left i)) 0:ℚ)^3=
      (g (e (left i)) c:ℚ)^3+(g (e (right i)) 0:ℚ)^3 := by exact_mod_cast h
  have eq : (g (e (right i)) c:ℚ)^3-(g (e (left i)) c:ℚ)^3 =
      (g (e (right i)) 0:ℚ)^3-(g (e (left i)) 0:ℚ)^3 := by linarith only [hq]
  have mono : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have pos := sub_pos.mpr (mono (hg.2.2.2.1 0 (WholeSquareRectangleGapClasses.left_lt_right (e i))))
  have vm : (WholeSquareRectangleGapClasses.V g (e i):ℚ) =
      (g (right (e i)) 0:ℚ)^3-(g (left (e i)) 0:ℚ)^3 := by
    have h : (WholeSquareRectangleGapClasses.V g (e i):ℤ) =
        g (right (e i)) 0^3-g (left (e i)) 0^3 := Int.natAbs_of_nonneg pos.le
    exact_mod_cast h
  dsimp only [signedGap]
  rw [eq,vm]
  rcases pair_under_permutation e i with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact Or.inl (by rw [hl,hr])
  · exact Or.inr (by rw [hl,hr]; ring)

/-- The sign convention in the working frame preserves the class of
the product of the two actual positive cube gaps. -/
theorem raw_class_actual {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i j : I) (d : ℚ) :
    HasClass d (rawMixed g e f i j) ↔ HasClass d
      ((WholeSquareRectangleGapClasses.V g (e i):ℚ)*(WholeSquareRectangleGapClasses.H g (f j):ℚ)) := by
  have row := row_difference hg e i (f 0)
  have col := row_difference (AxialSearch.transpose_grid hg) f j (e 0)
  change (signedGap (fun k => (g (e 0) (f k):ℚ)^3) j =
      (WholeSquareRectangleGapClasses.H g (f j):ℚ)) ∨
    (signedGap (fun k => (g (e 0) (f k):ℚ)^3) j =
      -(WholeSquareRectangleGapClasses.H g (f j):ℚ)) at col
  rcases row with r|r <;> rcases col with c|c <;> rw [rawMixed,r,c] <;>
    first | rfl | simp only [neg_mul,mul_neg,neg_neg,class_neg]

private theorem chart_completion {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) :
    unknown g e f ∈ completions 1 (H (known g e f)) (V (known g e f)) :=
  (physical_ratio_slice hg e f (0,0) (0,0) rfl).1

private theorem shape_positive {s : ℚ×ℚ} (hs : 1<s.1) (ht : 1<s.2) : 0<H s ∧ 0<V s := by
  have cb : StrictMono (fun x : ℚ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  exact ⟨sub_pos.mpr (by simpa using cb hs),sub_pos.mpr (by simpa using cb ht)⟩

theorem finite_shared_class (fr : FibreFinite) (fg : GenusTwoFinite)
    (e f : Perm) (er : e 0<e 1) (fc : f 0<f 1)
    {r d : ℚ} (rp : 0<r) (rs : r<1) (dn : d≠0)
    {i j : I} (shared : SharesOne i j) :
    {g ∈ candidates | rectangleRatio g e f=r ∧ HasClass d (rawMixed g e f i j)}.Finite := by
  let F (s : ℚ×ℚ) := {p ∈ completions 1 (H s) (V s) | HasClass d (mixed 1 (H s) (V s) p i j)}
  have hf (s : ℚ×ℚ) (a : 1<s.1) (b : 1<s.2) : (F s).Finite :=
    finite_shared_completions fg (by decide) (shape_positive a b).1 (shape_positive a b).2 dn shared
  apply (finite_corner_completion fr e f er fc rp rs F hf).subset
  rintro g ⟨hg,hr,hc⟩
  exact ⟨hg,hr,chart_completion hg.1 e f,(physical_class_iff hg.1 e f i j d).mp hc⟩

theorem finite_cross_of_left_classes (fr : FibreFinite) (fg : GenusTwoFinite)
    (e f : Perm) (er : e 0<e 1) (fc : f 0<f 1)
    {r d : ℚ} (rp : 0<r) (rs : r<1)
    {i j : I} (hi : i≠2) {S : Set ℚ} (fs : S.Finite) (sn : ∀ s ∈ S, s≠0) :
    {g ∈ candidates | rectangleRatio g e f=r ∧ HasClass d (rawMixed g e f i j) ∧
      ∃ s ∈ S, HasClass s (rowGap 1 (V (known g e f)) (unknown g e f).1 i)}.Finite := by
  let F (b : ℚ×ℚ) := {p ∈ completions 1 (H b) (V b) | HasClass d (mixed 1 (H b) (V b) p i j) ∧
    ∃ s ∈ S, HasClass s (rowGap 1 (V b) p.1 i)}
  have hf (s : ℚ×ℚ) (a : 1<s.1) (b : 1<s.2) : (F s).Finite :=
    finite_disjoint_of_left_classes fg (by decide) (shape_positive a b).1 (shape_positive a b).2 hi fs sn
  apply (finite_corner_completion fr e f er fc rp rs F hf).subset
  rintro g ⟨hg,hr,hc,hs⟩
  exact ⟨hg,hr,chart_completion hg.1 e f,(physical_class_iff hg.1 e f i j d).mp hc,hs⟩

private theorem valid_ratio {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm)
    (er : e 0<e 1) (fc : f 0<f 1) :
    0<rectangleRatio g e f ∧ rectangleRatio g e f<1 := by
  rw [rectangleRatio_physical hg]
  have p (i j : I) : (0:ℚ)<g (e i) (f j) := by exact_mod_cast hg.2.1 (e i) (f j)
  have b : (g (e 0) (f 0):ℚ)<g (e 0) (f 1) := by exact_mod_cast hg.2.2.1 (e 0) fc
  have c : (g (e 0) (f 0):ℚ)<g (e 1) (f 0) := by exact_mod_cast hg.2.2.2.1 (f 0) er
  have rel : (g (e 1) (f 1):ℚ)^3+(g (e 0) (f 0):ℚ)^3=
      (g (e 1) (f 0):ℚ)^3+(g (e 0) (f 1):ℚ)^3 := by
    exact_mod_cast (AxialSearch.rectangle hg (e 1) (e 0) (f 1) (f 0)).trans (add_comm _ _)
  have h := ordered_rectangle (p 0 0) (p 0 1) (p 1 0) (p 1 1) b c rel
  exact ⟨h.1,h.2.1⟩

private theorem menu_hit {g : Grid ℤ} (hg : SortedRootGrid g) (a b : I) {K : ℕ}
    (cap : WholeSquareSecondRectangleCofactor.CofactorAtMost g K (a,b)) :
    rectangleRatio g (chartOrder a) (chartOrder b) ∈ ratioMenu K ∩ Set.Ioo 0 1 := by
  let e := chartOrder a
  let f := chartOrder b
  have h := WholeSquarePairedRectangleMenus.rectangle_in_all
    (WholeSquareSecondRectangleCofactor.certificate_hits_menu hg cap) e f
      (chartOrder_indices a).2.2 (chartOrder_indices b).2.2
  have eq : WholeSquarePairedRectangleMenus.crossRatio g e f 1=rectangleRatio g e f :=
    (rectangleRatio_physical hg e f).symm
  rw [eq] at h
  have v := valid_ratio hg e f (chartOrder_first_lt a) (chartOrder_first_lt b)
  obtain ⟨t,ht,hr|hr⟩ := h
  · exact hr.symm ▸ ht
  · have bigger := (one_lt_inv₀ v.1).2 v.2
    exact False.elim ((not_lt_of_ge bigger.le) (hr ▸ ht.2.2))

/-- The first rectangle may be selected by its fourth-power cofactor.
The second rectangle shares exactly one omitted row or column. -/
theorem finite_fourth_shared
    (dg : WholeSquareIdentityPowers.DarmonGranville) (fr : FibreFinite) (fg : GenusTwoFinite)
    (a b : I) (K : ℕ) {d : ℚ} (dn : d≠0) {i j : I} (shared : SharesOne i j) :
    {g ∈ candidates | WholeSquareSecondRectangleCofactor.CofactorAtMost g K (a,b) ∧
      HasClass d (rawMixed g (chartOrder a) (chartOrder b) i j)}.Finite := by
  let e := chartOrder a
  let f := chartOrder b
  let R := ratioMenu K ∩ Set.Ioo 0 1
  let F (r : ℚ) := {g ∈ candidates | rectangleRatio g e f=r ∧ HasClass d (rawMixed g e f i j)}
  have Rf : R.Finite := (finite_ratio_menu dg K).subset Set.inter_subset_left
  apply (Rf.biUnion (t:=F) (fun r hr =>
    finite_shared_class fr fg e f (chartOrder_first_lt a) (chartOrder_first_lt b) hr.2.1 hr.2.2 dn shared)).subset
  rintro g ⟨hg,cap,hm⟩
  exact Set.mem_iUnion₂.mpr ⟨rectangleRatio g e f,menu_hit hg.1 a b cap,hg,rfl,hm⟩

theorem finite_fourth_shared_actual
    (dg : WholeSquareIdentityPowers.DarmonGranville) (fr : FibreFinite) (fg : GenusTwoFinite)
    (a b k l : I) (K : ℕ) {d : ℚ} (dn : d≠0)
    (shared : (a≠k ∧ b=l) ∨ (a=k ∧ b≠l)) :
    {g ∈ candidates | WholeSquareSecondRectangleCofactor.CofactorAtMost g K (a,b) ∧
      HasClass d ((WholeSquareRectangleGapClasses.V g k:ℚ)*(WholeSquareRectangleGapClasses.H g l:ℚ))}.Finite := by
  let e := chartOrder a
  let f := chartOrder b
  have ea : e 2=a := (chartOrder_indices a).2.2
  have fb : f 2=b := (chartOrder_indices b).2.2
  have sh : SharesOne (e.symm k) (f.symm l) := by
    rcases shared with ⟨a1,b1⟩|⟨a1,b1⟩
    · refine Or.inl ⟨?_,?_⟩
      · intro same
        exact a1 (ea.symm.trans (by rw [←same,Equiv.apply_symm_apply]))
      · rw [←b1,←fb,Equiv.symm_apply_apply]
    · refine Or.inr ⟨?_,?_⟩
      · rw [←a1,←ea,Equiv.symm_apply_apply]
      · intro same
        exact b1 (fb.symm.trans (by rw [←same,Equiv.apply_symm_apply]))
  apply (finite_fourth_shared dg fr fg a b K dn sh).subset
  rintro g ⟨hg,cap,h⟩
  refine ⟨hg,cap,(raw_class_actual hg.1 e f _ _ d).mpr ?_⟩
  simpa only [Equiv.apply_symm_apply] using h

def SharedOmissions (a b k l : I) : Prop := (a≠k ∧ b=l) ∨ (a=k ∧ b≠l)

theorem finite_shared_sublevel
    (dg : WholeSquareIdentityPowers.DarmonGranville) (fr : FibreFinite) (fg : GenusTwoFinite)
    (K L : ℕ) :
    {g ∈ candidates | ∃ a b k l : I, SharedOmissions a b k l ∧
      WholeSquareSecondRectangleCofactor.CofactorAtMost g K (a,b) ∧
      ∃ d ∈ Set.Icc (1:ℕ) L,
        HasClass (d:ℚ) ((WholeSquareRectangleGapClasses.V g k:ℚ)*
          (WholeSquareRectangleGapClasses.H g l:ℚ))}.Finite := by
  let F (z : Cell × Cell) (d : ℕ) :=
    {g ∈ candidates | WholeSquareSecondRectangleCofactor.CofactorAtMost g K z.1 ∧
      HasClass (d:ℚ) ((WholeSquareRectangleGapClasses.V g z.2.1:ℚ)*
        (WholeSquareRectangleGapClasses.H g z.2.2:ℚ)) ∧
      SharedOmissions z.1.1 z.1.2 z.2.1 z.2.2}
  have f (z : Cell × Cell) (d : ℕ) (hd : d ∈ Set.Icc (1:ℕ) L) : (F z d).Finite := by
    by_cases sh : SharedOmissions z.1.1 z.1.2 z.2.1 z.2.2
    · have h0 : (d:ℚ)≠0 := by exact_mod_cast (show d≠0 by have := hd.1; omega)
      exact (finite_fourth_shared_actual dg fr fg _ _ _ _ K h0 sh).subset
        (fun _ hg => ⟨hg.1,hg.2.1,hg.2.2.1⟩)
    · have eq : F z d=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hg => sh hg.2.2.2)
      rw [eq]
      exact Set.finite_empty
  have ff := Set.finite_iUnion (fun z : Cell × Cell =>
    (Set.finite_Icc (a:=1) (b:=L)).biUnion fun d hd => f z d hd)
  apply ff.subset
  rintro g ⟨hg,a,b,k,l,sh,cap,d,hd,hm⟩
  exact Set.mem_iUnion.mpr ⟨((a,b),(k,l)),Set.mem_iUnion₂.mpr ⟨d,hd,hg,cap,hm,sh⟩⟩

#print axioms raw_mixed_values
#print axioms physical_class_iff
#print axioms signed_product_class
#print axioms raw_class_actual
#print axioms finite_shared_class
#print axioms finite_cross_of_left_classes
#print axioms finite_fourth_shared
#print axioms finite_fourth_shared_actual
#print axioms finite_shared_sublevel

end OMA.SemiMagicCubes.WholeSquareCornerMixedGrid
