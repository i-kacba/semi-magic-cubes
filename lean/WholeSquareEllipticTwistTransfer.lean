import WholeSquareCornerMixedGrid

/-! A finite relative twist menu on a card adjacent to a small fourth-power
cofactor suffices for finiteness. The arithmetic geometry inputs are explicit. -/
namespace OMA.SemiMagicCubes.WholeSquareEllipticTwistTransfer

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCornerRatioLine (I completions GenusTwoFinite)
open WholeSquareCornerRatioGrid
open WholeSquareCornerMixedClass WholeSquareCornerMixedGrid
open WholeSquareCanonicalFibres (FibreFinite ordered_rectangle)
open WholeSquareProjectiveSectionSupport (ratioMenu finite_ratio_menu)
open WholeSquareSecondRectangleCofactor (CofactorAtMost certificate_hits_menu)

/-- The shifted ordinate equals the moving gap, including its sign. -/
theorem shifted_ordinate {x y K B : ℚ} (gap : y^3-x^3=K) :
    (4*(x^3+y^3)-4*(2*B+K))/8=x^3-B := by
  linear_combination gap / 2

theorem shifted_numerator_gcd {x y u v H V B C : ℚ}
    (h : y^3-x^3=H) (k : v^3-u^3=V) :
    (((4*(x^3+y^3)-4*(2*B+H))/8).num.natAbs).gcd
      (((4*(u^3+v^3)-4*(2*C+V))/8).num.natAbs) =
    ((x^3-B).num.natAbs).gcd ((u^3-C).num.natAbs) := by
  rw [shifted_ordinate h,shifted_ordinate k]

/-- Pulling a rational valuation into a field with ramification index e
cannot turn a nonzero cube digit into a cube valuation unless 3 divides e. -/
theorem ramification_required {e n : ℤ} (cube : 3 ∣ e*n) (noncube : ¬ 3 ∣ n) :
    3 ∣ e := by
  have p : Prime (3 : ℤ) := by norm_num
  exact (p.dvd_mul.mp cube).resolve_right noncube

/-- Independent cube rescalings leave the relative twist class invariant. -/
theorem relative_scale {a b d s t : ℚ} (sn : s≠0) (tn : t≠0) :
    HasClass d ((s^3*a)/(t^3*b)) ↔ HasClass d (a/b) := by
  have eq : (s^3*a)/(t^3*b)=(s/t)^3*(a/b) := by
    rw [div_pow,div_mul_div_comm]
  rw [eq]
  exact class_mul_cube _ _ _ (div_ne_zero sn tn)

/-- The nonzero relative twist, represented by d without division by a gap. -/
def RelativeClass (d a b : ℚ) : Prop := ∃ z : ℚ, z≠0 ∧ a=d*b*z^3

/-- Equality of the short Weierstrass coefficients under a rational
Weierstrass scaling occurs exactly for a trivial relative twist. -/
theorem relative_model_iff {a b : ℚ} :
    (∃ t : ℚ, t≠0 ∧ 16*a^2=t^6*(16*b^2)) ↔ RelativeClass 1 a b := by
  constructor
  · rintro ⟨t,tn,h⟩
    have e : (a-b*t^3)*(a+b*t^3)=0 := by linear_combination h/16
    rcases mul_eq_zero.mp e with h|h
    · exact ⟨t,tn,by simpa using sub_eq_zero.mp h⟩
    · refine ⟨-t,neg_ne_zero.mpr tn,?_⟩
      linear_combination h
  · rintro ⟨t,tn,h⟩
    exact ⟨t,tn,by rw [h]; ring⟩

private theorem shared_class {H V X U d : ℚ} (dn : d≠0)
    {i j : I} (shared : SharesOne i j)
    (h : RelativeClass d (rowGap 1 V X i) (colGap 1 H U j)) :
    HasClass (if i=2 then V^2/d else d*H^2) (mixed 1 H V (X,U) i j) := by
  obtain ⟨z,zn,hz⟩ := h
  rcases shared with ⟨in2,rfl⟩|⟨rfl,jn2⟩
  · have eq : rowGap 1 V X i=d*H*z^3 := hz
    refine ⟨z,?_⟩
    simp only [in2,if_false,mixed]
    rw [show colGap 1 H U 2=H by rfl,eq]
    ring
  · have eq : V=d*colGap 1 H U j*z^3 := hz
    refine ⟨z⁻¹,?_⟩
    change V*colGap 1 H U j=(if (2:I)=2 then V^2/d else d*H^2)*(z⁻¹)^3
    rw [if_pos rfl]
    field_simp [dn,zn]
    rw [show V*colGap 1 H U j*d*z^3=V*V by
      calc
        V*colGap 1 H U j*d*z^3=V*(d*colGap 1 H U j*z^3) := by ring
        _=V*V := by rw [←eq]]
    ring

private theorem normalized_gap (p a b : ℚ) (pn : p≠0) :
    p^3*((b/p)^3-(a/p)^3)=b^3-a^3 := by
  field_simp [pn]

open WholeSquareNineCornerCharts (left right)
open WholeSquareRectangleGapClasses (left_lt_right)

private theorem pair_under_permutation : ∀ (e : Perm) (i : I),
    (e (left i)=left (e i) ∧ e (right i)=right (e i)) ∨
      (e (left i)=right (e i) ∧ e (right i)=left (e i)) := by decide

private theorem row_representative {g : Grid ℤ} (hg : SortedRootGrid g) (e : Perm) (c i : I) :
    ∃ eps : ℚ, (eps=1 ∨ eps= -1) ∧
      signedGap (fun k => (g (e k) c:ℚ)^3) i = eps*(WholeSquareRectangleGapClasses.V g (e i):ℚ) := by
  have h := AxialSearch.rectangle hg (e (right i)) (e (left i)) c 0
  have hq : (g (e (right i)) c:ℚ)^3+(g (e (left i)) 0:ℚ)^3=
      (g (e (left i)) c:ℚ)^3+(g (e (right i)) 0:ℚ)^3 := by exact_mod_cast h
  have eq : signedGap (fun k => (g (e k) c:ℚ)^3) i =
      (g (e (right i)) 0:ℚ)^3-(g (e (left i)) 0:ℚ)^3 := by
    unfold signedGap
    linarith only [hq]
  have mono : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have pos := sub_pos.mpr (mono (hg.2.2.2.1 0 (left_lt_right (e i))))
  have vm : (WholeSquareRectangleGapClasses.V g (e i):ℚ) =
      (g (right (e i)) 0:ℚ)^3-(g (left (e i)) 0:ℚ)^3 := by
    have h : (WholeSquareRectangleGapClasses.V g (e i):ℤ) =
        g (right (e i)) 0^3-g (left (e i)) 0^3 := Int.natAbs_of_nonneg pos.le
    exact_mod_cast h
  rcases pair_under_permutation e i with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact ⟨1,Or.inl rfl,by rw [eq,hl,hr,vm,one_mul]⟩
  · exact ⟨-1,Or.inr rfl,by rw [eq,hl,hr,vm]; ring⟩

private theorem normalized_row {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i : I) :
    ∃ eps : ℚ, (eps=1 ∨ eps= -1) ∧
      (g (e 0) (f 0):ℚ)^3*rowGap 1 (V (known g e f)) (unknown g e f).1 i =
        eps*(WholeSquareRectangleGapClasses.V g (e i):ℚ) := by
  have pn : (g (e 0) (f 0):ℚ)≠0 := by exact_mod_cast (hg.2.1 ..).ne'
  have row (k : I) : (norm g e f k 0)^3=(![1,1+V (known g e f),(unknown g e f).1] : I → ℚ) k := by
    fin_cases k
    · simp [WholeSquareCornerRatioGrid.norm,pn]
    · simp [V,known]
    · rfl
  have rv : rowGap 1 (V (known g e f)) (unknown g e f).1 i =
      signedGap (fun k => (norm g e f k 0)^3) i := by
    dsimp only [signedGap]
    rw [row (right i),row (left i)]
    fin_cases i <;> first | rfl | simp [rowGap,left,right,WholeSquareNineCornerCharts.pairIndex,indexPair]
  rw [rv]
  simp only [signedGap,WholeSquareCornerRatioGrid.norm,normalized_gap _ _ _ pn]
  exact row_representative hg e (f 0) i

private theorem normalized_col {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (j : I) :
    ∃ eps : ℚ, (eps=1 ∨ eps= -1) ∧
      (g (e 0) (f 0):ℚ)^3*colGap 1 (H (known g e f)) (unknown g e f).2 j =
        eps*(WholeSquareRectangleGapClasses.H g (f j):ℚ) :=
  normalized_row (AxialSearch.transpose_grid hg) f e j

/-- The physical ratio of the two gaps on any card preserves its relative
twist in the first rectangle's normalized coordinates. -/
theorem chart_relative_class {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i j : I)
    {d : ℚ} (h : RelativeClass d (WholeSquareRectangleGapClasses.V g (e i):ℚ)
      (WholeSquareRectangleGapClasses.H g (f j):ℚ)) :
    RelativeClass d (rowGap 1 (V (known g e f)) (unknown g e f).1 i)
      (colGap 1 (H (known g e f)) (unknown g e f).2 j) := by
  obtain ⟨z,zn,hz⟩ := h
  obtain ⟨s,hs,rs⟩ := normalized_row hg e f i
  obtain ⟨t,ht,rt⟩ := normalized_col hg e f j
  have pn : (g (e 0) (f 0):ℚ)≠0 := by exact_mod_cast (hg.2.1 ..).ne'
  have get (w : ℚ) (hw : w=1 ∨ w= -1) : w^3=w ∧ w*w=1 ∧ w≠0 := by
    rcases hw with rfl|rfl <;> norm_num
  have hs' := get s hs
  have ht' := get t ht
  refine ⟨s*t*z,mul_ne_zero (mul_ne_zero hs'.2.2 ht'.2.2) zn,?_⟩
  apply (mul_left_cancel₀ (pow_ne_zero 3 pn))
  rw [rs,show ∀ (p q : ℚ), p*(d*q*(s*t*z)^3)=(p*q)*d*(s*t*z)^3 by intros; ring,rt,
    hz,mul_pow,mul_pow,hs'.1,ht'.1]
  linear_combination -(d*(WholeSquareRectangleGapClasses.H g (f j):ℚ)*s*z^3) * ht'.2.1

private theorem rectangle_menu_hit {g : Grid ℤ} (hg : SortedRootGrid g) (a b : I) {K : ℕ}
    (cap : CofactorAtMost g K (a,b)) :
    rectangleRatio g (chartOrder a) (chartOrder b) ∈ ratioMenu K ∩ Set.Ioo 0 1 := by
  let e := chartOrder a
  let f := chartOrder b
  have h := WholeSquarePairedRectangleMenus.rectangle_in_all
    (certificate_hits_menu hg cap) e f (chartOrder_indices a).2.2 (chartOrder_indices b).2.2
  have p (i j : I) : (0:ℚ)<g (e i) (f j) := by exact_mod_cast hg.2.1 (e i) (f j)
  have l : (g (e 0) (f 0):ℚ)<g (e 0) (f 1) := by
    exact_mod_cast hg.2.2.1 (e 0) (chartOrder_first_lt b)
  have u : (g (e 0) (f 0):ℚ)<g (e 1) (f 0) := by
    exact_mod_cast hg.2.2.2.1 (f 0) (chartOrder_first_lt a)
  have rel : (g (e 1) (f 1):ℚ)^3+(g (e 0) (f 0):ℚ)^3 =
      (g (e 1) (f 0):ℚ)^3+(g (e 0) (f 1):ℚ)^3 := by
    exact_mod_cast (AxialSearch.rectangle hg (e 1) (e 0) (f 1) (f 0)).trans (add_comm _ _)
  have v := ordered_rectangle (p 0 0) (p 0 1) (p 1 0) (p 1 1) l u rel
  obtain ⟨t,ht,eq|eq⟩ := h
  · exact (rectangleRatio_physical hg e f).trans eq ▸ ht
  · have bigger := (one_lt_inv₀ v.1).2 v.2.1
    exact False.elim ((not_lt_of_ge bigger.le) (eq ▸ ht.2.2))

theorem finite_adjacent_relative_class
    (fr : FibreFinite) (fg : GenusTwoFinite)
    (e f : Perm) (er : e 0<e 1) (fc : f 0<f 1)
    {r d : ℚ} (rp : 0<r) (rs : r<1) (dn : d≠0)
    {i j : I} (shared : SharesOne i j) :
    {g ∈ candidates | rectangleRatio g e f=r ∧
      RelativeClass d (WholeSquareRectangleGapClasses.V g (e i):ℚ)
        (WholeSquareRectangleGapClasses.H g (f j):ℚ)}.Finite := by
  let F (s : ℚ×ℚ) := {p ∈ completions 1 (H s) (V s) |
    HasClass (if i=2 then (V s)^2/d else d*(H s)^2) (mixed 1 (H s) (V s) p i j)}
  have hf (s : ℚ×ℚ) (sl : 1<s.1) (sr : 1<s.2) : (F s).Finite := by
    have cb : StrictMono (fun x : ℚ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
    have hp : 0<H s := sub_pos.mpr (by simpa using cb sl)
    have vp : 0<V s := sub_pos.mpr (by simpa using cb sr)
    apply finite_shared_completions fg (by decide) hp vp _ shared
    split_ifs
    · exact div_ne_zero (pow_ne_zero _ vp.ne') dn
    · exact mul_ne_zero dn (pow_ne_zero _ hp.ne')
  apply (finite_corner_completion fr e f er fc rp rs F hf).subset
  rintro g ⟨hg,hr,hc⟩
  refine ⟨hg,hr,(physical_ratio_slice hg.1 e f (0,0) (0,0) rfl).1,?_⟩
  exact shared_class dn shared (chart_relative_class hg.1 e f i j hc)

theorem finite_fourth_adjacent_twist_menu
    (dg : WholeSquareIdentityPowers.DarmonGranville) (fr : FibreFinite) (fg : GenusTwoFinite)
    (K : ℕ) {T : Set ℚ} (ft : T.Finite) (tn : ∀ d ∈ T, d≠0) :
    {g ∈ candidates | ∃ a b k l : I, SharedOmissions a b k l ∧
      CofactorAtMost g K (a,b) ∧ ∃ d ∈ T,
      RelativeClass d (WholeSquareRectangleGapClasses.V g k:ℚ)
        (WholeSquareRectangleGapClasses.H g l:ℚ)}.Finite := by
  let R := ratioMenu K ∩ Set.Ioo 0 1
  let P (a b i j : I) (r d : ℚ) := {g ∈ candidates |
    SharesOne i j ∧ rectangleRatio g (chartOrder a) (chartOrder b)=r ∧
      RelativeClass d (WholeSquareRectangleGapClasses.V g (chartOrder a i):ℚ)
        (WholeSquareRectangleGapClasses.H g (chartOrder b j):ℚ)}
  have rf : R.Finite := (finite_ratio_menu dg K).subset Set.inter_subset_left
  have pf (a b i j : I) (r : ℚ) (hr : r ∈ R) (d : ℚ) (hd : d ∈ T) :
      (P a b i j r d).Finite := by
    by_cases h : SharesOne i j
    · exact (finite_adjacent_relative_class fr fg _ _
        (chartOrder_first_lt a) (chartOrder_first_lt b) hr.2.1 hr.2.2 (tn d hd) h).subset
        (fun _ hg => ⟨hg.1,hg.2.2⟩)
    · exact Set.finite_empty.subset (fun _ hg => (h hg.2.1).elim)
  apply (Set.finite_iUnion (fun a : I => Set.finite_iUnion (fun b : I =>
    Set.finite_iUnion (fun i : I => Set.finite_iUnion (fun j : I =>
      rf.biUnion fun r hr => ft.biUnion fun d hd => pf a b i j r hr d hd))))).subset
  rintro g ⟨hg,a,b,k,l,sh,cap,d,hd,cls⟩
  let e := chartOrder a
  let f := chartOrder b
  let i := e.symm k
  let j := f.symm l
  have ei : e i=k := e.apply_symm_apply k
  have fj : f j=l := f.apply_symm_apply l
  have e2 : e 2=a := (chartOrder_indices a).2.2
  have f2 : f 2=b := (chartOrder_indices b).2.2
  have roweq : i=2 ↔ k=a := by
    constructor
    · intro h; rw [←ei,←e2,h]
    · intro h; exact e.injective (by rw [ei,e2,h])
  have coleq : j=2 ↔ l=b := by
    constructor
    · intro h; rw [←fj,←f2,h]
    · intro h; exact f.injective (by rw [fj,f2,h])
  have share : SharesOne i j := by
    rcases sh with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨fun h => x (roweq.mp h).symm, coleq.mpr y.symm⟩
    · exact Or.inr ⟨roweq.mpr x.symm, fun h => y (coleq.mp h).symm⟩
  refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨i,
    Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr ⟨rectangleRatio g e f,
      rectangle_menu_hit hg.1 a b cap,Set.mem_iUnion₂.mpr ⟨d,hd,hg,share,rfl,?_⟩⟩⟩⟩⟩⟩
  change RelativeClass d (WholeSquareRectangleGapClasses.V g (e i):ℚ)
    (WholeSquareRectangleGapClasses.H g (f j):ℚ)
  rw [ei,fj]
  exact cls

#print axioms shifted_ordinate
#print axioms shifted_numerator_gcd
#print axioms ramification_required
#print axioms relative_scale
#print axioms relative_model_iff
#print axioms chart_relative_class
#print axioms finite_adjacent_relative_class
#print axioms finite_fourth_adjacent_twist_menu

end OMA.SemiMagicCubes.WholeSquareEllipticTwistTransfer
