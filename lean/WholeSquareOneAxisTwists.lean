import ThreeRationalTranslates
import WholeSquareTwistCouplingBounds

/-! Scale classes for one fixed axial shape and the exact reduction to
finitely many occupied twists. -/
namespace OMA.SemiMagicCubes.WholeSquareOneAxisTwists

open ResearchClaims CubeProgressions
open ThreeRationalTranslates (starts)
open WholeSquareTwistCouplingBounds (raw)
open WholeSquareProjectiveUniform (normalized normalize_inj normalize_mem)
open WholeSquarePrimitiveFiniteness

abbrev I := Fin 3
abbrev Starts := I → ℚ

/-- Starting cube values divided by the first gap, in increasing order.
The actual twist has gaps `s, l*s`. -/
def atScale (l s : ℚ) : Set Starts :=
  {a | StrictMono a ∧ ∀ i : I, s*a i ∈ starts s (l*s)}

def family (l : ℚ) : Set Starts :=
  ⋃ s ∈ Set.Ioi (0 : ℚ), atScale l s

/-- If two scales admit the same projective row data, their ratio is a
rational cube. -/
theorem scale_unique {l s t : ℚ} (sp : 0<s) (tp : 0<t) {a : Starts}
    (hs : a ∈ atScale l s) (ht : a ∈ atScale l t) : raw s t := by
  obtain ⟨u,eu⟩ := (hs.2 0).2.1
  obtain ⟨v,ev⟩ := (ht.2 0).2.1
  have ap : 0<a 0 := pos_of_mul_pos_right (hs.2 0).1 sp.le
  have un : u≠0 := by
    intro z
    rw [z,zero_pow (by decide : (3:ℕ)≠0)] at eu
    exact (mul_pos sp ap).ne' eu.symm
  have vn : v≠0 := by
    intro z
    rw [z,zero_pow (by decide : (3:ℕ)≠0)] at ev
    exact (mul_pos tp ap).ne' ev.symm
  refine ⟨v/u,div_ne_zero vn un,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero 3 un),eu,ev]
  ring

/-- Changing only the positive cube factor of a scale preserves its entire
set of projective start tuples. -/
theorem move_scale {l s t : ℚ} (sp : 0<s) (tp : 0<t) (h : raw s t)
    {a : Starts} (ha : a ∈ atScale l t) : a ∈ atScale l s := by
  obtain ⟨u,un,eq⟩ := h
  have ap (i : I) := pos_of_mul_pos_right (ha.2 i).1 tp.le
  refine ⟨ha.1,fun i => ⟨mul_pos sp (ap i),?_⟩⟩
  have rescale {x y : ℚ} (h : CubeValue x) (eq : x=y*u^3) : CubeValue y := by
    obtain ⟨v,ev⟩ := h
    exact ⟨v/u,by rw [div_pow,ev,eq,mul_div_cancel_right₀ _ (pow_ne_zero 3 un)]⟩
  obtain ⟨base,low,high⟩ := (ha.2 i).2
  refine ⟨rescale base ?_,rescale low ?_,rescale high ?_⟩ <;> rw [eq] <;> ring

/-- Faltings for the fixed positive twists in the start-value chart. -/
def FixedTwistsFinite (l : ℚ) : Prop :=
  ∀ s : ℚ, 0<s → (starts s (l*s)).Finite

theorem finite_at_scale {l s : ℚ} (F : FixedTwistsFinite l) (sp : 0<s) :
    (atScale l s).Finite := by
  have finite : {z : Starts | ∀ i, z i∈starts s (l*s)}.Finite :=
    Set.Finite.pi' fun _ => F s sp
  apply Set.Finite.of_injOn (f := fun a i => s*a i) (ht := finite)
  · exact fun _ h => h.2
  · intro a _ b _ eq
    funext i
    exact mul_left_cancel₀ sp.ne' (congrFun eq i)

/-- The missing uniform statement at one fixed shape is finiteness of the
cube classes of scales that carry three distinct positive starts. -/
theorem finite_iff_scale_menu {l : ℚ} (F : FixedTwistsFinite l) :
    (family l).Finite ↔ ∃ T : Set ℚ, T.Finite ∧ (∀ t ∈ T, 0<t) ∧
      ∀ s : ℚ, 0<s → (atScale l s).Nonempty → ∃ t ∈ T, raw t s := by
  classical
  constructor
  · intro finite
    let _ := finite.fintype
    have data (a : family l) : ∃ s, 0<s ∧ a.1∈atScale l s := by
      obtain ⟨s,sp,ha⟩ := Set.mem_iUnion₂.mp a.2
      exact ⟨s,sp,ha⟩
    let scale (a : family l) : ℚ := (data a).choose
    have spec (a : family l) : 0<scale a ∧ a.1∈atScale l (scale a) :=
      (data a).choose_spec
    refine ⟨Set.range scale,Set.finite_range scale,?_,?_⟩
    · rintro _ ⟨a,rfl⟩
      exact (spec a).1
    · rintro s sp ⟨a,hs⟩
      let q : family l := ⟨a,Set.mem_iUnion₂.mpr ⟨s,sp,hs⟩⟩
      exact ⟨scale q,⟨q,rfl⟩,scale_unique (spec q).1 sp (spec q).2 hs⟩
  · rintro ⟨T,ft,positive,cover⟩
    apply (ft.biUnion (fun s hs => finite_at_scale F (positive s hs))).subset
    intro a ha
    obtain ⟨s,sp,hs⟩ := Set.mem_iUnion₂.mp ha
    obtain ⟨t,tT,matchScale⟩ := cover s sp ⟨a,hs⟩
    exact Set.mem_iUnion₂.mpr ⟨t,tT,move_scale (positive t tT) sp matchScale hs⟩

/-- On the nonzero-tag chart, the two Kummer equations have a solution
over any algebraically closed field for every tuple of tags. -/
theorem geometric_scale_exists {K : Type*} [Field K] [IsAlgClosed K] (v : I → K)
    (nz : ∀ i, v i≠0) :
    ∃ r : I → K, r 0=1 ∧ ∀ i, r i≠0 ∧ v i*(r i)^3=v 0 := by
  classical
  have data (i : I) : ∃ t : K, t≠0 ∧ v i*t^3=v 0 := by
    obtain ⟨t,eq⟩ := IsAlgClosed.exists_pow_nat_eq (v 0/v i) (by decide : 0<3)
    have h : v i*t^3=v 0 := by rw [eq]; field_simp [nz i]
    refine ⟨t,?_,h⟩
    intro e
    simp [e] at h
    exact nz 0 h.symm
  choose r hr using data
  refine ⟨fun i => if i=0 then 1 else r i,by simp,?_⟩
  intro i
  by_cases e : i=0
  · simp [e]
  · simpa only [if_neg e] using hr i

/-- The product of three tags in a single cube class is a cube. -/
theorem product_cube {K : Type*} [CommRing K] (v t : I → K) (s : K)
    (hv : ∀ i, v i=s*(t i)^3) : ∃ w, v 0*v 1*v 2=w^3 := by
  refine ⟨s*t 0*t 1*t 2,?_⟩
  rw [hv 0,hv 1,hv 2]
  ring

/-- The transverse shape is the ratio of differences of inverse tags.
The common scale cancels. -/
theorem transverse_shape_of_tags {K : Type*} [Field K] (v x : I → K) {s : K}
    (hs : s≠0) (hv : ∀ i, x i=s*(v i)⁻¹) :
    (x 1-x 0)/(x 2-x 0)=((v 1)⁻¹-(v 0)⁻¹)/((v 2)⁻¹-(v 0)⁻¹) := by
  rw [hv 0,hv 1,hv 2,←mul_sub,←mul_sub,mul_div_mul_left _ _ hs]

/-- In a pure cubic field the cube-root generator and its square generate the
same field, so the residue field alone loses the orientation of the class. -/
theorem square_same_field {K : Type*} [Field K] [Algebra ℚ K]
    {t : K} {a : ℚ} (an : a≠0) (h : t^3=algebraMap ℚ K a) :
    IntermediateField.adjoin ℚ ({t} : Set K) = IntermediateField.adjoin ℚ {t^2} := by
  have am : algebraMap ℚ K a≠0 := (map_ne_zero (algebraMap ℚ K)).mpr an
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have xt : x=t := Set.mem_singleton_iff.mp hx
    let E := IntermediateField.adjoin ℚ ({t^2} : Set K)
    have sq : t^2∈E := IntermediateField.subset_adjoin ℚ _ (by simp)
    have eq : (t^2)^2/(algebraMap ℚ K a)=t := by
      apply (div_eq_iff am).mpr
      rw [←h]
      ring
    rw [xt]
    change t∈E
    have mem : (t^2)^2/(algebraMap ℚ K a)∈E :=
      E.div_mem (pow_mem sq 2) (E.algebraMap_mem a)
    exact eq ▸ mem
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have xt : x=t^2 := Set.mem_singleton_iff.mp hx
    rw [xt]
    have tm : t ∈ IntermediateField.adjoin ℚ ({t} : Set K) :=
      IntermediateField.subset_adjoin ℚ _ (by simp)
    exact pow_mem tm 2

/-- Diagonal coefficients in the pencil defining the genus-ten curve,
ordered by the coordinates X, Y, Z, W. -/
def pencilCoefficients {K : Type*} [Field K] (l a b : K) : Fin 4 → K :=
  ![-(a+b),a,b,-(a+l*b)]

theorem pencil_unique_zero {K : Type*} [Field K] {l a b : K}
    (l0 : l≠0) (l1 : l≠1) (ab : ¬ (a=0 ∧ b=0))
    (i j : Fin 4) (hi : pencilCoefficients l a b i=0)
    (hj : pencilCoefficients l a b j=0) : i=j := by
  have zero01 (e : -(a+b)=0) (aa : a=0) : False := by
    exact ab ⟨aa,by linear_combination -e-aa⟩
  have zero02 (e : -(a+b)=0) (bb : b=0) : False := by
    exact ab ⟨by linear_combination -e-bb,bb⟩
  have zero03 (e : -(a+b)=0) (f : -(a+l*b)=0) : False := by
    have prod : (l-1)*b=0 := by linear_combination e-f
    exact zero02 e ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr l1))
  have zero13 (aa : a=0) (e : -(a+l*b)=0) : False := by
    have prod : l*b=0 := by linear_combination -e-aa
    exact ab ⟨aa,(mul_eq_zero.mp prod).resolve_left l0⟩
  have zero23 (bb : b=0) (e : -(a+l*b)=0) : False := by
    exact ab ⟨by linear_combination -e-l*bb,bb⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (zero01 hi hj).elim
    | exact (zero01 hj hi).elim
    | exact (zero02 hi hj).elim
    | exact (zero02 hj hi).elim
    | exact (zero03 hi hj).elim
    | exact (zero03 hj hi).elim
    | exact (ab ⟨hi,hj⟩).elim
    | exact (ab ⟨hj,hi⟩).elim
    | exact (zero13 hi hj).elim
    | exact (zero13 hj hi).elim
    | exact (zero23 hi hj).elim
    | exact (zero23 hj hi).elim

/-- Vanishing of the diagonal partials away from characteristic three
forces a coordinate vertex. -/
theorem cone_vertex {K : Type*} [Field K] {l a b : K}
    (l0 : l≠0) (l1 : l≠1) (ab : ¬ (a=0 ∧ b=0)) (v : Fin 4 → K)
    (nonzero : ∃ i, v i≠0) (partials : ∀ i, pencilCoefficients l a b i*(v i)^2=0) :
    ∃ i, ∀ j, j≠i → v j=0 := by
  obtain ⟨i,hi⟩ := nonzero
  refine ⟨i,fun j ji => ?_⟩
  by_contra vj
  have coeff (k : Fin 4) (hk : v k≠0) : pencilCoefficients l a b k=0 :=
    (mul_eq_zero.mp (partials k)).resolve_right (pow_ne_zero 2 hk)
  exact ji (pencil_unique_zero l0 l1 ab j i (coeff j vj) (coeff i hi))

def axisGap (g : Grid ℚ) : ℚ := g 0 1^3-g 0 0^3

def shaped (l : ℚ) : Set (Grid ℚ) :=
  {g ∈ normalized | g 0 2^3-g 0 0^3=l*axisGap g}

def relativeStarts (g : Grid ℚ) (i : I) : ℚ := g i 0^3/axisGap g

theorem normalized_to_family {l : ℚ} {g : Grid ℚ} (hg : g∈shaped l) :
    relativeStarts g∈family l := by
  let s := axisGap g
  have h := hg.1.1
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have sp : 0<s := sub_pos.mpr (mono (h.2.2.1 0 (by decide : (0:I)<1)))
  refine Set.mem_iUnion₂.mpr ⟨s,sp,?_,?_⟩
  · intro i j ij
    exact (div_lt_div_iff_of_pos_right sp).mpr (mono (h.2.2.2.1 0 ij))
  · intro i
    have eq : s*relativeStarts g i=g i 0^3 := by
      change s*(g i 0^3/s)=g i 0^3
      field_simp [sp.ne']
    rw [eq]
    refine ⟨pow_pos (h.2.1 i 0) 3,⟨g i 0,rfl⟩,⟨g i 1,?_⟩,⟨g i 2,?_⟩⟩
    · unfold s axisGap
      linarith only [h.2.2.2.2 i 1]
    · rw [show l*s=g 0 2^3-g 0 0^3 from hg.2.symm]
      linarith only [h.2.2.2.2 i 2]

theorem normalized_start_keys_injective (l : ℚ) : Set.InjOn relativeStarts (shaped l) := by
  intro g hg h hh eq
  have ph : axisGap h≠0 := sub_ne_zero.mpr
    ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (hh.1.1.2.2.1 0 (by decide : (0:I)<1))).ne'
  have scale : axisGap g=axisGap h := by
    have e := congrFun eq 0
    change g 0 0^3/axisGap g=h 0 0^3/axisGap h at e
    rw [hg.1.2,hh.1.2,one_pow,one_div,one_div] at e
    exact inv_injective e
  have bases (i : I) : g i 0^3=h i 0^3 := by
    have e := congrFun eq i
    change g i 0^3/axisGap g=h i 0^3/axisGap h at e
    rw [scale] at e
    exact (div_left_inj' ph).mp e
  have offsets (j : I) : g 0 j^3-g 0 0^3=h 0 j^3-h 0 0^3 := by
    fin_cases j
    · change g 0 0^3-g 0 0^3=h 0 0^3-h 0 0^3
      simp
    · exact scale
    · change g 0 2^3-g 0 0^3=h 0 2^3-h 0 0^3
      rw [hg.2,hh.2,scale]
  funext i j
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  linarith only [bases i,offsets j,hg.1.1.2.2.2.2 i j,hh.1.1.2.2.2.2 i j]

set_option maxHeartbeats 600000 in
/-- Every eligible tuple of normalized starts reconstructs a grid. The
positivity and cube progression argument exclude all cross-row collisions. -/
theorem family_to_normalized {l : ℚ} (hl : 1<l) {a : Starts} (ha : a∈family l) :
    ∃ g∈shaped l, relativeStarts g=a := by
  obtain ⟨s,sp,hs⟩ := Set.mem_iUnion₂.mp ha
  have sp' : 0<s := sp
  let o : I → ℚ := ![0,s,l*s]
  have ordered : StrictMono o := Fin.strictMono_iff_lt_succ.mpr (by
    intro j
    fin_cases j
    · exact sp'
    · change s < l*s
      simpa only [one_mul] using mul_lt_mul_of_pos_right hl sp')
  have cube (i j : I) : CubeValue (s*a i+o j) := by
    fin_cases j
    · change CubeValue (s*a i+0)
      simpa only [add_zero] using (hs.2 i).2.1
    · exact (hs.2 i).2.2.1
    · exact (hs.2 i).2.2.2
  have positive (i j : I) : 0<s*a i+o j :=
    add_pos_of_pos_of_nonneg (hs.2 i).1
      (ordered.monotone (Fin.zero_le j))
  have starts_ordered : StrictMono (fun i => s*a i) := by
    intro i j lt
    exact mul_lt_mul_of_pos_left (hs.1 lt) sp'
  have distinct := translated_cells_injective (fun i => s*a i) o
    starts_ordered.injective ordered.injective cube (fun i j => (positive i j).ne')
  choose q hq using cube
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have qp (i j : I) : 0<q i j :=
    mono.lt_iff_lt.mp (by simpa only [zero_pow (by decide : (3:ℕ)≠0),hq] using positive i j)
  let d := q 0 0
  have dp : 0<d := qp 0 0
  have d3 := pow_pos dp 3
  let g : Grid ℚ := fun i j => q i j/d
  have value (i j : I) : g i j^3=(s*a i+o j)/d^3 := by simp only [g,div_pow,hq]
  have sorted : SortedRootGrid g := by
    refine ⟨?_,fun i j => div_pos (qp i j) dp,?_,?_,?_⟩
    · intro i k j m e
      have h := congrArg (fun x : ℚ => x^3) e
      change g i j^3=g k m^3 at h
      rw [value i j,value k m] at h
      have pair : (i,j)=(k,m) := distinct ((div_left_inj' d3.ne').mp h)
      exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩
    · intro i j k lt
      apply mono.lt_iff_lt.mp
      rw [value i j,value i k]
      exact (div_lt_div_iff_of_pos_right d3).mpr (add_lt_add_right (ordered lt) _)
    · intro j i k lt
      apply mono.lt_iff_lt.mp
      change g i j^3 < g k j^3
      rw [value i j,value k j]
      exact (div_lt_div_iff_of_pos_right d3).mpr
        (add_lt_add_left (mul_lt_mul_of_pos_left (hs.1 lt) sp') _)
    · intro i j
      rw [value i j,value 0 0,value i 0,value 0 j,←add_div,←add_div]
      ring
  have firstGap : axisGap g = s/d^3 := by
    unfold axisGap
    rw [value 0 1,value 0 0,←sub_div]
    change (s*a 0+s-(s*a 0+0))/d^3=s/d^3
    ring
  refine ⟨g,⟨⟨sorted,div_self dp.ne'⟩,?_⟩,?_⟩
  · rw [value 0 2,value 0 0,←sub_div,firstGap]
    change (s*a 0+l*s-(s*a 0+0))/d^3=l*(s/d^3)
    ring
  · funext i
    unfold relativeStarts
    rw [value i 0,firstGap]
    change ((s*a i+0)/d^3)/(s/d^3)=a i
    field_simp [sp'.ne',dp.ne']
    ring

theorem finite_shaped_iff_family {l : ℚ} (hl : 1<l) : (shaped l).Finite ↔ (family l).Finite := by
  constructor
  · intro sf
    exact (sf.image relativeStarts).subset fun a ha => family_to_normalized hl ha
  · intro ff
    exact Set.Finite.of_injOn (f := relativeStarts) (ht := ff)
      (fun _ hg => normalized_to_family hg) (normalized_start_keys_injective l)

/-- A supplied finite set of shapes on either axis would imply primitive
finiteness if the occupied twist classes are finite at each supplied shape. -/
theorem primitive_of_shape_menu {L : Set ℚ} (fl : L.Finite)
    (fibre : ∀ l ∈ L, (family l).Finite) :
    {g ∈ candidates | ∃ l ∈ L, WholeSquareProjectiveUniform.normalize g ∈ shaped l ∨
      WholeSquareProjectiveUniform.tr (WholeSquareProjectiveUniform.normalize g) ∈ shaped l}.Finite := by
  let U := ⋃ l ∈ L, shaped l
  have fU : U.Finite := fl.biUnion fun l hl => Set.Finite.of_injOn
    (f := relativeStarts) (ht := fibre l hl)
    (fun _ hg => normalized_to_family hg) (normalized_start_keys_injective l)
  apply Set.Finite.of_injOn (f := WholeSquareProjectiveUniform.normalize)
    (ht := fU.union (fU.image WholeSquareProjectiveUniform.tr))
  · rintro g ⟨_,l,hl,h|h⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨l,hl,h⟩)
    · exact Or.inr ⟨_,Set.mem_iUnion₂.mpr ⟨l,hl,h⟩,rfl⟩
  · exact normalize_inj.mono (fun _ h => h.1)

#print axioms scale_unique
#print axioms move_scale
#print axioms finite_iff_scale_menu
#print axioms geometric_scale_exists
#print axioms product_cube
#print axioms transverse_shape_of_tags
#print axioms square_same_field
#print axioms pencil_unique_zero
#print axioms cone_vertex
#print axioms normalized_to_family
#print axioms normalized_start_keys_injective
#print axioms family_to_normalized
#print axioms finite_shaped_iff_family
#print axioms primitive_of_shape_menu

end OMA.SemiMagicCubes.WholeSquareOneAxisTwists
