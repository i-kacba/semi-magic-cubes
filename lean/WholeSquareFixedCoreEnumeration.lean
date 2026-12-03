import WholeSquareRelativeContentHeight
import WholeSquareFixedCoreFibre
import WholeSquarePlaneFibreEffectivity

/-! A finite generator from one ordered content ratio and fixed residual cells. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedCoreEnumeration

open ResearchClaims PrimitiveRoots WholeSquarePrimitiveFiniteness
open WholeSquarePhysicalScale (rowScale colScale crossGcd cell_factors)
open WholeSquareRelativeContentHeight (numerator)
open WholeSquareFixedCoreFibre (coreMatrix)
open WholeSquarePlaneFibreEffectivity (PositiveCube positiveCube_iff)
open WholeSquareMixedCubicBand (transpose)

abbrev I := Fin 3

/-- The outer loop is on the reduced numerator. For each numerator the
inner loop has its own strict bound. -/
def parameters (B C : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 B).biUnion fun u => (Finset.Ico 1 (u*C)).image (Prod.mk u)

theorem mem_parameters {B C u v : ℕ} :
    (u,v) ∈ parameters B C ↔ 0 < u ∧ u ≤ B ∧ 0 < v ∧ v < u*C := by
  simp [parameters, Finset.mem_Icc, Finset.mem_Ico, Nat.succ_le_iff, and_assoc]

theorem parameter_count (B C : ℕ) : (parameters B C).card ≤ B^2*C := by
  have sub : parameters B C ⊆ Finset.Icc 1 B ×ˢ Finset.range (B*C) := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu,ub,_,vb⟩ := mem_parameters.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu,ub⟩,
      Finset.mem_range.mpr (vb.trans_le (Nat.mul_le_mul_right _ ub))⟩
  have count := Finset.card_le_card sub
  simpa [Finset.card_product, Nat.card_Icc, pow_two, Nat.mul_assoc] using count

private def positiveRoot (q : ℚ) : ℚ :=
  if PositiveCube q then (Nat.nthRoot 3 q.num.natAbs:ℚ)/(Nat.nthRoot 3 q.den:ℚ) else 0

theorem positive_root_exact (q : ℚ) :
    (0 < positiveRoot q ↔ PositiveCube q) ∧ (0 < positiveRoot q → (positiveRoot q)^3 = q) := by
  by_cases h : PositiveCube q
  · have eq : (positiveRoot q)^3=q := by
      rw [positiveRoot, if_pos h, div_pow, ←Nat.cast_pow, ←Nat.cast_pow, h.2.1,h.2.2,
        ←Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr h.1).le,Rat.num_div_den]
    have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    have pos : 0 < positiveRoot q := mono.lt_iff_lt.mp (by simpa [eq] using h.1)
    exact ⟨⟨fun _ => h,fun _ => pos⟩,fun _ => eq⟩
  · simp [positiveRoot,h]

private theorem positiveRoot_pow {r : ℚ} (p : 0 < r) : positiveRoot (r^3) = r := by
  have h := (positiveCube_iff (r^3)).mpr ⟨r,p,rfl⟩
  obtain ⟨iff_pos,eq⟩ := positive_root_exact (r^3)
  exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective (eq (iff_pos.mpr h))

def content (g : Grid ℤ) : ℕ := Finset.univ.gcd fun p : I×I => (g p.1 p.2).natAbs

private theorem dvd_content (g : Grid ℤ) (d : ℕ) :
    d ∣ content g ↔ ∀ i j, (d:ℤ) ∣ g i j := by
  rw [content,Finset.dvd_gcd_iff]
  constructor
  · intro h i j
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h (i,j) (Finset.mem_univ _)))
  · intro h p _
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (h p.1 p.2))

theorem content_one_iff (g : Grid ℤ) : content g = 1 ↔ Primitive g := by
  constructor
  · intro one p hp h
    have d := (dvd_content g p).mpr h
    rw [one] at d
    exact hp.ne_one (Nat.dvd_one.mp d)
  · intro primitive
    by_contra h
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd h
    exact primitive p hp ((dvd_content g p).mp d)

private theorem content_scale (d : ℕ) (g : Grid ℤ) :
    content (fun i j => (d:ℤ)*g i j) = d * content g := by
  unfold content
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  simp [Finset.gcd_mul_left]

private def denLCM (q : Grid ℚ) : ℕ := Finset.univ.lcm fun p : I×I => (q p.1 p.2).den

private def clear (q : Grid ℚ) : Grid ℤ :=
  fun i j => (q i j).num * ((denLCM q / (q i j).den : ℕ):ℤ)

/-- Clear denominators and remove the entire common content of the entries. -/
def normalize (q : Grid ℚ) : Grid ℤ := fun i j => clear q i j / (content (clear q):ℤ)

private theorem clear_spec (q : Grid ℚ) (i j : I) :
    (clear q i j:ℚ) = (denLCM q:ℚ)*q i j := by
  have d : (q i j).den ∣ denLCM q := Finset.dvd_lcm (Finset.mem_univ (i,j))
  have dn : ((q i j).den:ℚ) ≠ 0 := by exact_mod_cast (q i j).den_pos.ne'
  have ratio : ((denLCM q / (q i j).den : ℕ):ℚ) = (denLCM q:ℚ)/(q i j).den :=
    (eq_div_iff dn).mpr (by exact_mod_cast Nat.div_mul_cancel d)
  rw [clear,Int.cast_mul,Int.cast_natCast,ratio]
  calc
    _ = (denLCM q:ℚ)*((q i j).num/(q i j).den : ℚ) := by ring
    _ = _ := by rw [Rat.num_div_den]

theorem normalize_scaled {g : Grid ℤ} (hg : g ∈ candidates) {s : ℕ} (hS : 0 < s)
    {q : Grid ℚ} (hq : ∀ i j, q i j = (g i j:ℚ)/(s:ℚ)) : normalize q = g := by
  have s0 : (s:ℚ) ≠ 0 := by positivity
  have denpos : 0 < denLCM q := by
    apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr fun p _ => (q p.1 p.2).den_pos.ne'
  have eq (i j : I) : (s:ℤ)*clear q i j = (denLCM q:ℤ)*g i j := by
    have e : (s:ℚ)*(clear q i j:ℚ) = (denLCM q:ℚ)*(g i j:ℚ) := by
      rw [clear_spec,hq i j]
      field_simp [s0]
    exact_mod_cast e
  have G := congrArg content (funext fun i => funext (eq i))
  rw [content_scale,content_scale,(content_one_iff g).mpr hg.2,mul_one] at G
  have cpos : 0 < content (clear q) := by
    have p : 0 < s*content (clear q) := G ▸ denpos
    exact Nat.pos_of_mul_pos_left p
  have sc : (s:ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  have factor (i j : I) : clear q i j = (content (clear q):ℤ)*g i j := by
    apply mul_left_cancel₀ sc
    rw [eq,←G,Nat.cast_mul,mul_assoc]
  funext i j
  have nz : (content (clear q):ℤ) ≠ 0 := by exact_mod_cast cpos.ne'
  apply mul_right_cancel₀ nz
  unfold normalize
  rw [Int.ediv_mul_cancel ((dvd_content (clear q) _).mp dvd_rfl i j),factor,mul_comm]

def pairOf (g : Grid ℤ) (i k : I) : ℕ×ℕ :=
  (numerator (rowScale g k) (rowScale g i), numerator (rowScale g i) (rowScale g k))

def gapFactor (c : Grid ℕ) (i k : I) (u v : ℕ) (j : I) : ℚ :=
  ((u:ℚ)*c k j)^3 - ((v:ℚ)*c i j)^3

def columnCube (c : Grid ℕ) (i k : I) (u v : ℕ) (j : I) : ℚ :=
  gapFactor c i k u v 0 / gapFactor c i k u v j

def width (c : Grid ℕ) (i k : I) (u v : ℕ) (r : I) : ℚ :=
  columnCube c i k u v 1 * (c r 1:ℚ)^3 - (c r 0:ℚ)^3

def rowCube (c : Grid ℕ) (i k : I) (u v : ℕ) (r : I) : ℚ :=
  (v:ℚ)^3 * width c i k u v i / width c i k u v r

/-- Each parameter pair produces just one rational table. Invalid cube
roots are marked by zero and will fail the sorted-grid verification. -/
def rationalGuess (c : Grid ℕ) (i k : I) (p : ℕ×ℕ) : Grid ℚ :=
  fun r j => positiveRoot (rowCube c i k p.1 p.2 r) *
    positiveRoot (columnCube c i k p.1 p.2 j) * c r j

private theorem scale_pos {g : Grid ℤ} (hg : g ∈ candidates) (r j : I) :
    0 < rowScale g r ∧ 0 < colScale g j ∧ 0 < coreMatrix g r j := by
  have pos := Int.natAbs_pos.mpr (hg.1.2.1 r j).ne'
  rw [cell_factors hg.1 hg.2] at pos
  simp only [coreMatrix,Nat.pos_iff_ne_zero,mul_ne_zero_iff] at pos ⊢
  exact ⟨pos.1.1,pos.1.2,pos.2⟩

private theorem physical_rat {g : Grid ℤ} (hg : g ∈ candidates) (r j : I) :
    (g r j:ℚ) = (rowScale g r:ℚ)*colScale g j*coreMatrix g r j := by
  have e : ((g r j).natAbs:ℤ) =
      ((rowScale g r*colScale g j*crossGcd g r j : ℕ):ℤ) := by
    exact_mod_cast cell_factors hg.1 hg.2 r j
  rw [Int.natAbs_of_nonneg (hg.1.2.1 r j).le] at e
  exact_mod_cast e

private theorem rectangle_rat {g : Grid ℤ} (hg : g ∈ candidates) (i k j l : I) :
    (g i j:ℚ)^3 + (g k l:ℚ)^3 = (g k j:ℚ)^3 + (g i l:ℚ)^3 := by
  exact_mod_cast AxialSearch.rectangle hg.1 i k j l

/-- Recovery and the strict denominator bound for any increasing pair of rows. -/
theorem recover {g : Grid ℤ} (hg : g ∈ candidates) {i k : I} (ik : i < k)
    {C : ℕ} (bound : ∀ r j, coreMatrix g r j ≤ C) :
    let p := pairOf g i k
    0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1*C ∧
      ∃ s : ℕ, 0 < s ∧ ∀ r j,
        rationalGuess (coreMatrix g) i k p r j = (g r j:ℚ)/(s:ℚ) := by
  dsimp only
  let c := coreMatrix g
  let u := (pairOf g i k).1
  let v := (pairOf g i k).2
  let t := (rowScale g k).gcd (rowScale g i)
  let e := colScale g 0
  let s := t*e
  let x (r : I) : ℚ := (rowScale g r:ℚ)/t
  let y (j : I) : ℚ := (colScale g j:ℚ)/e
  let F := gapFactor c i k u v
  let W := width c i k u v
  have tp : 0 < t := Nat.gcd_pos_of_pos_left _ (scale_pos hg k 0).1
  have ep : 0 < e := (scale_pos hg 0 0).2.1
  have sp : 0 < s := Nat.mul_pos tp ep
  have tq : (t:ℚ) ≠ 0 := by positivity
  have eq : (e:ℚ) ≠ 0 := by positivity
  have sq : (s:ℚ) ≠ 0 := by positivity
  have xp (r : I) : 0 < x r := by
    exact div_pos (by exact_mod_cast (scale_pos hg r 0).1) (by positivity)
  have yp (j : I) : 0 < y j := by
    exact div_pos (by exact_mod_cast (scale_pos hg 0 j).2.1) (by positivity)
  have y0 : y 0 = 1 := div_self eq
  have xu : x k = (u:ℚ) := by
    have d : u*t = rowScale g k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    exact (div_eq_iff tq).mpr (by exact_mod_cast d.symm)
  have xv : x i = (v:ℚ) := by
    have d : v*t = rowScale g i := by
      change rowScale g i / (rowScale g i).gcd (rowScale g k) * t = _
      rw [show (rowScale g i).gcd (rowScale g k) = t from Nat.gcd_comm ..]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    exact (div_eq_iff tq).mpr (by exact_mod_cast d.symm)
  have up : 0 < u := by have p := xp k; rw [xu] at p; exact_mod_cast p
  have vp : 0 < v := by have p := xp i; rw [xv] at p; exact_mod_cast p
  have cell (r j : I) : (g r j:ℚ) = (s:ℚ)*(x r*y j*c r j) := by
    rw [physical_rat hg r j]
    simp only [s,x,y,c,Nat.cast_mul]
    field_simp [tq,eq]
  have F_split (j : I) :
      (g k j:ℚ)^3 - (g i j:ℚ)^3 = (s:ℚ)^3*(y j)^3*F j := by
    rw [cell k j,cell i j]
    dsimp [F,gapFactor]
    rw [xu,xv]
    ring
  have cubeMono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have F_pos (j : I) : 0 < F j := by
    have ord : (g i j:ℚ) < g k j := by exact_mod_cast hg.1.2.2.2.1 j ik
    have pos := sub_pos.mpr (cubeMono ord)
    rw [F_split] at pos
    exact pos_of_mul_pos_right pos (by positivity)
  have columns (j : I) : columnCube c i k u v j = (y j)^3 := by
    change F 0 / F j = _
    apply (div_eq_iff (F_pos j).ne').mpr
    have e' : (g k 0:ℚ)^3 - (g i 0:ℚ)^3 = (g k j:ℚ)^3 - (g i j:ℚ)^3 := by
      linarith only [rectangle_rat hg k i j 0]
    rw [F_split 0,F_split j,y0,one_pow,mul_one] at e'
    apply mul_left_cancel₀ (a:=(s:ℚ)^3) (pow_ne_zero _ sq)
    linear_combination e'
  have W_split (r : I) :
      (g r 1:ℚ)^3 - (g r 0:ℚ)^3 = (s:ℚ)^3*(x r)^3*W r := by
    rw [cell r 1,cell r 0]
    dsimp [W,width]
    rw [columns,y0]
    ring
  have W_pos (r : I) : 0 < W r := by
    have ord : (g r 0:ℚ) < g r 1 := by exact_mod_cast hg.1.2.2.1 r (by decide : (0:I)<1)
    have pos := sub_pos.mpr (cubeMono ord)
    rw [W_split] at pos
    exact pos_of_mul_pos_right pos (by positivity)
  have rows (r : I) : rowCube c i k u v r = (x r)^3 := by
    change (v:ℚ)^3*W i / W r = _
    apply (div_eq_iff (W_pos r).ne').mpr
    have e' : (g i 1:ℚ)^3 - (g i 0:ℚ)^3 = (g r 1:ℚ)^3 - (g r 0:ℚ)^3 := by
      linarith only [rectangle_rat hg i r 1 0]
    rw [W_split i,W_split r,xv] at e'
    apply mul_left_cancel₀ (a:=(s:ℚ)^3) (pow_ne_zero _ sq)
    linear_combination e'
  have narrow : v < u*C := by
    have h := cubeMono.lt_iff_lt.mp (sub_pos.mp (F_pos 0))
    have casted : v*c i 0 < u*c k 0 := by exact_mod_cast h
    exact (Nat.le_mul_of_pos_right _ (scale_pos hg i 0).2.2).trans_lt
      (casted.trans_le (Nat.mul_le_mul_left u (bound k 0)))
  refine ⟨up,vp,narrow,s,sp,fun r j => ?_⟩
  change positiveRoot (rowCube c i k u v r)*positiveRoot (columnCube c i k u v j)*c r j = _
  rw [rows,columns,positiveRoot_pow (xp r),positiveRoot_pow (yp j)]
  apply (eq_div_iff sq).mpr
  rw [cell r j]
  ring

private def sortedDecidable (g : Grid ℤ) : Decidable (SortedRootGrid g) := by
  unfold SortedRootGrid Function.Injective2 StrictMono
  infer_instance

/-- Check the complete grid, its primitive content, the supplied cores, and
the exact pair that was used to generate it. All tests are decidable. -/
def checked (c : Grid ℕ) (i k : I) (p : ℕ×ℕ) (g : Grid ℤ) : Bool :=
  @decide (SortedRootGrid g) (sortedDecidable g) &&
    decide (content g = 1 ∧ coreMatrix g = c ∧ pairOf g i k = p)

theorem checked_iff (c : Grid ℕ) (i k : I) (p : ℕ×ℕ) (g : Grid ℤ) :
    checked c i k p g = true ↔ g ∈ candidates ∧ coreMatrix g = c ∧ pairOf g i k = p := by
  simp [checked, candidates, and_assoc, content_one_iff]

def attempt (c : Grid ℕ) (i k : I) (p : ℕ×ℕ) : Finset (Grid ℤ) :=
  let g := normalize (rationalGuess c i k p)
  if checked c i k p g then {g} else ∅

theorem mem_attempt {c : Grid ℕ} {i k : I} {p : ℕ×ℕ} {g : Grid ℤ} :
    g ∈ attempt c i k p ↔ g = normalize (rationalGuess c i k p) ∧
      g ∈ candidates ∧ coreMatrix g = c ∧ pairOf g i k = p := by
  let g' := normalize (rationalGuess c i k p)
  change g ∈ (if checked c i k p g' = true then {g'} else ∅) ↔ _
  constructor
  · intro hm
    split at hm
    · rename_i h
      have e : g = g' := Finset.mem_singleton.mp hm
      subst g
      exact ⟨rfl,(checked_iff c i k p g').mp h⟩
    · simp at hm
  · rintro ⟨rfl,h⟩
    rw [if_pos ((checked_iff c i k p g').mpr h)]
    exact Finset.mem_singleton_self _

/-- The scan is two-dimensional. Each attempt has zero or one output. -/
def rowGenerator (c : Grid ℕ) (B C : ℕ) (i k : I) : Finset (Grid ℤ) :=
  (parameters B C).biUnion (attempt c i k)

theorem row_mem {c : Grid ℕ} {B C : ℕ} {i k : I} {g : Grid ℤ}
    (ik : i < k) (bound : ∀ r j, c r j ≤ C) :
    g ∈ rowGenerator c B C i k ↔
      g ∈ candidates ∧ coreMatrix g = c ∧ (pairOf g i k).1 ≤ B := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hp,hg⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,hg,hc,peq⟩ := mem_attempt.mp hg
    refine ⟨hg,hc,?_⟩
    rw [peq]
    exact (mem_parameters.mp hp).2.1
  · rintro ⟨hg,hc,hB⟩
    obtain ⟨up,vp,small,s,sp,rec⟩ := recover hg ik (by simpa only [hc] using bound)
    have guess : normalize (rationalGuess c i k (pairOf g i k)) = g := by
      exact normalize_scaled hg sp (by simpa only [hc] using rec)
    refine Finset.mem_biUnion.mpr ⟨pairOf g i k,?_,mem_attempt.mpr ⟨guess.symm,hg,hc,rfl⟩⟩
    exact mem_parameters.mpr ⟨up,hB,vp,small⟩

private theorem core_transpose (g : Grid ℤ) :
    coreMatrix (transpose g) = fun i j => coreMatrix g j i := by
  funext i j
  exact Nat.gcd_comm _ _

def columnGenerator (c : Grid ℕ) (B C : ℕ) (i k : I) : Finset (Grid ℤ) :=
  (rowGenerator (fun r j => c j r) B C i k).image transpose

theorem column_mem {c : Grid ℕ} {B C : ℕ} {i k : I} {g : Grid ℤ}
    (ik : i < k) (bound : ∀ r j, c r j ≤ C) :
    g ∈ columnGenerator c B C i k ↔
      g ∈ candidates ∧ coreMatrix g = c ∧
        numerator (colScale g k) (colScale g i) ≤ B := by
  constructor
  · intro h
    obtain ⟨g',h',rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hg',hc,hu⟩ := (row_mem ik (fun r j => bound j r)).mp h'
    refine ⟨WholeSquareSixShiftShared.transposed hg',?_,hu⟩
    rw [core_transpose,hc]
  · rintro ⟨hg,hc,hu⟩
    refine Finset.mem_image.mpr ⟨transpose g,?_,rfl⟩
    apply (row_mem ik (fun r j => bound j r)).mpr
    exact ⟨WholeSquareSixShiftShared.transposed hg,by rw [core_transpose,hc],hu⟩

def increasingPairs : Finset (I×I) := Finset.univ.filter fun p => p.1 < p.2

theorem pair_count : increasingPairs.card = 3 := by decide

/-- Whether at least one of the six oriented line pairs meets the input bound. -/
def HasSmallNumerator (g : Grid ℤ) (B : ℕ) : Prop :=
  ∃ i k : I, i < k ∧ ((pairOf g i k).1 ≤ B ∨ numerator (colScale g k) (colScale g i) ≤ B)

def fixedCore (c : Grid ℕ) (B C : ℕ) : Finset (Grid ℤ) :=
  increasingPairs.biUnion fun p => rowGenerator c B C p.1 p.2 ∪ columnGenerator c B C p.1 p.2

theorem fixedCore_mem {c : Grid ℕ} {B C : ℕ} {g : Grid ℤ} (bound : ∀ i j, c i j ≤ C) :
    g ∈ fixedCore c B C ↔ g ∈ candidates ∧ coreMatrix g = c ∧ HasSmallNumerator g B := by
  constructor
  · intro h
    obtain ⟨⟨i,k⟩,ordered,found⟩ := Finset.mem_biUnion.mp h
    have ik : i < k := (Finset.mem_filter.mp ordered).2
    rcases Finset.mem_union.mp found with r | c
    · obtain ⟨hg,hc,hu⟩ := (row_mem ik bound).mp r
      exact ⟨hg,hc,i,k,ik,Or.inl hu⟩
    · obtain ⟨hg,hc,hu⟩ := (column_mem ik bound).mp c
      exact ⟨hg,hc,i,k,ik,Or.inr hu⟩
  · rintro ⟨hg,hc,i,k,ik,hu|hu⟩
    all_goals
      apply Finset.mem_biUnion.mpr
      refine ⟨(i,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ik⟩,Finset.mem_union.mpr ?_⟩
      first
      | exact Or.inl ((row_mem ik bound).mpr ⟨hg,hc,hu⟩)
      | exact Or.inr ((column_mem ik bound).mpr ⟨hg,hc,hu⟩)

/-- The finite outer loop on all nine core entries uses only
the supplied core cap. Zero entries can be ignored by the verifier. -/
def boundedCores (B C : ℕ) : Finset (Grid ℤ) :=
  (Finset.univ : Finset (Grid (Fin (C+1)))).biUnion fun c =>
    fixedCore (fun i j => (c i j).val) B C

theorem boundedCores_mem {B C : ℕ} {g : Grid ℤ} :
    g ∈ boundedCores B C ↔
      g ∈ candidates ∧ (∀ i j, coreMatrix g i j ≤ C) ∧ HasSmallNumerator g B := by
  constructor
  · intro h
    obtain ⟨c,_,hm⟩ := Finset.mem_biUnion.mp h
    have cap (i j : I) : (c i j).val ≤ C := Nat.le_of_lt_succ (c i j).isLt
    obtain ⟨hg,hc,hu⟩ := (fixedCore_mem cap).mp hm
    exact ⟨hg,by rw [hc]; exact cap,hu⟩
  · rintro ⟨hg,cap,hu⟩
    let c (i j : I) : Fin (C+1) := ⟨coreMatrix g i j,Nat.lt_succ_of_le (cap i j)⟩
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,(fixedCore_mem cap).mpr ⟨hg,rfl,hu⟩⟩

def coreCap (c : Grid ℕ) : ℕ := Finset.univ.sup fun p : I×I => c p.1 p.2

private theorem core_le_cap (c : Grid ℕ) (i j : I) : c i j ≤ coreCap c :=
  Finset.le_sup (f:=fun p : I×I => c p.1 p.2) (Finset.mem_univ (i,j))

/-- The caller supplies only the core table and a numerator bound. -/
def generate (c : Grid ℕ) (B : ℕ) : Finset (Grid ℤ) := fixedCore c B (coreCap c)

theorem generate_mem {c : Grid ℕ} {B : ℕ} {g : Grid ℤ} :
    g ∈ generate c B ↔ g ∈ candidates ∧ coreMatrix g = c ∧ HasSmallNumerator g B :=
  fixedCore_mem (core_le_cap c)

theorem row_generator_card (c : Grid ℕ) (B C : ℕ) (i k : I) :
    (rowGenerator c B C i k).card ≤ B^2*C := by
  calc
    _ ≤ ∑ p ∈ parameters B C, (attempt c i k p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ parameters B C, 1 := by
      apply Finset.sum_le_sum
      intro p _
      unfold attempt
      dsimp only
      split <;> simp
    _ = (parameters B C).card := by simp
    _ ≤ _ := parameter_count B C

theorem core_table_count (C : ℕ) : Fintype.card (Grid (Fin (C+1))) = (C+1)^9 := by
  simp [←pow_mul]

theorem emitted_root_box {B C : ℕ} {g : Grid ℤ} (h : g ∈ boundedCores B C) :
    ∀ i j, g i j ∈ Set.Icc (1:ℤ) ((B^4*C^7:ℕ):ℤ) := by
  obtain ⟨hg,cap,small⟩ := boundedCores_mem.mp h
  exact WholeSquareRelativeContentHeight.root_box_of_one_ratio hg cap small


#print axioms mem_parameters
#print axioms parameter_count
#print axioms positive_root_exact
#print axioms content_one_iff
#print axioms normalize_scaled
#print axioms recover
#print axioms checked_iff
#print axioms mem_attempt
#print axioms row_mem
#print axioms column_mem
#print axioms pair_count
#print axioms fixedCore_mem
#print axioms boundedCores_mem
#print axioms generate_mem
#print axioms row_generator_card
#print axioms core_table_count
#print axioms emitted_root_box

end OMA.SemiMagicCubes.WholeSquareFixedCoreEnumeration
