import WholeSquareSixShiftCanonical
import WholeSquareSixShiftSaturation

/-! Generation of the rational group from an upper bound on the tripling quotient. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftWeakThree

open WholeSquareSixShiftArithmetic
open WholeSquareSixShiftCanonical
open WholeSquareSixShiftSaturation
open ExclusiveDiagonalHeight (H)

def generated : AddSubgroup E.Point where
  carrier := {P | ∃ n j : ℤ, P=n • B+j • T}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨n,j,rfl⟩ ⟨m,i,rfl⟩
    exact ⟨n+m,j+i,by simp only [add_zsmul]; abel⟩
  neg_mem' := by
    rintro _ ⟨n,j,rfl⟩
    exact ⟨-n,-j,by simp only [neg_zsmul]; abel⟩

theorem base_mem : B∈generated := ⟨1,0,by simp⟩
theorem flex_mem : T∈generated := ⟨0,1,by simp⟩

theorem small_mem {P : E.Point} (m : H (X P)≤6) : P∈generated := by
  by_cases zero : P=0
  · rw [zero]; exact generated.zero_mem
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero zero
  have above {x y v : ℚ} (e : y^2=x^3+9) (f : v^2=x^3+9) (mem : point x v f∈generated) :
      point x y e∈generated := by
    rcases same_X e f with eq|eq
    · rwa [eq]
    · rw [eq]; exact generated.neg_mem mem
  rcases small_X e m with rfl|rfl|rfl|rfl
  · exact above e _ (B_add_T ▸ generated.add_mem base_mem flex_mem)
  · exact above e _ flex_mem
  · exact above e _ base_mem
  · exact above e _ (B_sub_T ▸ generated.sub_mem base_mem flex_mem)

theorem low_height_mem {P : E.Point} (bound : canonical P≤1/5) : P∈generated := by
  apply small_mem
  by_contra! large
  have pow := Nat.pow_le_pow_left (show 7≤H (X P) by omega) 5
  have cmp := Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) (by positivity : (0:ℝ)<2^14)
    (show (2:ℝ)^14≤(H (X P):ℝ)^5 by exact_mod_cast (show 2^14≤H (X P)^5 by omega))
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at cmp
  norm_num at cmp
  have acc := (abs_le.mp (canonical_error P)).2
  unfold naive at acc; linarith

theorem canonical_nonneg (P : E.Point) : 0≤canonical P := by
  apply ge_of_tendsto' (limit_value P)
  intro k
  change 0≤(1/4:ℝ)^k*naive _
  apply mul_nonneg (by positivity)
  unfold naive
  exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast ExclusiveDiagonalHeight.one_le_H _)) (by norm_num)

/-- Only surjectivity onto the quotient by tripling is required. -/
def WeakThree : Prop := ∀ P : E.Point, ∃ n j : ℤ, ∃ R : E.Point, P=n • B+j • T+(3:ℤ) • R

theorem balanced (weak : WeakThree) (P : E.Point) : ∃ n j : ℤ, ∃ R : E.Point,
    (n= -1 ∨ n=0 ∨ n=1) ∧ P=n • B+j • T+(3:ℤ) • R := by
  obtain ⟨u,j,R,rep⟩ := weak P
  let k := (u+1)/3
  let n := (u+1)%3-1
  have eq : u=n+3*k := by dsimp [n,k]; omega
  refine ⟨n,j,k • B+R,by dsimp [n]; omega,?_⟩
  rw [rep,eq,add_zsmul,mul_zsmul,zsmul_add]; abel

theorem generate (weak : WeakThree) (P : E.Point) : P∈generated := by
  have all (k : ℕ) (Q : E.Point) (cap : 135*canonical Q ≤ k) : Q∈generated := by
    induction k generalizing Q with
    | zero => apply low_height_mem; norm_num at cap; linarith
    | succ k ih =>
      by_cases sm : canonical Q≤1/5
      · exact low_height_mem sm
      obtain ⟨i,j,R,mi,rep⟩ := balanced weak Q
      have decomp : Q-i • B=(3:ℤ) • R+j • T := by rw [rep]; abel
      have hR : canonical (Q-i • B)=9*canonical R := by
        rw [decomp]
        change heightLaw.value ((3:ℤ) • R+j • T)=_
        rw [value_translate,heightLaw.scale]; norm_num [heightLaw]
      have hB : canonical (i • B)≤2/3 := by
        have b := heightLaw.base.2
        change canonical B<2/3 at b
        rcases mi with rfl|rfl|rfl <;> simp [canonical_zero,canonical_neg] <;> linarith
      have upper := parallelogram_upper Q (i • B)
      rw [hR] at upper
      have nonneg := canonical_nonneg (Q+i • B)
      have next : 135*canonical R ≤ k := by push_cast at cap; linarith
      rw [rep]; exact generated.add_mem
        (generated.add_mem (generated.zsmul_mem base_mem i) (generated.zsmul_mem flex_mem j))
        (generated.zsmul_mem (ih _ next) 3)
  obtain ⟨k,le⟩ := exists_nat_ge (135*canonical P)
  exact all k P le

theorem rank_of_weak (weak : WeakThree) : RankOneModuloT := ⟨B,generate weak⟩

/-- Cardinality at most nine of E(Q)/3E(Q), including exclusion of an
infinite quotient. This formulation does not require a Fintype instance. -/
def AtMostNine : Prop := ∀ f : Fin 10 → E.Point, ∃ i j, i≠j ∧ ∃ R : E.Point, f i-f j=(3:ℤ) • R

def coset (i : Fin 9) : E.Point := ((i.val/3:ℕ):ℤ) • B+((i.val%3:ℕ):ℤ) • T

open ExclusiveDiagonalMW (curve coords mulN addN coords_add coords_nsmul eq_zero_of_coords)
open ExclusiveDiagonalReduction (Good redHom redP redP_some_int intg_ofNat intg_zero eqn_c)

theorem goodSeven : Good 7 (9:ℚ) (9:ZMod 7) := ⟨intg_ofNat _,by norm_num,by decide,by decide,by decide⟩

theorem exponent_seven (Q : (curve (9:ZMod 7)).toAffine.Point) : (3:ℤ) • Q=0 := by
  change (3:ℕ) • Q=0
  rcases Q with _|⟨x,y,h⟩
  · exact nsmul_zero ..
  · apply eq_zero_of_coords
    rw [coords_nsmul (by decide : 7≠2) (show coords (.some x y h)=some (x.val,y.val) from rfl)]
    apply (show ∀ x y : ZMod 7, y^2=x^3+9 → mulN 7 (some (x.val,y.val)) 3=none by decide +kernel)
    exact eqn_c h.1

def coset_value (i : Fin 9) := addN 7 (mulN 7 (some (3,6)) (i.val/3)) (mulN 7 (some (0,3)) (i.val%3))

theorem reduction_coset (i : Fin 9) : coords (redHom goodSeven (coset i))=coset_value i := by
  have b : coords (redHom goodSeven B)=some (3,6) := by
    change coords (redP goodSeven (.some 3 6 (nonsingular (by norm_num))))=_
    rw [redP_some_int goodSeven _ (intg_ofNat 3)]
    simp only [coords,Rat.cast_ofNat]; decide
  have t : coords (redHom goodSeven T)=some (0,3) := by
    change coords (redP goodSeven (.some 0 3 (nonsingular (by norm_num))))=_
    rw [redP_some_int goodSeven _ intg_zero]
    simp only [coords,Rat.cast_zero,Rat.cast_ofNat]; decide
  simp only [coset,coset_value,map_add,natCast_zsmul,map_nsmul,coords_add (by decide : 7≠2),
    coords_nsmul (by decide : 7≠2) b,coords_nsmul (by decide : 7≠2) t]

theorem distinct_coset {i j : Fin 9} {R : E.Point} (eq : coset i-coset j=(3:ℤ) • R) : i=j := by
  have red := congrArg (redHom goodSeven) eq
  rw [map_sub,map_zsmul,exponent_seven] at red
  have nums := congrArg coords (sub_eq_zero.mp red)
  rw [reduction_coset,reduction_coset] at nums
  exact (show ∀ i j : Fin 9, coset_value i=coset_value j → i=j by decide +kernel) i j nums

theorem weak_of_nine (bound : AtMostNine) : WeakThree := by
  intro P
  obtain ⟨i,j,ne,R,eq⟩ := bound (Fin.cases P coset)
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · rename_i j
    change P-coset j=(3:ℤ) • R at eq
    exact ⟨_,_,R,by change P=coset j+_; rw [←eq]; abel⟩
  · rename_i i
    change coset i-P=(3:ℤ) • R at eq
    exact ⟨_,_,-R,by change P=coset i+_; rw [zsmul_neg,←eq]; abel⟩
  · rename_i i j
    change coset i-coset j=(3:ℤ) • R at eq
    exact (ne (congrArg Fin.succ (distinct_coset eq))).elim



#print axioms base_mem
#print axioms flex_mem
#print axioms small_mem
#print axioms low_height_mem
#print axioms canonical_nonneg
#print axioms balanced
#print axioms generate
#print axioms rank_of_weak
#print axioms goodSeven
#print axioms exponent_seven
#print axioms reduction_coset
#print axioms distinct_coset
#print axioms weak_of_nine

end OMA.SemiMagicCubes.WholeSquareSixShiftWeakThree
