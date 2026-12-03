import WholeSquarePrimitiveFiniteness
import WholeSquareTranslationDescentObstruction
import CubeProgressions
import WitnessSearch
import WholeSquareThirdStarts

/-! Permuting the five positive additive coordinates gives finite-degree
correspondences. Their rational arrows preserve primitive height. -/
namespace OMA.SemiMagicCubes.WholeSquareIncrementCorrespondence

open ResearchClaims
open WholeSquarePrimitiveFiniteness (candidates)
open PrimitiveRoots (Primitive)
open scoped BigOperators

def increments (g : Grid ℤ) : Fin 5 → ℤ :=
  ![g 0 0^3, g 1 0^3-g 0 0^3, g 2 0^3-g 1 0^3,
    g 0 1^3-g 0 0^3, g 0 2^3-g 0 1^3]

def rowOffset {R : Type*} [AddZeroClass R] (d : Fin 5 → R) : Fin 3 → R :=
  ![0, d 1, d 1+d 2]

def colOffset {R : Type*} [AddZeroClass R] (d : Fin 5 → R) : Fin 3 → R :=
  ![0, d 3, d 3+d 4]

def values {R : Type*} [AddZeroClass R] (d : Fin 5 → R) (i j : Fin 3) : R :=
  d 0 + rowOffset d i + colOffset d j

private theorem inc_pos {g : Grid ℤ} (hg : SortedRootGrid g) (k : Fin 5) :
    0 < increments g k := by
  let c := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  fin_cases k
  · exact pow_pos (hg.2.1 0 0) 3
  · exact sub_pos.mpr (c (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))
  · exact sub_pos.mpr (c (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2)))
  · exact sub_pos.mpr (c (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  · exact sub_pos.mpr (c (hg.2.2.1 0 (by decide : (1:Fin 3)<2)))

private theorem values_of_inc {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    values (increments g) i j = (g i j)^3 := by
  have row : rowOffset (increments g) i = (g i 0)^3-(g 0 0)^3 := by
    fin_cases i <;> simp [rowOffset,increments]
  have col : colOffset (increments g) j = (g 0 j)^3-(g 0 0)^3 := by
    fin_cases j <;> simp [colOffset,increments]
  unfold values
  rw [row,col]
  change (g 0 0)^3+((g i 0)^3-(g 0 0)^3)+((g 0 j)^3-(g 0 0)^3) = _
  linarith only [hg.2.2.2.2 i j]

private theorem inc_of_values {h : Grid ℤ} {d : Fin 5 → ℤ}
    (lift : ∀ i j, (h i j)^3 = values d i j) (k : Fin 5) : increments h k = d k := by
  fin_cases k <;> simp [increments,lift,values,rowOffset,colOffset]

private theorem source_gap_not_cube {g : Grid ℤ} (hg : SortedRootGrid g)
    {k : Fin 5} (ne : k ≠ 0) : ¬ ∃ x : ℚ, x^3 = (increments g k:ℚ) := by
  have gap {a b : ℤ} (ap : 0 < a) (ab : a < b) :
      ¬ ∃ x : ℚ, x^3 = ((b^3-a^3:ℤ):ℚ) := by
    push_cast
    exact WholeSquareTranslationDescentObstruction.positive_cube_gap_not_cube
      (by exact_mod_cast ap) (by exact_mod_cast ab)
  fin_cases k
  · exact False.elim (ne rfl)
  · exact gap (hg.2.1 0 0) (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1))
  · exact gap (hg.2.1 1 0) (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2))
  · exact gap (hg.2.1 0 0) (hg.2.2.1 0 (by decide : (0:Fin 3)<1))
  · exact gap (hg.2.1 0 1) (hg.2.2.1 0 (by decide : (1:Fin 3)<2))

private theorem sorted_of_values {h : Grid ℤ} {d : Fin 5 → ℤ} (dp : ∀ k, 0 < d k)
    (lift : ∀ i j, (h i j)^3 = values d i j) : SortedRootGrid h := by
  have rm : StrictMono (rowOffset d) := Fin.strictMono_iff_lt_succ.mpr (by
    intro k
    fin_cases k
    · exact dp 1
    · change d 1 < d 1+d 2; linarith only [dp 2])
  have cm : StrictMono (colOffset d) := Fin.strictMono_iff_lt_succ.mpr (by
    intro k
    fin_cases k
    · exact dp 3
    · change d 3 < d 3+d 4; linarith only [dp 4])
  have vp (i j : Fin 3) : 0 < values d i j := by
    unfold values
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (dp 0) (rm.monotone (Fin.zero_le i)))
      (cm.monotone (Fin.zero_le j))
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  let x (i : Fin 3) := ((d 0+rowOffset d i:ℤ):ℚ)
  let y (j : Fin 3) := ((colOffset d j : ℤ) : ℚ)
  have xc : StrictMono x := fun i k lt => by
    dsimp [x]
    exact_mod_cast (show d 0+rowOffset d i < d 0+rowOffset d k by linarith only [rm lt])
  have yc : StrictMono y := fun j l lt => by dsimp [y]; exact_mod_cast cm lt
  have v (i j : Fin 3) : x i+y j=((values d i j:ℤ):ℚ) := by simp [values,x,y]
  have cub (i j : Fin 3) : CubeProgressions.CubeValue (x i+y j) := by
    refine ⟨(h i j:ℚ),?_⟩
    rw [v]
    exact_mod_cast lift i j
  have vn (i j : Fin 3) : x i+y j ≠ 0 := by
    rw [v]
    exact_mod_cast (vp i j).ne'
  let inj := CubeProgressions.translated_cells_injective x y xc.injective yc.injective cub vn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    have eq : x i+y j = x k+y l := by
      rw [v i j,v k l,←lift i j,←lift k l,e]
    have same : (i,j)=(k,l) := inj eq
    exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
  · intro i j
    apply mono.lt_iff_lt.mp
    simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),lift] using vp i j
  · intro i j l e
    apply mono.lt_iff_lt.mp
    rw [lift,lift]
    unfold values
    linarith only [cm e]
  · intro j i k e
    apply mono.lt_iff_lt.mp
    rw [lift,lift]
    unfold values
    linarith only [rm e]
  · intro i j
    simp only [lift,values,rowOffset,colOffset,Matrix.cons_val_zero,add_zero]
    ring

private theorem prime_dvd_increments {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime) :
    (∀ i j, (p:ℤ) ∣ g i j) ↔ ∀ k, (p:ℤ) ∣ increments g k := by
  constructor
  · intro all
    have z (i j : Fin 3) : (p:ℤ) ∣ (g i j)^3 := (all i j).trans (dvd_pow_self _ (by decide))
    intro k
    fin_cases k
    · exact z 0 0
    · exact dvd_sub (z 1 0) (z 0 0)
    · exact dvd_sub (z 2 0) (z 1 0)
    · exact dvd_sub (z 0 1) (z 0 0)
    · exact dvd_sub (z 0 2) (z 0 1)
  · intro all i j
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    rw [←values_of_inc hg]
    unfold values
    apply dvd_add
    · apply dvd_add (all 0)
      fin_cases i
      · exact dvd_zero _
      · exact all 1
      · exact dvd_add (all 1) (all 2)
    · fin_cases j
      · exact dvd_zero _
      · exact all 3
      · exact dvd_add (all 3) (all 4)

private theorem sum_values (d : Fin 5 → ℤ) : (∑ k, d k) = values d 2 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  simp [values,rowOffset,colOffset]
  ring

/-- On a rational arrow the pivot is fixed. The target is already an
integral primitive full grid in the source's physical scale. -/
theorem full_arrow {g : Grid ℤ} (hg : g ∈ candidates) (σ : Equiv.Perm (Fin 5))
    {q : Grid ℚ} (lift : ∀ i j, (q i j)^3 = ((values (fun k => increments g (σ k)) i j:ℤ):ℚ)) :
    σ 0 = 0 ∧ ∃ h : Grid ℤ, h ∈ candidates ∧ (∀ i j, q i j = (h i j:ℚ)) ∧
      h 0 0 = g 0 0 ∧ h 2 2 = g 2 2 ∧ ∀ k, increments h k = increments g (σ k) := by
  have fix : σ 0 = 0 := by
    by_contra ne
    exact source_gap_not_cube hg.1 ne ⟨q 0 0, by simpa [values,rowOffset,colOffset] using lift 0 0⟩
  refine ⟨fix,?_⟩

  have integer (i j : Fin 3) : ∃ t : ℤ, values (fun k => increments g (σ k)) i j = t^3 :=
    WitnessSearch.int_cube_of_rat_cube (lift i j).symm
  choose h eq using integer
  have eh (i j : Fin 3) : (h i j)^3 = values (fun k => increments g (σ k)) i j := (eq i j).symm
  have hh := sorted_of_values (fun k => inc_pos hg.1 (σ k)) eh
  have inc := inc_of_values eh
  have prim : Primitive h := by
    intro p hp all
    apply hg.2 p hp
    apply (prime_dvd_increments hg.1 hp).2
    intro k
    have d := (prime_dvd_increments hh hp).1 all (σ.symm k)
    rwa [inc,σ.apply_symm_apply] at d
  let cubeQ := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  let cubeZ := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  refine ⟨h,⟨hh,prim⟩,fun i j => cubeQ.injective ?_,cubeZ.injective ?_,cubeZ.injective ?_,inc⟩
  · rw [lift]
    exact_mod_cast eq i j
  · rw [eh]
    simpa [values,rowOffset,colOffset,fix] using (show increments g 0=g 0 0^3 from rfl)
  · calc
      _ = values (fun k => increments g (σ k)) 2 2 := eh 2 2
      _ = ∑ k, increments g (σ k) := (sum_values _).symm
      _ = ∑ k, increments g k := Equiv.sum_comp σ _
      _ = (g 2 2)^3 := (sum_values _).trans (values_of_inc hg.1 2 2)

/-- The projective relation already has a common cube scale at the
unchanged far corner. Primitivization recovers the raw integral lift. -/
theorem projective_arrow {g h : Grid ℤ} (G : g ∈ candidates) (H : h ∈ candidates)
    (σ : Equiv.Perm (Fin 5))
    (arrow : ∀ i j, (h i j)^3*(g 2 2)^3 =
      (h 2 2)^3*values (fun k => increments g (σ k)) i j) :
    σ 0 = 0 ∧ h 0 0 = g 0 0 ∧ h 2 2 = g 2 2 ∧
      ∀ k, increments h k = increments g (σ k) := by
  let q : Grid ℚ := fun i j => (h i j:ℚ)*(g 2 2:ℚ)/(h 2 2:ℚ)
  have hn : (h 2 2:ℚ) ≠ 0 := by exact_mod_cast (H.1.2.1 2 2).ne'
  have lift (i j : Fin 3) : (q i j)^3 =
      ((values (fun k => increments g (σ k)) i j : ℤ) : ℚ) := by
    dsimp [q]
    rw [div_pow,mul_pow,div_eq_iff (pow_ne_zero 3 hn)]
    have a := arrow i j
    rw [mul_comm ((h 2 2)^3) _] at a
    exact_mod_cast a
  obtain ⟨fix,u,U,qu,m,z,inc⟩ := full_arrow G σ lift
  have scale (i j : Fin 3) : g 2 2*h i j = h 2 2*u i j := by
    have e := (div_eq_iff hn).mp (qu i j)
    exact_mod_cast (show (g 2 2:ℚ)*(h i j:ℚ) = (h 2 2:ℚ)*(u i j:ℚ)
      from by simpa [q,mul_comm] using e)
  have same := (WholeSquareThirdStarts.primitive_scale_unique H.1 U.1 H.2 U.2
    (G.1.2.1 2 2) (H.1.2.1 2 2) scale).2
  rw [same]
  exact ⟨fix,m,z,inc⟩

private theorem gap_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (n : ℤ) :
    (∀ i j, n ∣ (g i j)^3-(g 0 0)^3) ↔
      ∀ k, k ≠ 0 → n ∣ increments g k := by
  constructor
  · intro all k ne
    fin_cases k
    · exact False.elim (ne rfl)
    · exact all 1 0
    · have h := dvd_sub (all 2 0) (all 1 0)
      change n ∣ (g 2 0)^3-(g 1 0)^3
      simpa only [sub_sub_sub_cancel_right] using h
    · exact all 0 1
    · have h := dvd_sub (all 0 2) (all 0 1)
      change n ∣ (g 0 2)^3-(g 0 1)^3
      simpa only [sub_sub_sub_cancel_right] using h
  · intro all i j
    have e : (g i j)^3 - (g 0 0)^3 =
        rowOffset (increments g) i+colOffset (increments g) j := by
      rw [←values_of_inc hg i j]
      change (increments g 0+rowOffset (increments g) i+colOffset (increments g) j)-
        increments g 0 = _
      ring
    rw [e]
    apply dvd_add
    · fin_cases i
      · exact dvd_zero _
      · exact all 1 (by decide)
      · exact dvd_add (all 1 (by decide)) (all 2 (by decide))
    · fin_cases j
      · exact dvd_zero _
      · exact all 3 (by decide)
      · exact dvd_add (all 3 (by decide)) (all 4 (by decide))

/-- The divisors of all the cube differences are invariant, including at
the ramified prime. This statement has no hypothesis on the modulus. -/
theorem common_cube_divisors {g h : Grid ℤ} (G : SortedRootGrid g) (H : SortedRootGrid h)
    (σ : Equiv.Perm (Fin 5)) (fix : σ 0 = 0)
    (e : ∀ k, increments h k = increments g (σ k)) (n : ℤ) :
    (∀ i j, n ∣ (g i j)^3-(g 0 0)^3) ↔ (∀ i j, n ∣ (h i j)^3-(h 0 0)^3) := by
  rw [gap_dvd G, gap_dvd H]
  constructor
  · intro gdiv k nz
    rw [e]
    exact gdiv (σ k) (fun u => nz (σ.injective (u.trans fix.symm)))
  · intro hdiv k nz
    have u : σ.symm k ≠ 0 := by
      intro q
      exact nz (by rw [←σ.apply_symm_apply k,q,fix])
    have div := hdiv (σ.symm k) u
    rwa [e,σ.apply_symm_apply] at div

/-- If the source has cube-difference gcd one, the correspondence
cannot create any common divisor of the root differences. -/
theorem root_divisor_from_source {g h : Grid ℤ} (G : SortedRootGrid g) (H : SortedRootGrid h)
    (σ : Equiv.Perm (Fin 5)) (fix : σ 0 = 0)
    (e : ∀ k, increments h k = increments g (σ k)) {n : ℤ}
    (d : ∀ i j, n ∣ h i j-h 0 0) : ∀ i j, n ∣ (g i j)^3-(g 0 0)^3 := by
  apply (common_cube_divisors G H σ fix e n).mpr
  intro i j
  rw [show (h i j)^3-(h 0 0)^3 = (h i j-h 0 0)*
    ((h i j)^2+h i j*h 0 0+(h 0 0)^2) by ring]
  exact dvd_mul_of_dvd_left (d i j) _

/-- At the split prime seven the shared seven cells can keep their roots
while the root phase of an unshared cell changes the common residue. -/
theorem split_phase_seven :
    let source : Grid (ZMod 7) := fun i j => if (i,j)=(0,2) then 2 else 1
    let target : Grid (ZMod 7) := fun _ _ => 1
    (∀ i j, (source i j)^3=1 ∧ (target i j)^3=1) ∧
    (∀ i j, (i,j)≠(0,2) → source i j=target i j) ∧
    source 0 2 ≠ source 0 0 := by decide +kernel

def firstSwap : Equiv.Perm (Fin 5) := Equiv.swap 1 3

/-- On the lowest-degree example seven roots are already supplied by
the source, and two specified cube conditions are necessary and sufficient. -/
theorem first_swap_lift_iff {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∃ q : Grid ℚ, ∀ i j, (q i j)^3 =
      ((values (fun k => increments g (firstSwap k)) i j : ℤ) : ℚ)) ↔
    CubeProgressions.CubeValue ((increments g 0+increments g 1+increments g 4 : ℤ) : ℚ) ∧
    CubeProgressions.CubeValue ((increments g 0+increments g 3+increments g 2 : ℤ) : ℚ) := by
  let d := increments g
  have swap0 : firstSwap 0 = 0 := by decide
  have swap1 : firstSwap 1 = 3 := by decide
  have swap2 : firstSwap 2 = 2 := by decide
  have swap3 : firstSwap 3 = 1 := by decide
  have swap4 : firstSwap 4 = 4 := by decide
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨⟨q 0 2,?_⟩,⟨q 2 0,?_⟩⟩
    · simpa [values,rowOffset,colOffset,swap0,swap3,swap4,add_assoc] using hq 0 2
    · simpa [values,rowOffset,colOffset,swap0,swap1,swap2,add_assoc] using hq 2 0
  · rintro ⟨⟨r,rr⟩,⟨s,ss⟩⟩
    let q : Grid ℚ :=
      ![![(g 0 0:ℚ),(g 1 0:ℚ),r],
        ![(g 0 1:ℚ),(g 1 1:ℚ),(g 1 2:ℚ)],
        ![s,(g 2 1:ℚ),(g 2 2:ℚ)]]
    refine ⟨q,?_⟩
    have old (i j : Fin 3) : (g i j:ℚ)^3 = ((values d i j:ℤ):ℚ) := by
      exact_mod_cast (values_of_inc hg i j).symm
    intro i j
    fin_cases i <;> fin_cases j
    · change (g 0 0:ℚ)^3 = ((values (fun k => d (firstSwap k)) 0 0 : ℤ) : ℚ)
      rw [old]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
    · change (g 1 0:ℚ)^3 = ((values (fun k => d (firstSwap k)) 0 1 : ℤ) : ℚ)
      rw [old]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
    · change r^3 = ((values (fun k => d (firstSwap k)) 0 2 : ℤ) : ℚ)
      rw [rr]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
      ring
    · change (g 0 1:ℚ)^3 = ((values (fun k => d (firstSwap k)) 1 0 : ℤ) : ℚ)
      rw [old]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
    · change (g 1 1:ℚ)^3 = ((values (fun k => d (firstSwap k)) 1 1 : ℤ) : ℚ)
      rw [old]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
      ring
    · change (g 1 2:ℚ)^3 = ((values (fun k => d (firstSwap k)) 1 2 : ℤ) : ℚ)
      rw [old]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
      ring
    · change s^3 = ((values (fun k => d (firstSwap k)) 2 0 : ℤ) : ℚ)
      rw [ss]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
      ring
    · change (g 2 1:ℚ)^3 = ((values (fun k => d (firstSwap k)) 2 1 : ℤ) : ℚ)
      rw [old]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
      ring
    · change (g 2 2:ℚ)^3 = ((values (fun k => d (firstSwap k)) 2 2 : ℤ) : ℚ)
      rw [old]
      simp [values,rowOffset,colOffset,d,swap0,swap1,swap2,swap3,swap4]
      ring

private def forms (a b c d : Fin 4) : Finset (Finset (Fin 4)) :=
  {∅,{a},{a,b},{c},{a,c},{a,b,c},{c,d},{a,c,d},{a,b,c,d}}

/-- Swapping the two first increments preserves seven branch
hyperplanes, giving two new cubic radicals over the source field. -/
theorem first_swap_overlap :
    ((forms 0 1 2 3) ∩ forms 2 1 0 3).card = 7 ∧
    ((forms 0 1 2 3) ∪ forms 2 1 0 3).card = 11 := by decide +kernel

theorem first_swap_degree : (3:ℕ)^10 = 3^8*9 := by decide

#print axioms full_arrow
#print axioms projective_arrow
#print axioms common_cube_divisors
#print axioms root_divisor_from_source
#print axioms split_phase_seven
#print axioms first_swap_lift_iff
#print axioms first_swap_overlap
#print axioms first_swap_degree

end OMA.SemiMagicCubes.WholeSquareIncrementCorrespondence
