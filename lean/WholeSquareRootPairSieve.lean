import WholeSquareSplitIdealHeight
import RowPrimePatternControl
import WholeSquareMixedMinor
import WholeSquareBlackboard
import SixGapSharpness

/-! Ordinary pair collisions in split local grids, uniformly in the prime. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims WholeSquareMixedMinor
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3

private def first (j : Fin 3) : ℤ := ![-167,-228,-255] j
private def last (j : Fin 3) : ℤ := ![436,423,414] j
private def shift : ℤ := 87539319

private theorem taxicab (j : Fin 3) : last j^3 = first j^3+shift := by
  fin_cases j <;> decide +kernel

private def base (i j : Fin 3) : ℤ := first j^3+(if i=2 then shift else 0)

/-- The value grid has one selected vertical cube gap equal to q, while all
other gaps are units when q is a high power of a sufficiently large prime. -/
def values (q : ℤ) (i j : Fin 3) : ℤ :=
  base i j+((i.val : ℤ)+3*(j.val : ℤ)+1)*q

theorem values_additive (q : ℤ) : SixGapSharpness.IsAdditive (values q) := by
  intro i j
  simp only [values,base,show (0 : Fin 3) ≠ 2 by decide,if_false]
  ring

theorem marked_gap (q : ℤ) : values q 1 0-values q 0 0=q := by
  norm_num [values,base,show (1 : Fin 3) ≠ 2 by decide,show (0 : Fin 3) ≠ 2 by decide] <;> ring

private theorem large_nonzero {p : ℕ} (big : 10^15 < p) {a : ℤ} (ne : a ≠ 0)
    (small : a.natAbs ≤ 10^15) : (a : ZMod p) ≠ 0 := by
  intro h
  apply ne
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  simpa only [Int.natAbs_natCast] using small.trans_lt big

private theorem base_nonzero (i j : Fin 3) :
    base i j ≠ 0 ∧ (base i j).natAbs ≤ 10^15 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem base_difference_small (i j k l : Fin 3) :
    (base i j-base k l).natAbs ≤ 10^15 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

private theorem base_collision (i j k l : Fin 3) :
    base i j = base k l ↔ j=l ∧ (i=k ∨ i≠2 ∧ k≠2) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

private theorem value_red {p : ℕ} {q : ℤ} (qz : (q : ZMod p)=0) (i j : Fin 3) :
    (values q i j : ZMod p) = (base i j : ZMod p) := by
  simp only [values,Int.cast_add,Int.cast_mul,qz,mul_zero,add_zero]

theorem exact_gap_depth {p s : ℕ} [pr : Fact p.Prime] (big : 10^15 < p) (hs : 0 < s) :
    padicValInt p (SixGapSharpness.gapProduct (values ((p : ℤ)^s))) = s := by
  let q := (p : ℤ)^s
  let f := values q
  let R := (f 2 0-f 0 0)*(f 2 0-f 1 0)*
    ((f 0 1-f 0 0)*(f 0 2-f 0 0)*(f 0 2-f 0 1))
  have eq : SixGapSharpness.gapProduct f = q*R := by
    rw [SixGapSharpness.gapProduct,Fin.prod_univ_three,Fin.prod_univ_three]
    change (f 1 0-f 0 0)*(f 2 0-f 0 0)*(f 2 0-f 1 0)*
      ((f 0 1-f 0 0)*(f 0 2-f 0 0)*(f 0 2-f 0 1)) = q*R
    rw [show f 1 0-f 0 0=q from marked_gap q]
    dsimp [R]
    ring
  have qz : (q : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mpr
    (dvd_pow (dvd_refl _) hs.ne')
  have un (i j k l : Fin 3) (ne : base i j ≠ base k l) :
      ((f i j-f k l : ℤ) : ZMod p) ≠ 0 := by
    simp only [f,Int.cast_sub,value_red qz]
    rw [← Int.cast_sub]
    exact large_nonzero big (sub_ne_zero.mpr ne) (base_difference_small i j k l)
  have ru : ¬ (p : ℤ) ∣ R := by
    intro d
    have red := (ZMod.intCast_zmod_eq_zero_iff_dvd R p).mpr d
    apply (mul_ne_zero
      (mul_ne_zero (un 2 0 0 0 (by decide)) (un 2 0 1 0 (by decide)))
      (mul_ne_zero (mul_ne_zero (un 0 1 0 0 (by decide)) (un 0 2 0 0 (by decide)))
        (un 0 2 0 1 (by decide))))
    simpa only [R,Int.cast_mul] using red
  have pn : (p : ℤ) ≠ 0 := by exact_mod_cast pr.out.ne_zero
  have rn : R ≠ 0 := fun h => ru (by rw [h]; exact dvd_zero _)
  change padicValInt p (SixGapSharpness.gapProduct f) = s
  rw [eq,padicValInt.mul (pow_ne_zero _ pn) rn,
    padicValInt.eq_zero_of_not_dvd ru,add_zero]
  change padicValInt p ((p : ℤ)^s) = s
  rw [WholeSquareBlackboard.padicValInt_pow pn,padicValInt_self,mul_one]

private def phase {R : Type} [CommRing R] (u : R) (ordinary : Bool) (j : Fin 3) : R :=
  ![if ordinary then 1 else u,u,u^2] j

private def seed {R : Type} [CommRing R] (u : R) (ordinary : Bool)
    (i j : Fin 3) : R :=
  if i=0 then (first j : R)
  else if i=1 then phase u ordinary j*(first j : R)
  else (last j : R)

private theorem phase_cube {R : Type} [CommRing R] {u : R} (hu : u^3=1)
    (o : Bool) (j : Fin 3) : (phase u o j)^3 = 1 := by
  fin_cases j
  · cases o <;> simp [phase,hu]
  · exact hu
  · change (u^2)^3=1
    rw [← pow_mul,show 2*3=3*2 by decide,pow_mul,hu,one_pow]

private theorem cube_seed {R : Type} [CommRing R] {u : R} (hu : u^3=1)
    (o : Bool) (i j : Fin 3) : (seed u o i j)^3 = (base i j : R) := by
  fin_cases i
  · change (first j : R)^3 = (base 0 j : R)
    simp [base]
  · change (phase u o j*(first j : R))^3 = (base 1 j : R)
    simp [mul_pow,phase_cube hu,base]
  · change (last j : R)^3 = (base 2 j : R)
    have eq := congrArg (Int.cast : ℤ → R) (taxicab j)
    simpa [base] using eq

private theorem phase_one {p : ℕ} [Fact p.Prime] (big : 10^15 < p)
    {u : ZMod p} (h : u^2+u+1=0) (o : Bool) (j : Fin 3) :
    phase u o j = 1 ↔ o = true ∧ j = 0 := by
  have uc : u^3=1 := by linear_combination (u-1)*h
  have u1 : u ≠ 1 := by
    intro eq
    rw [eq] at h
    exact large_nonzero big (a := 3) (by decide) (by decide) (by linear_combination h)
  have u2 : u^2 ≠ 1 := by
    intro eq
    apply u1
    rwa [pow_succ (n := 2),eq,one_mul] at uc
  fin_cases j
  · cases o <;> simp [phase,u1]
  · change u=1 ↔ o=true ∧ (1 : Fin 3)=0
    simp [u1]
  · change u^2=1 ↔ o=true ∧ (2 : Fin 3)=0
    simp [u2]

def marked (a b : Cell) : Prop :=
  (a=(0,0) ∧ b=(1,0)) ∨ (a=(1,0) ∧ b=(0,0))

private theorem seed_matches {p : ℕ} [Fact p.Prime] (big : 10^15 < p)
    {u : ZMod p} (hu : u^2+u+1=0) (o : Bool) (a b : Cell) :
    seed u o a.1 a.2 = seed u o b.1 b.2 ↔ a=b ∨ o=true ∧ marked a b := by
  have uc : u^3=1 := by linear_combination (u-1)*hu
  have step (j : Fin 3) : seed u o 0 j = seed u o 1 j ↔ o=true ∧ j=0 := by
    change (first j : ZMod p) = phase u o j*(first j : ZMod p) ↔ _
    have f (j : Fin 3) : (first j : ZMod p) ≠ 0 := by
      intro eq
      have h := cube_seed uc o 0 j
      change (first j : ZMod p)^3 = _ at h
      rw [eq,zero_pow (by decide : (3:ℕ) ≠ 0)] at h
      exact (large_nonzero big (base_nonzero 0 j).1 (base_nonzero 0 j).2) h.symm
    rw [← phase_one big hu]
    constructor
    · intro h
      apply mul_right_cancel₀ (f j)
      rw [one_mul]
      exact h.symm
    · intro h
      rw [h,one_mul]
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  constructor
  · intro eq
    have cubes := congrArg (fun z : ZMod p => z^3) eq
    rw [cube_seed uc,cube_seed uc] at cubes
    have bd : base i j=base k l := by
      by_contra hn
      apply large_nonzero big (sub_ne_zero.mpr hn) (base_difference_small i j k l)
      rw [Int.cast_sub,cubes,sub_self]
    obtain ⟨rfl,hik⟩ := (base_collision i j k l).mp bd
    rcases hik with rfl | ⟨hi,hk⟩
    · exact Or.inl rfl
    · by_cases eqik : i=k
      · exact Or.inl (by rw [eqik])
      · have cases : (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) := by omega
        rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · obtain ⟨h,rfl⟩ := (step j).mp eq
          exact Or.inr ⟨h,Or.inl ⟨rfl,rfl⟩⟩
        · obtain ⟨h,rfl⟩ := (step j).mp eq.symm
          exact Or.inr ⟨h,Or.inr ⟨rfl,rfl⟩⟩
  · rintro (eq | ⟨h,hs⟩)
    · cases eq
      rfl
    · change ((i,j)=(0,0) ∧ (k,l)=(1,0)) ∨ ((i,j)=(1,0) ∧ (k,l)=(0,0)) at hs
      rcases hs with ⟨e,f⟩ | ⟨e,f⟩
      · cases e
        cases f
        exact (step 0).mpr ⟨h,rfl⟩
      · cases e
        cases f
        exact ((step 0).mpr ⟨h,rfl⟩).symm

open RectangleQuotientRankDual (ev znorm ev_norm)

private theorem det_seed {R : Type} [CommRing R] {u : R} (hu : u^2+u+1=0)
    (o : Bool) :
    (Matrix.of (seed u o)).det = ev u (if o then (-5085594,-16921161) else (-7335585,-14671170)) := by
  cases o <;> simp [Matrix.det_fin_three,seed,phase,first,last,ev]
  all_goals linear_combination 7335585*hu

private theorem minor_seed {R : Type} [CommRing R] {u : R} (hu : u^2+u+1=0)
    (o : Bool) :
    minor (seed u o) = ev u (if o then (-9432,-27288) else (-12438,-24282)) := by
  cases o <;> simp [minor,m,seed,phase,first,last,ev,Fin.castSucc,Fin.succ]
  all_goals linear_combination 12240*hu

private theorem small_norm_nonzero {p : ℕ} (big : 10^15 < p) {u : ZMod p}
    (hu : u^2+u+1=0) (x : ℤ × ℤ) (hn : znorm x ≠ 0)
    (hl : (znorm x).natAbs ≤ 10^15) : ev u x ≠ 0 := by
  intro h
  apply large_nonzero big hn hl
  rw [← ev_norm hu,h,zero_mul]

/-- At any sufficiently large split prime and at any prescribed positive
depth, both the zero-match and one-match patterns have p-adic lifts. -/
theorem local_model {p s : ℕ} (hp : p.Prime) (big : 10^15 < p) (split : p % 3=1)
    (hs : 0 < s) (o : Bool) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3 = (values ((p : ℤ)^s) i j : ℤ_[p])) ∧
      (∀ i j, PadicInt.toZMod (g i j) ≠ 0) ∧
      (∀ a b : Cell, PadicInt.toZMod (g a.1 a.2) = PadicInt.toZMod (g b.1 b.2) ↔
        a=b ∨ o=true ∧ marked a b) ∧
      PadicInt.toZMod ((Matrix.of g).det) ≠ 0 ∧ PadicInt.toZMod (minor g) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ : ∃ u : ZMod p, u^2+u+1=0 := by
    let F (k : ℕ) : Prop := ∃ u : ZMod k, u^2+u+1=0
    have r : F (p^1) := WholeSquareSplitIdealHeight.split_root_power hp split 1
    exact (congrArg F (pow_one p)).mp r
  have uc : u^3=1 := by linear_combination (u-1)*hu
  let q := (p : ℤ)^s
  have qz : (q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mpr
    (dvd_pow (dvd_refl _) hs.ne')
  have castval := value_red qz
  have units (i j : Fin 3) : seed u o i j ≠ 0 := by
    intro h
    have c := cube_seed uc o i j
    rw [h,zero_pow (by decide : (3:ℕ)≠0)] at c
    exact large_nonzero big (base_nonzero i j).1 (base_nonzero i j).2 c.symm
  have cell (i j : Fin 3) : ∃ t : ℤ_[p], t^3 = (values q i j : ℤ_[p]) ∧
      PadicInt.toZMod t = seed u o i j := by
    let A : ℤ := (seed u o i j).val
    have ea : (A : ZMod p) = seed u o i j := by
      simpa only [A,Int.cast_natCast] using ZMod.natCast_zmod_val (seed u o i j)
    have h3 : ((3*A^2 : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [ea]
      have h : (3 : ZMod p) ≠ 0 := by
        simpa only [Int.cast_ofNat] using large_nonzero big (a := 3) (by decide) (by decide)
      exact mul_ne_zero h
        (pow_ne_zero _ (units i j))
    have hd : ((A^3-values q i j : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ea,cube_seed uc,castval,sub_self]
    obtain ⟨t,c,r⟩ := RowPrimePatternControl.root_near h3 hd
    exact ⟨t,c,r.trans ea⟩
  choose g cub red using cell
  refine ⟨g,cub,fun i j => red i j ▸ units i j,
    fun a b => by rw [red,red]; exact seed_matches big hu o a b,?_ ,?_⟩
  · have d : PadicInt.toZMod ((Matrix.of g).det) = (Matrix.of (seed u o)).det := by
      simp only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,red]
    rw [d,det_seed hu]
    cases o <;> exact small_norm_nonzero big hu _ (by decide) (by decide)
  · have e : PadicInt.toZMod (minor g) = minor (seed u o) := by
      simp only [minor,m,map_add,map_sub,map_mul,red]
    rw [e,minor_seed hu]
    cases o <;> exact small_norm_nonzero big hu _ (by decide) (by decide)

#print axioms values_additive
#print axioms exact_gap_depth
#print axioms local_model

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
