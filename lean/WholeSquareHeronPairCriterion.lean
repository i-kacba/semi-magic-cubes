import WholeSquareHeronSixShapes
import WitnessSearch

/-! A homogeneous, two-sided compatibility test for a pair of Heron shapes. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPairCriterion

open WholeSquareUnitaryCubes (I Table cubes pairProduct)
open WholeSquareHeronSixShapes (signedHeron)

abbrev Triple := I → ℚ

def opposite (t : Triple) : Triple := ![t 1*t 2, t 0*t 2, t 0*t 1]

def radicand (a b : Triple) (i : I) : ℚ :=
  (∑ j, ((a j)^3 + (b j)^3))/2 - ((a i)^3 + (b i)^3)

def compatible (a b t : Triple) : Prop := ∀ i, (t i)^3 = radicand a b i

def assemble (a b t : Triple) : Table :=
  ![opposite t, fun i => a i*t i, fun i => b i*t i]

def balanced (g : Table) : Prop :=
  ∃ S : ℚ, (∀ i, ∑ j, cubes g i j = S) ∧ (∀ j, ∑ i, cubes g i j = S)

theorem weighted_balance (a b t : Triple) (h : compatible a b t) :
    2 * (∑ i, ((a i)^3-(b i)^3)*(t i)^3) = signedHeron b - signedHeron a := by
  unfold compatible at h
  simp only [h, radicand, signedHeron, Fin.sum_univ_three]
  ring

private theorem complementary_sums (a b t : Triple) (h : compatible a b t) :
    (a 0)^3+(b 0)^3=(t 1)^3+(t 2)^3 ∧
    (a 1)^3+(b 1)^3=(t 0)^3+(t 2)^3 ∧
    (a 2)^3+(b 2)^3=(t 0)^3+(t 1)^3 := by
  unfold compatible at h
  simp only [h, radicand, Fin.sum_univ_three]
  exact ⟨by ring, by ring, by ring⟩

theorem assemble_balanced_iff (a b t : Triple) (h : compatible a b t) :
    balanced (assemble a b t) ↔ signedHeron a = signedHeron b := by
  let row (i : I) := ∑ j, cubes (assemble a b t) i j
  have residual : 2*(row 1-row 2)=signedHeron b-signedHeron a := by
    convert weighted_balance a b t h using 1
    simp [row, cubes, assemble, Fin.sum_univ_three]
    ring
  obtain ⟨s₀,s₁,s₂⟩ := complementary_sums a b t h
  have col (j : I) : ∑ i, cubes (assemble a b t) i j = row 0 := by
    fin_cases j <;> simp [row, cubes, assemble, opposite, Fin.sum_univ_three] <;>
      first | linear_combination (t 0)^3*s₀ | linear_combination (t 1)^3*s₁ |
        linear_combination (t 2)^3*s₂
  constructor
  · rintro ⟨s,rs,_⟩
    have e : row 1=row 2 := (rs 1).trans (rs 2).symm
    linarith
  · intro eq
    have e : row 1=row 2 := by linarith
    have total : ∑ i, row i = ∑ j : I, row 0 := by
      change ∑ i, ∑ j, cubes (assemble a b t) i j = _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => col j)
    simp only [Fin.sum_univ_three] at total
    refine ⟨row 0,?_,col⟩
    intro i
    change row i = row 0
    fin_cases i
    · rfl
    · change row 1=row 0
      linarith
    · change row 2=row 0
      linarith

theorem physical_radicands (g : Table) (hg : balanced g) :
    compatible (fun i => g 0 i*g 1 i) (fun i => g 0 i*g 2 i) (opposite (g 0)) := by
  obtain ⟨s,rows,cols⟩ := hg
  have other (i : I) : (g 1 i)^3 + (g 2 i)^3 =
      ((g 0 0)^3+(g 0 1)^3+(g 0 2)^3) - (g 0 i)^3 := by
    have hr := rows 0
    have hc := cols i
    simp only [cubes, Fin.sum_univ_three] at hr hc
    linarith
  intro i
  simp only [radicand, Fin.sum_univ_three, mul_pow, ←mul_add]
  simp only [other]
  fin_cases i <;> simp [opposite] <;> ring

theorem physical_roundtrip (g : Table) (i j : I) :
    assemble (fun k => g 0 k*g 1 k) (fun k => g 0 k*g 2 k) (opposite (g 0)) i j =
      (g 0 0*g 0 1*g 0 2)*g i j := by
  fin_cases i <;> fin_cases j <;> simp [assemble,opposite] <;> ring

theorem assembled_packets (a b t : Triple) :
    (fun i => assemble a b t 0 i * assemble a b t 1 i) =
      (fun i => (t 0*t 1*t 2)*a i) ∧
    (fun i => assemble a b t 0 i * assemble a b t 2 i) =
      (fun i => (t 0*t 1*t 2)*b i) := by
  constructor <;> funext i <;> fin_cases i <;> simp [assemble,opposite] <;> ring

/-- All input triples are normalized at a common positive rational scale.
The separate distinctness test is on the nine displayed quadratic monomials. -/
theorem pair_criterion (a b : Triple) (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i) :
    (∃ (g : Table) (u : ℚ), balanced g ∧ (∀ i j, 0<g i j) ∧ Function.Injective2 g ∧
      0<u ∧ (∀ i, g 0 i*g 1 i=u*a i) ∧ (∀ i, g 0 i*g 2 i=u*b i)) ↔
    signedHeron a = signedHeron b ∧ ∃ t : Triple, (∀ i, 0<t i) ∧ compatible a b t ∧
      Function.Injective2 (assemble a b t) := by
  constructor
  · rintro ⟨g,u,bal,hp,inj,hu,h₁,h₂⟩
    let t : Triple := fun i => opposite (g 0) i / u
    have ht (i : I) : 0<t i := by
      apply div_pos _ hu
      fin_cases i <;> exact mul_pos (hp _ _) (hp _ _)
    have hc := physical_radicands g bal
    have h : compatible a b t := by
      intro i
      have e := hc i
      simp only [radicand, h₁, h₂, Fin.sum_univ_three, mul_pow] at e
      dsimp [t,radicand]
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hu.ne')]
      simp only [Fin.sum_univ_three]
      linear_combination e
    have shape₁ := WholeSquareHeronSixShapes.signedHeron_scale a u
    have shape₂ := WholeSquareHeronSixShapes.signedHeron_scale b u
    obtain ⟨s,rs,cs⟩ := bal
    have common (k : I) := WholeSquareHeronSixShapes.packet_discriminant g s rs cs (.inl k)
    have ea : (fun i => u*a i) = WholeSquareHeronSixShapes.packet g (.inl 0) := by
      funext i
      exact (h₁ i).symm
    have eb : (fun i => u*b i) = WholeSquareHeronSixShapes.packet g (.inl 1) := by
      funext i
      exact (h₂ i).symm
    have same := (common 0).trans (common 1).symm
    rw [←ea,←eb,shape₁,shape₂] at same
    refine ⟨mul_left_cancel₀ (pow_ne_zero _ hu.ne') same, t, ht, h, ?_⟩
    have rescale (i j : I) :
        u^2*assemble a b t i j=(g 0 0*g 0 1*g 0 2)*g i j := by
      rw [←physical_roundtrip]
      have hA (k : I) : a k= g 0 k*g 1 k/u := (eq_div_iff hu.ne').mpr (by rw [h₁]; ring)
      have hB (k : I) : b k= g 0 k*g 2 k/u := (eq_div_iff hu.ne').mpr (by rw [h₂]; ring)
      fin_cases i <;> fin_cases j <;> simp [assemble,opposite,t,hA,hB] <;> field_simp
    intro i j k l eq
    apply inj
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hp 0 0).ne' (hp 0 1).ne') (hp 0 2).ne')
    rw [←rescale i k, ←rescale j l, eq]
  · rintro ⟨same,t,ht,h,inj⟩
    obtain ⟨e₁,e₂⟩ := assembled_packets a b t
    refine ⟨assemble a b t, t 0*t 1*t 2, (assemble_balanced_iff a b t h).mpr same, ?_,
      inj, mul_pos (mul_pos (ht 0) (ht 1)) (ht 2), congrFun e₁, congrFun e₂⟩
    intro i j
    fin_cases i
    · fin_cases j <;> exact mul_pos (ht _) (ht _)
    · exact mul_pos (ha j) (ht j)
    · exact mul_pos (hb j) (ht j)

/-- Existential equivalence with the type of the upstream conjecture. -/
theorem official_iff_pair :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) ↔
      ∃ a b t : Triple, (∀ i, 0<a i) ∧ (∀ i, 0<b i) ∧ (∀ i, 0<t i) ∧
        signedHeron a = signedHeron b ∧ compatible a b t ∧ Function.Injective2 (assemble a b t) := by
  constructor
  · rintro ⟨m,s,mi,mc,rs,cs⟩
    choose n np ne using mc
    let g : Table := fun i j => (n i j : ℚ)
    have hp (i j : I) : 0<g i j := by
      dsimp [g]
      exact_mod_cast np i j
    have old (i j : I) : (m i j : ℚ)=cubes g i j := by
      dsimp [cubes,g]
      exact_mod_cast ne i j
    have bal : balanced g := by
      refine ⟨(s:ℚ),fun i => ?_,fun j => ?_⟩
      · simp_rw [←old]
        exact_mod_cast rs i
      · simp_rw [←old]
        exact_mod_cast cs j
    have inj : Function.Injective2 g := by
      intro i k j l eq
      apply mi
      apply Nat.cast_injective (R := ℚ)
      rw [old,old]
      exact congrArg (·^3) eq
    let a (i : I) := g 0 i*g 1 i
    let b (i : I) := g 0 i*g 2 i
    have ha (i : I) : 0<a i := mul_pos (hp _ _) (hp _ _)
    have hb (i : I) : 0<b i := mul_pos (hp _ _) (hp _ _)
    obtain ⟨hd,t,ht,h,hn⟩ := (pair_criterion a b ha hb).mp
      ⟨g,1,bal,hp,inj,one_pos,fun _ => (one_mul _).symm,fun _ => (one_mul _).symm⟩
    exact ⟨a,b,t,ha,hb,ht,hd,h,hn⟩
  · rintro ⟨a,b,t,ha,hb,ht,hd,h,hn⟩
    obtain ⟨g,_,⟨s,rs,cs⟩,hp,hi,_⟩ := (pair_criterion a b ha hb).mpr ⟨hd,t,ht,h,hn⟩
    let r : Table := fun i j => g (cell.symm (i,j)).1 (cell.symm (i,j)).2
    apply OMA.WitnessSearch.official_of_rat_grid r (fun i j => hp _ _)
    · intro i k j l e
      have m := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective e
      exact Prod.mk_inj.mp (cell.symm.injective (Prod.ext (hi m).1 (hi m).2))
    · have coords : r =
          ![![g 1 0,g 0 1,g 2 2],![g 2 1,g 1 2,g 0 0],![g 0 2,g 2 0,g 1 1]] := by
        funext i j
        fin_cases i <;> fin_cases j <;> rfl
      intro i j
      simp only [Fin.sum_univ_three,cubes] at rs cs
      fin_cases i <;> fin_cases j <;> simp [coords] <;> linarith only [rs 0,rs 1,rs 2,cs 0,cs 1,cs 2]

#print axioms official_iff_pair
#print axioms weighted_balance
#print axioms assemble_balanced_iff
#print axioms physical_radicands
#print axioms physical_roundtrip
#print axioms assembled_packets
#print axioms pair_criterion
end OMA.SemiMagicCubes.WholeSquareHeronPairCriterion
