import WholeSquarePrymFamily

/-! Four ramification fibers with both ordered cube-gap ratios fixed. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymInterpolated
open WholeSquarePrymFamily

def A {F : Type*} [Field F] (t : F) := ((t-2)*(t-3)/2)^6
def B {F : Type*} [Field F] (t : F) := (t*(t-1)/12)^6

def model {F : Type*} [Field F] (t : F) : Fin 5 → F :=
  ![B t,B t-63*A t,A t,A t-124*B t,7]

def weight {R : Type*} [CommRing R] (t : R) (i : Fin 5) : R :=
  ∏ j ∈ Finset.univ.erase i, (t-(j.val:R))^8

def den {R : Type*} [CommRing R] (t : R) := ∑ i, weight t i
def num {F : Type*} [Field F] (t : F) := ∑ i, weight t i*model t i
def base {F : Type*} [Field F] (t : F) := num t/den t
def cell {F : Type*} [Field F] (t : F) (i j : Fin 3) := base t+a i*A t+b j*B t

/-- This holds in the polynomial ring too, so it certifies vanishing order. -/
theorem weighted_jet {R : Type*} [CommRing R] (t : R) (m : Fin 5 → R) (i : Fin 5) :
    (t-(i.val:R))^8 ∣ (∑ j, weight t j*m j)-den t*m i := by
  unfold den
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  by_cases ij : i=j
  · subst j
    simp
  rw [←mul_sub]
  apply dvd_mul_of_dvd_left
  exact Finset.dvd_prod_of_mem _ (by simpa using ij : i ∈ Finset.univ.erase j)

theorem node_jet {F : Type*} [Field F] (t : F) (i : Fin 5) :
    (t-(i.val:F))^8 ∣ num t-den t*model t i := weighted_jet t (model t) i

#print axioms weighted_jet

theorem nodes : (∀ i : Fin 5, den (i.val:ℚ)≠0 ∧ base (i.val:ℚ)=model (i.val:ℚ) i) ∧
    A (4:ℚ)=1 ∧ B (4:ℚ)=1 ∧ base (4:ℚ)=7 := by decide +kernel

theorem all_gaps {F : Type*} [Field F] (t : F) (i j : Fin 3) :
    cell t i j-cell t i 0=b j*B t ∧ cell t i j-cell t 0 j=a i*A t := by
  dsimp [cell,a,b]
  constructor <;> ring

theorem fixed_ratios {F : Type*} [Field F] (t : F) (i j : Fin 3) :
    124*(cell t i 2-cell t i 0)=215*(cell t i 1-cell t i 0) ∧
    63*(cell t 2 j-cell t 0 j)=124*(cell t 1 j-cell t 0 j) := by
  dsimp [cell,a,b]
  constructor <;> ring

/-- Each pair of rows (or columns) contains index 0 or 1. -/
theorem every_pair_hits : ∀ i j : Fin 3, i≠j → i.val≤1 ∨ j.val≤1 := by decide +kernel

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem congruence : den (4:ZMod 11)≠0 ∧ ∀ i j,
    (modGrid i j)^3*cell (4:ZMod 11) 0 0=cell 4 i j := by decide +kernel

/-- The positive root of a quadratic with negative constant term, by radicals. -/
theorem positive_quadratic {a b c : ℝ} (ha : 0<a) (hc : 0<c) :
    ∃ u : ℝ, 0<u ∧ a*u^2+b*u=c := by
  let d := Real.sqrt (b^2+4*a*c)
  have f : 0<4*a*c := by positivity
  have ds : d^2=b^2+4*a*c := Real.sq_sqrt (by positivity)
  have dn : 0≤d := Real.sqrt_nonneg _
  have db : b<d := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤b+d)
    nlinarith
  refine ⟨(d-b)/(2*a),div_pos (sub_pos.mpr db) (by positivity),?_⟩
  field_simp [ha.ne']
  nlinarith [ds]

/-- Every k in the common window yields the three real rows. Its start needs
at most a square root and each relative width needs at most a cube root. -/
theorem common_window_rows (k : ℝ) (s : Fin 3 → ℝ)
    (hs : ∀ i, 0<s i) (lo : ∀ i, 1<k*s i) (hi : ∀ i, k*(s i)^3<1) :
    ∃ u d : Fin 3 → ℝ, d 0=1 ∧ ∀ i,
      0<u i ∧ 0<d i ∧
      3*(k*s i-1)*(u i)^2+3*(k*(s i)^2-1)*u i=1-k*(s i)^3 ∧
      (d i)^3*((u i+s i)^3-(u i)^3)=(u 0+s 0)^3-(u 0)^3 := by
  choose u hu eq using fun i => positive_quadratic
    (by linarith [lo i] : 0<3*(k*s i-1)) (sub_pos.mpr (hi i)) (b:=3*(k*(s i)^2-1))
  let G := fun i => (u i+s i)^3-(u i)^3
  have gp (i : Fin 3) : 0<G i := by
    dsimp [G]
    exact sub_pos.mpr (pow_lt_pow_left₀ (lt_add_of_pos_right _ (hs i)) (hu i).le (by decide))
  let d := fun i => (G 0/G i)^(1/3:ℝ)
  refine ⟨u,d,?_,?_⟩
  · simp [d, (gp 0).ne']
  intro i
  have h := div_pos (gp 0) (gp i)
  have dc : (d i)^3=G 0/G i := by
    dsimp only [d]
    rw [←Real.rpow_natCast,←Real.rpow_mul h.le]
    norm_num
  exact ⟨hu i,Real.rpow_pos_of_pos h _,eq i,dc ▸ div_mul_cancel₀ _ (gp i).ne'⟩

#print axioms positive_quadratic
#print axioms common_window_rows
#print axioms node_jet
#print axioms nodes
#print axioms all_gaps
#print axioms fixed_ratios
#print axioms every_pair_hits
#print axioms congruence
end OMA.SemiMagicCubes.WholeSquarePrymInterpolated

