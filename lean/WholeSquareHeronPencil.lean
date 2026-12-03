import WholeSquareUnitaryCubes
import PrimitiveRootGrid

/-! The discriminant of the difference of the two monic cubics and
the six row and column products on its short Mordell model. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPencil

open ResearchClaims (Grid SortedRootGrid)
abbrev I := Fin 3

variable {R : Type*} [CommRing R]

def sum1 (p : I → R) := p 0 + p 1 + p 2
def sum2 (p : I → R) := p 0*p 1 + p 0*p 2 + p 1*p 2
def prod3 (p : I → R) := p 0*p 1*p 2
def monic (p : I → R) (t : R) := (t-p 0)*(t-p 1)*(t-p 2)

def slope (p q : I → R) := sum1 p - sum1 q
def middle (p q : I → R) := sum2 p - sum2 q
def constant (p q : I → R) := prod3 p - prod3 q
def delta (p q : I → R) := middle p q^2 - 4*slope p q*constant p q
def pencil (p q : I → R) (t : R) := monic q t - monic p t
def ord (p q : I → R) (t : R) := 4*slope p q*(2*slope p q*t - middle p q)
def coeff (p q : I → R) := 16*slope p q^2*delta p q

theorem quadratic_identity (p q : I → R) (t : R) :
    pencil p q t = slope p q*t^2 - middle p q*t + constant p q := by
  unfold pencil monic slope middle constant sum1 sum2 prod3
  ring

theorem short_model {p q : I → R} {t u : R} (h : pencil p q t = u^3) :
    ord p q t ^ 2 = (4*slope p q*u)^3 + coeff p q := by
  rw [quadratic_identity] at h
  unfold ord coeff delta
  linear_combination 64 * slope p q ^ 3 * h

theorem six_products {p q : I → R} {g : I → I → R}
    (read : ∀ i j, p i - q j = g i j^3) :
    (∀ i, pencil p q (p i) = prod3 (g i)^3) ∧
    (∀ j, pencil p q (q j) = prod3 (fun i => g i j)^3) := by
  have vanish (v : I → R) (i : I) : monic v (v i) = 0 := by
    fin_cases i <;> simp [monic]
  constructor
  · intro i
    rw [pencil, vanish p i, sub_zero]
    simp only [monic, read, prod3]
    ring
  · intro j
    have rev (i : I) : q j - p i = -(g i j^3) := by rw [← read]; ring
    rw [pencil, vanish q j, zero_sub]
    simp only [monic, rev, prod3]
    ring

theorem ordinate_difference (p q : I → R) (i j : I) :
    ord p q (p i) - ord p q (q j) = 8*slope p q^2*(p i-q j) := by
  unfold ord
  ring

theorem delta_eq_neg_heron (p q : I → ℚ) :
    delta p q = -WholeSquareUnitaryCubes.disc
      (WholeSquareValueDeterminant.square (fun i j => p i - q j)) := by
  simp [WholeSquareValueDeterminant.square_table, WholeSquareUnitaryCubes.disc,
    WholeSquareUnitaryCubes.heron, WholeSquareUnitaryCubes.pairProduct,
    WholeSquareUnitaryCubes.first, WholeSquareUnitaryCubes.second,
    delta, middle, slope, constant, sum2, sum1, prod3]
  ring

theorem delta_ne_zero {p q : I → ℤ} {g : Grid ℤ}
    (read : ∀ i j, p i - q j = g i j^3) (nz : ∀ i j, g i j ≠ 0) : delta p q ≠ 0 := by
  let v : WholeSquareUnitaryCubes.Table := fun i j => (g i j : ℚ)
  let a : I → ℚ := fun i => (p i : ℚ)
  let b : I → ℚ := fun j => (q j : ℚ)
  have readQ (i j : I) : a i - b j = v i j ^ 3 := by
    dsimp [a, b, v]
    exact_mod_cast read i j
  have nonzero (i j : I) : WholeSquareValueDeterminant.square v i j ≠ 0 := by
    unfold WholeSquareValueDeterminant.square v
    exact_mod_cast nz _ _
  have table : WholeSquareValueDeterminant.square (fun i j => a i - b j) =
      WholeSquareUnitaryCubes.cubes (WholeSquareValueDeterminant.square v) := by
    funext i j
    exact readQ _ _
  have d := delta_eq_neg_heron a b
  rw [table] at d
  have nonzeroQ : delta a b ≠ 0 := by
    rw [d]
    exact neg_ne_zero.mpr (WholeSquareUnitaryCubes.disc_ne_zero _ nonzero)
  dsimp [delta, a, b, middle, slope, constant, sum1, sum2, prod3] at nonzeroQ ⊢
  exact_mod_cast nonzeroQ

def rowNode (g : Grid ℤ) (i : I) := g i 0 ^ 3
def colNode (g : Grid ℤ) (j : I) := g 0 0 ^ 3 - g 0 j ^ 3

theorem physical_read {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    rowNode g i - colNode g j = g i j^3 := by
  unfold rowNode colNode
  linarith only [hg.2.2.2.2 i j]

theorem physical_marks {g : Grid ℤ} (hg : SortedRootGrid g) :
    let p := rowNode g
    let q := colNode g
    delta p q ≠ 0 ∧
    (∀ i, ord p q (p i)^2 = (4*slope p q*prod3 (g i))^3 + coeff p q) ∧
    (∀ j, ord p q (q j)^2 = (4*slope p q*prod3 (fun i => g i j))^3 + coeff p q) ∧
    ∀ i j, ord p q (p i) - ord p q (q j) = 8*slope p q^2*g i j^3 := by
  let read := physical_read hg
  obtain ⟨rows,cols⟩ := six_products read
  exact ⟨delta_ne_zero read (fun i j => (hg.2.1 i j).ne'), fun i => short_model (rows i),
    fun j => short_model (cols j), fun i j => (ordinate_difference _ _ _ _).trans (by rw [read])⟩

/-- A bound on the absolute coefficient of this integral model gives an
absolute root bound even when the primitive scale is unknown. -/
theorem height_lt_coefficient {g : Grid ℤ} (hg : SortedRootGrid g) :
    16 * g 2 2 ^ 6 < |coeff (rowNode g) (colNode g)| := by
  let p := rowNode g
  let q := colNode g
  have diag : slope p q = g 0 0^3 + g 1 1^3 + g 2 2^3 := by
    unfold slope sum1
    linear_combination physical_read hg 0 0 + physical_read hg 1 1 + physical_read hg 2 2
  have pos0 := hg.2.1 0 0
  have pos1 := hg.2.1 1 1
  have pos2 := hg.2.1 2 2
  have sz : g 2 2 ^ 3 < slope p q := by
    rw [diag]
    linarith only [pow_pos pos0 3, pow_pos pos1 3]
  have zpos : 0 ≤ g 2 2 ^ 3 := by positivity
  have sq : (g 2 2^3)^2 < (slope p q)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr sz) (show 0 < slope p q + g 2 2 ^ 3 by omega)]
  have dn : delta p q ≠ 0 := (physical_marks hg).1
  have one : 1 ≤ |delta p q| := by have := abs_pos.mpr dn; omega
  change _ < |16 * slope p q ^ 2 * delta p q|
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16 * slope p q ^ 2)]
  nlinarith only [sq, mul_nonneg (sq_nonneg (slope p q)) (sub_nonneg.mpr one)]

/-- The nine cross differences determine the primitive cube coordinates up
to their common gcd, even when the six ordinates have been rescaled. -/
theorem primitive_ordinate_content {g : Grid ℤ} (prim : PrimitiveRoots.Primitive g)
    {a b : I → ℤ} {c : ℤ} (h : ∀ i j, a i-b j = c*g i j^3) :
    (Finset.univ : Finset (I × I)).gcd (fun ij => (a ij.1-b ij.2).natAbs) = c.natAbs := by
  let indices : Finset (I × I) := Finset.univ
  have one : indices.gcd (fun ij => (g ij.1 ij.2).natAbs^3) = 1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    apply prim p hp
    intro i j
    have div : p ∣ (g i j).natAbs^3 := pd.trans (Finset.gcd_dvd (Finset.mem_univ (i,j)))
    exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow div)
  change indices.gcd _ = _
  simp only [h, Int.natAbs_mul, Int.natAbs_pow, Finset.gcd_mul_left, normalize_eq, one, mul_one]

#print axioms quadratic_identity
#print axioms short_model
#print axioms six_products
#print axioms ordinate_difference
#print axioms delta_eq_neg_heron
#print axioms delta_ne_zero
#print axioms physical_read
#print axioms physical_marks
#print axioms height_lt_coefficient
#print axioms primitive_ordinate_content

end OMA.SemiMagicCubes.WholeSquareHeronPencil
