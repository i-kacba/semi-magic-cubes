import WholeSquareSixBranchModuli
import WholeSquarePivotDenominatorEscape

/-! A rational elliptic family that passes all four cubical moduli tests. -/
namespace OMA.SemiMagicCubes.WholeSquareSixBranchModuliControl

open WholeSquareProductShape (Ordered Interior)
open CubeProgressions (CubeValue)

def v₀ : ℚ := 7/8
def w₀ : ℚ := 26/27
def kappa (x : ℚ) : ℚ := (1-x^3)/v₀

def diagonal (x y : ℚ) : Prop := 208*x^3-189*y^3=19

theorem two_points : diagonal 1 1 ∧ diagonal (1/2) (1/3) := by
  norm_num [diagonal]

theorem moduli_point {x y : ℚ} (hx : 1/2<x) (hx' : x<1) (h : diagonal x y) :
    Ordered (kappa x) v₀ w₀ ∧ Interior (kappa x) v₀ w₀ := by
  have h₃ := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have hlow := h₃ hx
  have hhigh := h₃ hx'
  refine ⟨⟨?_,?_,by norm_num [v₀],by norm_num [v₀,w₀],by norm_num [w₀]⟩,
    ⟨⟨1/2,by norm_num [v₀]⟩,⟨1/3,by norm_num [w₀]⟩,⟨x,?_⟩,⟨y,?_⟩⟩⟩
  · norm_num [kappa,v₀] at *
    linarith
  · norm_num [kappa,v₀] at *
    linarith
  · unfold kappa v₀
    ring
  · unfold kappa v₀ w₀
    dsimp [diagonal] at h
    linarith only [h]

theorem kappa_injective : Function.Injective kappa := by
  intro x y h
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  change x^3=y^3
  dsimp [kappa,v₀] at h
  linarith

theorem infinite_moduli
    (inf : {x : ℚ | 1/2<x ∧ x<1 ∧ ∃ y : ℚ, diagonal x y}.Infinite) :
    {k : ℚ | Ordered k v₀ w₀ ∧ Interior k v₀ w₀}.Infinite := by
  apply (inf.image kappa_injective.injOn).mono
  rintro k ⟨x,⟨hx,hx',y,hy⟩,rfl⟩
  exact moduli_point hx hx' hy

theorem moduli_height_unbounded
    (inf : {x : ℚ | 1/2<x ∧ x<1 ∧ ∃ y : ℚ, diagonal x y}.Infinite) (H : ℕ) :
    ∃ k : ℚ, Ordered k v₀ w₀ ∧ Interior k v₀ w₀ ∧
      H < max k.num.natAbs k.den := by
  by_contra neg
  apply infinite_moduli inf
  apply (WholeSquareSixBranchModuli.finite_rational_height H).subset
  rintro k ⟨o,i⟩
  have h : max k.num.natAbs k.den ≤ H := by
    by_contra a
    exact neg ⟨k,o,i,lt_of_not_ge a⟩
  exact max_le_iff.mp h

theorem fermat_weierstrass {u v D : ℚ} (h : u^3+v^3=D) (nz : u+v≠0) :
    (36*D*(u-v)/(u+v))^2 = (12*D/(u+v))^3-432*D^2 := by
  rw [←h]
  field_simp
  ring

/-- The diagonal cubic has this short Weierstrass Jacobian. The
identification and the torsion reduction theorem are classical inputs. -/
def B : ℤ := -432*(208*189*19)^2

def points (p : ℕ) [NeZero p] : ℕ :=
  1 + (Finset.univ.filter (fun t : ZMod p × ZMod p =>
    t.2^2=t.1^3+(B : ZMod p))).card

theorem reduced_orders :
    (B : ZMod 31)≠0 ∧ (B : ZMod 37)≠0 ∧ points 31=39 ∧ points 37=48 := by
  decide +kernel

theorem possible_torsion_order {n : ℕ} (a : n ∣ 39) (b : n ∣ 48) : n=1 ∨ n=3 := by
  have d : n ∣ 3 := Nat.dvd_gcd a b
  exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d

theorem no_three_candidate {x y : ℚ} (onCurve : y^2=x^3+(B : ℚ))
    (division : x=0 ∨ x^3=-4*(B : ℚ)) : False := by
  rcases division with h|h
  · have bn : (B : ℚ)<0 := by norm_num [B]
    rw [h] at onCurve
    nlinarith only [onCurve,bn,sq_nonneg y]
  · have e : x^3 = ((-4*B : ℤ):ℚ) := by push_cast; exact h
    have den : x.den ^ 3=1 := by rw [←Rat.den_pow,e,Rat.den_intCast]
    have one : x.den=1 := by rcases Nat.pow_eq_one.mp den with h|h <;> omega
    have val := Rat.coe_int_num_of_den_eq_one one
    have v : x.num^3 = -4*B := by exact_mod_cast (show (x.num:ℚ)^3=((-4*B:ℤ):ℚ) by rw [val,e])
    have prime13 : Prime (13:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have dvd : (13:ℤ)∣-4*B := by decide +kernel
    have dx : (13:ℤ)∣x.num := prime13.dvd_of_dvd_pow (v.symm ▸ dvd)
    exact (by decide +kernel : ¬ (13:ℤ)^3∣-4*B) (v ▸ pow_dvd_pow_of_dvd dx 3)

open WholeSquareMovingUnits (rawRoot)
open WholeSquarePivotDenominatorEscape (ellipse)
open WholeSquareSixBranchModuli (rectangleRatio)

private def numerator (n : ℤ) := rawRoot n 0*rawRoot n 1
private def denominator (n : ℤ) := rawRoot n 3*rawRoot n 2

def ellipseRatio (n : ℤ) : ℚ := ((numerator n : ℚ)/(denominator n : ℚ))^3

private theorem denominator_pos {n : ℤ} (hn : 100≤n) : 0<denominator n := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have a : 0 < rawRoot n 3^3 := WholeSquarePivotDenominatorEscape.positive hn 0 1
  have b : 0 < rawRoot n 2^3 := WholeSquarePivotDenominatorEscape.positive hn 1 0
  exact mul_pos (mono.lt_iff_lt.mp (by simpa using a)) (mono.lt_iff_lt.mp (by simpa using b))

private theorem ellipse_ratio_poly (s t : ℤ) (hs : 0 ≤ s) (ht : 0 < t) :
    numerator (s+100)*denominator (s+t+100) <
      numerator (s+t+100)*denominator (s+100) := by
  simp [numerator,denominator,rawRoot]
  apply sub_pos.mp
  ring_nf
  positivity

theorem ellipse_ratio_mono {n m : ℤ} (hn : 100 ≤ n) (hm : n < m) :
    ellipseRatio n<ellipseRatio m := by
  have d₁ : 0 < (denominator n : ℚ) := by exact_mod_cast denominator_pos hn
  have d₂ : 0 < (denominator m : ℚ) := by exact_mod_cast denominator_pos (hn.trans hm.le)
  unfold ellipseRatio
  apply Odd.strictMono_pow (by decide : Odd 3)
  apply (div_lt_div_iff₀ d₁ d₂).mpr
  have e := ellipse_ratio_poly (n-100) (m-n) (by omega) (by omega)
  rw [show n-100+100=n by ring, show n-100+(m-n)+100=m by ring] at e
  exact_mod_cast e

theorem ellipse_mark (n : ℤ) :
    rectangleRatio (ellipse n 0 0 : ℚ) (ellipse n 1 0 : ℚ) 0
      ((ellipse n 0 0-ellipse n 0 1 : ℤ):ℚ)=ellipseRatio n := by
  have h := WholeSquarePivotDenominatorEscape.additive n 1 1
  have z : ellipse n 1 1=ellipse n 1 0+ellipse n 0 1-ellipse n 0 0 := by
    linarith only [h]
  unfold ellipseRatio
  rw [WholeSquareSixBranchModuli.anchored_ratio,← Int.cast_sub,← Int.cast_sub]
  rw [show ellipse n 0 0-(ellipse n 0 0-ellipse n 0 1)=ellipse n 0 1 by ring,
    show ellipse n 1 0-(ellipse n 0 0-ellipse n 0 1)=ellipse n 1 1 by linarith only [z]]
  change (((rawRoot n 0^3:ℤ):ℚ)*((rawRoot n 1^3:ℤ):ℚ))/
    ((((rawRoot n 3^3:ℤ):ℚ)*((rawRoot n 2^3:ℤ):ℚ))) = _
  simp only [Int.cast_pow, numerator, denominator, Int.cast_mul, div_pow, mul_pow]

/-- Passing to a field containing the last cube root leaves the six rational
branch points and their varying marked ratio exactly as they were. -/
theorem ellipse_all_cubes {F : Type*} [Field F] [CharZero F] (n : ℤ) {e : F}
    (he : e^3=(ellipse n 2 2 : F)) :
    ∀ i j : Fin 3, ∃ r : F, r^3=(ellipse n i 0 : F)-
      ((ellipse n 0 0 : F)-(ellipse n 0 j : F)) := by
  intro i j
  have z := WholeSquarePivotDenominatorEscape.additive n i j
  have a : (ellipse n i j : F)=(ellipse n i 0 : F)-
      ((ellipse n 0 0 : F)-(ellipse n 0 j : F)) := by
    exact_mod_cast (show ellipse n i j=ellipse n i 0-(ellipse n 0 0-ellipse n 0 j) by
      linarith only [z])
  rw [←a]
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact ⟨e,he⟩
    | (first
        | change ∃ r : F, r^3=((rawRoot n 0^3:ℤ):F)
        | change ∃ r : F, r^3=((rawRoot n 1^3:ℤ):F)
        | change ∃ r : F, r^3=((rawRoot n 2^3:ℤ):F)
        | change ∃ r : F, r^3=((rawRoot n 3^3:ℤ):F)
        | change ∃ r : F, r^3=((rawRoot n 4^3:ℤ):F)
        | change ∃ r : F, r^3=((rawRoot n 5^3:ℤ):F)
        | change ∃ r : F, r^3=((rawRoot n 6^3:ℤ):F)
        | change ∃ r : F, r^3=((rawRoot n 7^3:ℤ):F))
      exact ⟨_,(Int.cast_pow _ _).symm⟩

#print axioms ellipse_ratio_mono
#print axioms ellipse_mark
#print axioms ellipse_all_cubes

#print axioms two_points
#print axioms moduli_point
#print axioms kappa_injective
#print axioms infinite_moduli
#print axioms moduli_height_unbounded
#print axioms fermat_weierstrass
#print axioms reduced_orders
#print axioms possible_torsion_order
#print axioms no_three_candidate

end OMA.SemiMagicCubes.WholeSquareSixBranchModuliControl
