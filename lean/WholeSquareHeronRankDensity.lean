import WholeSquareHeronGlobalMenu
import WholeSquareHeronTransversalIsogeny

/-! Factor-16 transport, BES local mass arithmetic and a physical torsion test. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankDensity

open WholeSquareHeronGlobalMenu (Square key model_at_key)
open WholeSquareHeronFixedTwist (Model model_twist_ne_zero)
open WholeSquareUnitaryCubes (cubes disc heron pairProduct)
open WholeSquareUnitaryScale (rationalRoots)
open WholeSquareHeronTransversalIsogeny (D H N target_curve H_positive N_positive torsion_window)

def coefficientDigit (e : Fin 6) : Fin 6 := e + 4
def heronDigit (j : Fin 6) : Fin 6 := j + 2
def withDigit (e : Fin 6) (n : ℤ) := (2:ℤ)^e.val * n
def coefficientScale (e : Fin 6) : ℤ := if e.val < 2 then 1 else 2

theorem digit_inverse (e : Fin 6) :
    heronDigit (coefficientDigit e)=e ∧ coefficientDigit (heronDigit e)=e := by
  fin_cases e <;> decide

theorem multiplication_by_sixteen (e : Fin 6) (n : ℤ) :
    16 * withDigit e n = withDigit (coefficientDigit e) n * (coefficientScale e)^6 := by
  fin_cases e <;> norm_num [withDigit,coefficientDigit,coefficientScale,Fin.add_def] <;> ring

theorem height_bands (j : Fin 6) (n : ℤ) :
    (if 4 ≤ j.val then 16*(withDigit (heronDigit j) n).natAbs
      else (withDigit (heronDigit j) n).natAbs)
    = (if 4 ≤ j.val then (withDigit j n).natAbs else 4*(withDigit j n).natAbs) := by
  fin_cases j <;> simp [withDigit,heronDigit,Fin.add_def,Int.natAbs_mul] <;> omega

theorem bounded_conversion (j : Fin 6) (n : ℤ) :
    (withDigit (heronDigit j) n).natAbs ≤ 4*(withDigit j n).natAbs := by
  have h := height_bands j n
  split at h <;> omega

theorem ordered_cutoff (j : Fin 6) (n : ℤ) (X : ℕ) :
    (withDigit (heronDigit j) n).natAbs ≤ X ↔
      (4 ≤ j.val ∧ (withDigit j n).natAbs ≤ 16*X) ∨
        (j.val < 4 ∧ (withDigit j n).natAbs ≤ X/4) := by
  have h := height_bands j n
  by_cases hj : 4 ≤ j.val
  · simp [hj] at h ⊢
    omega
  · have hl : j.val < 4 := by omega
    simp [hj,hl] at h ⊢
    omega

theorem zeta_upper_expression :
    (1+1/2^6+1/3^6+1/(5*3^5):ℚ)<509/500 := by norm_num

/-- Conservative transfer, using an upper bound for the sixth zeta value. -/
theorem conservative_density {z : ℝ} (hz : z ≤ 509/500) :
    23/500 < (1-(801/1000)*z)/4 := by linarith

def local₂zero : ℚ := 58/63
def local₂side : ℚ := 5/126
def local₅side : ℚ := 65/3906
def local₅zero : ℚ := 1-2*local₅side

/-- The two digits of the Heron key at which the coefficient at two can be active. -/
theorem active_two_digits (e : Fin 6) :
    (coefficientDigit e = 0 ∨ coefficientDigit e = 2) ↔ e = 2 ∨ e = 4 := by
  fin_cases e <;> decide

theorem local_two_mass :
    local₂side = (8/63+2/63)/4 ∧ local₂zero+2*local₂side=1 := by
  norm_num [local₂side,local₂zero]

theorem local_three_mass :
    (243+81+27+9+3+1 : ℚ)=364 ∧
    (162+81+12+3+1 : ℚ)=259 ∧
    (728-(27+259+1) : ℚ)=441 := by norm_num

theorem local_five_mass :
    2*local₅side = (5^(-2:ℤ)+5^(-4:ℤ))/(1+5^(-1:ℤ)+5^(-2:ℤ)+5^(-3:ℤ)+
      5^(-4:ℤ)+5^(-5:ℤ)) := by norm_num [local₅side]

/-- The balance of sign and the three-adic exponent, before adding the other places. -/
theorem sign_three_mass :
    (441+259 : ℚ)/(2*728)=25/52 ∧
    (27+441+259+1 : ℚ)/(2*728)=1/2 ∧
    (27+1 : ℚ)/(2*728)=1/52 := by norm_num

theorem tame_tail_bound :
    (1/11^2+1/11^4+(1/11+1/(3*11^3))/6 : ℚ)<1/40 := by norm_num

def balance₂ : ℚ := local₂zero*(25/52)+local₂side*(1/2)
def nextToBalance₂ : ℚ := local₂zero*(1/2)+local₂side*(2*(25/52)+1/52)
def balance₂₅ : ℚ := local₅zero*balance₂+local₅side*nextToBalance₂

/-- Half of the neutral stratum, keeping only the inactive tail. -/
theorem direct_density : (221/1000:ℚ) < (39/80)*balance₂₅ := by
  norm_num [balance₂₅,nextToBalance₂,balance₂,local₂zero,local₂side,local₅side,local₅zero]

theorem ambient_integer_density : (217/1000:ℚ)<(221/1000)/(509/500) := by norm_num

theorem four_not_rational_cube (x : ℚ) : x^3≠4 := by
  intro h
  have hn := congrArg (fun z : ℚ => z.num.natAbs) h
  have hs : x.num.natAbs^3=4 := by
    simpa [Rat.num_pow,Int.natAbs_pow] using hn
  have hp := congrArg (fun n : ℕ => n.factorization 2) hs
  change (x.num.natAbs^3).factorization 2 = (4:ℕ).factorization 2 at hp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hp
  have hfour : (4:ℕ).factorization 2=2 := Nat.factorization_pow_self (n:=2) Nat.prime_two
  rw [hfour] at hp
  omega

/-- Necessary coordinate alternatives for rational torsion, supplied externally
by the torsion-order bound, the 3-division polynomial and the doubling law. -/
def TorsionCase (B x y : ℚ) : Prop :=
  y=0 ∨ x=0 ∨ x^3= -4*B ∨
    ∃ t q : ℚ, t^3= -B ∧ (q=0 ∨ q^3= -4*B) ∧ (q=0 → x^3=8*B)

theorem window_excludes_torsion_cases {B x y : ℚ} (hB : B≠0)
    (eq : y^2=x^3+B) (hx : 0<x) (lo : 3*x^3<4*y^2) (hi : 8*y^2<9*x^3) :
    ¬ TorsionCase B x y := by
  intro ht
  rcases ht with e | e | e | ⟨t,q,ht,hq,hzero⟩
  · have xp : 0<x^3 := pow_pos hx _
    rw [e] at lo
    linarith only [lo,xp]
  · exact hx.ne' e
  · linarith only [eq,lo,e]
  · rcases hq with e | e
    · linarith only [eq,hi,hzero e]
    · have htn : t≠0 := by
        intro hz
        rw [hz] at ht
        exact hB (by linarith only [ht])
      apply four_not_rational_cube (q/t)
      rw [div_pow,div_eq_iff (pow_ne_zero _ htn)]
      linarith only [e,ht]

theorem physical_dual_mark {d : ℚ} (m : Model d) :
    ∃ x y : ℚ, y^2=x^3+(-432*d) ∧ ¬ TorsionCase (-432*d) x y := by
  let v := rationalRoots m.roots
  let a := pairProduct v 0 0
  let b := pairProduct v 0 1
  let c := pairProduct v 0 2
  let s : ℚ := m.scale
  have hp (i j : WholeSquareUnitaryCubes.I) : 0 < v i j := by
    dsimp [v,rationalRoots]
    exact_mod_cast m.positive i j
  have pp (j : WholeSquareUnitaryCubes.I) : 0 < pairProduct v 0 j :=
    mul_pos (hp _ _) (hp _ _)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast m.scale_pos
  have hd : D a b c=d*s^6 := by
    calc
      D a b c = -disc (cubes v) := by
        dsimp [a,b,c,D,disc,heron,pairProduct,cubes]
        ring
      _ = d*s^6 := by
        change -disc (cubes (rationalRoots m.roots))=d*s^6
        rw [m.equation]
        ring
  let x := 12*H a b c/s^2
  let y := -36*N a b c/s^3
  have x3 : x^3=(12*H a b c)^3/s^6 := by dsimp [x]; rw [div_pow,← pow_mul]
  have y2 : y^2=(-36*N a b c)^2/s^6 := by dsimp [y]; rw [div_pow,← pow_mul]
  have mark : y^2=x^3+(-432*d) := by
    rw [x3,y2]
    have eq := target_curve a b c
    rw [hd] at eq
    field_simp [hs.ne']
    linear_combination eq
  have hx : 0<x := div_pos (mul_pos (by norm_num) (H_positive a b c (pp 0) (pp 1) (pp 2)))
    (pow_pos hs _)
  obtain ⟨lo,hi⟩ := torsion_window a b c (pp 0) (pp 1) (pp 2)
  have low : 3*x^3<4*y^2 := by
    rw [x3,y2,← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right (pow_pos hs 6)]
    nlinarith only [lo]
  have high : 8*y^2<9*x^3 := by
    rw [x3,y2,← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right (pow_pos hs 6)]
    nlinarith only [hi]
  exact ⟨x,y,mark,window_excludes_torsion_cases
    (mul_ne_zero (by norm_num) (model_twist_ne_zero m)) mark hx low high⟩

/-- Apply the necessary rank-zero alternatives to the mark from the actual grid. -/
theorem physical_rank_zero_exclusion (g : Square)
    (rankZeroCases : ∀ x y : ℚ, y^2=x^3+(-432*(key g:ℚ)) →
      TorsionCase (-432*(key g:ℚ)) x y) : False := by
  obtain ⟨m,_⟩ := model_at_key g
  obtain ⟨x,y,h,hn⟩ := physical_dual_mark m
  exact hn (rankZeroCases x y h)

#print axioms digit_inverse
#print axioms multiplication_by_sixteen
#print axioms height_bands
#print axioms bounded_conversion
#print axioms ordered_cutoff
#print axioms zeta_upper_expression
#print axioms conservative_density
#print axioms active_two_digits
#print axioms local_two_mass
#print axioms local_three_mass
#print axioms local_five_mass
#print axioms sign_three_mass
#print axioms tame_tail_bound
#print axioms direct_density
#print axioms ambient_integer_density
#print axioms four_not_rational_cube
#print axioms window_excludes_torsion_cases
#print axioms physical_dual_mark
#print axioms physical_rank_zero_exclusion

end OMA.SemiMagicCubes.WholeSquareHeronRankDensity
