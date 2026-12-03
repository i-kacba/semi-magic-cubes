import WholeSquareTieNodalArithmetic
import Mathlib.Data.ZMod.Basic

/-! Character counts and elliptic quotient equations for the full tied fibre. -/
namespace OMA.SemiMagicCubes.WholeSquareTieFibreTrace

abbrev Character := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

/-- Take the first nonzero entry to be one, selecting one of each pair of
inverse characters. -/
def characters : List Character :=
  let a : List (ZMod 3) := [0, 1, 2]
  (a.flatMap fun i => a.flatMap fun j => a.map fun k => (1,i,j,k)) ++
  (a.flatMap fun j => a.map fun k => (0,1,j,k)) ++
  (a.map fun k => (0,0,1,k)) ++ [(0,0,0,1)]

def weights (e : Character) : List (ZMod 3) :=
  let (a,b,c,d) := e
  [a,b,c,d,-c-d,-a-b]

def support (e : Character) : ℕ := ((weights e).filter (· ≠ 0)).length

theorem character_counts :
    characters.Nodup ∧ characters.length = 40 ∧
      ([2,3,4,5,6].map fun n => (characters.filter (fun e => support e = n)).length) =
        [6,2,18,12,2] := by decide +kernel

theorem elliptic_and_full_support :
    characters.filter (fun e => support e = 3) = [(1,1,0,0),(0,0,1,1)] ∧
      characters.filter (fun e => support e = 6) = [(1,1,1,1),(1,1,2,2)] := by
  decide +kernel

theorem genus_and_quotient_degrees :
    (characters.map (fun e => support e - 2)).sum = 82 ∧
      (3 : ℕ)^4 = 3*27 ∧ (3 : ℕ)^4*2 = 3*54 := by decide +kernel

theorem base_coordinates {P Q R : ℚ} (p0 : P ≠ 0) (p1 : P ≠ 1)
    (pq : 1-P*Q ≠ 0) (h : P*Q*R+2=P+Q+R) :
    let T := WholeSquareMixedCubicTieGeometry.slope (1/P) Q
    let L := WholeSquareMixedCubicTieGeometry.product (1/P) Q
    T = (1-Q)/(P-1) ∧ L = (P-1)^2/(1-P*Q) ∧ 1-T*L = R := by
  obtain ⟨ht,hl⟩ := WholeSquareTieNodalArithmetic.axis_from_profile p0 p1 pq
  dsimp only
  refine ⟨ht,hl,?_⟩
  rw [ht,hl]
  have hp : P-1 ≠ 0 := sub_ne_zero.mpr p1
  have he : (1-Q)/(P-1)*((P-1)^2/(1-P*Q)) = (1-Q)*(P-1)/(1-P*Q) := by
    field_simp [pq,hp]
  rw [he]
  calc
    _ = ((1-P*Q)-(1-Q)*(P-1))/(1-P*Q) := by rw [sub_div, div_self pq]
    _ = R := (div_eq_iff pq).mpr (by linear_combination h)

section Field

variable {K : Type*} [Field K]

theorem inverse_base {T L : K} (hR : 1-T*L ≠ 0) :
    let P := (1-L)/(1-T*L)
    let Q := (1-T^2*L)/(1-T*L)
    P-1 = (T-1)*L/(1-T*L) ∧
      1-Q = T*(T-1)*L/(1-T*L) ∧
      1-P*Q = (T-1)^2*L/(1-T*L)^2 := by
  dsimp only
  constructor
  · calc
      _ = ((1-L)-(1-T*L))/(1-T*L) := by
        rw [sub_div (1-L) (1-T*L) (1-T*L), div_self hR]
      _ = _ := by congr 1 <;> ring
  constructor
  · calc
      _ = ((1-T*L)-(1-T^2*L))/(1-T*L) := by
        rw [sub_div (1-T*L) (1-T^2*L) (1-T*L), div_self hR]
      _ = _ := by congr 1 <;> ring
  · calc
      _ = ((1-T*L)^2-(1-L)*(1-T^2*L))/(1-T*L)^2 := by
        rw [sub_div ((1-T*L)^2) ((1-L)*(1-T^2*L)) ((1-T*L)^2),
          div_self (pow_ne_zero 2 hR), div_mul_div_comm, ← pow_two (1-T*L)]
      _ = _ := by congr 1 <;> ring

theorem twist_numerator {P Q : K} (hp : P-1 ≠ 0) :
    let T := (1-Q)/(P-1)
    (P-1)^2*(4*T*(T-1)) = 4*(1-Q)*(2-P-Q) := by
  dsimp only
  calc
    _ = (P-1)^2*(4*((1-Q)/(P-1))*((2-P-Q)/(P-1))) := by
      have h : (1-Q)/(P-1)-1=((1-Q)-(P-1))/(P-1) := by
        rw [sub_div (1-Q) (P-1) (P-1), div_self hp]
      rw [h, show (1-Q)-(P-1) = 2-P-Q by ring]
    _ = (4*(1-Q)*(2-P-Q))*((P-1)/(P-1))^2 := by ring
    _ = _ := by rw [div_self hp, one_pow, mul_one]

theorem aligned_involution {x T L : K} (hx : x ≠ 0) (hL : L ≠ 0) :
    L/(L/x) = x ∧
      (1-L/x)*(1-T*(L/x))*(1-L/(L/x))*(1-T*L/(L/x)) =
        (1-x)*(1-T*x)*(1-L/x)*(1-T*L/x) := by
  have hi : L/(L/x) = x := by field_simp [hx,hL]
  have ht : T*L/(L/x) = T*x := by field_simp [hx,hL]
  rw [hi,ht]
  constructor
  · rfl
  · rw [mul_div_assoc]
    ring

theorem paired_radicals (T x z : K) :
    (1-x)*(1-T*x)*(1-z)*(1-T*z) =
      (1+x*z-(x+z))*(1+T^2*(x*z)-T*(x+z)) := by ring

theorem elliptic_coordinates {T A B s y : K} (h : y^3 = (A-s)*(B-T*s)) :
    (4*T*(2*T*s-(T*A+B)))^2 = (4*T*y)^3+(4*T*(T*A-B))^2 := by
  rw [show (4*T*y)^3 = (4*T)^3*y^3 by ring, h]
  ring

theorem common_twist {T L r : K} (h : 1-T*L = r^3) :
    4*T*(T*(1+L)-(1+T^2*L)) = (4*T*(T-1))*r^3 := by
  rw [← h]
  ring

theorem remove_cube_twist {c r X Y : K} (hr : r ≠ 0) :
    Y^2 = X^3+(c*r^3)^2 ↔ (Y/r^3)^2 = (X/r^2)^3+c^2 := by
  have h : r^6 ≠ 0 := pow_ne_zero _ hr
  have hc : (c*r^3)^2/r^6 = c^2 := (div_eq_iff h).mpr (by ring)
  have hy : (Y/r^3)^2 = Y^2/r^6 := by rw [div_pow, ← pow_mul]
  have hx : (X/r^2)^3 = X^3/r^6 := by rw [div_pow, ← pow_mul]
  calc
    _ ↔ Y^2/r^6 = (X^3+(c*r^3)^2)/r^6 :=
      ⟨fun H => congrArg (· / r^6) H,
        fun H => mul_right_cancel₀ h ((div_eq_div_iff h h).mp H)⟩
    _ ↔ _ := by rw [hy,hx,add_div,hc]

theorem sextic_equation {z Z y f : K} (hZ : z^2 = Z) (hf : y^3 = f) :
    (z*y)^6 = Z^3*f^2 ∧ (z*y)^3 = z*Z*f := by
  rw [← hZ,← hf]
  constructor <;> ring

end Field

theorem trivalent_component_genus {g d b : ℤ} (hd : 0 < d) (hb : b ≤ 3)
    (rh : 3*(2*g-2)=d*(2*b-6)) : g ≤ 1 := by
  have hn := mul_nonpos_of_nonneg_of_nonpos hd.le (show 2*b-6 ≤ 0 by omega)
  omega

theorem alternating_boundary_genus :
    (6 : ℕ) - 3 + 1 = 4 := by decide +kernel

#print axioms character_counts
#print axioms elliptic_and_full_support
#print axioms genus_and_quotient_degrees
#print axioms base_coordinates
#print axioms inverse_base
#print axioms twist_numerator
#print axioms aligned_involution
#print axioms paired_radicals
#print axioms elliptic_coordinates
#print axioms common_twist
#print axioms remove_cube_twist
#print axioms sextic_equation
#print axioms trivalent_component_genus
#print axioms alternating_boundary_genus

end OMA.SemiMagicCubes.WholeSquareTieFibreTrace
