import WholeSquarePairSecantGram
import AxialGapSearch

/-! Quadratic norm comparisons on both axes of a rectangle of cube values. -/
namespace OMA.SemiMagicCubes.WholeSquareEisensteinRectangleBlocks

open ResearchClaims
open WholeSquarePairSecantGram (quad)

def minor (a b c d : ℤ) := b*c-a*d

/-- Twice the real part of (b-ζa) times the conjugate of (d-ζc). -/
def traceProduct (a b c d : ℤ) := 2*a*c+2*b*d+a*d+b*c

theorem norm_identity (a b c d : ℤ) :
    traceProduct a b c d ^ 2 + 3*minor a b c d ^ 2 = 4*quad a b*quad c d := by
  unfold traceProduct minor quad
  ring

/-- The two trace forms record the same minor and their difference is fixed. -/
theorem axes (a b c d : ℤ) :
    minor a c b d = minor a b c d ∧
    traceProduct a b c d-traceProduct a c b d = 2*(d-a)*(b-c) := by
  unfold minor traceProduct
  constructor <;> ring

/-- This comparison applies to both parallel pairs in any physical rectangle. -/
theorem unequal_norms {a b c d : ℤ} (pa : 0 < a) (pb : 0 < b) (ac : a<c) (bd : b<d) :
    quad a b < quad c d := by
  unfold quad
  have p := mul_pos (sub_pos.mpr ac) (show 0<a+c+b by omega)
  have q := mul_pos (sub_pos.mpr bd) (show 0<b+d+c by omega)
  linarith only [p,q]

/-- A common divisor of the four norms pays the same minor on the two axes. -/
theorem common_dvd_minor_times_step {a b c d : ℤ} {G : ℕ}
    (ab : (G:ℤ) ∣ quad a b) (cd : (G:ℤ) ∣ quad c d)
    (ac : (G:ℤ) ∣ quad a c) (bd : (G:ℤ) ∣ quad b d) :
    (G:ℤ) ∣ minor a b c d * (b-c) := by
  have id : minor a b c d * (b-c) =
      -(b-a)*quad a b+(c-a)*quad a c-d*(quad a b-quad a c)
      +(b+c)*(quad b d-quad c d) := by unfold minor quad; ring
  rw [id]
  exact dvd_add (dvd_sub (dvd_add (ab.mul_left _) (ac.mul_left _)) ((dvd_sub ab ac).mul_left _))
    ((dvd_sub bd cd).mul_left _)

/-- The entire common divisor divides the product of the two diagonal differences. -/
theorem common_dvd_diagonals {a b c d : ℤ} {G : ℕ}
    (ab : (G:ℤ) ∣ quad a b) (cd : (G:ℤ) ∣ quad c d)
    (ac : (G:ℤ) ∣ quad a c) (bd : (G:ℤ) ∣ quad b d) :
    (G:ℤ) ∣ (d-a)*(b-c) := by
  have id : (d-a)*(b-c) = (quad b d-quad c d)-(quad a b-quad a c) := by
    unfold quad
    ring
  rw [id]
  exact dvd_sub (dvd_sub bd cd) (dvd_sub ab ac)

/-- In particular, a prime private to one axial gap cannot enter this common block. -/
theorem common_dvd_both_gaps {a b c : ℤ} {G : ℕ}
    (ab : (G:ℤ) ∣ quad a b) (ac : (G:ℤ) ∣ quad a c) :
    (G:ℤ) ∣ b^3-a^3 ∧ (G:ℤ) ∣ c^3-a^3 := by
  have diff (x : ℤ) : x^3-a^3 = (x-a)*quad a x := by unfold quad; ring
  rw [diff b,diff c]
  exact ⟨ab.mul_left _,ac.mul_left _⟩

private theorem cancel_gcd {G M X : ℕ} (gp : 0<G) (h : G ∣ M*X) :
    G / G.gcd M ∣ X := by
  let e := G.gcd M
  have ed : e ∣ G := Nat.gcd_dvd_left ..
  have ep : 0<e := Nat.gcd_pos_of_pos_left _ gp
  have ge : (G/e)*e = G := Nat.div_mul_cancel ed
  have hswap : G ∣ X*M := by simpa only [Nat.mul_comm X M] using h
  have h' : G ∣ e*X := by
    simpa [e,Nat.mul_comm,Nat.gcd_comm] using Nat.dvd_mul_gcd_iff_dvd_mul.mpr hswap
  obtain ⟨k,hk⟩ := h'
  refine ⟨k, Nat.eq_of_mul_eq_mul_left ep ?_⟩
  calc
    e*X = G*k := hk
    _ = e*((G/e)*k) := by calc
      G*k = ((G/e)*e)*k := congrArg (·*k) ge.symm
      _ = _ := by ring

/-- No primitivity or cube-value assumptions are needed for cancellation. -/
theorem common_remainder {a b c d : ℤ} {G : ℕ} (gp : 0<G)
    (ab : (G:ℤ) ∣ quad a b) (cd : (G:ℤ) ∣ quad c d)
    (ac : (G:ℤ) ∣ quad a c) (bd : (G:ℤ) ∣ quad b d) :
    G / G.gcd (minor a b c d).natAbs ∣ (b-c).gcd (d-a) := by
  have first := common_dvd_minor_times_step ab cd ac bd
  have second := common_dvd_minor_times_step (a:=b) (b:=a) (c:=d) (d:=c) (by simpa [quad,add_comm,add_left_comm,add_assoc,mul_comm] using ab)
    (by simpa [quad,add_comm,add_left_comm,add_assoc,mul_comm] using cd) bd ac
  have sign : minor b a d c*(a-d) = minor a b c d*(d-a) := by unfold minor; ring
  rw [sign] at second
  apply Nat.dvd_gcd
  · apply cancel_gcd gp
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr first
  · apply cancel_gcd gp
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr second

/-- For every ordered rectangle in a cube grid the remaining whole block
is at most the ordinary gap between the two off-diagonal roots. -/
theorem physical_remainder {g : Grid ℤ} (hg : SortedRootGrid g) {i k j l : Fin 3}
    (ik : i<k) (_jl : j<l) {G : ℕ} (gp : 0<G)
    (ab : (G:ℤ) ∣ quad (g i j) (g i l)) (cd : (G:ℤ) ∣ quad (g k j) (g k l))
    (ac : (G:ℤ) ∣ quad (g i j) (g k j)) (bd : (G:ℤ) ∣ quad (g i l) (g k l)) :
    G / G.gcd (minor (g i j) (g i l) (g k j) (g k l)).natAbs ≤ (g i l-g k j).natAbs := by
  have en : g i l ≠ g k j := fun eq => ik.ne (hg.1 eq).1
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr en))
    ((common_remainder gp ab cd ac bd).trans (Nat.gcd_dvd_left ..))

theorem rectangle_control :
    (9:ℤ)^3-2^3=16^3-15^3 ∧ quad (2:ℤ) 9=103 ∧ quad (15:ℤ) 16=721 ∧
    ¬ ∃ x : ℚ, 103*x^2=721 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rintro ⟨x,hx⟩
  have h : IsSquare (((7:ℤ):ℚ)) := ⟨x,by norm_num at *; nlinarith only [hx]⟩
  rcases Rat.isSquare_intCast_iff.mp h with ⟨z,hz⟩
  have lo : -2 ≤ z := by
    by_contra! h
    have h' : z ≤ -3 := by omega
    nlinarith only [hz,mul_self_nonneg (z+3),h']
  have hi : z ≤ 2 := by
    by_contra! h
    have h' : 3 ≤ z := by omega
    nlinarith only [hz,mul_self_nonneg (z-3),h']
  interval_cases z <;> norm_num at hz

/-- In a positive cube rectangle the bound by the diagonal gcd is attained. -/
theorem attained_remainder :
    (22:ℤ)^3-9^3=9919 ∧ (58:ℤ)^3-57^3=9919 ∧
    Nat.gcd (Int.gcd (quad 9 22) (quad 57 58)) (Int.gcd (quad 9 57) (quad 22 58))=7 ∧
    7 / Nat.gcd 7 (minor 9 22 57 58).natAbs=((22:ℤ)-57).gcd (58-9) ∧
    ((22:ℤ)-57).gcd (58-9)=7 := by decide

#print axioms norm_identity
#print axioms axes
#print axioms unequal_norms
#print axioms common_dvd_minor_times_step
#print axioms common_dvd_diagonals
#print axioms common_dvd_both_gaps
#print axioms common_remainder
#print axioms physical_remainder
#print axioms rectangle_control
#print axioms attained_remainder

end OMA.SemiMagicCubes.WholeSquareEisensteinRectangleBlocks
