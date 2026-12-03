import WholeSquareHeronSexticMenu
import WholeSquareHeronTransversalIsogeny

/-! Algebraic witnesses for simultaneous local packet neutrality on one Heron twist. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronJointSelmer

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScaleLocal (Grid pair corner trace localJ)
open WholeSquareHeronSexticMenu (D cubeTable fullProduct crossTrace)
open WholeSquareHeronTransversalIsogeny (H N s₁ s₂ s₃)

section Ring

variable {R : Type*} [CommRing R]

def symmetric (k : R) : Grid R := fun i j => if i=j then 1-2*k else k

def rootArc (g t : R) : Grid R := fun i j => if i=j then g else t^2

theorem symmetric_sums (k : R) :
    (∀ i, ∑ j, symmetric k i j=1) ∧ (∀ j, ∑ i, symmetric k i j=1) := by
  constructor <;> intro i <;> fin_cases i <;> simp [Fin.sum_univ_three,symmetric] <;> ring

theorem arc_cubes (g t : R) (hg : g^3=1-2*t^6) :
    cubeTable (rootArc g t) = symmetric (t^6) := by
  funext i j
  by_cases e : i=j
  · simp [cubeTable,rootArc,symmetric,e,hg]
  · simp [cubeTable,rootArc,symmetric,e]
    ring

theorem symmetric_discriminant (k : R) : D (symmetric k) = k^3*(-4+9*k) := by
  simp [symmetric,D,localJ,trace,corner,pair,first,second,third]
  ring

theorem arc_product (g t : R) : fullProduct (rootArc g t)=(g*t^4)^3 := by
  simp [rootArc,fullProduct,Fin.prod_univ_three]
  ring

theorem arc_rectangles (g t : R) (hg : g^3=1-2*t^6) (r c : I) :
    corner (rootArc g t) r c = (if r=c then g^2*t^4 else g*t^6) ∧
    trace (cubeTable (rootArc g t)) r c = (if r=c then t^6*(2-5*t^6) else t^12) := by
  rw [arc_cubes g t hg]
  fin_cases r <;> fin_cases c <;>
    simp [corner,trace,pair,first,second,third,rootArc,symmetric] <;> constructor <;> ring

def H₀ (g t : R) : R := 3*g^2+2*g*t^2+t^4
def N₀ (g t : R) : R := (2*g+t^2)*H₀ g t - g^2*t^2

theorem arc_packets (g t : R) (r : I) :
    let a := pair (rootArc g t) r 0
    let b := pair (rootArc g t) r 1
    let c := pair (rootArc g t) r 2
    H a b c=t^4*H₀ g t ∧ N a b c=t^6*N₀ g t := by
  fin_cases r <;> simp [H,N,s₁,s₂,s₃,H₀,N₀,rootArc,pair,first,second] <;> constructor <;> ring

theorem arc_transpose (g t : R) (i j : I) : rootArc g t i j=rootArc g t j i := by
  simp [rootArc,eq_comm (a:=i)]

theorem arc_dual_leading : H₀ (1:R) 0 = 3 ∧ N₀ (1:R) 0 = 6 := by
  norm_num [H₀,N₀]

theorem diagonal_cross_trace (k : R) (r : I) :
    crossTrace 1 (symmetric k) r r=2*k^2*(1-3*k) := by
  fin_cases r <;> simp [crossTrace,symmetric,first,third] <;> ring

theorem off_diagonal_cross_trace (k : R) (r c : I) (h : r≠c) :
    crossTrace 1 (symmetric k) r c=k^2*(1-3*k) ∨
      crossTrace 1 (symmetric k) r c= -(k^2*(1-3*k)) := by
  fin_cases r <;> fin_cases c <;> simp [crossTrace,symmetric,first,third] at h ⊢
  all_goals first | (left; ring_nf; done) | (right; ring)

/-- Homogeneous projective coordinates on the normalized rectangle curve. -/
theorem rectangle_projective (t P d u : R) (h : t^2=4*P^3+d*u^6) :
    (4*t)^2*u^3=(4*P*u)^3+16*d*(u^3)^3 := by
  linear_combination 16*u^3*h

/-- Homogeneous projective coordinates on the normalized dual packet curve. -/
theorem packet_projective (H N d u : R) (h : d*u^6=4*H^3-3*N^2) :
    (-36*N)^2*u^3=(12*H*u)^3-432*d*(u^3)^3 := by
  linear_combination 432*u^3*h

end Ring

section Field

variable {F : Type*} [Field F]

theorem square_implies_cube {a P : F} (hP : P≠0) (h : a^2=P^3) : (a/P)^3=a := by
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ hP)).mpr
  linear_combination a*h

theorem residue_cube_root {t P : F} (h2 : (2:F)≠0) (hP : P≠0) (h : t^2=4*P^3) :
    ((t/2)/P)^3=t/2 := by
  apply square_implies_cube hP
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ h2)).mpr
  linear_combination h

theorem packet_units_at_boundary {a b c : F} (h3 : (3:F)≠0) (h4 : (4:F)≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hD : WholeSquareHeronTransversalIsogeny.D a b c=0) :
    H a b c≠0 ∧ N a b c≠0 := by
  rw [WholeSquareHeronTransversalIsogeny.symmetric_discriminant, sub_eq_zero] at hD
  have hs : s₃ a b c≠0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have nonH : H a b c≠0 := by
    intro e
    have nf : N a b c= -(s₃ a b c) := by simp [N,e]
    rw [e,nf] at hD
    exact (mul_ne_zero h3 (pow_ne_zero 2 (neg_ne_zero.mpr hs))) (by simpa using hD.symm)
  refine ⟨nonH,fun e => ?_⟩
  exact (mul_ne_zero h4 (pow_ne_zero 3 nonH)) (by simpa [e] using hD)

theorem arc_norm_leading [CharZero F] (t z ε : F) :
    (t^6*(2-5*t^6)+2*z*t^9)/2=t^6*(1-(5/2)*t^6+z*t^3) ∧
    (t^12+2*z*t^9)/2=t^9*(t^3/2+z) ∧
    (2*t^12*(1-3*t^6)+2*t^6*(2*z*t^9))/2=t^12*(1-3*t^6+2*z*t^3) ∧
    (ε*t^12*(1-3*t^6)+(1-t^6)*(2*z*t^9))/2=
      t^9*(ε*t^3*(1-3*t^6)/2+(1-t^6)*z) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- When a nonzero trace and discriminant both occur, conjugation cannot act by a sign. -/
theorem conjugate_ne_signed [CharZero F] {t w : F} (ht : t≠0) (hw : w≠0) :
    (t+w)/2≠(t-w)/2 ∧ (t+w)/2≠ -((t-w)/2) := by
  constructor
  · intro e
    exact hw (by linear_combination e)
  · intro e
    exact ht (by linear_combination e)

end Field

theorem packet_margin_fill {M : Type*} [AddCommGroup M]
    (r₀ r₁ r₂ c₀ c₁ c₂ a b c d : M) (h : r₀+r₁+r₂=c₀+c₁+c₂) :
    let e := r₀-a-b
    let f := r₁-c-d
    let g := c₀-a-c
    let i := c₁-b-d
    let j := r₂-g-i
    e+f+j=c₂ := by
  dsimp
  calc
    _ = r₀+r₁+r₂-(c₀+c₁) := by abel
    _ = c₂ := by rw [h]; abel

#print axioms symmetric_sums
#print axioms arc_cubes
#print axioms symmetric_discriminant
#print axioms arc_product
#print axioms arc_rectangles
#print axioms arc_packets
#print axioms arc_transpose
#print axioms arc_dual_leading
#print axioms diagonal_cross_trace
#print axioms off_diagonal_cross_trace
#print axioms rectangle_projective
#print axioms packet_projective
#print axioms residue_cube_root
#print axioms packet_units_at_boundary
#print axioms arc_norm_leading
#print axioms conjugate_ne_signed
#print axioms packet_margin_fill

end OMA.SemiMagicCubes.WholeSquareHeronJointSelmer
