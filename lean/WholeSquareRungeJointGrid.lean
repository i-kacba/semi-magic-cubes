import WholeSquareRungeJoint
import WholeSquareSingleLineHeight

/-! The two joint determinant estimates on an actual three-root line,
using the existing single-line denominator chart. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint
open ResearchClaims PrimitiveRoots WholeSquareSingleLineHeight

private theorem width_le {G : Grid ℤ} (L : Line G) (j : I) : (width G L.d j:ℤ)≤L.d :=
  Int.le_of_dvd L.pos (by simpa only [width,root,←Rat.divInt_eq_div] using Rat.den_dvd (G j 0) L.d)

private theorem raw_height {G : Grid ℤ} (hg : SortedRootGrid G) (L : Line G)
    {B : ℤ} (bp : 0<B) (b : B=L.a 2^3-L.a 0^3) : G 2 2^2<B*L.d^3 := by
  have z1 := height_from_widths hg L
  rw [←b] at z1
  nlinarith only [z1,mul_le_mul_of_nonneg_left (width_le L 2) (mul_nonneg bp.le (sq_nonneg L.d))]

theorem grid_bound {G : Grid ℤ} (hg : SortedRootGrid G) (L : Line G) :
    ∃ P Q : Data,
      P.d=width G L.d (leftCol L.r) ∧ Q.d=width G L.d (rightCol L.r) ∧
      P.x=(root G L.d (leftCol L.r) 0).num ∧ Q.x=(root G L.d (rightCol L.r) 0).num ∧
      P.A=L.a 1^3-L.a 0^3 ∧ Q.A=P.A ∧ P.B=L.a 2^3-L.a 0^3 ∧ Q.B=P.B ∧
      G 2 2^4 < 9*(L.a 2^3-L.a 0^3)^9*
        residual L.d (slopeDet P Q)^3*residual L.d (valueDet P Q) := by
  let i := leftCol L.r
  let k := rightCol L.r
  have ii (r : Fin 3) : leftCol r<rightCol r := by fin_cases r <;> decide
  obtain ⟨P,px,_,_,pw,pa,pb⟩ := WholeSquareSingleLineHeight.chart hg L i
  obtain ⟨Q,qx,_,_,qw,qa,qb⟩ := WholeSquareSingleLineHeight.chart hg L k
  have link (R : Data) (j : I) (x : R.x=(root G L.d j 0).num) (w : R.d=width G L.d j) :
      (R.x:ℚ)/R.d=root G L.d j 0 := by rw [x,w];exact Rat.num_div_den _
  have ltq : (P.x:ℚ)/P.d<(Q.x:ℚ)/Q.d := by
    rw [link P i px pw,link Q k qx qw]
    exact div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.2.1 0 (ii L.r)) (by exact_mod_cast L.pos)
  have lt : P.x*Q.d<Q.x*P.d := by
    exact_mod_cast (div_lt_div_iff₀ (show (0:ℚ)<P.d by exact_mod_cast P.dp) (show (0:ℚ)<Q.d by exact_mod_cast Q.dp)).mp ltq
  refine ⟨P,Q,pw,qw,px,qx,pa,qa.trans pa.symm,pb,qb.trans pb.symm,?_⟩
  have h := mismatch_bound P Q (pa.trans qa.symm) (pb.trans qb.symm) lt (pw ▸ width_le L i) (qw ▸ width_le L k)
  have Bp := (sizes P).1.trans (sizes P).2.1
  rw [←pb]
  have z2 := raw_height hg L Bp pb
  have z4 := pow_lt_pow_left₀ z2 (sq_nonneg _) (by decide : 2≠0)
  nlinarith only [z4,mul_lt_mul_of_pos_left h (sq_pos_of_pos Bp)]

/-- Height from a sufficiently large, fully matching common depth of the
two shifted points. Both marginal phase sets may be full. -/
theorem concentrated_grid {G : Grid ℤ} (hg : SortedRootGrid G) (L : Line G)
    (P Q : Data) (a : P.A=Q.A) (b : P.B=Q.B) (line : P.B=L.a 2^3-L.a 0^3)
    (lt : P.x*Q.d<Q.x*P.d) {h : ℤ} (hp : 0<h) (width : P.d*Q.d=L.d*h)
    (shared : L.d≤h^2) (ds : h^3∣slopeDet P Q) (vs : h^3∣valueDet P Q) :
    G 2 2^2<81*P.B^15 := by
  have bp := (sizes P).1.trans (sizes P).2.1
  have cap := concentrated_width P Q a b lt hp width shared ds vs
  have z := raw_height hg L bp line
  nlinarith only [z,mul_lt_mul_of_pos_left cap bp]

/-- Perpendicular line contents are coprime. A perpendicular line's
content therefore divides the corresponding root of the primitive seed. -/
theorem perpendicular_divides {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G) (L : Line G)
    {k : I} {c : ℤ} (col : ∀ i,c∣G i k) : IsCoprime c L.d ∧ c∣L.a k := by
  have cp : IsCoprime c L.d := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp pc pd
    apply prim p hp
    intro i j
    have row (l : I) : (p:ℤ)∣G L.r l := by rw [L.eq];exact dvd_mul_of_dvd_left pd _
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    rw [show G i j^3=G i k^3+G L.r j^3-G L.r k^3 by linarith only [AxialSearch.rectangle hg i L.r j k]]
    exact dvd_sub (dvd_add (dvd_pow (pc.trans (col i)) (by decide)) (dvd_pow (row j) (by decide)))
      (dvd_pow (row k) (by decide))
  exact ⟨cp,cp.dvd_of_dvd_mul_left (L.eq k ▸ col L.r)⟩

#print axioms grid_bound
#print axioms concentrated_grid
#print axioms perpendicular_divides
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
