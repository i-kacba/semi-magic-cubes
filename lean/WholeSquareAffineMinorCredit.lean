import WholeSquareMixedVandermonde
import WholeSquarePrimitiveFiniteness
import RationalGapDenominator

/-! A sixth power from a common residue of all nine integer cube roots. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorCredit

open ResearchClaims WholeSquareMixedMinor WholeSquarePrimitiveFiniteness Polynomial

/-- The order-five expansion of the cube root at r³, scaled by 729 r¹⁴. -/
private noncomputable def jet (r : ℤ) : ℤ[X] :=
  C (729*r^15) + C (243*r^12)*X - C (81*r^9)*X^2 +
    C (45*r^6)*X^3 - C (30*r^3)*X^4 + C 22*X^5

private theorem jet_error (r t : ℤ) :
    t^6 ∣ (jet r).eval ((r+t)^3-r^3)-729*r^14*(r+t) := by
  refine ⟨12474*r^9+44550*r^8*t+75735*r^7*t^2+79695*r^6*t^3+
    56826*r^5*t^4+28350*r^4*t^5+9870*r^3*t^6+2310*r^2*t^7+330*r*t^8+22*t^9,?_⟩
  simp only [jet,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  ring

private theorem minor_congr {F H : Grid ℤ} {n : ℤ}
    (h : ∀ i j, F i j ≡ H i j [ZMOD n]) : minor F ≡ minor H [ZMOD n] := by
  have mixed (i j : Fin 2) : m F i j ≡ m H i j [ZMOD n] :=
    (((h _ _).add (h _ _)).sub (h _ _)).sub (h _ _)
  exact ((mixed 0 0).mul (mixed 1 1)).sub ((mixed 0 1).mul (mixed 1 0))

private theorem minor_scale (u : ℤ) (g : Grid ℤ) :
    minor (fun i j => u*g i j) = u^2*minor g := by
  unfold minor m
  ring

private theorem delta_dvd {A : Fin 3 → ℤ} {D : ℤ} (h : ∀ i, D ∣ A i) :
    D^3 ∣ delta A := by
  simpa only [delta,pow_succ,pow_zero,one_mul] using
    mul_dvd_mul (mul_dvd_mul (dvd_sub (h 1) (h 0)) (dvd_sub (h 2) (h 1)))
      (dvd_sub (h 2) (h 0))

/-- The common offset is a unit modulo the step in a primitive grid. -/
theorem offset_coprime {g : Grid ℤ} (hg : g∈candidates) {r D : ℤ}
    (common : ∀ i j, D ∣ g i j-r) : IsCoprime D r := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pd pr
  exact hg.2 p hp fun i j => by simpa using dvd_add (pd.trans (common i j)) pr

/-- The same factor works at every prime, including the ramified prime 3.
The offset can be any representative of the common residue. -/
theorem grid_credit {g : Grid ℤ} (hg : g∈candidates) {D r : ℤ}
    (common : ∀ i j, D ∣ g i j-r) : D^6 ∣ (531441:ℤ)*minor g := by
  let A (i : Fin 3) := g i 0^3-r^3
  let B (j : Fin 3) := g 0 j^3-g 0 0^3
  let F : Grid ℤ := fun i j => (jet r).eval (A i+B j)
  let S : ℤ := 729*r^14
  let H : Grid ℤ := fun i j => S*g i j
  have cube (i j : Fin 3) : D ∣ g i j^3-r^3 := by
    have e : g i j^3-r^3=(g i j-r)*(g i j^2+g i j*r+r^2) := by ring
    rw [e]
    exact (common i j).mul_right _
  have row (i : Fin 3) : D ∣ A i := cube i 0
  have col (j : Fin 3) : D ∣ B j := by
    rw [show B j=(g 0 j^3-r^3)-(g 0 0^3-r^3) by dsimp [B]; ring]
    exact dvd_sub (cube 0 j) (cube 0 0)
  have vand : D^6 ∣ delta A*delta B := by
    simpa only [← pow_add] using mul_dvd_mul (delta_dvd row) (delta_dvd col)
  have f : D^6 ∣ minor F :=
    vand.trans (WholeSquareMixedVandermonde.polynomial_minor_dvd (jet r) A B)
  have eq (i j : Fin 3) : H i j ≡ F i j [ZMOD D^6] := by
    have e : A i+B j=g i j^3-r^3 := by
      dsimp [A,B]
      linarith only [hg.1.2.2.2.2 i j]
    change S*g i j ≡ (jet r).eval (A i+B j) [ZMOD D^6]
    rw [e]
    apply Int.modEq_iff_dvd.mpr
    have rem := jet_error r (g i j-r)
    rw [show r+(g i j-r)=g i j by ring] at rem
    exact (pow_dvd_pow_of_dvd (common i j) 6).trans rem
  have all := Int.modEq_zero_iff_dvd.mp ((minor_congr eq).trans (Int.modEq_zero_iff_dvd.mpr f))
  change D^6 ∣ minor (fun i j => S*g i j) at all
  rw [minor_scale] at all
  have c : IsCoprime (D^6) (r^28) := (offset_coprime hg common).pow
  apply c.dvd_of_dvd_mul_left
  rw [show r^28*(531441*minor g)=S^2*minor g by dsimp [S]; ring]
  exact all

#print axioms offset_coprime
#print axioms grid_credit

end OMA.SemiMagicCubes.WholeSquareAffineMinorCredit
