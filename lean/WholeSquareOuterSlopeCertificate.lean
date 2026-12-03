import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! A symbolic integral certificate from the three outer cubics. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeCertificate

def quad {R : Type*} [Ring R] (X T : R) : R := 3*X^2+3*X*T+T^2

def scaledQuad {R : Type*} [Ring R] (m n X T : R) : R :=
  3*n^2*X^2+3*n*m*X*T+m^2*T^2

def sideFactor {R : Type*} [Ring R] (r n : R) : R := (r-n)*(r^2-r*n+n^2)

/-- The two horizontal quadratics give an exact elimination identity modulo the top span. -/
theorem annihilate_span {R : Type*} [CommRing R] (k r n C v : R)
    (f : v*quad C v=0) (h : k*v*scaledQuad r n C v=0) :
    k*sideFactor r n*v^4=0 := by
  unfold quad scaledQuad sideFactor at *
  linear_combination 3*n^2*k*(r-n)*v*f - (3*n*C+(2*n-r)*v)*h +
    (3*n*C+(2*n-r)*v)*k*n^2*f

def outer {R : Type*} [Ring R] (A C u v : R) : R :=
  u*quad A u-v*quad C v

def horizontal {R : Type*} [Ring R] (p q r n A C u v : R) : R :=
  p*n^3*u*scaledQuad p q A u-r*q^3*v*scaledQuad r n C v

def vertical {R : Type*} [Ring R] (a b c d A C u v : R) : R :=
  d^3*((b-a)*A+a*C)^3-b^3*((d-c)*(A+u)+c*(C+v))^3 +
    (b*d)^3*((A+u)^3-A^3)

def leftCoeff {R : Type*} [Ring R] (a b c d : R) : R :=
  d^3*(b-a)^3-b^3*(d-c)^3

def rightCoeff {R : Type*} [Ring R] (a b c d : R) : R :=
  d^3*a^3-b^3*c^3

def slopeCoeff {R : Type*} [Ring R] (p q r n : R) : R := 9*q^2*n^2*(p*n-r*q)

def slopeRelation {R : Type*} [Ring R] (p q r n A C u v : R) : R :=
  p*n^3*scaledQuad p q A u*quad C v-r*q^3*scaledQuad r n C v*quad A u

theorem cancelled_horizontal {p q r n A C u v : ℤ} (un : u≠0)
    (o : outer A C u v=0) (h : horizontal p q r n A C u v=0) :
    slopeRelation p q r n A C u v=0 := by
  apply (mul_eq_zero.mp ?_).resolve_left un
  unfold slopeRelation outer horizontal at *
  linear_combination quad C v*h-r*q^3*scaledQuad r n C v*o

theorem slopeRelation_boundary {R : Type*} [CommRing R] (p q r n A C : R) :
    slopeRelation p q r n A C 0 0 = slopeCoeff p q r n*A^2*C^2 := by
  unfold slopeRelation slopeCoeff scaledQuad quad
  ring

theorem vertical_boundary {R : Type*} [CommRing R] (a b c d A C : R) :
    ∃ X Y : R, vertical a b c d A C 0 0 =
      leftCoeff a b c d*A^3+C*X ∧
      vertical a b c d A C 0 0 = rightCoeff a b c d*C^3+A*Y := by
  refine ⟨
    d^3*(3*((b-a)*A)^2*a+3*(b-a)*A*a^2*C+a^3*C^2) -
      b^3*(3*((d-c)*A)^2*c+3*(d-c)*A*c^2*C+c^3*C^2),
    d^3*((b-a)^3*A^2+3*(b-a)^2*A*a*C+3*(b-a)*(a*C)^2) -
      b^3*((d-c)^3*A^2+3*(d-c)^2*A*c*C+3*(d-c)*(c*C)^2),
    ?_, ?_⟩ <;> simp only [vertical, leftCoeff, rightCoeff] <;> ring

/-- Two unit directions on the collision line exhaust its possible common annihilator. -/
theorem primitive_boundary {R : Type*} [CommRing R] {K L U A C X Y : R}
    (prim : IsCoprime A C) (h : K*A^2*C^2=0)
    (hL : L*A^3+C*X=0) (hU : U*C^3+A*Y=0) :
    K*L^2*U^2=0 := by
  have ka : (K*L^2*U^2)*A^8=0 := by
    linear_combination U^2*K*A^2*(L*A^3-C*X)*hL+U^2*X^2*h
  have kc : (K*L^2*U^2)*C^8=0 := by
    linear_combination L^2*K*C^2*(U*C^3-A*Y)*hU+L^2*Y^2*h
  obtain ⟨x,y,e⟩ := prim.pow (m := 8) (n := 8)
  linear_combination x*ka+y*kc-(K*L^2*U^2)*e

private theorem toNat_cast_zero {u : ℤ} (hu : 0≤u) :
    (u : ZMod u.toNat)=0 := by
  calc (u : ZMod u.toNat) = ((u.toNat : ℤ) : ZMod u.toNat) :=
        congrArg (fun z : ℤ => (z : ZMod u.toNat)) (Int.toNat_of_nonneg hu).symm
    _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl

theorem top_span_dvd {p q r n A C u v : ℤ} (hu : 0<u)
    (o : outer A C u v=0) (h : horizontal p q r n A C u v=0) :
    u ∣ r*q^3*sideFactor r n*v^4 := by
  let m := u.toNat
  have uz : (u : ZMod m)=0 := toNat_cast_zero hu.le
  have oz := congrArg (fun z : ℤ => (z : ZMod m)) o
  have hz := congrArg (fun z : ℤ => (z : ZMod m)) h
  simp [outer, quad, uz] at oz
  simp [horizontal, scaledQuad, uz, mul_assoc] at hz
  have e := annihilate_span ((r : ZMod m)*(q : ZMod m)^3) (r : ZMod m)
    (n : ZMod m) (C : ZMod m) (v : ZMod m)
    (by simpa [quad] using oz) (by simpa [scaledQuad, mul_assoc] using hz)
  have f : ((r*q^3*sideFactor r n*v^4 : ℤ) : ZMod m)=0 := by
    simpa [sideFactor] using e
  simpa only [m, Int.toNat_of_nonneg hu.le] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp f

theorem common_span_dvd {p q r n a b c d A C u v : ℤ} (hu : u≠0)
    (prim : ∃ w x y z : ℤ, w*A+x*C+y*(A+u)+z*(C+v)=1)
    (o : outer A C u v=0) (h : horizontal p q r n A C u v=0)
    (f : vertical a b c d A C u v=0) :
    (Int.gcd u v : ℤ) ∣ slopeCoeff p q r n*(leftCoeff a b c d)^2*(rightCoeff a b c d)^2 := by
  let g := Int.gcd u v
  have uz : (u : ZMod g)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr (Int.gcd_dvd_left u v)
  have vz : (v : ZMod g)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr (Int.gcd_dvd_right u v)
  obtain ⟨w,x,y,z,e⟩ := prim
  have cp : IsCoprime (A : ZMod g) (C : ZMod g) := by
    refine ⟨(w : ZMod g)+(y : ZMod g),(x : ZMod g)+(z : ZMod g),?_⟩
    have e' := congrArg (fun k : ℤ => (k : ZMod g)) e
    simp [Int.cast_add, Int.cast_mul, uz, vz] at e'
    linear_combination e'
  have sh := congrArg (fun k : ℤ => (k : ZMod g)) (cancelled_horizontal hu o h)
  have hz : (slopeCoeff (p : ZMod g) (q : ZMod g) (r : ZMod g) (n : ZMod g)) *
      (A : ZMod g)^2*(C : ZMod g)^2=0 := by
    rw [← slopeRelation_boundary]
    simpa [slopeRelation, scaledQuad, quad, uz, vz] using sh
  have fz : vertical (a : ZMod g) (b : ZMod g) (c : ZMod g) (d : ZMod g)
      (A : ZMod g) (C : ZMod g) 0 0=0 := by
    simpa [vertical, uz, vz] using congrArg (fun k : ℤ => (k : ZMod g)) f
  obtain ⟨X,Y,fl,fr⟩ := vertical_boundary (a : ZMod g) (b : ZMod g)
    (c : ZMod g) (d : ZMod g) (A : ZMod g) (C : ZMod g)
  have l := fl.symm.trans fz
  have rr := fr.symm.trans fz
  have f' := primitive_boundary cp hz l rr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp
  simpa [slopeCoeff, leftCoeff, rightCoeff] using f'

private theorem replace_span_by_gcd {u v K : ℤ} (hu : 0<u) (h : u∣K*v^4) :
    u∣K*(Int.gcd u v : ℤ)^4 := by
  let m := u.toNat
  have uz : (u : ZMod m)=0 := toNat_cast_zero hu.le
  have cast_h : ((K*v^4 : ℤ) : ZMod m)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (by simpa [m, hu.le] using h)
  have cz : (K : ZMod m)*(v : ZMod m)^4=0 := by simpa using cast_h
  have e := congrArg (fun k : ℤ => (k : ZMod m)) (Int.gcd_eq_gcd_ab u v)
  simp [Int.cast_add, Int.cast_mul, uz] at e
  have z : ((K*(Int.gcd u v : ℤ)^4 : ℤ) : ZMod m)=0 := by
    push_cast
    rw [e, mul_pow]
    linear_combination ((Int.gcdB u v : ℤ) : ZMod m)^4*cz
  simpa only [m, Int.toNat_of_nonneg hu.le] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp z

def budget (p q r n a b c d : ℤ) : ℤ :=
  r*q^3*sideFactor r n * (slopeCoeff p q r n)^4 *
    (leftCoeff a b c d)^8 * (rightCoeff a b c d)^8

/-- A nonzero integer supported only on coefficient primes bounds the primitive top span. -/
theorem primitive_span_dvd {p q r n a b c d A C u v : ℤ} (hu : 0<u)
    (prim : ∃ w x y z : ℤ, w*A+x*C+y*(A+u)+z*(C+v)=1)
    (o : outer A C u v=0) (h : horizontal p q r n A C u v=0)
    (f : vertical a b c d A C u v=0) : u∣budget p q r n a b c d := by
  have d₁ := replace_span_by_gcd hu (top_span_dvd hu o h)
  obtain ⟨j,e⟩ := common_span_dvd hu.ne' prim o h f
  apply d₁.trans
  refine ⟨j^4,?_⟩
  unfold budget
  calc r*q^3*sideFactor r n * slopeCoeff p q r n^4 *
      leftCoeff a b c d^8 * rightCoeff a b c d^8 =
      r*q^3*sideFactor r n * (slopeCoeff p q r n *
        leftCoeff a b c d^2 * rightCoeff a b c d^2)^4 := by ring
    _ = _ := by rw [e]; ring

theorem budget_ne_zero {p q r n a b c d : ℤ}
    (hr : 0<r) (hq : 0<q) (hrn : r<n) (hs : r*q<p*n)
    (ht : b*c<a*d) :
    budget p q r n a b c d ≠ 0 := by
  have sm := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3))
  have ln : d*(b-a) < b*(d-c) := by nlinarith only [ht]
  have L : leftCoeff a b c d < 0 := by
    unfold leftCoeff
    exact sub_neg.mpr (by simpa only [mul_pow] using sm ln)
  have U : 0 < rightCoeff a b c d := by
    unfold rightCoeff
    exact sub_pos.mpr (by simpa only [mul_pow, mul_comm] using sm ht)
  have K : 0 < slopeCoeff p q r n := by
    unfold slopeCoeff
    have hn := hr.trans hrn
    positivity
  have Q : 0 < r^2-r*n+n^2 := by
    nlinarith only [sq_nonneg (r-n), mul_pos hr (hr.trans hrn)]
  have Sf : sideFactor r n ≠ 0 := by
    unfold sideFactor
    exact mul_ne_zero (sub_ne_zero.mpr hrn.ne) Q.ne'
  unfold budget
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hr.ne' (pow_ne_zero _ hq.ne')) Sf) (pow_ne_zero _ K.ne'))
    (pow_ne_zero _ L.ne)) (pow_ne_zero _ U.ne')

#print axioms annihilate_span
#print axioms cancelled_horizontal
#print axioms slopeRelation_boundary
#print axioms vertical_boundary
#print axioms primitive_boundary
#print axioms top_span_dvd
#print axioms common_span_dvd
#print axioms primitive_span_dvd
#print axioms budget_ne_zero

end OMA.SemiMagicCubes.WholeSquareOuterSlopeCertificate
