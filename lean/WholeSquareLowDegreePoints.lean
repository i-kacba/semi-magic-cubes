import WitnessTripleContact
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt

/-! Archived cubic completions and a nonvertical quadratic point. -/
namespace OMA.SemiMagicCubes.WholeSquareLowDegreePoints

open Polynomial OMA.WitnessTripleContact

theorem power_extension {d : ℕ} (dp : d.Prime) {q : ℚ}
    (h : ¬ ∃ x : ℚ, x^d=q) :
    Irreducible (X^d-C q) ∧ Module.finrank ℚ (AdjoinRoot (X^d-C q))=d := by
  have irr : Irreducible (X^d-C q) := by
    apply X_pow_sub_C_irreducible_of_prime dp
    exact fun x hx => h ⟨x,hx⟩
  refine ⟨irr,?_⟩
  rw [(AdjoinRoot.powerBasis irr.ne_zero).finrank,AdjoinRoot.powerBasis_dim,natDegree_X_pow_sub_C]

theorem cubic_samples :
    (Irreducible (X^3-C (fF 1)) ∧ Module.finrank ℚ (AdjoinRoot (X^3-C (fF 1)))=3) ∧
    (Irreducible (X^3-C (fF 2)) ∧ Module.finrank ℚ (AdjoinRoot (X^3-C (fF 2)))=3) := by
  have h1 : ∀ x : ZMod 19, x^3 ≠ (1094347284626240 : ℤ) := by decide +kernel
  have h2 : ∀ x : ZMod 19, x^3 ≠ (68183628638101677 : ℤ) := by decide +kernel
  refine ⟨power_extension (by decide) ?_,power_extension (by decide) ?_⟩
  · rintro ⟨x,hx⟩
    exact not_rat_cube_of_zmod h1 ⟨x, by norm_num [fF] at hx ⊢; exact hx.symm⟩
  · rintro ⟨x,hx⟩
    exact not_rat_cube_of_zmod h2 ⟨x, by norm_num [fF] at hx ⊢; exact hx.symm⟩

theorem cubic_prime_certificates :
    (1094347284626240 : ℤ) % 25=15 ∧ (68183628638101677 : ℤ) % 5=2 := by decide +kernel

abbrev I := Fin 3
abbrev Cell := I × I

section Frame
variable {K : Type*} [Field K] [CharZero K]

def a (t : K) : K := -37/4+59/2*t-37/4*t^2
def b (t : K) : K := 197/32+509/16*t+629/32*t^2
def c (t : K) : K := -555/64+1197/32*t+1221/64*t^2
def d (t : K) : K := 291/64+1419/32*t-333/64*t^2
def u (t : K) : K := -333/64-357/32*t+5955/64*t^2
def v (t : K) : K := -37/32-157/16*t+2987/32*t^2
def s (t : K) : K := 118809/2368+573/32*t-555/64*t^2
def r (t : K) : K := 59543/1184+275/16*t-37/32*t^2

def frame (t z : K) : I → I → K :=
  ![![a t,c t,s t],![d t,b t,r t],![u t,v t,z]]

def missing (t : K) : K := u t^3+s t^3-a t^3

theorem frame_additive {t z : K} (hz : z^3=missing t) (i j : I) :
    frame t z i j^3+frame t z 0 0^3=frame t z i 0^3+frame t z 0 j^3 := by
  fin_cases i <;> fin_cases j <;> simp [frame] <;>
    first
    | rw [hz]; unfold missing; ring
    | simp only [a,b,c,d,u,v,s,r]; ring
  
private def normW : ℚ := 1512560215459349643074/735868284488287776743
private def normZ : ℚ := 121046287967566993841049792/735868284488287776743
private def constant : ℚ := (normW+141/37)/7
def discriminant : ℚ := normW^2-4*constant

def last (t : K) : K := (normZ : K)*(7*t-1)/(7*1184)

/-- The archived quotient point completes the grid whenever t lies over it. -/
theorem quadratic_completion {t : K} (h : t^2=(normW : K)*t-(constant : K)) :
    (last t)^3=missing t := by
  let den : K := 7*t-1
  let num : K := 7*t^2+141/37
  have hnum : num=(normW : K)*den := by
    dsimp [num,den]
    push_cast [constant] at h
    linear_combination 7*h
  have identity :
      343*1184^3*missing t=1369*(976859568557*num^3-355596342594*num^2*den
        -1732168616484*num*den^2-169324700120*den^3) := by
    dsimp [missing,u,s,a,num,den]
    ring
  have hpoint :
      (normZ : K)^3=1369*(976859568557*(normW : K)^3-355596342594*(normW : K)^2
      -1732168616484*(normW : K)-169324700120) := by
    norm_num [normZ,normW]
  rw [hnum] at identity
  have eq : 343*1184^3*missing t = (normZ : K)^3*den^3 := by
    linear_combination identity - den^3*hpoint
  apply (mul_left_cancel₀ (by norm_num : (343*1184^3 : K) ≠ 0))
  dsimp [last,den] at eq ⊢
  linear_combination -eq

/-- Rationality of the corner ratio would recover the quadratic parameter over Q. -/
theorem recover_from_ratio {t : K} (h : t^2=(normW : K)*t-(constant : K))
    (p : ℚ) (hp : c t=(p : K)*a t) : ∃ q : ℚ, t=(q : K) := by
  let A : ℚ := -37/4+37/4*constant
  let B : ℚ := 59/2-37/4*normW
  let U : ℚ := -555/64-1221/64*constant
  let V : ℚ := 1197/32+1221/64*normW
  have ha : a t=(A : K)+(B : K)*t := by
    dsimp [a,A,B]
    push_cast
    linear_combination -37/4*h
  have hc : c t=(U : K)+(V : K)*t := by
    dsimp [c,U,V]
    push_cast
    linear_combination 1221/64*h
  have det : A*V-B*U ≠ 0 := by norm_num [A,B,U,V,constant,normW]
  have eq : ((V-p*B : ℚ) : K)*t = ((p*A-U : ℚ) : K) := by
    rw [ha,hc] at hp
    push_cast
    linear_combination hp
  have hn : V-p*B ≠ 0 := by
    intro ht
    have hu : p*A-U=0 := by
      rw [ht,Rat.cast_zero,zero_mul] at eq
      exact_mod_cast eq.symm
    apply det
    linear_combination A*ht+B*hu
  refine ⟨(p*A-U)/(V-p*B),?_⟩
  push_cast
  have hh : (V : K)-(p : K)*(B : K) ≠ 0 := by exact_mod_cast hn
  apply (eq_div_iff hh).mpr
  rw [mul_comm]
  exact_mod_cast eq

end Frame

private def deltaInt : ℤ := 31704778195325348255953769402063296029426167808
private def deltaScale : ℚ := 259*735868284488287776743

theorem discriminant_nonsquare : ¬ ∃ q : ℚ, q^2=discriminant := by
  rintro ⟨q,hq⟩
  let v := q*deltaScale
  have hv : v^2=(deltaInt : ℚ) := by
    dsimp [v]
    rw [mul_pow,hq]
    norm_num [discriminant,constant,normW,deltaScale,deltaInt]
  have hden : v.den^2=1 := by rw [← Rat.den_pow,hv,Rat.den_intCast]
  have den1 : v.den=1 := by
    rcases Nat.pow_eq_one.mp hden with l | l <;> omega
  have castv := Rat.coe_int_num_of_den_eq_one den1
  rw [← castv] at hv
  have hz : v.num^2=deltaInt := by exact_mod_cast hv
  have mod : ∀ x : ZMod 5, x^2 ≠ (deltaInt : ℤ) := by decide +kernel
  exact mod v.num (by exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 5)) hz)

theorem quadratic_degree :
    Irreducible (X^2-C discriminant) ∧ Module.finrank ℚ (AdjoinRoot (X^2-C discriminant))=2 :=
  power_extension (by decide) discriminant_nonsquare

theorem quadratic_parameter_nonrational {t : ℝ} (h : t^2=(normW : ℝ)*t-(constant : ℝ)) :
    ¬ ∃ q : ℚ, t=(q : ℝ) := by
  rintro ⟨q,rfl⟩
  have hq : q^2=normW*q-constant := by exact_mod_cast h
  exact discriminant_nonsquare ⟨2*q-normW, by unfold discriminant; linear_combination 4*hq⟩

noncomputable def minusParameter : ℝ := ((normW : ℝ)-Real.sqrt (discriminant : ℝ))/2
noncomputable def plusParameter : ℝ := ((normW : ℝ)+Real.sqrt (discriminant : ℝ))/2

private theorem discr_pos : 0 < (discriminant : ℝ) := by norm_num [discriminant,constant,normW]
private theorem discr_sqrt : Real.sqrt (discriminant : ℝ)^2=(discriminant : ℝ) :=
  Real.sq_sqrt discr_pos.le

theorem parameter_equations :
    minusParameter^2 = (normW : ℝ)*minusParameter-(constant : ℝ) ∧
    plusParameter^2 = (normW : ℝ)*plusParameter-(constant : ℝ) := by
  have hd : (discriminant : ℝ)=(normW : ℝ)^2-4*(constant : ℝ) := by
    simp [discriminant]
  constructor <;> simp only [minusParameter,plusParameter] <;>
    linear_combination discr_sqrt / 4 + hd / 4

private theorem t_bounds :
    (56061/100000 < minusParameter ∧ minusParameter < 56062/100000) ∧
    (149486/100000 < plusParameter ∧ plusParameter < 149487/100000) := by
  have h1 : (normW : ℝ)-2*(56062/100000) < Real.sqrt (discriminant : ℝ) := by
    apply (Real.lt_sqrt (by norm_num [normW])).2
    norm_num [discriminant,constant,normW]
  have h2 : Real.sqrt (discriminant : ℝ) < (normW : ℝ)-2*(56061/100000) := by
    apply (Real.sqrt_lt' (by norm_num [normW])).2
    norm_num [discriminant,constant,normW]
  have h3 : 2*(149486/100000)-(normW : ℝ) < Real.sqrt (discriminant : ℝ) := by
    apply (Real.lt_sqrt (by norm_num [normW])).2
    norm_num [discriminant,constant,normW]
  have h4 : Real.sqrt (discriminant : ℝ) < 2*(149487/100000)-(normW : ℝ) := by
    apply (Real.sqrt_lt' (by norm_num [normW])).2
    norm_num [discriminant,constant,normW]
  unfold minusParameter plusParameter
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

private def minusIntervals : I → I → ℕ := ![![4,18,57],![27,30,59],![17,22,58]]
private def plusIntervals : I → I → ℕ := ![![14,89,57],![59,97,73],![186,192,187]]

private theorem interval_bounds :
    (∀ i j, (minusIntervals i j : ℝ) < frame minusParameter (last minusParameter) i j ∧
      frame minusParameter (last minusParameter) i j < (minusIntervals i j+1 : ℝ)) ∧
    (∀ i j, (plusIntervals i j : ℝ) < frame plusParameter (last plusParameter) i j ∧
      frame plusParameter (last plusParameter) i j < (plusIntervals i j+1 : ℝ)) := by
  obtain ⟨⟨lm,hm⟩,⟨lp,hp⟩⟩ := t_bounds
  have lim (t lo hi : ℝ) (pos : 0<lo) (tl : lo<t) (th : t<hi) : lo^2<t^2 ∧ t^2<hi^2 := by
    constructor
    · nlinarith only [mul_pos (sub_pos.mpr tl) (show 0<t+lo by linarith)]
    · nlinarith only [mul_pos (sub_pos.mpr th) (show 0<hi+t by linarith)]
  obtain ⟨lm2,hm2⟩ := lim _ _ _ (by norm_num) lm hm
  obtain ⟨lp2,hp2⟩ := lim _ _ _ (by norm_num) lp hp
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [frame,a,b,c,d,u,v,s,r,last,normZ,minusIntervals,plusIntervals] <;>
    constructor <;> linarith

private theorem intervals_physical {g : I → I → ℝ} {k : I → I → ℕ}
    (ki : Function.Injective (fun e : Cell => k e.1 e.2))
    (h : ∀ i j, (k i j : ℝ)<g i j ∧ g i j<(k i j+1 : ℝ)) :
    (∀ i j, 0<g i j) ∧ Function.Injective (fun e : Cell => g e.1 e.2) := by
  refine ⟨fun i j => (Nat.cast_nonneg _).trans_lt (h i j).1, ?_⟩
  rintro ⟨i,j⟩ ⟨m,n⟩ eq
  apply ki
  have e : g i j=g m n := eq
  rcases lt_trichotomy (k i j) (k m n) with lt | eq' | gt
  · have le : (k i j : ℝ)+1 ≤ (k m n : ℝ) := by exact_mod_cast lt
    linarith [(h i j).2,(h m n).1]
  · exact eq'
  · have le : (k m n : ℝ)+1 ≤ (k i j : ℝ) := by exact_mod_cast gt
    linarith [(h m n).2,(h i j).1]

/-- Both real embeddings are in the positive distinct chamber, and the corner ratio
generates the quadratic parameter. -/
theorem quadratic_grid_physical :
    let Physical (t : ℝ) :=
      (∀ i j, frame t (last t) i j^3+frame t (last t) 0 0^3 =
        frame t (last t) i 0^3+frame t (last t) 0 j^3) ∧
      (∀ i j, 0<frame t (last t) i j) ∧
      Function.Injective (fun e : Cell => frame t (last t) e.1 e.2) ∧
      ¬ ∃ p : ℚ, c t=(p : ℝ)*a t
    Physical minusParameter ∧ Physical plusParameter := by
  dsimp only
  have mi : Function.Injective (fun e : Cell => minusIntervals e.1 e.2) := by decide +kernel
  have pi : Function.Injective (fun e : Cell => plusIntervals e.1 e.2) := by decide +kernel
  obtain ⟨mp,md⟩ := intervals_physical mi interval_bounds.1
  obtain ⟨pp,pd⟩ := intervals_physical pi interval_bounds.2
  exact ⟨⟨frame_additive (quadratic_completion parameter_equations.1),mp,md,
    fun ⟨p,hp⟩ => quadratic_parameter_nonrational parameter_equations.1
      (recover_from_ratio parameter_equations.1 p hp)⟩,
    ⟨frame_additive (quadratic_completion parameter_equations.2),pp,pd,
    fun ⟨p,hp⟩ => quadratic_parameter_nonrational parameter_equations.2
      (recover_from_ratio parameter_equations.2 p hp)⟩⟩

/-- Equality of cubes in a real quadratic chart can be checked in both components. -/
theorem quadratic_cube_parts {K : Type*} [CommRing K] {A B D e : K} (he : e^2=D) :
    (A+B*e)^3=(A^3+3*D*A*B^2)+(3*A^2*B+D*B^3)*e := by
  linear_combination (3*A*B^2+B^3*e)*he

theorem real_quadratic_nonvertical {A B D : ℝ} (hd : 0<D) (hb : B≠0) :
    3*A^2*B+D*B^3 ≠ 0 := by
  have h : 0 < 3*A^2+D*B^2 :=
    add_pos_of_nonneg_of_pos (by positivity) (mul_pos hd (sq_pos_of_ne_zero hb))
  rw [show 3*A^2*B+D*B^3 = B*(3*A^2+D*B^2) by ring]
  exact mul_ne_zero hb h.ne'

private def countGamma (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter fun q : ZMod p × ZMod p =>
    q.2^3=1369*(976859568557*q.1^3-355596342594*q.1^2-1732168616484*q.1-169324700120)).card +
  (Finset.univ.filter fun z : ZMod p => z^3=1369*976859568557).card

private def binDisc (a b c d : ℤ) := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

/-- Smooth-reduction discriminant checks and point counts for three small primes. -/
theorem quotient_good_reductions :
    (binDisc 976859568557 (-355596342594) (-1732168616484) (-169324700120)) % 5 ≠ 0 ∧
    (binDisc 976859568557 (-355596342594) (-1732168616484) (-169324700120)) % 13 ≠ 0 ∧
    (binDisc 976859568557 (-355596342594) (-1732168616484) (-169324700120)) % 19 ≠ 0 ∧
    countGamma 5=6 ∧ countGamma 13=21 ∧ countGamma 19=28 := by decide +kernel

private def sexticCoefficients : List (ZMod 5) :=
  [210712070571029,210375916609998,24747729560715,-84321881134652,
    -117675907324197,-486811393011186,1337320749354533]

private def sexticDerivative : List (ZMod 5) :=
  (List.range 6).map fun i => (i+1 : ℕ) * sexticCoefficients.getD (i+1) 0

private def productCoefficient (a b : List (ZMod 5)) (i : ℕ) : ZMod 5 :=
  ((List.range (i+1)).map fun j => a.getD j 0 * b.getD (i-j) 0).sum

/-- All the coefficients of the modular Bézout identity for the sextic. -/
theorem sextic_bezout_mod_five :
    sexticCoefficients.getD 6 0 ≠ 0 ∧
    ∀ i : Fin 11,
      productCoefficient [3,2,4,0,4] sexticCoefficients i +
      productCoefficient [3,1,2,3,3,1] sexticDerivative i = if i=0 then 1 else 0 := by
  decide +kernel

/-- Scale recovery from the four known rectangle roots is rational in the full
two-dimensional parameter family. -/
theorem ellipse_recovery_identities (p q : ℚ) :
    aE p q-bE p q+mE p q*(cE p q-dE p q)=2*(1-mE p q^3) ∧
    cE p q-dE p q=2*(p-mE p q^2) := by
  simp only [aE,bE,cE,dE]
  constructor <;> ring

#print axioms power_extension
#print axioms cubic_samples
#print axioms cubic_prime_certificates
#print axioms frame_additive
#print axioms quadratic_completion
#print axioms recover_from_ratio
#print axioms discriminant_nonsquare
#print axioms quadratic_degree
#print axioms quadratic_grid_physical
#print axioms quadratic_cube_parts
#print axioms real_quadratic_nonvertical
#print axioms quotient_good_reductions
#print axioms sextic_bezout_mod_five
#print axioms ellipse_recovery_identities

end OMA.SemiMagicCubes.WholeSquareLowDegreePoints
