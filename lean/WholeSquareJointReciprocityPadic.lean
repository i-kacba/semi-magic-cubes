import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

namespace OMA.SemiMagicCubes.WholeSquareJointReciprocity
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

/-- At every prime, including divisors of N, a quantitative ball about 1 consists of N-th powers. -/
theorem padic_power_ball {N : ℕ} {a : ℤ_[p]} (ball : ‖a-1‖ < ‖(N:ℤ_[p])‖^2) :
    ∃ b : ℤ_[p], b^N=a := by
  let f : Polynomial ℤ_[p] := X^N-C a
  have der : f.derivative.aeval (1:ℤ_[p])=(N:ℤ_[p]) := by simp [f,derivative_X_pow]
  have val (x : ℤ_[p]) : f.aeval x=x^N-a := by simp [f]
  have cond : ‖f.aeval (1:ℤ_[p])‖ < ‖f.derivative.aeval (1:ℤ_[p])‖^2 := by
    simpa only [val,der,one_pow,norm_sub_rev (1:ℤ_[p]) a] using ball
  obtain ⟨b,h,-⟩ := hensels_lemma cond
  exact ⟨b,sub_eq_zero.mp ((val b) ▸ h)⟩

private theorem close_cell (c d : ℤ_[p]) (small : ‖d‖<1) :
    ∃ z : ℤ_[p], z^3=1+c*(3*d)^3 ∧ d ∣ z-1 ∧ (c=0 → z=1) := by
  by_cases zero : c=0
  · exact ⟨1,by simp [zero],by simp,fun _ => rfl⟩
  let f : Polynomial ℤ_[p] := X + C (3*d)*X^2 + C (3*d^2)*X^3 - C (3*d^2*c)
  have der : f.derivative.aeval (0:ℤ_[p])=1 := by
    simp only [f,derivative_sub,derivative_add,derivative_C,derivative_X,derivative_C_mul_X_pow]
    norm_num
  have val (x : ℤ_[p]) : f.aeval x=x+3*d*x^2+3*d^2*x^3-3*d^2*c := by simp [f]
  have bound : ‖3*d^2*c‖<1 := by
    rw [show 3*d^2*c=(3*d*c)*d by ring]
    exact PadicInt.norm_lt_one_mul small
  have cond : ‖f.aeval (0:ℤ_[p])‖ < ‖f.derivative.aeval (0:ℤ_[p])‖^2 := by
    simpa [val,der] using bound
  obtain ⟨w,h,-⟩ := hensels_lemma cond
  rw [val] at h
  refine ⟨1+3*d*w,?_,⟨3*w,by ring⟩,fun e => (zero e).elim⟩
  linear_combination 9*d*h

private theorem polynomial_congr {I R : Type*} [CommRing R] (z : I → R) (d : R)
    (close : ∀ i, d ∣ z i-1) (f : MvPolynomial I R) :
    d ∣ MvPolynomial.eval z f-MvPolynomial.eval (fun _ => 1) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b,?_⟩
    simp only [map_add]
    linear_combination ha+hb
  | mul_X f i hf =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := close i
    refine ⟨a+MvPolynomial.eval z f*b,?_⟩
    simp only [map_mul,MvPolynomial.eval_X,mul_one]
    linear_combination ha+MvPolynomial.eval z f*hb

/-- One nonboundary, primitive local branch for every integral shape at every prime.
All integral polynomials valued 1 at the boundary simultaneously evaluate to N-th powers.
The parameter t = 3d can be taken arbitrarily deep by increasing k. -/
theorem padic_all_normalized_polynomials {I : Type*} (c : I → ℤ_[p]) (N k : ℕ) (hn : 0<N) :
    let d := (p:ℤ_[p])^(k+1)*(N:ℤ_[p])^2
    ∃ z : I → ℤ_[p], 3*d≠0 ∧
      (∀ i, (z i)^3=1+c i*(3*d)^3 ∧ d ∣ z i-1 ∧ (c i=0 → z i=1)) ∧
      (Function.Injective c → Function.Injective z) ∧
      (∀ f : MvPolynomial I ℤ_[p], MvPolynomial.eval (fun _ => 1) f=1 →
        ∃ b : ℤ_[p], b^N=MvPolynomial.eval z f) := by
  dsimp only
  let d := (p:ℤ_[p])^(k+1)*(N:ℤ_[p])^2
  have pn : (p:ℤ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
  have nn : (N:ℤ_[p])≠0 := by exact_mod_cast hn.ne'
  have dne : d≠0 := mul_ne_zero (pow_ne_zero _ pn) (pow_ne_zero _ nn)
  have tne : 3*d≠0 := mul_ne_zero (by norm_num) dne
  have lp : ‖(p:ℤ_[p])‖<1 := PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl _)
  have powlt : ‖(p:ℤ_[p])^(k+1)‖<1 := by rw [pow_succ]; exact PadicInt.norm_lt_one_mul lp
  have dn : ‖d‖<‖(N:ℤ_[p])‖^2 := by
    dsimp [d]
    rw [norm_mul,norm_pow (N:ℤ_[p])]
    simpa only [one_mul] using mul_lt_mul_of_pos_right powlt (pow_pos (norm_pos_iff.mpr nn) 2)
  have small : ‖d‖<1 := dn.trans_le (by simpa only [← norm_pow] using PadicInt.norm_le_one ((N:ℤ_[p])^2))
  choose z hz using fun i => close_cell (c i) d small
  refine ⟨z,tne,hz,?_,?_⟩
  · intro ci i j e
    apply ci
    have eq := congrArg (fun x : ℤ_[p] => x^3) e
    change (z i)^3=(z j)^3 at eq
    rw [(hz i).1,(hz j).1] at eq
    exact mul_right_cancel₀ (pow_ne_zero _ tne) (add_left_cancel eq)
  · intro f one
    obtain ⟨a,ha⟩ := polynomial_congr z d (fun i => (hz i).2.1) f
    rw [one] at ha
    apply padic_power_ball
    rw [ha,norm_mul]
    exact lt_of_le_of_lt (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one a) (norm_nonneg d)) dn

#print axioms padic_power_ball
#print axioms padic_all_normalized_polynomials
end OMA.SemiMagicCubes.WholeSquareJointReciprocity
