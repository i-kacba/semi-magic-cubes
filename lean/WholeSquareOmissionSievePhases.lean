import DeterminantCredit

/-! A balanced moment and the cubic degree cost of polynomial tests
that vanish on every phase of an additive cube deformation. -/
namespace OMA.SemiMagicCubes.WholeSquareOmissionSievePhases

open scoped BigOperators
open Polynomial

def occupancy (f : Fin 9 → Fin 3) (j : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => f i=j)).card

theorem balanced_sum {R : Type*} [CommRing R] {w u : R}
    (hw : 1+w+w^2=0) {f : Fin 9 → Fin 3} (bal : ∀ j, occupancy f j=3) :
    (∑ i, u*w^(f i).val)=0 := by
  classical
  rw [← Finset.mul_sum]
  have h := Finset.sum_fiberwise' (Finset.univ : Finset (Fin 9)) f (fun j => w^j.val)
  rw [← h]
  simp only [occupancy] at bal
  simp only [Finset.sum_const,nsmul_eq_mul,bal,Fin.sum_univ_three]
  norm_num
  linear_combination u*3*hw

/-- All balanced prime powers divide the same positive ordinary sum,
independent of how the three classes are assigned to the cells. -/
theorem balanced_product {x : Fin 9 → ℤ} {S : Finset ℕ}
    (prime : ∀ p∈S, p.Prime) (e : ℕ → ℕ)
    (h : ∀ p∈S, ∃ (w : ZMod (p^e p)) (f : Fin 9 → Fin 3),
      1+w+w^2=0 ∧ (∀ j, occupancy f j=3) ∧
        ∀ i, (x i : ZMod (p^e p))=(x 0 : ZMod (p^e p))*w^(f i).val) :
    (∏ p ∈ S, (p:ℤ)^e p) ∣ ∑ i, x i := by
  apply DeterminantCredit.combine_primes e prime
  intro p hp
  obtain ⟨w,f,hw,bal,phase⟩ := h p hp
  have d : ((p^e p:ℕ):ℤ) ∣ ∑ i, x i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      push_cast
      rw [Finset.sum_congr rfl fun i _ => phase i]
      exact balanced_sum hw bal)
  simpa only [Nat.cast_pow] using d

private theorem powers_mod_three {R : Type*} [CommRing R] {w : R} (h : w^3=1) (n : ℕ) :
    w^n=w^(n%3) := by
  calc
    w^n = w^(n%3+3*(n/3)) := congrArg (fun m => w^m) (Nat.mod_add_div n 3).symm
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem orthogonal_one {R : Type*} [CommRing R] {w : R} (hw : 1+w+w^2=0)
    (a b : Fin 3) :
    (∑ s : Fin 3, w^(s.val*a.val)*w^(s.val*(3-b.val))) = if a=b then (3:R) else 0 := by
  have h₃ : w^3=1 := by linear_combination (w-1)*hw
  have one (s : Fin 3) : w^(s.val*a.val)*w^(s.val*(3-b.val)) =
      w^((s.val*a.val+s.val*(3-b.val))%3) := by
    rw [←pow_add,powers_mod_three h₃]
  simp only [one,Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> norm_num <;>
    first | exact hw | linear_combination hw

/-- The tensor product of the three phase evaluations recovers each
reduced monomial coefficient in any ring where three is invertible. -/
theorem phase_detection {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : R} (hw : 1+w+w^2=0) (h3 : IsUnit (3:R))
    (f : (ι → Fin 3) → R)
    (zero : ∀ s : ι → Fin 3, (∑ r, f r * ∏ i, w^((s i).val*(r i).val))=0) :
    ∀ q, f q=0 := by
  classical
  intro q
  let inv (s : ι → Fin 3) := ∏ i, w^((s i).val*(3-(q i).val))
  have ortho (r : ι → Fin 3) :
      ∑ s : ι → Fin 3, (∏ i, w^((s i).val*(r i).val))*inv s =
        if r=q then (3:R)^Fintype.card ι else 0 := by
    simp only [inv,← Finset.prod_mul_distrib]
    have eq := Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 3))
      (fun i s => w^(s.val*(r i).val)*w^(s.val*(3-(q i).val)))
    rw [Fintype.piFinset_univ] at eq
    rw [eq]
    simp_rw [orthogonal_one hw]
    by_cases h : r=q
    · simp [h]
    · have h' : ∃ i, r i≠q i := not_forall.mp (fun h' => h (funext h'))
      obtain ⟨i,hi⟩ := h'
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have e : ∑ s, (∑ r, f r * ∏ i, w^((s i).val*(r i).val))*inv s = 0 := by
    simp only [zero,zero_mul,Finset.sum_const_zero]
  simp_rw [Finset.sum_mul,mul_assoc] at e
  rw [Finset.sum_comm] at e
  simp_rw [← Finset.mul_sum,ortho,mul_ite,mul_zero] at e
  have fz : f q*(3:R)^Fintype.card ι=0 := by
    rwa [Finset.sum_ite_eq' (Finset.univ : Finset (ι → Fin 3)) q,if_pos (Finset.mem_univ q)] at e
  exact ((h3.pow _).mul_right_cancel (fz.trans (zero_mul _).symm))

private def reducedIndex {ι : Type*} (e : ι → ℕ) (i : ι) : Fin 3 :=
  ⟨e i%3, Nat.mod_lt _ (by decide)⟩

/-- The coefficient of the selected monomial after reducing every root
exponent modulo three on the given cube-linear deformation. -/
noncomputable def reducedCoefficient {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (T : Finset (ι → ℕ)) (c : (ι → ℕ) → K) (a : ι → K) (r : ι → Fin 3) : K[X] := by
  classical
  exact ∑ e ∈ T.filter (fun e => reducedIndex e=r), C (c e)*∏ i, (1+C (a i)*X)^(e i/3)

private theorem coefficient_degree {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (T : Finset (ι → ℕ)) (c : (ι → ℕ) → K) (a : ι → K) (r : ι → Fin 3) {D : ℕ}
    (degree : ∀ e∈T, ∑ i, e i ≤ D) :
    (reducedCoefficient T c a r).natDegree ≤ D/3 := by
  classical
  unfold reducedCoefficient
  apply natDegree_sum_le_of_forall_le
  intro e he
  apply (natDegree_mul_le).trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  have upper (i : ι) : ((1+C (a i)*X)^(e i/3)).natDegree ≤ e i/3 := by
    have b : (1+C (a i)*X).natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le
      · simp
      · apply natDegree_mul_le.trans
        simp
    exact natDegree_pow_le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (e i/3) b)
  apply (Finset.sum_le_sum fun i _ => upper i).trans
  have s : 3*(∑ i, e i/3) ≤ ∑ i, e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (e i) 3
  exact (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (by
    rw [mul_comm]
    exact s.trans (degree e (Finset.mem_filter.mp he).1))

/-- If every phase specialization vanishes in a truncated jet ring,
a nonzero reduced coefficient costs at least three degrees per order.
The slopes can be any exact additive array, including its ninth cell. -/
theorem cubic_degree_barrier {K R : Type*} [Field K] [CommRing R] {ι : Type*} [Fintype ι]
    (T : Finset (ι → ℕ)) (c : (ι → ℕ) → K) (a : ι → K) {D k : ℕ}
    (degree : ∀ e∈T, ∑ i, e i ≤ D) (nonzero : ∃ r, reducedCoefficient T c a r≠0)
    (φ : K[X] →+* R) (kernel : ∀ P, φ P=0 → X^k∣P)
    {w : R} (hw : 1+w+w^2=0) (h3 : IsUnit (3:R))
    (b : ι → Rˣ) (cube : ∀ i, (b i:R)^3=φ (1+C (a i)*X))
    (vanish : ∀ s : ι → Fin 3, (∑ e ∈ T, φ (C (c e))*
        ∏ i, (w^(s i).val*(b i:R))^(e i))=0) :
    3*k ≤ D := by
  classical
  let base (r : ι → Fin 3) : R := ∏ i, (b i:R)^(r i).val
  have bu (r : ι → Fin 3) : IsUnit (base r) :=
    ⟨∏ i, (b i)^(r i).val, by simp [base]⟩
  let f (r : ι → Fin 3) := φ (reducedCoefficient T c a r)*base r
  have zero (s : ι → Fin 3) : (∑ r, f r * ∏ i, w^((s i).val*(r i).val))=0 := by
    have h₃ : w^3=1 := by linear_combination (w-1)*hw
    have local_eq (e : ι → ℕ) (i : ι) :
        (w^(s i).val*(b i:R))^e i =
          φ (1+C (a i)*X)^(e i/3) * (b i:R)^(reducedIndex e i).val *
            w^((s i).val*(reducedIndex e i).val) := by
      have m := (Nat.mod_add_div (e i) 3).symm
      have wzero : (w^(s i).val)^3=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,h₃,one_pow]
      conv_lhs => rw [m]
      rw [mul_pow,pow_add,pow_add, pow_mul _ 3, pow_mul _ 3,wzero,one_pow,mul_one,cube]
      rw [←pow_mul]
      change _ = _ * (b i : R)^(e i%3) * w^((s i).val*(e i%3))
      ring
    let value (e : ι → ℕ) := φ (C (c e))*∏ i, (w^(s i).val*(b i:R))^e i
    have v (e : ι → ℕ) : value e =
        (φ (C (c e))*∏ i, φ (1+C (a i)*X)^(e i/3))*
        base (reducedIndex e)*(∏ i, w^((s i).val*(reducedIndex e i).val)) := by
      simp only [value,base,local_eq,Finset.prod_mul_distrib]
      ring
    calc
      _ = ∑ r, ∑ e ∈ T.filter (fun e => reducedIndex e=r), value e := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [f,reducedCoefficient,map_sum,map_mul,map_prod,map_pow,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e he
        rw [v,(Finset.mem_filter.mp he).2]
      _ = ∑ e ∈ T, value e := Finset.sum_fiberwise T reducedIndex value
      _ = 0 := vanish s
  obtain ⟨r,nz⟩ := nonzero
  have v := phase_detection hw h3 f zero r
  have ν : φ (reducedCoefficient T c a r)=0 := (bu r).mul_right_cancel (v.trans (zero_mul _).symm)
  have lb := natDegree_le_of_dvd (kernel _ ν) nz
  rw [natDegree_X_pow] at lb
  have le := lb.trans (coefficient_degree T c a r degree)
  simpa only [mul_comm 3 k] using (Nat.le_div_iff_mul_le (by decide : 0<3)).mp le

#print axioms balanced_sum
#print axioms balanced_product
#print axioms phase_detection
#print axioms cubic_degree_barrier

end OMA.SemiMagicCubes.WholeSquareOmissionSievePhases
