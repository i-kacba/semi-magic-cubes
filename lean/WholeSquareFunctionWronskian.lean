import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Wronskian obstruction for an affine chart of a plane of cube values. -/
namespace OMA.SemiMagicCubes.WholeSquareFunctionWronskian

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

noncomputable def wronskian3 (a b c : K[X]) : K[X] :=
  a * (derivative b * derivative (derivative c) - derivative c * derivative (derivative b)) -
  b * (derivative a * derivative (derivative c) - derivative c * derivative (derivative a)) +
  c * (derivative a * derivative (derivative b) - derivative b * derivative (derivative a))

theorem cube_wronskian_factor (a b c : K[X]) :
    a * b * c ∣ wronskian3 (a^3) (b^3) (c^3) := by
  let s (p : K[X]) := C (3 : K) * p * derivative p
  let t (p : K[X]) := C (3 : K) *
    ((2 : K[X]) * derivative p ^ 2 + p * derivative (derivative p))
  have d1 (p : K[X]) : derivative (p^3) = p * s p := by
    rw [derivative_pow]
    norm_num
    dsimp [s]
    ring
  have d2 (p : K[X]) : derivative (derivative (p^3)) = p * t p := by
    rw [d1]
    simp only [s, t, derivative_mul, derivative_C, zero_mul, zero_add]
    ring
  refine ⟨a^2*(s b*t c-s c*t b)-b^2*(s a*t c-s c*t a)+c^2*(s a*t b-s b*t a), ?_⟩
  unfold wronskian3
  rw [d2 a,d2 b,d2 c,d1 a,d1 b,d1 c]
  ring

theorem wronskian3_degree {a b c : K[X]} {n : ℕ} (hn : 2 ≤ n)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) (hc : c.natDegree ≤ n) :
    (wronskian3 a b c).natDegree ≤ 3*n-3 := by
  have d1 (p : K[X]) (h : p.natDegree ≤ n) : (derivative p).natDegree ≤ n-1 :=
    (natDegree_derivative_le p).trans (Nat.sub_le_sub_right h 1)
  have d2 (p : K[X]) (h : p.natDegree ≤ n) : (derivative (derivative p)).natDegree ≤ n-2 := by
    have e := (natDegree_derivative_le (derivative p)).trans (Nat.sub_le_sub_right (d1 p h) 1)
    omega
  have term (u v w : K[X]) (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ n) (hw : w.natDegree ≤ n) :
      (u * (derivative v * derivative (derivative w) -
        derivative w * derivative (derivative v))).natDegree ≤ 3*n-3 := by
    have h1 := (natDegree_mul_le (p := derivative v) (q := derivative (derivative w))).trans
      (Nat.add_le_add (d1 v hv) (d2 w hw))
    have h2 := (natDegree_mul_le (p := derivative w) (q := derivative (derivative v))).trans
      (Nat.add_le_add (d1 w hw) (d2 v hv))
    have hs : (derivative v * derivative (derivative w) -
        derivative w * derivative (derivative v)).natDegree ≤ (n-1)+(n-2) := by
      simpa only [max_self] using natDegree_sub_le_of_le h1 h2
    have e := (natDegree_mul_le (p := u)).trans (Nat.add_le_add hu hs)
    omega
  unfold wronskian3
  exact natDegree_add_le_of_degree_le
    (by simpa only [max_self] using natDegree_sub_le_of_le (term a b c ha hb hc) (term b a c hb ha hc))
    (term c a b hc ha hb)

private theorem all_factors {I : Type*} [Fintype I] (f : I → K[X]) {W : K[X]}
    (fn : ∀ i, f i ≠ 0)
    (support : ∀ p : K[X], Prime p → ∃ i j : I, i ≠ j ∧
      ∀ k : I, p ∣ f k → k=i ∨ k=j)
    (pair : ∀ i j : I, i ≠ j → f i * f j ∣ W) : (∏ i, f i) ∣ W := by
  classical
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (Finset.prod_ne_zero_iff.mpr (fun i _ => fn i))]
  intro p hp
  obtain ⟨i,j,ne,cover⟩ := support p hp
  rw [Finset.emultiplicity_prod hp]
  calc
    _ = ∑ k ∈ ({i,j} : Finset I), emultiplicity p (f k) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ h
      apply emultiplicity_eq_zero.mpr
      intro hk
      exact h (by simpa using cover k hk)
    _ = emultiplicity p (f i * f j) := by
      simp [ne, emultiplicity_mul hp]
    _ ≤ _ := emultiplicity_le_emultiplicity_of_dvd_right (pair i j ne)

/-- All nine root polynomials have the same positive degree in a chart
whose infinity avoids their zeros. Each prime is allowed in two roots.
Wronskians of the triples must be constant multiples of one common nonzero W. -/
theorem no_equal_degree_plane {f : Fin 9 → K[X]} {d : ℕ} (dp : 0<d)
    (degree : ∀ i, (f i).natDegree=d)
    {W : K[X]} (WN : W≠0)
    (initial : W=wronskian3 ((f 0)^3) ((f 1)^3) ((f 2)^3))
    (support : ∀ p : K[X], Prime p → ∃ i j : Fin 9, i≠j ∧
      ∀ k : Fin 9, p ∣ f k → k=i ∨ k=j)
    (change : ∀ i j : Fin 9, i≠j → ∃ (k : Fin 9) (c : K),
      W=C c * wronskian3 ((f i)^3) ((f j)^3) ((f k)^3)) : False := by
  have fn (i : Fin 9) : f i ≠ 0 := by
    intro h
    have eq := degree i
    rw [h, natDegree_zero] at eq
    omega
  have dvd := all_factors f fn support (W:=W) (by
    intro i j ij
    obtain ⟨k,c,e⟩ := change i j ij
    rw [e]
    exact (dvd_mul_right _ _).trans ((cube_wronskian_factor (f i) (f j) (f k)).mul_left _))
  have low := natDegree_le_of_dvd dvd WN
  rw [natDegree_prod Finset.univ f (fun i _ => fn i)] at low
  simp only [degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at low
  have high : W.natDegree ≤ 3*(3*d)-3 := by
    rw [initial]
    apply wronskian3_degree (n:=3*d) (by omega) <;> simp [natDegree_pow, degree, Nat.mul_comm]
  omega

private noncomputable def combination (a b c : K[X]) (u : K × K × K) : K[X] :=
  C u.1*a + C u.2.1*b + C u.2.2*c

private def determinant (u v w : K × K × K) : K :=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) - u.2.1*(v.1*w.2.2-v.2.2*w.1) +
  u.2.2*(v.1*w.2.1-v.2.1*w.1)

theorem wronskian3_change (a b c : K[X]) (u v w : K × K × K) :
    wronskian3 (combination a b c u) (combination a b c v) (combination a b c w) =
      C (determinant u v w)*wronskian3 a b c := by
  simp only [wronskian3, combination, determinant, derivative_mul,
    derivative_C, zero_mul, zero_add, map_add, map_sub, map_mul]
  ring

private theorem fixed_third : ∀ i j : Fin 9, ∃ k : Fin 9, k≠i ∧ k≠j := by decide

/-- Polynomial form of the plane obstruction. The span and base-point-free
hypotheses imply the pairwise support and all Wronskian changes of basis. -/
theorem no_plane_cube_span {f : Fin 9 → K[X]} {d : ℕ} (dp : 0<d)
    (degree : ∀ i, (f i).natDegree=d)
    (WN : wronskian3 ((f 0)^3) ((f 1)^3) ((f 2)^3) ≠ 0)
    (no_base : ∀ p : K[X], Prime p → ∃ l, ¬p ∣ f l)
    (span : ∀ i j k : Fin 9, i≠j → k≠i → k≠j → ∀ l : Fin 9,
      ∃ (u v w : K), (f l)^3=C u*(f i)^3 + C v*(f j)^3 + C w*(f k)^3) : False := by
  apply no_equal_degree_plane dp degree WN rfl
  · intro p hp
    by_cases h : ∃ i, p ∣ f i
    · obtain ⟨i,hi⟩ := h
      by_cases h' : ∃ j, j≠i ∧ p ∣ f j
      · obtain ⟨j,hji,hj⟩ := h'
        refine ⟨i,j,hji.symm,fun k hk => ?_⟩
        by_contra! hne
        obtain ⟨l,hl⟩ := no_base p hp
        obtain ⟨a,b,c,eq⟩ := span i j k hji.symm hne.1 hne.2 l
        apply hl
        apply hp.dvd_of_dvd_pow (n:=3)
        rw [eq]
        exact ((dvd_mul_of_dvd_right (dvd_pow hi (by decide)) _).add
          (dvd_mul_of_dvd_right (dvd_pow hj (by decide)) _)).add
          (dvd_mul_of_dvd_right (dvd_pow hk (by decide)) _)
      · obtain ⟨j,hj,_⟩ := fixed_third i i
        exact ⟨i,j,hj.symm,fun k hk => Or.inl (not_ne_iff.mp (fun hki => h' ⟨k,hki,hk⟩))⟩
    · exact ⟨0,1,by decide,fun k hk => (h ⟨k,hk⟩).elim⟩
  · intro i j ij
    obtain ⟨k,ki,kj⟩ := fixed_third i j
    obtain ⟨a,b,c,h0⟩ := span i j k ij ki kj 0
    obtain ⟨u,v,w,h1⟩ := span i j k ij ki kj 1
    obtain ⟨x,y,z,h2⟩ := span i j k ij ki kj 2
    exact ⟨k,determinant (a,b,c) (u,v,w) (x,y,z), by
      conv_lhs => rw [h0,h1,h2]
      exact wronskian3_change _ _ _ (a,b,c) (u,v,w) (x,y,z)⟩

/-- Genus bound from the total Wronskian degree and the nine root divisors. -/
theorem plane_genus_floor (degree genus W : ℤ)
    (lower : 9*degree ≤ W) (total : W = 9*degree + 6*genus - 6) : 1 ≤ genus := by
  omega

/-- Riemann--Hurwitz for a rational Kummer image with ramification index
three at each branch point and degree a power of three. -/
theorem rational_kummer_degree (r b : ℕ) (hurwitz : 3^r * (3-(b:ℤ))=3) :
    (r=0 ∧ b=0) ∨ (r=1 ∧ b=2) := by
  cases r with
  | zero =>
    simp at hurwitz
    exact Or.inl ⟨rfl, by omega⟩
  | succ r =>
    cases r with
    | zero =>
      norm_num at hurwitz
      exact Or.inr ⟨rfl, by omega⟩
    | succ r =>
      have h : (9:ℤ) ∣ 3 := ⟨3^r*(3-(b:ℤ)), by
        calc
          3 = 3^(r+1+1)*(3-(b:ℤ)) := hurwitz.symm
          _ = 9*(3^r*(3-(b:ℤ))) := by rw [pow_succ, pow_succ]; ring⟩
      norm_num at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem seven_cells_rectangle :
    ∀ cells : Fin 3 → Fin 3 → Bool,
      7 ≤ ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun ij => cells ij.1 ij.2)).card →
      ∃ i j r s, i≠j ∧ r≠s ∧ cells i r ∧ cells i s ∧ cells j r ∧ cells j s := by
  decide +kernel


#print axioms cube_wronskian_factor
#print axioms wronskian3_degree
#print axioms no_equal_degree_plane
#print axioms wronskian3_change
#print axioms no_plane_cube_span
#print axioms plane_genus_floor
#print axioms rational_kummer_degree
#print axioms seven_cells_rectangle

end OMA.SemiMagicCubes.WholeSquareFunctionWronskian
