import WholeSquareArrangementConicsCertificate
import ConicSectionLines

/-! Residue factorization on a rational value curve and cubic coefficient tests. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementRationalCurves

open Polynomial

/-- The factorization of a section into a cube and the residual contact
orders, after choosing linear factors on the rational normalization. -/
theorem factor_orders {P R : Type*} [CommMonoid R] (ps : Finset P)
    (L : P → R) (order : P → ℕ) :
    ∏ p ∈ ps, L p ^ order p =
      (∏ p ∈ ps, L p ^ (order p / 3))^3 * ∏ p ∈ ps, L p ^ (order p % 3) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul,← pow_add]
  congr 1
  omega

/-- The orders of the cube factors can grow with the degree even with
three fixed residual factors. -/
theorem contact_degree {d q : ℕ} (a : Fin 3 → ℕ) (small : ∀ i, a i < 3)
    (total : d=3*q+∑ i,a i) : 3*q≤d ∧ d≤3*q+6 := by
  rw [Fin.sum_univ_three] at total
  have h0 := small 0; have h1 := small 1; have h2 := small 2
  omega

/-- A nontrivial branch permutation fixes only the constant line inside
the degree-zero residue plane. This includes a transposition in characteristic three. -/
theorem fixed_residues : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → ZMod 3),
    σ ≠ 1 → (∑ i,a i)=0 → (∀ i,a (σ i)=a i) → ∀ i j,a i=a j := by
  decide +kernel

/-- A degree-zero residue vector outside the constant line fixes each
of the three marks under any permutation preserving that vector. -/
theorem permutation_trivial {σ : Equiv.Perm (Fin 3)} {a : Fin 3 → ZMod 3}
    (s : (∑ i,a i)=0) (f : ∀ i,a (σ i)=a i) (nc : ∃ i j,a i≠a j) : σ=1 := by
  by_contra h
  obtain ⟨i,j,ne⟩ := nc
  exact ne (fixed_residues σ a h s f i j)

/-- Pullback multiplies orders by the ramification index. The displayed
condition detects the branch only when the two mod-three factors survive. -/
theorem pulled_contact (e m : ℕ) : (e*m)%3≠0 ↔ e%3≠0 ∧ m%3≠0 := by
  rw [Nat.mul_mod]
  have he := Nat.mod_lt e (by decide : 0<3)
  have hm := Nat.mod_lt m (by decide : 0<3)
  interval_cases (e%3) <;> interval_cases (m%3) <;> decide

/-- Sum of the local Wronskian bounds for a minimal dependent family of
`r+1` sections after its common divisor is removed. -/
theorem circuit_contact_degree {r n d loss W : ℤ}
    (lower : (r+1)*d ≤ W+n*loss) (total : W=r*d-2*loss) :
    d ≤ (n-2)*loss := by
  linarith only [lower,total]

/-- Four ratio pole divisors suffice to bound the degree of five sections
having no common zero. In an additive array one can take a row and a column. -/
theorem degree_of_four_pole_budgets {P : Type*} [Fintype P]
    (m : Fin 5 → P → ℕ) (D H : ℕ)
    (degree : (∑ p : P, m 0 p) = D) (zero_at : ∀ p, ∃ i, m i p = 0)
    (pole : ∀ i : Fin 5, (∑ p : P, (m 0 p - m i p)) ≤ H) : D ≤ 4 * H := by
  classical
  let others := (Finset.univ : Finset (Fin 5)).erase 0
  rw [← degree]
  calc
    (∑ p : P, m 0 p) ≤ ∑ p : P, ∑ i ∈ others, (m 0 p - m i p) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases z : m 0 p=0
      · simp [z]
      · obtain ⟨i,hi⟩ := zero_at p
        have mem : i∈others := by
          refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
          rintro rfl
          exact z hi
        have h := Finset.single_le_sum (f := fun i => m 0 p - m i p)
          (fun j _ => Nat.zero_le _) mem
        simpa [hi] using h
    _ = ∑ i ∈ others, ∑ p : P, (m 0 p - m i p) := Finset.sum_comm
    _ ≤ ∑ _i ∈ others, H := Finset.sum_le_sum (fun i _ => pole i)
    _ = 4 * H := by simp [others]

/-- When all zeros are at three marks, a section avoiding one mark pays
the entire degree at the other two. -/
theorem three_mark_degree {I : Type*} (m : I → Fin 3 → ℕ) (D H : ℕ)
    (degree : ∀ i, (∑ p : Fin 3, m i p) = D) (zero_at : ∀ p, ∃ i, m i p = 0)
    (contact : ∀ i j p, m i p ≤ m j p + H) : D ≤ 2 * H := by
  obtain ⟨i,hi⟩ := zero_at 0
  obtain ⟨j,hj⟩ := zero_at 1
  obtain ⟨k,hk⟩ := zero_at 2
  have h₁ := contact i j 1
  have h₂ := contact i k 2
  have d := degree i
  rw [Fin.sum_univ_three,hi] at d
  omega

/-- Exactly the residual possibilities of a binary cubic. The cube-factor
degree is one in the split type and zero in the seven mixed types. -/
private theorem residueTypes : ∀ a : Fin 3 → Fin 3,
    (∑ i, (a i).val)=3 → (fun i => (a i).val)=![1,1,1] ∨
    ∃ σ : Equiv.Perm (Fin 3), (fun i => (a i).val) = (![2,1,0] : Fin 3 → ℕ) ∘ σ := by
  decide +kernel

theorem cubic_orders (a : Fin 3 → ℕ) (q : ℕ) (small : ∀ i,a i<3)
    (total : 3=3*q+∑ i,a i) :
    (q=1 ∧ a=![0,0,0]) ∨
    (q=0 ∧ (a=![1,1,1] ∨ ∃ σ : Equiv.Perm (Fin 3), a=(![2,1,0] : Fin 3 → ℕ) ∘ σ)) := by
  by_cases z : q=0
  · right
    refine ⟨z, residueTypes (fun i => ⟨a i,small i⟩) ?_⟩
    simpa [z,Eq.comm] using total
  · have eq : q=1 := by omega
    left
    refine ⟨eq,?_⟩
    rw [Fin.sum_univ_three] at total
    have e0 : a 0=0 := by omega
    have e1 : a 1=0 := by omega
    have e2 : a 2=0 := by omega
    funext i; fin_cases i <;> assumption

/-- An explicit separating chart. These two cubic ratios recover the
affine parameter, so a separate high-degree section does not imply precomposition. -/
theorem two_cubic_ratios {F : Type*} [Field F] [CharZero F] (x : F)
    (nz : x^2+x+1≠0) :
    let a := x^3
    let b := (x+1)^3
    let d := (b-a-1)/3
    (a+d)/(d+1)=x := by
  have e : ((x+1)^3-x^3-1)/3=x^2+x := by ring
  dsimp only
  rw [e]
  apply (div_eq_iff nz).mpr
  ring

/-- The cubic coefficients of the product of three normalized factors. -/
def jet {F : Type*} [CommRing F] (a b c : F) : Fin 4 → F :=
  ![1,a+b+c,a*b+a*c+b*c,a*b*c]

noncomputable def poly {F : Type*} [Semiring F] (u : Fin 4 → F) : F[X] :=
  ∑ i, C (u i)*X^(i:ℕ)

theorem jet_factor {F : Type*} [CommRing F] (a b c : F) :
    poly (jet a b c)=(1+C a*X)*(1+C b*X)*(1+C c*X) := by
  simp [poly,jet,Fin.sum_univ_four]
  ring

theorem coeff_poly {F : Type*} [Semiring F] (u : Fin 4 → F) (i : Fin 4) :
    (poly u).coeff i.val=u i := by
  rw [poly,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hn : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hn]
  · simp

/-- In a normalized binary chart the nine pointwise additive identities
hold exactly when the four coefficient arrays are additive. -/
theorem additive_jet_iff {F : Type*} [Field F] [Infinite F] (u : Fin 3 → Fin 3 → Fin 4 → F) :
    (∀ z : F, WholeSquareArrangementLines.Additive (fun i j => (poly (u i j)).eval z)) ↔
    ∀ k, WholeSquareArrangementLines.Additive (fun i j => u i j k) := by
  constructor
  · intro h k i j
    have e : poly (u i j)+poly (u 0 0)=poly (u i 0)+poly (u 0 j) := by
      apply Polynomial.funext
      intro z
      simpa only [eval_add] using h z i j
    simpa only [coeff_add,coeff_poly] using congrArg (fun p : F[X] => p.coeff k.val) e
  · intro h z i j
    simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,← Finset.sum_add_distrib,←add_mul]
    exact Finset.sum_congr rfl (fun k _ => by rw [h k i j])

/-- If all four terms of a physical rectangle are pure cubes of real
linear forms, all four slopes must be the same. -/
theorem pure_rectangle {a b c d x y z w : ℝ}
    (pos₁ : 0<a) (pos₂ : 0<b) (ne₁ : a≠c) (ne₂ : a≠d)
    (line : ConicSection.LineOn a x b y c z d w) :
    ¬ConicSection.RankTwo a x b y c z d w := by
  intro h
  exact ConicSection.no_rankTwo_line_through_positive h line (σ:=1) (τ:=0)
    (by simpa using pos₁) (by simpa using pos₂) (by simpa using ne₁) (by simpa using ne₂)

/-- A sum of two normalized real pure cubes has only one real linear
factor when its two linear forms are independent. -/
theorem pure_difference_zero {x y : ℝ} : x^3-y^3=0 ↔ x=y := by
  rw [sub_eq_zero]
  exact ⟨ConicSection.cube_inj,fun h => h ▸ rfl⟩

/-- The difference of pure cubes with independent coefficient vectors
cannot vanish at two different projective real parameters. -/
theorem pure_difference_two_zeros {a b c d s t u v : ℝ} (ind : s*v-t*u≠0)
    (hp : (a*s+b*t)^3-(c*s+d*t)^3=0) (hq : (a*u+b*v)^3-(c*u+d*v)^3=0) :
    a=c ∧ b=d := by
  have p := pure_difference_zero.mp hp
  have q := pure_difference_zero.mp hq
  have e : (a-c)*(s*v-t*u)=0 := by linear_combination v*p-t*q
  have f : (b-d)*(s*v-t*u)=0 := by linear_combination s*q-u*p
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ind),
    sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right ind)⟩

noncomputable def slopePolynomial (a b c d : ℚ) : ℚ[X] := poly ![a,3*b,3*c,d]

/-- A nonzero hyperplane equation for the other three terms of a rectangle
cuts the twisted cubic of pure jets in a finite slope menu. -/
theorem slope_menu (a b c d : ℚ) (h : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) :
    ∃ S : Finset ℚ, S.card≤3 ∧ ∀ x : ℚ, a+3*b*x+3*c*x^2+d*x^3=0 → x∈S := by
  classical
  let p := slopePolynomial a b c d
  have nz : p≠0 := by
    intro eq
    have hc (i : Fin 4) : (![a,3*b,3*c,d] : Fin 4 → ℚ) i=0 := by
      calc
        _ = p.coeff i.val := (coeff_poly ![a,3*b,3*c,d] i).symm
        _ = 0 := by rw [eq,coeff_zero]
    have e0 : a=0 := hc 0
    have e1 : 3*b=0 := hc 1
    have e2 : 3*c=0 := hc 2
    have e3 : d=0 := hc 3
    rcases h with ha|hb|hc|hd
    · exact ha e0
    · exact hb (by linarith only [e1])
    · exact hc (by linarith only [e2])
    · exact hd e3
  have deg : p.natDegree≤3 := by
    dsimp [p,slopePolynomial,poly]
    rw [Fin.sum_univ_four]
    compute_degree
  refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans deg),?_⟩
  intro x hx
  rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
  simpa [p,slopePolynomial,poly,Polynomial.IsRoot,Fin.sum_univ_four,mul_assoc] using hx

end OMA.SemiMagicCubes.WholeSquareArrangementRationalCurves

open OMA.SemiMagicCubes.WholeSquareArrangementRationalCurves
#print axioms factor_orders
#print axioms contact_degree
#print axioms fixed_residues
#print axioms permutation_trivial
#print axioms pulled_contact
#print axioms circuit_contact_degree
#print axioms degree_of_four_pole_budgets
#print axioms three_mark_degree
#print axioms cubic_orders
#print axioms two_cubic_ratios
#print axioms jet_factor
#print axioms additive_jet_iff
#print axioms pure_rectangle
#print axioms pure_difference_zero
#print axioms pure_difference_two_zeros
#print axioms slope_menu
