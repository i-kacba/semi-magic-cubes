import Mathlib

/-! The two-sided valuation profile of the six physical Heron lines. -/
namespace OMA.SemiMagicCubes.WholeSquareLineDefectProfiles

abbrev I := Fin 3
abbrev F := ZMod 3
abbrev Matrix := I → I → F

def chart (a b c d : F) : Matrix :=
  ![![a,b,-a-b], ![c,d,-c-d], ![-a-c,-b-d,a+b+c+d]]

theorem chart_of_sums (M : Matrix) (hr : ∀ i, ∑ j, M i j = 0)
    (hc : ∀ j, ∑ i, M i j = 0) : M = chart (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  simp only [Fin.sum_univ_three] at hr hc
  have h02 : M 0 2 = -M 0 0 - M 0 1 := by linear_combination hr 0
  have h12 : M 1 2 = -M 1 0 - M 1 1 := by linear_combination hr 1
  have h20 : M 2 0 = -M 0 0 - M 1 0 := by linear_combination hc 0
  have h21 : M 2 1 = -M 0 1 - M 1 1 := by linear_combination hc 1
  have h22 : M 2 2 = M 0 0 + M 0 1 + M 1 0 + M 1 1 := by
    linear_combination hr 2 - h20 - h21
  funext i j
  fin_cases i <;> fin_cases j <;> simp [chart, h02, h12, h20, h21, h22]

def lineOK (f : I → F) : Bool := f 0 != f 1 || f 0 == 0
def axisOK (M : Matrix) : Bool := (List.finRange 3).all (fun i => lineOK (M i))
def transpose (M : Matrix) : Matrix := fun i j => M j i

def lines (M : Matrix) : ℕ :=
  ((List.finRange 3).filter (fun i => M i 0 != M i 1)).length

def weight (M : Matrix) : ℕ :=
  ((List.finRange 3).flatMap (fun i =>
    (List.finRange 3).filter (fun j => M i j != 0))).length

def transversal (M : Matrix) : F := M 0 0 + M 1 1 + M 2 2

def neutralCount (M : Matrix) : ℕ :=
  ((List.finRange 3).flatMap (fun i => (List.finRange 3).filter (fun j =>
    M i j == 0 && (M i 0 != M i 1 || M 0 j != M 1 j)))).length

def Profile (M : Matrix) : Prop :=
  (weight M = 0 ∧ lines M = 0 ∧ lines (transpose M) = 0 ∧
    neutralCount M = 0 ∧ transversal M = 0) ∨
  (weight M = 4 ∧ lines M = 2 ∧ lines (transpose M) = 2 ∧
    neutralCount M = 4 ∧ transversal M ≠ 0) ∨
  (weight M = 6 ∧ lines M = 3 ∧ lines (transpose M) = 3 ∧
    neutralCount M = 3 ∧ transversal M = 0)

theorem profile (M : Matrix) (hr : ∀ i, ∑ j, M i j = 0) (hc : ∀ j, ∑ i, M i j = 0)
    (h : (axisOK M && axisOK (transpose M)) = true) : Profile M := by
  have e : ∀ a b c d : F,
      (axisOK (chart a b c d) && axisOK (transpose (chart a b c d))) = true →
      Profile (chart a b c d) := by
    unfold Profile
    decide +kernel
  rw [chart_of_sums M hr hc] at h ⊢
  exact e _ _ _ _ h

theorem split_test {u v w k : ℕ} (norm : u+v = 3*w)
    (same : u=v → u ≤ k) (different : u≠v → min u v = k) :
    u % 3 ≠ 0 ↔ k % 3 ≠ 0 ∧ 2*k < 3*w := by
  constructor
  · intro nonzero
    have ne : u ≠ v := by omega
    have h := different ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · rw [min_eq_left lt.le] at h
      omega
    · rw [min_eq_right lt.le] at h
      omega
  · rintro ⟨kd, cap⟩
    have ne : u ≠ v := by
      intro eq
      have h := same eq
      omega
    have h := different ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · rw [min_eq_left lt.le] at h
      omega
    · rw [min_eq_right lt.le] at h
      omega

/-- In a normalized physical packet a unique least valuation forces
the discriminant depth to be six times that valuation. -/
theorem packet_pattern {a b c k : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (base : 3*a ≤ k) (unique : a < b → k = 3*a)
    (digit : k % 3 ≠ 0)
    (hit : 2*k < 3*(a+b) ∨ 2*k < 3*(a+c) ∨ 2*k < 3*(b+c)) :
    a = b ∧ b < c ∧ 3*a < k ∧ 2*k < 3*(a+c) := by
  have eq : a = b := by
    by_contra ne
    exact digit (by rw [unique (lt_of_le_of_ne ab ne)]; omega)
  subst b
  omega

theorem six_pattern_depth {a b c k : ℚ}
    (ab : 3*(a+b) < k) (ac : 3*(a+c) < k) (bc : 3*(b+c) < k)
    (upper : k < 3*(a+b+c)) :
    2*(a+b+c) < k ∧ 4*k < 3*(4*(a+b+c)) := by
  constructor <;> linarith

/-- Relabel the three neutral marks to the diagonal. Each row or column
input records its two equal low products and the strict high product. -/
structure PermutationDepth (N : I → I → ℕ) : Prop where
  row0 : N 1 1 + N 2 1 = N 1 2 + N 2 2
  row1 : N 0 0 + N 2 0 = N 0 2 + N 2 2
  row2 : N 0 0 + N 1 0 = N 0 1 + N 1 1
  col0 : N 1 1 + N 1 2 = N 2 1 + N 2 2
  col1 : N 0 0 + N 0 2 = N 2 0 + N 2 2
  col2 : N 0 0 + N 0 1 = N 1 0 + N 1 1
  high0 : N 1 1 + N 2 1 < N 1 0 + N 2 0
  high1 : N 0 0 + N 2 0 < N 0 1 + N 2 1
  high2 : N 0 0 + N 1 0 < N 0 2 + N 1 2

private theorem cases3 : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel

theorem permutation_depth_profile {N : I → I → ℕ} (h : PermutationDepth N)
    (primitive : ∃ i j, N i j = 0) :
    (∀ i, N i i = 0) ∧ (∀ i j, N i j = N j i) ∧
      ∀ i j, i ≠ j → 0 < N i j := by
  obtain ⟨r0,r1,r2,c0,c1,c2,h0,h1,h2⟩ := h
  have d0 : N 0 0 = N 2 2 := by omega
  have d1 : N 1 1 = N 2 2 := by omega
  have a : N 0 1 = N 1 0 := by omega
  have b : N 0 2 = N 2 0 := by omega
  have c : N 1 2 = N 2 1 := by omega
  have t0 : N 2 2 < N 0 1 := by omega
  have t1 : N 2 2 < N 0 2 := by omega
  have t2 : N 2 2 < N 1 2 := by omega
  obtain ⟨i,j,hz⟩ := primitive
  have zero : N 2 2 = 0 := by
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 j with rfl | rfl | rfl <;> omega
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases cases3 i with rfl | rfl | rfl <;> omega
  · intro i j
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 j with rfl | rfl | rfl <;> omega
  · intro i j ne
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 j with rfl | rfl | rfl <;> simp at ne <;> omega

theorem circulation_error_depth {s h k : ℕ} (triangle : 2*h < s) (cap : 2*k < 3*s) :
    k+2 ≤ 3*(s-h) := by omega

private theorem exact_order_of_congr {p : ℕ} [Fact p.Prime] {a b : ℤ} {n : ℕ}
    (ha : a ≠ 0) (hn : padicValInt p a = n) (h : (p:ℤ)^(n+1) ∣ a-b) :
    b ≠ 0 ∧ padicValInt p b = n := by
  have na : ¬ (p:ℤ)^(n+1) ∣ a := by
    intro hd
    have hd' := ((padicValInt_dvd_iff (p := p) _ _).mp hd).resolve_left ha
    omega
  have nb : ¬ (p:ℤ)^(n+1) ∣ b := fun hd => na (by simpa using dvd_add h hd)
  have bn : b ≠ 0 := fun eq => nb (eq.symm ▸ dvd_zero _)
  have An : (p:ℤ)^n ∣ a := hn ▸ padicValInt_dvd (p := p) a
  have Hn := (pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans h
  have Bn : (p:ℤ)^n ∣ b := by simpa using dvd_sub An Hn
  have lower := ((padicValInt_dvd_iff (p := p) _ _).mp Bn).resolve_left bn
  have upper : ¬ n+1 ≤ padicValInt p b := fun hc =>
    nb ((padicValInt_dvd_iff (p := p) _ _).mpr (Or.inr hc))
  exact ⟨bn, by omega⟩

theorem half_gap_exact {p : ℕ} [Fact p.Prime] {D A B : ℤ} {k : ℕ}
    (nz : D ≠ 0) (hd : padicValInt p D = 2*k)
    (tail : (p:ℤ)^(2*k+1) ∣ D-(A-B)^2) :
    A-B ≠ 0 ∧ padicValInt p (A-B) = k := by
  obtain ⟨nq, vq⟩ := exact_order_of_congr nz hd tail
  have ne : A-B ≠ 0 := fun h => nq (by simp [h])
  rw [pow_two, padicValInt.mul ne ne] at vq
  exact ⟨ne, by omega⟩

theorem circulation_exact {p : ℕ} [Fact p.Prime] {L U e err : ℤ}
    (Ln : L ≠ 0) (Udepth : padicValInt p U = padicValInt p (2:ℤ))
    (balance : 2*L = U*e+err)
    (error : (p:ℤ)^(padicValInt p (2*L)+1) ∣ err) :
    e ≠ 0 ∧ padicValInt p e = padicValInt p L := by
  have h : (p:ℤ)^(padicValInt p (2*L)+1) ∣ 2*L-U*e := by simpa [balance] using error
  have nz : 2*L ≠ 0 := mul_ne_zero (by decide) Ln
  obtain ⟨pn, depth⟩ := exact_order_of_congr nz rfl h
  have un : U ≠ 0 := fun eq => pn (by simp [eq])
  have en : e ≠ 0 := fun eq => pn (by simp [eq])
  rw [padicValInt.mul un en, padicValInt.mul (by decide : (2:ℤ) ≠ 0) Ln, Udepth] at depth
  exact ⟨en, by omega⟩

theorem two_cube_complements :
    ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x^3+y^3 ≠ 1 := by decide +kernel

theorem three_cube_complements :
    ∀ x y : ZMod 9, x^3 ≠ 0 → y^3 ≠ 0 → x^3+y^3 ≠ 1 := by decide +kernel

theorem three_units_not_zero :
    ∀ a b c : ZMod 9, a^3 ≠ 0 → b^3 ≠ 0 → c^3 ≠ 0 →
      a^3+b^3+c^3 ≠ 0 := by decide +kernel

theorem real_gap_near_max {A B C U : ℝ} (a0 : 0 ≤ A) (b0 : 0 ≤ B) (c0 : 0 ≤ C)
    (aU : A ≤ U) (bU : B ≤ U) (cU : C ≤ U) :
    2*((A-B)^2+(A-C)^2+(B-C)^2) ≤ 3*(3*U^2+(A+B-C)^2-4*A*B) := by
  have h : (A+B+C)^2 ≤ (3*U)^2 := by gcongr; linarith
  nlinarith only [h]

#print axioms chart_of_sums
#print axioms profile
#print axioms split_test
#print axioms packet_pattern
#print axioms six_pattern_depth
#print axioms permutation_depth_profile
#print axioms circulation_error_depth
#print axioms half_gap_exact
#print axioms circulation_exact
#print axioms two_cube_complements
#print axioms three_cube_complements
#print axioms three_units_not_zero
#print axioms real_gap_near_max

end OMA.SemiMagicCubes.WholeSquareLineDefectProfiles
