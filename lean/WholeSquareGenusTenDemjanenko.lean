import WholeSquareGenusTenCharacters

/-! CM menus, arithmetic controls, and the rank gate for the genus-ten quotients. -/
namespace OMA.SemiMagicCubes.WholeSquareGenusTen

open CubeProgressions WholeSquareShiftCurve

private theorem dvd27_cases {x : ℕ} (h : x ∣ 27) : x=1 ∨ x=3 ∨ x=9 ∨ x=27 := by
  have h' : x ∣ (3 : ℕ)^3 := by norm_num; exact h
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h'
  interval_cases j <;> norm_num

/-- The integrality gate for the middle-denominator elliptic curve.
Here `m/n` is the larger-to-smaller gap ratio. -/
theorem integral_j_middle_menu {m n : ℕ} (hnm : n < m) (cop : n.Coprime m)
    (integral : n*(m-n)^3 ∣ 27*m*(8*n+m)^3) :
    ((m=2 ∨ m=4 ∨ m=10 ∨ m=28) ∧ n=1) ∨
    (m=4 ∧ n=3) ∨ (m=10 ∧ n=9) ∨ (m=28 ∧ n=27) := by
  have N : n ∣ 27*m*(8*n+m)^3 := (dvd_mul_right n _).trans integral
  have x : n.Coprime (8*n+m) := by
    rw [add_comm]; exact (Nat.coprime_add_mul_right_right _ _ _).mpr cop
  have nd : n ∣ 27 := cop.dvd_of_dvd_mul_right ((x.pow_right 3).dvd_of_dvd_mul_right N)
  let d := m-n
  have dd : d^3 ∣ 27*m*(8*n+m)^3 := (dvd_mul_left (d^3) n).trans integral
  have dm : d.Coprime m := (Nat.coprime_self_sub_left hnm.le).mpr cop
  have dn : d.Coprime n := (Nat.coprime_sub_self_left hnm.le).mpr cop.symm
  have dp : d^3 ∣ (3*(8*n+m))^3 := by
    rw [mul_pow, show (3 : ℕ)^3=27 by decide]
    apply (dm.pow_left 3).dvd_of_dvd_mul_left
    simpa [mul_assoc,mul_left_comm,mul_comm] using dd
  have ds := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp dp
  have md : n+d=m := Nat.add_sub_of_le hnm.le
  have e : 3*(8*n+m) = 27*n+3*d := by omega
  rw [e] at ds
  have dn27 : d ∣ 27*n := by
    simpa using Nat.dvd_sub ds (dvd_mul_left d 3)
  have d27 : d ∣ 27 := dn.dvd_of_dvd_mul_right dn27
  have either : n=1 ∨ d=1 := by
    by_contra! h
    have h₃n : 3 ∣ n := by
      rcases dvd27_cases nd with e | e | e | e <;> rw [e] <;> simp_all
    have h₃d : 3 ∣ d := by
      rcases dvd27_cases d27 with e | e | e | e <;> rw [e] <;> simp_all
    have v := Nat.dvd_gcd h₃d h₃n
    rw [dn.gcd_eq_one] at v
    omega
  rcases either with h | h
  · left
    refine ⟨?_,h⟩
    rcases dvd27_cases d27 with e | e | e | e <;> omega
  · rcases dvd27_cases nd with e | e | e | e <;> omega

private def rationalSingularModuli : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
    16581375, -884736000, -147197952000, -262537412640768000}

private def jBelow (m n : ℕ) : ℚ :=
  -((27*m*(8*n+m)^3 : ℕ) : ℚ)/((n*(n-m)^3 : ℕ) : ℚ)

private def jAbove (m n : ℕ) : ℚ :=
  (27*m*(8*n+m)^3 : ℕ)/((n*(m-n)^3 : ℕ) : ℚ)

/-- The external CM list and integrality are explicit inputs. -/
theorem cm_extreme_ratio {m n : ℕ} (hm : 0 < m) (hmn : m < n) (cop : n.Coprime m)
    (integral : n*(n-m)^3 ∣ 27*m*(8*n+m)^3) (cm : jBelow m n ∈ rationalSingularModuli) :
    m=8 ∧ n=9 := by
  rcases integral_j_menu hm hmn cop integral with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [jBelow,rationalSingularModuli] at cm
  all_goals norm_num

/-- For the middle denominator, the lone possible CM ratio has equally spaced
cube values and is already excluded on positive rows. -/
theorem cm_middle_ratio {m n : ℕ} (hnm : n < m) (cop : n.Coprime m)
    (integral : n*(m-n)^3 ∣ 27*m*(8*n+m)^3) (cm : jAbove m n ∈ rationalSingularModuli) :
    m=2 ∧ n=1 := by
  rcases integral_j_middle_menu hnm cop integral with ⟨rfl | rfl | rfl | rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [jAbove,rationalSingularModuli] at cm
  all_goals norm_num

private def controlParams : Fin 4 → ℚ := ![152551,8727992,8575441,152551*8727992*8575441]

private def v3 (p : ℕ) (q : ℚ) : ZMod 3 := padicValRat p q

private def signatures (a : ℚ) : ZMod 3 × ZMod 3 × ZMod 3 := (v3 13 a, v3 19 a, v3 31 a)

private theorem control_signatures : Function.Injective (signatures ∘ controlParams) := by
  decide +kernel

private theorem v3_eq {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : CubeValue (a/b)) : v3 p a = v3 p b := by
  obtain ⟨r, hr⟩ := h
  have e : padicValRat p a-padicValRat p b = 3*padicValRat p r := by
    rw [← padicValRat.div ha hb, ← hr, padicValRat.pow]
    norm_num
  have E := congrArg (fun z : ℤ => (z : ZMod 3)) e
  simpa only [v3, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, show (3 : ZMod 3)=0 by decide,
    zero_mul, sub_eq_zero] using E

/-- The existing two-row control has none of the six possible class collisions. -/
theorem two_row_control_distinct_classes {i j : Fin 4} (eq : CubeValue (controlParams i/controlParams j)) : i=j := by
  have unit : ∀ l, controlParams l ≠ 0 := by decide +kernel
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply control_signatures
  exact Prod.ext (v3_eq (unit i) (unit j) eq)
    (Prod.ext (v3_eq (unit i) (unit j) eq) (v3_eq (unit i) (unit j) eq))

/-- Once evaluation at marked points is injective, the usual rank-smaller-than-maps
hypothesis is impossible. Injectivity from distinct Galois modules is external. -/
theorem evaluation_rank_gate {M V : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ev : M →ₗ[ℚ] V)
    (inj : Function.Injective ev) : Module.finrank ℚ M ≤ Module.finrank ℚ V :=
  LinearMap.finrank_le_finrank_of_injective inj

/-- One of `k+1` combinations of the same two marked classes has nonzero
projection in every one of `k` factors where at least one mark is nonzero. -/
theorem common_marked_combination {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] (a b : ∀ i, V i)
    (nonzero : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ t : Fin (Fintype.card ι+1), ∀ i, a i + (t.val : ℚ) • b i ≠ 0 := by
  classical
  by_contra! h
  choose bad miss using h
  have inj : Function.Injective bad := by
    intro s t e
    have hs := miss s
    have ht := miss t
    rw [← e] at ht
    have diff : ((s.val : ℚ)-(t.val : ℚ)) • b (bad s) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_left_cancel (hs.trans ht.symm))
    have hb : b (bad s) ≠ 0 := by
      intro z
      have az : a (bad s) = 0 := by simpa [z] using hs
      exact (nonzero (bad s)).elim (fun h => h az) (fun h => h z)
    have same := sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_right hb)
    apply Fin.ext
    exact_mod_cast same
  have card := Fintype.card_le_of_injective bad inj
  rw [Fintype.card_fin] at card
  omega

/-- The good-five rank floors leave five extra rank units before the
quadratic Chabauty threshold for a genus-ten Jacobian of rational NS rank seven.
The genus, NS rank, and Chabauty criterion are external. -/
theorem quadratic_chabauty_budget (e : Fin 4 → ℕ) (g : Fin 3 → ℕ)
    (he : ∀ i, 1 ≤ e i) (hg : ∀ i, 2 ≤ g i) :
    ((∑ i,e i)+(∑ i,g i) < 10+7-1) ↔
    (∑ i, (e i-1))+(∑ i, (g i-2)) ≤ 5 := by
  have E : (∑ i,e i) = (∑ i, (e i-1))+4 := by
    calc
      _ = ∑ i, ((e i-1)+1) := Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (he i)).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  have G : (∑ i,g i) = (∑ i, (g i-2))+6 := by
    calc
      _ = ∑ i, ((g i-2)+2) := Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hg i)).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [E,G]
  omega

/-- A genus-four pair with both ranks at least two passes its rank gate
exactly when both are two, for rational NS rank two. -/
theorem pair_quadratic_chabauty_gate {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    r+s<4+2-1 ↔ r=2 ∧ s=2 := by omega

#print axioms quadratic_chabauty_budget
#print axioms pair_quadratic_chabauty_gate
#print axioms common_marked_combination
#print axioms integral_j_middle_menu
#print axioms cm_extreme_ratio
#print axioms cm_middle_ratio
#print axioms two_row_control_distinct_classes
#print axioms evaluation_rank_gate

end OMA.SemiMagicCubes.WholeSquareGenusTen
