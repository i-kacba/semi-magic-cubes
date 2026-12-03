import WholeSquareMarkedUniformCount
import WholeSquareMarkedUniformHeight
import WholeSquareProjectiveUniform

/-! Reconstruction, finite duplication estimates, and the two-point fiber
of the Abel map on the symmetric square of a genus-two curve. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedUniformAmplification
open scoped BigOperators
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
abbrev I := Fin 3

theorem primitive_scale {g h : Grid ℤ} (hg : g∈candidates) (hh : h∈candidates)
    {d e : ℚ} (dn : d≠0) (en : e≠0)
    (phys : ∀ i j,(g i j:ℚ)/d=(h i j:ℚ)/e) : g=h := by
  apply normalize_inj hg hh
  funext i j
  have gp : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  have hp : (h 0 0:ℚ)≠0 := by exact_mod_cast (hh.1.2.1 0 0).ne'
  have s (k l : I) := (div_eq_div_iff dn en).mp (phys k l)
  apply (div_eq_div_iff gp hp).mpr
  apply (mul_left_injective₀ en)
  linear_combination (h 0 0:ℚ)*(s i j)-(h i j:ℚ)*(s 0 0)

/-- The factor 1/6 is one half (the elliptic normalization) times
the geometric series 1/4+1/16+... . -/
theorem finite_duplication (a : ℕ → ℝ) (D : ℝ)
    (step : ∀ s, |a (s+1)-4*a s|≤D) (n : ℕ) :
    |a n-(4:ℝ)^n*a 0|≤D*((4:ℝ)^n-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [abs_le] at ih ⊢
    have e := abs_le.mp (step n)
    rw [pow_succ]
    constructor <;> linarith [ih.1,ih.2,e.1,e.2]

theorem doubling_limit (a : ℕ → ℝ) {D H : ℝ} (pos : 0≤D)
    (step : ∀ s, |a (s+1)-4*a s|≤D)
    (limit : Filter.Tendsto (fun n : ℕ => a n/(2*4^n)) Filter.atTop (nhds H)) :
    |H-a 0/2|≤D/6 := by
  apply le_of_tendsto' ((limit.sub tendsto_const_nhds).abs)
  intro n
  have p : 0<(4:ℝ)^n := by positivity
  have e := finite_duplication a D step n
  rw [show a n/(2*4^n)-a 0/2=(a n-4^n*a 0)/(2*4^n) by field_simp,abs_div,
    abs_of_pos (by positivity : 0<(2:ℝ)*4^n),div_le_iff₀ (by positivity)]
  linarith

theorem conjugate_start {F : Type*} [Field F] {t u h k : F}
    (eq : t*(t+h)=u^3*(t+k)) (nk : t+k≠0) :
    u^3-h-t= -k*(t+h)/(t+k) := by
  apply (eq_div_iff nk).mpr
  linear_combination -eq

/-- Riemann--Roch on an actual genus-two curve supplies the input:
two linearly equivalent effective pairs either agree or both belong to
the hyperelliptic pencil. -/
theorem positive_sum_free {C J : Type*} [AddCommGroup J] (f : C → J) (ι : C → C)
    (O : C) (zero : f O=0)
    (RR : ∀ a b c d, f a+f b=f c+f d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ (a=ι b ∧ c=ι d))
    {P Q R : C} (po : P≠O) (qo : Q≠O) (rb : R≠ι O) : f P+f Q≠f R := by
  intro h
  have hd : f P+f Q=f R+f O := by rw [zero,add_zero,h]
  rcases RR _ _ _ _ hd with h|h|h
  · exact qo h.2
  · exact po h.1
  · exact rb h.2

theorem doubling_points {C J : Type*} [AddCommGroup J] (f : C → J) (ι : C → C)
    (O : C) (zero : f O=0)
    (RR : ∀ a b c d, f a+f b=f c+f d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ (a=ι b ∧ c=ι d))
    (pencil : ∀ x,f (ι x)+f x=f (ι O)) (P : C) :
    (∃ Q, f P+f P=f Q) ↔ P=O ∨ P=ι P := by
  constructor
  · rintro ⟨Q,h⟩
    have hd : f P+f P=f Q+f O := by rw [zero,add_zero,h]
    rcases RR _ _ _ _ hd with h|h|h
    · exact Or.inl h.2
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (rfl|h)
    · exact ⟨P,by simp [zero]⟩
    · exact ⟨ι O,by simpa only [←h] using pencil P⟩

theorem six_weights (w : Fin 6 → ℕ) : (∏ i,w i)≤∑ i,(w i)^6 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  calc
    _ ≤ ∏ _j : Fin 6,w i := Finset.prod_le_prod' (fun j hj => hi j hj)
    _ = (w i)^6 := by simp
    _ ≤ _ := Finset.single_le_sum (fun j _ => Nat.zero_le ((w j)^6)) (Finset.mem_univ i)

/-- The rank bound has been eliminated in favor of the number of primes
of the actual integer gap product. -/
theorem prime_count {B r w T : ℕ} (support : r≤4*w) (cap : T≤B*2^r) :
    T^2≤B^2*256^w := by
  calc
    T^2 ≤ (B*2^(4*w))^2 := by
      apply Nat.pow_le_pow_left
      exact cap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) support))
    _ = B^2*(2^(4*2))^w := by rw [mul_pow]; congr 1; simp only [←pow_mul]; congr 1; ring
    _ = _ := by norm_num

/-- Split the actual prime divisors at a fixed integer threshold.  Each
large prime pays for one factor of the threshold from the integer itself. -/
theorem prime_weight_cutoff {q n : ℕ} (qn : 1≤q) (nn : 0<n) :
    q^n.primeFactors.card≤q^q*n := by
  let S := n.primeFactors.filter (fun p => p<q)
  let L := n.primeFactors.filter (fun p => ¬p<q)
  have size : S.card+L.card=n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not _
  have small : S.card≤q := by
    have sub : S⊆Finset.range q := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card sub
  have large : q^L.card≤n := by
    calc
      _ = ∏ _p ∈ L,q := by simp
      _ ≤ ∏ p ∈ L,p := Finset.prod_le_prod' (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      _ ≤ n := Nat.le_of_dvd nn ((Finset.prod_dvd_prod_of_subset L n.primeFactors id
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  rw [←size,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right qn small) large

/-- A per-model subpower bound on all completions.  Its constant for
each integer exponent is explicit, uniform in the line and in its rank. -/
theorem line_count_power {B N W X : ℕ} (m : ℕ) (nw : 0<W)
    (size : W≤X^9) (model : N≤B^2*256^W.primeFactors.card) :
    N^m≤(B^2*256^(256^m))^m*X^9 := by
  let q : ℕ := 256^m
  have one : 1 ≤ q := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (256 : ℕ)) m)
  have comm (e : ℕ) : ((256:ℕ)^e)^m=q^e := by
    unfold q
    rw [←pow_mul,←pow_mul,Nat.mul_comm e m]
  calc
    _ ≤ (B^2*256^W.primeFactors.card)^m := Nat.pow_le_pow_left model _
    _ = (B^2)^m*q^W.primeFactors.card := by rw [mul_pow,comm]
    _ ≤ (B^2)^m*(q^q*W) := Nat.mul_le_mul_left _ (prime_weight_cutoff one nw)
    _ ≤ (B^2)^m*(q^q*X^9) := by gcongr
    _ = _ := by rw [mul_pow,comm]; ac_rfl

/-- Taking the worst fiber is valid even when their supports differ and
each primitive grid admits more than one primitive marked line. -/
theorem all_grid_count_power {α : Type*} (lines : Finset α) (fiber : α → ℕ)
    (m B X N : ℕ) (number : lines.card≤6*X^3)
    (cover : N≤∑ a ∈ lines,fiber a)
    (line : ∀ a ∈ lines,(fiber a)^m≤(B^2*256^(256^m))^m*X^9)
    (hm : m ≠ 0) :
    N^m≤(6*X^3*(B^2*256^(256^m)))^m*X^9 := by
  classical
  by_cases ne : lines.Nonempty
  · obtain ⟨a,ha,top⟩ := Finset.exists_max_image lines fiber ne
    have total : N≤(6*X^3)*fiber a := calc
      _ ≤ ∑ j ∈ lines,fiber j := cover
      _ ≤ ∑ _j ∈ lines,fiber a := Finset.sum_le_sum top
      _ = lines.card*fiber a := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ number
    calc
      _ ≤ ((6*X^3)*fiber a)^m := Nat.pow_le_pow_left total _
      _ ≤ (6*X^3)^m*((B^2*256^(256^m))^m*X^9) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (line a ha)
      _ = _ := by rw [mul_pow (6*X^3) (B^2*256^(256^m))]; ac_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne] at cover
    simp at cover
    simp [cover,hm]

/-- Project the division hull of the entire cubic phase orbit onto one
sextic coordinate.  Its curve intersection has size at most 4B by YYZ,
and each point has at most 81 lifts on the joint curve. -/
theorem joint_fiber_count {D S : Type*} [Finite S] (p : D → S)
    [∀ s, Finite {x : D // p x=s}] (B : ℕ) (marks : Nat.card S≤4*B)
    (degree : ∀ s,Nat.card {x : D // p x=s}≤81) : Nat.card D≤324*B := by
  classical
  let _ := Fintype.ofFinite S
  calc
    Nat.card D = Nat.card ((s : S) × {x : D // p x=s}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv p).symm
    _ = ∑ s : S,Nat.card {x : D // p x=s} := Nat.card_sigma
    _ ≤ ∑ _s : S,81 := Finset.sum_le_sum (fun s _ => degree s)
    _ = Nat.card S*81 := by simp [Nat.card_eq_fintype_card]
    _ ≤ (4*B)*81 := Nat.mul_le_mul_right _ marks
    _ = _ := by ring

#print axioms joint_fiber_count
#print axioms prime_weight_cutoff
#print axioms line_count_power
#print axioms all_grid_count_power

#print axioms primitive_scale
#print axioms finite_duplication
#print axioms doubling_limit
#print axioms conjugate_start
#print axioms positive_sum_free
#print axioms doubling_points
#print axioms six_weights
#print axioms prime_count
end OMA.SemiMagicCubes.WholeSquareMarkedUniformAmplification
