import WitnessQuotientSection
import WitnessCommonProduct

/-! Exact adjacent secants of the corner family modulo transposition. -/

namespace OMA.WitnessAdjacentQuotientSecants

open OMA.WitnessQuotientSection (M)
open OMA.WitnessCommonProduct (sqrt? sqrt_of_square)

def K (m : ℚ) : ℚ := m^3-1
def C (m : ℚ) : ℚ := m^3+2
def z0 (m : ℚ) : ℚ := -m*K m/2
def c1 (m : ℚ) : ℚ := 3*m^2*K m*(2*C m^2-K m^2)/4
def c2 (m : ℚ) : ℚ := -3*m*K m^3/2
def c3 (m : ℚ) : ℚ := 18*m^3*C m^2+54*m^6-K m^3

theorem centered_form (m x : ℚ) :
    M (m/2+x) (m/2-x) 1 = z0 m^3+c1 m*x+c2 m*x^2+c3 m*x^3 := by
  simp only [M,z0,c1,c2,c3,C,K]
  ring

def slope (m h : ℚ) : ℚ := h*c1 m/(3*z0 m^2)

def A (m h : ℚ) : ℚ := slope m h^3-c3 m
def B (m h : ℚ) : ℚ := 3*z0 m*slope m h^2-c2 m
def F (m h : ℚ) : ℚ := 3*z0 m^2*slope m h-c1 m

def discriminant (m h : ℚ) : ℚ := B m h^2-4*A m h*F m h

theorem secant_factor (m h x : ℚ) :
    (z0 m+slope m h*x)^3-M (m/2+x) (m/2-x) 1 =
      x*(A m h*x^2+B m h*x+F m h) := by
  rw [centered_form]
  simp only [A,B,F]
  ring

theorem rectangle_discriminant (m x : ℚ) :
    3*(4*((m/2+x)^3+(m/2-x)^3)-1)=3*(m^3-1)+36*m*x^2 := by ring

def FibreLabel (m n : ℕ) : Prop :=
  9 ≤ n ∧ n ≤ 20 ∧ 0 < m ∧ m < n ∧ 7*n ≤ 10*m ∧ 5*m ≤ 4*n ∧ m.Coprime n

instance (m n : ℕ) : Decidable (FibreLabel m n) := by unfold FibreLabel; infer_instance

def fibreLabels : List (ℕ × ℕ) :=
  ((List.range 21).flatMap fun n => (List.range 21).map (·,n)).filter
    (fun p => decide (FibreLabel p.1 p.2))

theorem fibre_exact (m n : ℕ) : (m,n)∈fibreLabels ↔ FibreLabel m n := by
  unfold fibreLabels
  rw [List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    exact ⟨List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by unfold FibreLabel at h; omega),
      List.mem_map.mpr ⟨m,List.mem_range.mpr (by unfold FibreLabel at h; omega),rfl⟩⟩,
      decide_eq_true h⟩

def SlopeLabel (m : ℤ) (n : ℕ) : Prop :=
  m.natAbs ≤ 8 ∧ 0 < n ∧ n ≤ 8 ∧ m.natAbs.Coprime n ∧ m ≠ (n:ℤ)

instance (m : ℤ) (n : ℕ) : Decidable (SlopeLabel m n) := by unfold SlopeLabel; infer_instance

def signedNumerators : List ℤ := (List.range 17).map (fun n : ℕ => (n:ℤ)-8)

theorem signed_mem (m : ℤ) (h : m.natAbs≤8) : m∈signedNumerators := by
  apply List.mem_map.mpr
  exact ⟨(m+8).toNat,List.mem_range.mpr (by omega),by omega⟩

def slopeLabels : List (ℤ × ℕ) :=
  ((List.range 9).flatMap fun n => signedNumerators.map (·,n)).filter
    (fun p => decide (SlopeLabel p.1 p.2))

theorem slope_exact (m : ℤ) (n : ℕ) : (m,n)∈slopeLabels ↔ SlopeLabel m n := by
  unfold slopeLabels
  rw [List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    exact ⟨List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by unfold SlopeLabel at h; omega),
      List.mem_map.mpr ⟨m,signed_mem m h.1,rfl⟩⟩,decide_eq_true h⟩

def mu (p : ℕ × ℕ) : ℚ := p.1/p.2
def ratio (p : ℤ × ℕ) : ℚ := p.1/p.2

def tested (p : ℕ × ℕ) (q : ℤ × ℕ) : Bool :=
  decide (A (mu p) (ratio q) ≠ 0) && (sqrt? (discriminant (mu p) (ratio q))).isNone

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : fibreLabels.length=11 ∧ slopeLabels.length=86 ∧
    fibreLabels.all (fun p => slopeLabels.all (tested p))=true := by
  decide +kernel

theorem only_section (p : ℕ × ℕ) (q : ℤ × ℕ)
    (hp : FibreLabel p.1 p.2) (hq : SlopeLabel q.1 q.2) {x : ℚ}
    (hx : (z0 (mu p)+slope (mu p) (ratio q)*x)^3=M (mu p/2+x) (mu p/2-x) 1) :
    x=0 := by
  have verify := List.all_eq_true.mp (List.all_eq_true.mp checked.2.2 p
    ((fibre_exact p.1 p.2).mpr hp)) q ((slope_exact q.1 q.2).mpr hq)
  by_contra h0
  set m := mu p
  set h := ratio q
  have eq := secant_factor m h x
  rw [hx,sub_self] at eq
  have root := (mul_eq_zero.mp eq.symm).resolve_left h0
  have ident : (2*A m h*x+B m h)^2=discriminant m h := by
    unfold discriminant
    linear_combination 4*A m h*root
  have square : |2*A m h*x+B m h|^2=discriminant m h := by rw [sq_abs,ident]
  have lift := sqrt_of_square (abs_nonneg (2*A m h*x+B m h))
  rw [square] at lift
  have fail := (Bool.and_eq_true_iff.mp verify).2
  change (sqrt? (discriminant m h)).isNone=true at fail
  simp [lift] at fail

theorem no_lift (p : ℕ × ℕ) (q : ℤ × ℕ)
    (hp : FibreLabel p.1 p.2) (hq : SlopeLabel q.1 q.2) {x : ℚ}
    (hx : (z0 (mu p)+slope (mu p) (ratio q)*x)^3=M (mu p/2+x) (mu p/2-x) 1) :
    ¬ ∃ d : ℚ, d^2=3*(4*((mu p/2+x)^3+(mu p/2-x)^3)-1) := by
  have e := only_section p q hp hq hx
  have hn : (0:ℚ)<p.2 := by
    have : 0 < p.2 := by unfold FibreLabel at hp; omega
    exact_mod_cast this
  have hm : (0:ℚ) < mu p := by
    apply div_pos _ hn
    have : 0 < p.1 := by unfold FibreLabel at hp; omega
    exact_mod_cast this
  have hm1 : mu p < 1 := by
    apply (div_lt_iff₀ hn).mpr
    simp only [one_mul]
    have : p.1 < p.2 := hp.2.2.2.1
    exact_mod_cast this
  have hc : mu p^3 < 1 := by
    simpa using pow_lt_pow_left₀ hm1 hm.le (by decide : (3:ℕ)≠0)
  rw [rectangle_discriminant,e]
  rintro ⟨d,hd⟩
  nlinarith [sq_nonneg d]

theorem control :
    discriminant (7/9) (1/2)=1311648625031344894009665173/89454001122846724130064 ∧
    0 < discriminant (7/9) (1/2) ∧ sqrt? (discriminant (7/9) (1/2))=none := by
  decide +kernel

end OMA.WitnessAdjacentQuotientSecants

#print axioms OMA.WitnessAdjacentQuotientSecants.centered_form
#print axioms OMA.WitnessAdjacentQuotientSecants.fibre_exact
#print axioms OMA.WitnessAdjacentQuotientSecants.slope_exact
#print axioms OMA.WitnessAdjacentQuotientSecants.checked
#print axioms OMA.WitnessAdjacentQuotientSecants.only_section
#print axioms OMA.WitnessAdjacentQuotientSecants.no_lift
#print axioms OMA.WitnessAdjacentQuotientSecants.control
