import WholeSquareArrangementMovingCubics
import WholeSquareArrangementCubicStationary

/-! Rational direction menus from integer annihilators of three cubic rays. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open WholeSquareArrangementConics (Cell Box boxes bit)
open WholeSquareArrangementMovingCubics (sumPair diffPair)

abbrev Vec := ℤ × ℤ × ℤ × ℤ

inductive Ray where
  | blank
  | mixed (label : ℕ)
  | pure (a b : ℤ)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def mixedLabels : List ℕ := [2,3,4,12,7,14,6]

def coeff : Ray → Vec
  | .blank => (0,0,0,0)
  | .mixed n =>
    let c := WholeSquareArrangementCubicStationary.coeff n
    (c 0,c 1,c 2,c 3)
  | .pure a b => (a^3,3*a^2*b,3*a*b^2,b^3)

def dot (u v : Vec) : ℤ :=
  u.1*v.1+u.2.1*v.2.1+u.2.2.1*v.2.2.1+u.2.2.2*v.2.2.2

def normalised (a b : ℤ) : Prop :=
  (a=0 ∧ b=1) ∨ (0<a ∧ Int.gcd a b=1)

instance (a b : ℤ) : Decidable (normalised a b) := inferInstanceAs (Decidable (_ ∨ _))

def edge (a b c d : ℤ) : ℤ := if d ≠ 0 then d else if c ≠ 0 then c else if b ≠ 0 then b else a

private theorem divides_edge {a b A B C D : ℤ} (ha : a≠0) (co : IsCoprime a b)
    (h : A*a^3+B*a^2*b+C*a*b^2+D*b^3=0) :
    a ∣ edge A B C D := by
  unfold edge
  split_ifs with hd hc hb
  · apply (co.pow_right (n:=3)).dvd_of_dvd_mul_right
    exact ⟨-(A*a^2+B*a*b+C*b^2),by linear_combination h⟩
  · have eD := not_not.mp hd
    have eq : a*(A*a^2+B*a*b+C*b^2)=0 := by linear_combination h-b^3*eD
    apply (co.pow_right (n:=2)).dvd_of_dvd_mul_right
    exact ⟨-(A*a+B*b),by linear_combination (mul_eq_zero.mp eq).resolve_left ha⟩
  · have eD := not_not.mp hd
    have eC := not_not.mp hc
    have eq : a^2*(A*a+B*b)=0 := by linear_combination h-b^3*eD-a*b^2*eC
    apply co.dvd_of_dvd_mul_right
    exact ⟨-A,by linear_combination (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ ha)⟩
  · have eD := not_not.mp hd
    have eC := not_not.mp hc
    have eB := not_not.mp hb
    have eq : A*a^3=0 := by linear_combination h-b^3*eD-a*b^2*eC-a^2*b*eB
    rw [(mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ ha)]
    exact dvd_zero _

private theorem edge_ne_zero {A B C D : ℤ} (h : (A,B,C,D) ≠ (0,0,0,0)) :
    edge A B C D ≠ 0 := by
  unfold edge
  split_ifs with hd hc hb
  · exact hd
  · exact hc
  · exact hb
  · intro hn
    exact h (by simp [hn,not_not.mp hb,not_not.mp hc,not_not.mp hd])

private theorem abs_le_of_divides {a b : ℤ} (hn : b ≠ 0) (h : a ∣ b) :
    a.natAbs ≤ b.natAbs := by
  obtain ⟨k,rfl⟩ := h
  have hnk : k ≠ 0 := fun h => hn (by simp [h])
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hnk)

def trailing (u : Vec) : ℕ :=
  (edge u.1 (3*u.2.1) (3*u.2.2.1) u.2.2.2).natAbs
def leading (u : Vec) : ℕ :=
  (edge u.2.2.2 (3*u.2.2.1) (3*u.2.1) u.1).natAbs

/-- Numerator and denominator of a non-axis rational zero are bounded by the
first and last nonzero coefficients after the zero factors are removed. -/
theorem root_bounds {u : Vec} (un : u ≠ (0,0,0,0)) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (co : Int.gcd a b = 1)
    (h : dot u (coeff (.pure a b))=0) :
    a.natAbs ≤ trailing u ∧ b.natAbs ≤ leading u := by
  rcases u with ⟨A,B,C,D⟩
  have h₁ : A*a^3+(3*B)*a^2*b+(3*C)*a*b^2+D*b^3=0 := by
    unfold dot coeff at h
    linear_combination h
  have h₂ : D*b^3+(3*C)*b^2*a+(3*B)*b*a^2+A*a^3=0 := by
    linear_combination h₁
  have hco := Int.isCoprime_iff_gcd_eq_one.mpr co
  constructor
  · apply abs_le_of_divides _ (divides_edge ha hco h₁)
    apply edge_ne_zero
    simpa [Prod.mk.injEq, mul_eq_zero] using un
  · apply abs_le_of_divides _ (divides_edge hb hco.symm h₂)
    apply edge_ne_zero
    simpa [Prod.mk.injEq, mul_eq_zero, and_comm, and_left_comm] using un

def candidates (u : Vec) : List Ray :=
  [.pure 0 1,.pure 1 0] ++ (List.range (trailing u+1)).flatMap fun (a : ℕ) =>
    ((List.range (2*leading u+1)).filterMap fun (j : ℕ) =>
      let b := (j:ℤ) - (leading u:ℤ)
      if a ≠ 0 ∧ b ≠ 0 ∧ Int.gcd (a:ℤ) b=1 then some (.pure (a:ℤ) b) else none)

theorem root_mem_candidates {u : Vec} (un : u ≠ (0,0,0,0)) {a b : ℤ}
    (norm : normalised a b) (h : dot u (coeff (.pure a b))=0) :
    Ray.pure a b ∈ candidates u := by
  rcases norm with ⟨rfl,rfl⟩|⟨ap,co⟩
  · simp [candidates]
  by_cases bz : b=0
  · subst b
    have a1 : a=1 := by
      have h : a.natAbs=1 := by simpa using co
      omega
    subst a
    simp [candidates]
  · obtain ⟨al,bl⟩ := root_bounds un ap.ne' bz co h
    rw [candidates,List.mem_append]
    right
    apply List.mem_flatMap.mpr
    have aRange : a.toNat < trailing u+1 := by omega
    refine ⟨a.toNat,List.mem_range.mpr aRange,?_⟩
    apply List.mem_filterMap.mpr
    let j := (b+(leading u:ℤ)).toNat
    have eq : (j:ℤ)-(leading u:ℤ)=b := by dsimp [j]; omega
    have jRange : j < 2*leading u+1 := by dsimp [j]; omega
    refine ⟨j,List.mem_range.mpr jRange,?_⟩
    have ea : (a.toNat:ℤ)=a := by omega
    have ne : a.toNat≠0 := by omega
    simp [eq,ea,ne,bz,co]

abbrev Triple := Ray × Ray × Ray
abbrev Step := Cell × Cell × Cell × Cell

structure MenuRecord where
  key : Triple
  normals : List Vec
  options : List Ray

abbrev MenuBuckets := List (List MenuRecord)

def rayHash : Ray → ℕ
  | .blank => 0
  | .mixed n => n
  | .pure a b => 15+11*a.natAbs+5*b.natAbs+(if b<0 then 1 else 0)

def keyHash (k : Triple) : ℕ :=
  (7*rayHash k.1 + 13*rayHash k.2.1 + 23*rayHash k.2.2)%64

structure Schedule where
  mask : ℕ
  mixedOrder : List Cell
  pureSteps : List Step

def menuCheck (r : MenuRecord) : Bool :=
  match r.normals with
  | [] => false
  | u :: us =>
    u != (0,0,0,0) &&
      (u::us).all (fun n => dot n (coeff r.key.1) == 0 &&
        dot n (coeff r.key.2.1) == 0 && dot n (coeff r.key.2.2) == 0) &&
      r.options == ((candidates u).filter fun x =>
        (u::us).all fun n => dot n (coeff x) == 0)

theorem menu_complete {r : MenuRecord} (ok : menuCheck r)
    {a b : ℤ} (norm : normalised a b)
    (h : ∀ n ∈ r.normals, dot n (coeff (.pure a b))=0) :
    Ray.pure a b ∈ r.options := by
  cases hn : r.normals with
  | nil => simp [menuCheck,hn] at ok
  | cons u us =>
    rw [menuCheck,hn,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [eq_of_beq ok.2]
    apply List.mem_filter.mpr
    refine ⟨root_mem_candidates (by simpa using ok.1.1) norm (h _ (by simp [hn])),?_⟩
    exact List.all_eq_true.mpr (fun n hn' => beq_iff_eq.mpr (h n (by simpa only [hn] using hn')))

theorem menu_annihilates {r : MenuRecord} (ok : menuCheck r) {n : Vec}
    (hn : n ∈ r.normals) :
    dot n (coeff r.key.1)=0 ∧ dot n (coeff r.key.2.1)=0 ∧ dot n (coeff r.key.2.2)=0 := by
  cases eq : r.normals with
  | nil => simp [eq] at hn
  | cons u us =>
    rw [menuCheck,eq,Bool.and_eq_true,Bool.and_eq_true] at ok
    have h := List.all_eq_true.mp ok.1.2 n (by simpa only [eq] using hn)
    simpa [Bool.and_eq_true, and_assoc] using h

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
