import ResearchClaims

/-! Primitive gap triples and the common radical incidence budget for ordinary abc. -/
namespace OMA.SemiMagicCubes.WholeSquareABCBudget

open scoped BigOperators

theorem primitive_edge {A B D : ℕ} (pA : 0 < A) (eq : A^3+D=B^3) :
    let g := A.gcd B
    let a := A/g
    let b := B/g
    let d := D/g^3
    g^3 ∣ D ∧ a^3+d=b^3 ∧ a.Coprime b := by
  dsimp only
  let g := A.gcd B
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pA
  have ea : A/g*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have eb : B/g*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have cancel : (A/g)^3*g^3+D=(B/g)^3*g^3 := by
    rw [←Nat.mul_pow,←Nat.mul_pow,ea,eb,eq]
  have sub : D=(B/g)^3*g^3-(A/g)^3*g^3 := by omega
  have hD : g^3 ∣ D := by
    rw [sub]
    exact Nat.dvd_sub ⟨_,Nat.mul_comm ..⟩ ⟨_,Nat.mul_comm ..⟩
  refine ⟨hD,?_,Nat.gcd_div_gcd_div_gcd_of_pos_left pA⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos gp 3)
  rwa [Nat.add_mul,Nat.div_mul_cancel hD]

theorem primitive_sum {A B D : ℕ} (pA : 0 < A) (eq : A+B=D) :
    let g := A.gcd B
    let a := A/g
    let b := B/g
    let d := D/g
    g ∣ D ∧ a+b=d ∧ a.Coprime b ∧ a.Coprime d ∧ b.Coprime d := by
  dsimp only
  let g := A.gcd B
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pA
  have hA := Nat.gcd_dvd_left A B
  have hB := Nat.gcd_dvd_right A B
  have hD : g ∣ D := eq ▸ Nat.dvd_add hA hB
  have cp : (A/g).Coprime (B/g) := Nat.gcd_div_gcd_div_gcd_of_pos_left pA
  have s : A/g+B/g=D/g := by
    apply Nat.eq_of_mul_eq_mul_right gp
    rwa [Nat.add_mul,Nat.div_mul_cancel hA,Nat.div_mul_cancel hB,Nat.div_mul_cancel hD]
  refine ⟨hD,s,cp,?_,?_⟩
  · change (A/g).gcd (D/g)=1
    rw [←s,Nat.add_comm,Nat.gcd_add_self_right]
    exact cp
  · change (B/g).gcd (D/g)=1
    rw [←s,Nat.gcd_add_self_right]
    exact cp.symm

theorem primitive_edge_support {a b d : ℕ} (ap : a ≠ 0) (bp : b ≠ 0) (dp : d ≠ 0)
    (cp : a.Coprime b) (eq : a^3+d=b^3) :
    (a^3*d*b^3).primeFactors = a.primeFactors ∪ d.primeFactors ∪ b.primeFactors ∧
    Disjoint a.primeFactors d.primeFactors ∧
    Disjoint b.primeFactors d.primeFactors ∧
    Disjoint a.primeFactors b.primeFactors := by
  have cp' : (a^3).Coprime (b^3) := Nat.pow_gcd_pow_of_gcd_eq_one cp
  have ad : (a^3).Coprime d := by
    change (a^3).gcd d=1
    change (a^3).gcd (b^3)=1 at cp'
    rwa [←eq,Nat.add_comm,Nat.gcd_add_self_right] at cp'
  have bd : (b^3).Coprime d := by
    change (b^3).gcd d=1
    rw [←eq,Nat.gcd_add_self_left]
    exact ad
  refine ⟨?_,?_,?_,(Nat.disjoint_primeFactors ap bp).mpr cp⟩
  · rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero _ ap) dp) (pow_ne_zero _ bp),
      Nat.primeFactors_mul (pow_ne_zero _ ap) dp,
      Nat.primeFactors_pow _ (by decide : (3:ℕ) ≠ 0),
      Nat.primeFactors_pow _ (by decide : (3:ℕ) ≠ 0)]
  · simpa only [Nat.primeFactors_pow _ (by decide : (3:ℕ) ≠ 0)] using
      (Nat.disjoint_primeFactors (pow_ne_zero 3 ap) dp).mpr ad
  · simpa only [Nat.primeFactors_pow _ (by decide : (3:ℕ) ≠ 0)] using
      (Nat.disjoint_primeFactors (pow_ne_zero 3 bp) dp).mpr bd

/-- Bounding the three radicals by the integers themselves leaves an
inequality already forced by the integer cube gap. -/
theorem crude_edge_redundant {a b d : ℤ} (ap : 0 < a) (ab : a < b)
    (eq : a^3+d=b^3) : b^3 ≤ a*b*d := by
  have bp : 0 < b := ap.trans ab
  have ba : 1 ≤ b-a := by omega
  have f : d=(b-a)*(b^2+b*a+a^2) := by linear_combination eq
  have floor : b^2≤d := by
    rw [f]
    calc
      _ ≤ b^2+b*a+a^2 := by nlinarith only [mul_nonneg bp.le ap.le,sq_nonneg a]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) ba
  have dp : 0 ≤ d := (sq_nonneg b).trans floor
  calc
    b^3 = b*b^2 := by ring
    _ ≤ b*d := mul_le_mul_of_nonneg_left floor bp.le
    _ ≤ a*(b*d) := le_mul_of_one_le_left (mul_nonneg bp.le dp) (by omega)
    _ = _ := by ring

abbrev Cell := Fin 3 × Fin 3
abbrev Gap := Fin 2 × Fin 3
abbrev Reading := Gap × Fin 3
abbrev Tag := Cell ⊕ Gap

/-- Index the gap pairs as 01, 12, 02 on either axis. -/
def ends (i : Fin 3) : Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)] i

def cellAt (axis : Fin 2) (line step : Fin 3) : Cell :=
  if axis=0 then (line,step) else (step,line)

def pairTags (r : Reading) : Finset Tag :=
  {Sum.inl (cellAt r.1.1 r.2 (ends r.1.2).1),
   Sum.inl (cellAt r.1.1 r.2 (ends r.1.2).2),
   Sum.inr r.1}

def sumTags (a : Fin 2) : Finset Tag :=
  {Sum.inr (a,0),Sum.inr (a,1),Sum.inr (a,2)}

def occurrence (tag : Tag) : ℕ :=
  (Finset.univ.filter fun r : Reading => tag ∈ pairTags r).card +
  (Finset.univ.filter fun a : Fin 2 => tag ∈ sumTags a).card

/-- The eighteen readings and two sums count each common radical tag
four times with unit test weights. -/
theorem four_occurrences (t : Tag) : occurrence t=4 := by
  rcases t with ⟨i,j⟩|⟨a,j⟩
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases a <;> fin_cases j <;> decide

def profile (H : ℚ) : Tag → ℚ
  | Sum.inl _ => H
  | Sum.inr _ => 3*H

def mass (H : ℚ) (s : Finset Tag) : ℚ := ∑ t ∈ s, profile H t

theorem pair_mass (H : ℚ) (r : Reading) : mass H (pairTags r)=5*H := by
  rcases r with ⟨⟨a,j⟩,i⟩
  fin_cases a <;> fin_cases j <;>
    simp [pairTags,mass,profile,cellAt,ends,Finset.sum_insert,Finset.mem_insert] <;> ring

theorem sum_mass (H : ℚ) (a : Fin 2) : mass H (sumTags a)=9*H := by
  simp [sumTags,mass,profile,Finset.sum_insert,Finset.mem_insert]
  ring

/-- Any nonnegative combination of the twenty abc tests admits the
same recession profile, even counting the tags with their exact incidence. -/
theorem weighted_recession (p : Reading → ℚ) (s : Fin 2 → ℚ)
    (pp : ∀ i, 0 ≤ p i) (sp : ∀ i, 0 ≤ s i)
    {H θ : ℚ} (Hp : 0 ≤ H) (t : θ ≤ 1) :
    θ*(3*H*((∑ i, p i)+(∑ i, s i))) + H*(2*(∑ i, p i)+6*(∑ i, s i)) ≤
      (∑ i, p i*mass H (pairTags i)) + (∑ i, s i*mass H (sumTags i)) := by
  simp_rw [pair_mass,sum_mass,←Finset.sum_mul]
  have wp : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => pp i
  have ws : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => sp i
  have h : θ*(3*H*((∑ i, p i)+(∑ i, s i))) ≤ 1*(3*H*((∑ i, p i)+(∑ i, s i))) :=
    mul_le_mul_of_nonneg_right t (by positivity)
  linarith only [h]

#print axioms primitive_edge
#print axioms primitive_sum
#print axioms primitive_edge_support
#print axioms crude_edge_redundant
#print axioms four_occurrences
#print axioms pair_mass
#print axioms sum_mass
#print axioms weighted_recession

end OMA.SemiMagicCubes.WholeSquareABCBudget
