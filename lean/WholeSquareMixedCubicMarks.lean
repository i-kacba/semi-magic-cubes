import WholeSquareTwistCouplingBounds

/-! Completing three marked corners in the table of products of axial gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicMarks

abbrev I := Fin 3
abbrev Flags := I → I → Bool

def count (f : Flags) : ℕ := ∑ i, ∑ j, (f i j).toNat

def reach (f : Flags) (i j : I) : Bool :=
  f i j || decide (∃ k l : I, f i l = true ∧ f k l = true ∧ f k j = true)

def band (f : Flags) := (∃ i, ∀ j, f i j = true) ∨ ∃ j, ∀ i, f i j = true

def blockAndPoint (f : Flags) := ∃ i j : I, ∀ k l, f k l = true ↔ (k=i ↔ l=j)

private abbrev Triple := Bool × Bool × Bool
private def row (t : Triple) : I → Bool := ![t.1,t.2.1,t.2.2]
private def table (a b c : Triple) : Flags := ![row a,row b,row c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tables : ∀ a b c : Triple, 5 ≤ count (table a b c) →
    band (reach (table a b c)) ∨ (count (table a b c)=5 ∧ blockAndPoint (table a b c)) := by
  unfold band blockAndPoint
  decide +kernel

/-- Among at least five marked products, one rectangle completion gives a
complete band unless the marks form exactly a 2 by 2 block and its opposite cell. -/
theorem five_marks (f : Flags) (h : 5 ≤ count f) :
    band (reach f) ∨ (count f=5 ∧ blockAndPoint f) := by
  let t (i : I) : Triple := (f i 0,f i 1,f i 2)
  have e : table (t 0) (t 1) (t 2)=f := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [e] using tables (t 0) (t 1) (t 2) (e ▸ h)

def menu (S : Set ℚ) : Set ℚ :=
  S ∪ (fun t : ℚ × ℚ × ℚ => t.1*t.2.2/t.2.1) '' (S ×ˢ (S ×ˢ S))

theorem menu_finite {S : Set ℚ} (hs : S.Finite) : (menu S).Finite :=
  hs.union ((hs.prod (hs.prod hs)).image _)

def represented (S : Set ℚ) (x : ℚ) := ∃ c ∈ S, ∃ t : ℚ, t≠0 ∧ x=c*t^3

theorem reach_represents {S : Set ℚ} {v h : I → ℚ} (vp : ∀ i, 0<v i) (hp : ∀ j, 0<h j)
    {f : Flags} (marks : ∀ i j, f i j=true → represented S (v i*h j)) :
    ∀ i j, reach f i j=true → represented (menu S) (v i*h j) := by
  intro i j hit
  by_cases old : f i j=true
  · obtain ⟨c,cs,t,tn,eq⟩ := marks _ _ old
    exact ⟨c,Or.inl cs,t,tn,eq⟩
  have more : ∃ k l : I, f i l=true ∧ f k l=true ∧ f k j=true := by
    simpa [reach, Bool.eq_false_iff.mpr old] using hit
  obtain ⟨k,l,il,kl,kj⟩ := more
  obtain ⟨a,ha,x,xn,ex⟩ := marks _ _ il
  obtain ⟨b,hb,y,yn,ey⟩ := marks _ _ kl
  obtain ⟨c,hc,z,zn,ez⟩ := marks _ _ kj
  have bn : b≠0 := by
    intro e
    rw [e,zero_mul] at ey
    exact (mul_pos (vp k) (hp l)).ne' ey
  refine ⟨a*c/b,Or.inr ⟨(a,b,c),⟨ha,hb,hc⟩,rfl⟩,x*z/y,div_ne_zero (mul_ne_zero xn zn) yn,?_⟩
  rw [div_pow,mul_pow,div_mul_div_comm,eq_div_iff (mul_ne_zero bn (pow_ne_zero _ yn))]
  calc
    v i*h j*(b*y^3) = (v i*h l)*(v k*h j) := by rw [←ey]; ring
    _ = _ := by rw [ex,ez]; ring

/-- The gap values and their prime supports can vary across the family. Only
the initial finite menu of cubic classes is shared by all instances. -/
theorem covered_band {S : Set ℚ} {v h : I → ℚ} (vp : ∀ i, 0<v i) (hp : ∀ j, 0<h j)
    {f : Flags} (marks : ∀ i j, f i j=true → represented S (v i*h j))
    (many : 5 ≤ count f) :
    (∃ i, ∀ j, represented (menu S) (v i*h j)) ∨
    (∃ j, ∀ i, represented (menu S) (v i*h j)) ∨ (count f=5 ∧ blockAndPoint f) := by
  have rep := reach_represents vp hp marks
  rcases five_marks f many with (⟨i,r⟩|⟨j,c⟩)|ex
  · exact Or.inl ⟨i,fun j => rep i j (r j)⟩
  · exact Or.inr (Or.inl ⟨j,fun i => rep i j (c i)⟩)
  · exact Or.inr (Or.inr ex)

/-- The exceptional incidence pattern is closed under the rectangle rule. -/
theorem exceptional_example : let f : Flags := fun i j => decide (i=0 ↔ j=0)
    count f=5 ∧ blockAndPoint f ∧ ¬band (reach f) := by
  unfold blockAndPoint band
  decide +kernel

#print axioms exceptional_example
#print axioms five_marks
#print axioms menu_finite
#print axioms reach_represents
#print axioms covered_band
end OMA.SemiMagicCubes.WholeSquareMixedCubicMarks
