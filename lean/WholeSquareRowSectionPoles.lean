import RowUnitFiniteness

/-! The exact three-section equation for a fixed semimagic row, and the
finite pole-balance obstruction on real elliptic directions. -/
namespace OMA.SemiMagicCubes.WholeSquareRowSectionPoles

open scoped BigOperators

abbrev I := Fin 3

def level (a : I → ℚ) : ℚ := ∑ j, (a j)^3

def threeRows (a u v : I → ℚ) : I → I → ℚ := ![a,u,v]

theorem row_completion (a u v : I → ℚ) :
    ((∀ i, level (threeRows a u v i)=level a) ∧
      (∀ j, (∑ i, (threeRows a u v i j)^3)=level a)) ↔
    (∀ j, (u j)^3+(v j)^3=level a-(a j)^3) ∧ level u=level a := by
  constructor
  · intro h
    refine ⟨fun j => ?_,h.1 1⟩
    have e := h.2 j
    rw [Fin.sum_univ_three] at e
    change (a j)^3+(u j)^3+(v j)^3=level a at e
    linarith only [e]
  · rintro ⟨h,hu⟩
    have hv : level v=level a := by
      change (∑ j, (u j)^3)=level a at hu
      change (∑ j, (v j)^3)=level a
      rw [Fin.sum_univ_three] at hu ⊢
      have h₀ := h 0
      have h₁ := h 1
      have h₂ := h 2
      have e : level a=(a 0)^3+(a 1)^3+(a 2)^3 := Fin.sum_univ_three _
      linarith only [hu,h₀,h₁,h₂,e]
    refine ⟨fun i => ?_,fun j => ?_⟩
    · fin_cases i
      · rfl
      · exact hu
      · exact hv
    · rw [Fin.sum_univ_three]
      change (a j)^3+(u j)^3+(v j)^3=level a
      linarith only [h j]

/-- The three complementary section levels are distinct and obey strict
triangle inequalities on every positive distinct row. -/
theorem section_levels {a : I → ℚ} (pos : ∀ i, 0<a i) (inj : Function.Injective a) :
    let s (i : I) := level a-(a i)^3
    Function.Injective s ∧ 0<s 0 ∧ 0<s 1 ∧ 0<s 2 ∧
      s 0<s 1+s 2 ∧ s 1<s 0+s 2 ∧ s 2<s 0+s 1 := by
  dsimp only
  have h₀ : 0 < (a 0)^3 := pow_pos (pos 0) 3
  have h₁ : 0 < (a 1)^3 := pow_pos (pos 1) 3
  have h₂ : 0 < (a 2)^3 := pow_pos (pos 2) 3
  have e : level a=(a 0)^3+(a 1)^3+(a 2)^3 := Fin.sum_univ_three _
  refine ⟨fun p q h => ?_,?_,?_,?_,?_,?_,?_⟩
  · apply inj
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    linarith only [h]
  all_goals linarith only [h₀,h₁,h₂,e]

/-- The rational completions of one labelled original row. -/
def completions (a : I → ℚ) : Set (I → I → ℚ) :=
  {g | g 0=a ∧ (∀ i, level (g i)=level a) ∧ (∀ j, (∑ i, (g i j)^3)=level a)}

def normalized (g : I → I → ℤ) (i j : I) : ℚ := (g i j:ℚ)/(g 0 0:ℚ)

theorem normalized_unique {g h : I → I → ℤ}
    (gp : PrimitiveRoots.Primitive g) (hp : PrimitiveRoots.Primitive h)
    (gz : 0 < g 0 0) (hz : 0 < h 0 0) (eq : normalized g=normalized h) :
    g=h := by
  apply RowUnitFiniteness.eq_of_proportional gp hp gz hz
  intro i j
  have gz' : (g 0 0:ℚ)≠0 := by exact_mod_cast gz.ne'
  have hz' : (h 0 0:ℚ)≠0 := by exact_mod_cast hz.ne'
  have e := congrFun (congrFun eq i) j
  change (g i j:ℚ)/(g 0 0:ℚ)=(h i j:ℚ)/(h 0 0:ℚ) at e
  have mul := (div_eq_div_iff gz' hz').mp e
  exact_mod_cast (by simpa only [mul_comm] using mul :
    (h 0 0:ℚ)*(g i j:ℚ)=(g 0 0:ℚ)*(h i j:ℚ))

/-- The finiteness of the rational fixed-row fibres transfers any finite
menu of normalized first rows to primitive grids. -/
theorem finite_from_row_menu {menu : Set (I → ℚ)} (hf : menu.Finite)
    (fibres : ∀ a ∈ menu, (completions a).Finite) :
    {g : I → I → ℤ | PrimitiveRoots.Primitive g ∧ 0 < g 0 0 ∧
      (∃ t : ℚ, (∀ i, level (fun j => (g i j:ℚ))=t) ∧
        (∀ j, (∑ i, (g i j:ℚ)^3)=t)) ∧ (normalized g 0) ∈ menu}.Finite := by
  apply Set.Finite.of_injOn (f:=normalized) (ht:=hf.biUnion fibres)
  · rintro g ⟨_,_,⟨t,rows,cols⟩,mem⟩
    let a := normalized g 0
    have e₀ : (∑ j, (g 0 j:ℚ)^3)=t := rows 0
    refine Set.mem_iUnion₂.mpr ⟨a,mem,rfl,?_,?_⟩
    · intro i
      have ei : (∑ j, (g i j:ℚ)^3)=t := rows i
      simp only [a,level,normalized,div_pow,←Finset.sum_div,ei,e₀]
    · intro j
      simp only [a,level,normalized,div_pow,←Finset.sum_div,cols j,e₀]
  · intro g hg h hh eq
    exact normalized_unique hg.1 hh.1 hg.2.1 hh.2.1 eq

section Balance

variable {α : Type*} [DecidableEq α]

def poleMass (A : Finset α) (a : ℝ) : ℝ := abs a * ((max 1 A.card : ℕ):ℝ)^3

def poleSum (A B C : Finset α) (a b c : ℝ) (x : α) : ℝ :=
  (if x∈A then a else 0)+(if x∈B then b else 0)+(if x∈C then c else 0)

private theorem abs_triangle_obstruction {a b c : ℝ} (sum : a+b+c=0)
    (ab : abs a < abs b+abs c) (bc : abs b < abs a+abs c) (ca : abs c < abs a+abs b) : False := by
  rcases le_total 0 a with ha|ha <;>
    rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc <;>
    simp only [abs_of_nonneg,abs_of_nonpos,ha,hb,hc] at ab bc ca <;> linarith

private theorem abs_pair {a b : ℝ} (h : a+b=0) : abs a=abs b := by
  rw [show a = -b by linarith,abs_neg]

private theorem disjoint_balance {A B C : Finset α} {a b c : ℝ}
    (az : a≠0) (bz : b≠0) (cz : c≠0)
    (ab : poleMass A a≠poleMass B b) (ac : poleMass A a≠poleMass C c)
    (bc : poleMass B b≠poleMass C c)
    (active : A.Nonempty ∨ B.Nonempty ∨ C.Nonempty)
    (dAB : Disjoint A B)
    (dac : A.Nonempty → A⊆C → A.card∣C.card)
    (dbc : B.Nonempty → B⊆C → B.card∣C.card)
    (bal : ∀ x, poleSum A B C a b c x=0) : False := by
  have hac : A⊆C := by
    intro x hA
    by_contra hC
    have hB : x∉B := fun hb => Finset.disjoint_left.mp dAB hA hb
    exact az (by simpa [poleSum,hA,hB,hC] using bal x)
  have hbc : B⊆C := by
    intro x hB
    by_contra hC
    have hA : x∉A := fun ha => Finset.disjoint_left.mp dAB ha hB
    exact bz (by simpa [poleSum,hA,hB,hC] using bal x)
  have union : C=A∪B := by
    ext x
    rw [Finset.mem_union]
    constructor
    · intro hC
      by_contra! h
      exact cz (by simpa [poleSum,h.1,h.2,hC] using bal x)
    · exact fun h => h.elim (fun h => hac h) (fun h => hbc h)
  have sumA (x : α) (hx : x∈A) : a+c=0 := by
    have hn : x∉B := fun h => Finset.disjoint_left.mp dAB hx h
    simpa [poleSum,hx,hn,hac hx] using bal x
  have sumB (x : α) (hx : x∈B) : b+c=0 := by
    have hn : x∉A := fun h => Finset.disjoint_left.mp dAB h hx
    simpa [poleSum,hx,hn,hbc hx] using bal x
  by_cases ha : A.Nonempty
  · obtain ⟨x,hx⟩ := ha
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy⟩ := hb
      have sizes : C.card=A.card+B.card := by
        rw [union,Finset.card_union_of_disjoint dAB]
      have da := dac ⟨x,hx⟩ hac
      have db := dbc ⟨y,hy⟩ hbc
      rw [sizes] at da db
      have dab : A.card∣B.card := by
        simpa [Nat.add_comm] using Nat.dvd_sub da (dvd_refl A.card)
      have dba : B.card∣A.card := by
        simpa using Nat.dvd_sub db (dvd_refl B.card)
      have eq : A.card=B.card := Nat.dvd_antisymm dab dba
      exact ab (by simp only [poleMass,eq,show a=b by linarith only [sumA x hx,sumB y hy]])
    · have eq : C=A := by simp [union,Finset.not_nonempty_iff_eq_empty.mp hb]
      exact ac (by simp only [poleMass,eq,abs_pair (sumA x hx)])
  · have eq : C=B := by simp [union,Finset.not_nonempty_iff_eq_empty.mp ha]
    have hb : B.Nonempty := by
      rcases active with h|h|h
      · exact (ha h).elim
      · exact h
      · rwa [eq] at h
    obtain ⟨y,hy⟩ := hb
    exact bc (by simp only [poleMass,eq,abs_pair (sumB y hy)])

set_option maxHeartbeats 1000000 in
/-- Three translated cyclic pole fibres cannot cancel with distinct
positive section masses satisfying strict triangle inequalities. Inclusion
of pole fibres is used only through the divisibility of their sizes. -/
theorem no_pole_balance {A B C : Finset α} {a b c : ℝ}
    (az : a≠0) (bz : b≠0) (cz : c≠0)
    (ab : poleMass A a≠poleMass B b) (ac : poleMass A a≠poleMass C c)
    (bc : poleMass B b≠poleMass C c)
    (triA : poleMass A a<poleMass B b+poleMass C c)
    (triB : poleMass B b<poleMass A a+poleMass C c)
    (triC : poleMass C c<poleMass A a+poleMass B b)
    (active : A.Nonempty ∨ B.Nonempty ∨ C.Nonempty)
    (dab : A.Nonempty → A⊆B → A.card∣B.card)
    (dac : A.Nonempty → A⊆C → A.card∣C.card)
    (dba : B.Nonempty → B⊆A → B.card∣A.card)
    (dbc : B.Nonempty → B⊆C → B.card∣C.card)
    (dca : C.Nonempty → C⊆A → C.card∣A.card)
    (dcb : C.Nonempty → C⊆B → C.card∣B.card) :
    ¬∀ x, poleSum A B C a b c x=0 := by
  intro bal
  by_cases triple : ∃ x, x∈A ∧ x∈B ∧ x∈C
  · obtain ⟨x,xa,xb,xc⟩ := triple
    have sum : a+b+c=0 := by simpa [poleSum,xa,xb,xc] using bal x
    have mem (y : α) : (y∈A ↔ y∈B) ∧ (y∈B ↔ y∈C) := by
      have e := bal y
      by_cases ya : y∈A <;> by_cases yb : y∈B <;> by_cases yc : y∈C <;>
        simp [poleSum,ya,yb,yc] at e ⊢
      all_goals first
        | exact az (by linarith only [e,sum])
        | exact bz (by linarith only [e,sum])
        | exact cz (by linarith only [e,sum])
    have eAB : A=B := Finset.ext fun y => (mem y).1
    have eBC : B=C := Finset.ext fun y => (mem y).2
    rw [eAB,eBC] at triA triB triC
    simp only [poleMass,←add_mul] at triA triB triC
    have positive : 0<((max 1 C.card : ℕ):ℝ)^3 := by positivity
    exact abs_triangle_obstruction sum (lt_of_mul_lt_mul_right triA positive.le)
      (lt_of_mul_lt_mul_right triB positive.le) (lt_of_mul_lt_mul_right triC positive.le)
  · by_cases sAB : Disjoint A B
    · exact disjoint_balance az bz cz ab ac bc active sAB dac dbc bal
    by_cases sAC : Disjoint A C
    · have move : A.Nonempty ∨ C.Nonempty ∨ B.Nonempty := by
        rcases active with hA|hB|hC
        · exact Or.inl hA
        · exact Or.inr (Or.inr hB)
        · exact Or.inr (Or.inl hC)
      apply disjoint_balance az cz bz ac ab bc.symm move sAC dab dcb
      intro x
      simpa only [poleSum,add_comm,add_assoc,add_left_comm] using bal x
    by_cases sBC : Disjoint B C
    · have move : B.Nonempty ∨ C.Nonempty ∨ A.Nonempty := by
        rcases active with hA|hB|hC
        · exact Or.inr (Or.inr hA)
        · exact Or.inl hB
        · exact Or.inr (Or.inl hC)
      apply disjoint_balance bz cz az bc ab.symm ac.symm move sBC dba dca
      intro x
      simpa only [poleSum,add_comm,add_assoc,add_left_comm] using bal x
    obtain ⟨x,xA,xB⟩ := Finset.not_disjoint_iff.mp sAB
    obtain ⟨y,yA,yC⟩ := Finset.not_disjoint_iff.mp sAC
    obtain ⟨z,zB,zC⟩ := Finset.not_disjoint_iff.mp sBC
    have xC : x∉C := fun h => triple ⟨x,xA,xB,h⟩
    have yB : y∉B := fun h => triple ⟨y,yA,h,yC⟩
    have zA : z∉A := fun h => triple ⟨z,h,zB,zC⟩
    have s₁ : a+b=0 := by simpa [poleSum,xA,xB,xC] using bal x
    have s₂ : a+c=0 := by simpa [poleSum,yA,yB,yC] using bal y
    have s₃ : b+c=0 := by simpa [poleSum,zA,zB,zC] using bal z
    exact az (by linarith only [s₁,s₂,s₃])

end Balance

#print axioms row_completion
#print axioms section_levels
#print axioms normalized_unique
#print axioms finite_from_row_menu
#print axioms no_pole_balance

end OMA.SemiMagicCubes.WholeSquareRowSectionPoles
