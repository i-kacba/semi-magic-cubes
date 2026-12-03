import CubeProgressions

/-! Finite and arithmetic certificates for the canonical-model argument. -/
namespace OMA.SemiMagicCubes.WholeSquareCanonicalRigidity

open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3
abbrev Opposite (p q : Cell) : Prop := p.1 ≠ q.1 ∧ p.2 ≠ q.2
abbrev Rook (p q : Cell) : Prop := p.1 = q.1 ∨ p.2 = q.2

/-- The projective base of the opposite-pair quadrics is the union of the
    coordinate row and column planes. This is the support implication. -/
theorem support_in_line (S : Finset Cell)
    (h : ∀ p ∈ S, ∀ q ∈ S, ¬ Opposite p q) :
    (∃ r, ∀ p ∈ S, p.1=r) ∨ (∃ c, ∀ p ∈ S, p.2=c) := by
  by_cases ex : ∃ a∈S, ∃ b∈S, a.1≠b.1
  · obtain ⟨a,ha,b,hb,ab⟩ := ex
    have same : a.2=b.2 := by
      by_contra unequal
      exact h a ha b hb ⟨ab,unequal⟩
    right
    refine ⟨a.2,fun q hq => ?_⟩
    by_contra different
    have ar : q.1=a.1 := by
      by_contra ar
      exact h q hq a ha ⟨ar,different⟩
    have br : q.1=b.1 := by
      by_contra br
      exact h q hq b hb ⟨br,fun e => different (e.trans same.symm)⟩
    exact ab (ar.symm.trans br)
  · left
    by_cases nonempty : S.Nonempty
    · obtain ⟨a,ha⟩ := nonempty
      refine ⟨a.1,fun q hq => ?_⟩
      by_contra different
      exact ex ⟨q,hq,a,ha,different⟩
    · exact ⟨0,fun _ hq => (nonempty ⟨_,hq⟩).elim⟩

theorem quadrics_count :
    (Finset.univ.filter fun p : Cell × Cell =>
      Opposite p.1 p.2 ∧
        3*p.1.1.val+p.1.2.val < 3*p.2.1.val+p.2.2.val).card=18 := by
  decide +kernel

theorem generator_at_row : ∀ (z : Cell) (r : Fin 3), z.1≠r → ∃ j : Fin 3, Opposite z (r,j) := by
  decide +kernel

theorem generator_at_column : ∀ (z : Cell) (c : Fin 3), z.2≠c → ∃ i : Fin 3, Opposite z (i,c) := by
  decide +kernel

/-- Every rook edge admits a common opposite neighbor after deletion of any cell. -/
theorem common_neighbor_survives : ∀ a b z : Cell, Rook a b →
    ∃ r : Cell, r≠z ∧ Opposite a r ∧ Opposite b r := by
  decide +kernel

theorem rook_path_survives : ∀ a b z : Cell, a≠z → b≠z →
    ∃ r : Cell, r≠z ∧ Rook a r ∧ Rook r b := by
  decide +kernel

/-- On the stratum with a given possible zero coordinate, the opposite-pair
    products recover every projective ratio among the remaining coordinates. -/
theorem products_recover_ratios {F : Type*} [Field F] {x y : Cell → F} (z : Cell) (c : F)
    (hx : ∀ p, p≠z → x p≠0) (hy : ∀ p, p≠z → y p≠0)
    (products : ∀ p q, Opposite p q → x p*x q=c*y p*y q) :
    ∀ a b, a≠z → b≠z → x a/x b=y a/y b := by
  have sameScale (a b : Cell) (ha : a≠z) (hb : b≠z) (h : Rook a b) : x a/y a=x b/y b := by
    obtain ⟨r,hr,ar,br⟩ := common_neighbor_survives a b z h
    apply (div_eq_div_iff (hy a ha) (hy b hb)).mpr
    apply mul_right_cancel₀ (hx r hr)
    linear_combination y b*products a r ar-y a*products b r br
  intro a b ha hb
  obtain ⟨r,hr,ar,rb⟩ := rook_path_survives a b z ha hb
  have eq := (sameScale a r ha hr ar).trans (sameScale r b hr hb rb)
  apply (div_eq_div_iff (hx b hb) (hy b hb)).mpr
  simpa only [mul_comm (y a) (x b)] using (div_eq_div_iff (hy a ha) (hy b hb)).mp eq

/-- Each nonzero additive direction uses at least one full row's worth of cells. -/
theorem additive_support_at_least_three {A : Type*} [AddCommGroup A] [DecidableEq A]
    (g : Fin 3 → Fin 3 → A)
    (additive : ∀ i j k l, g i j+g k l=g i l+g k j)
    (nonzero : ∃ i j, g i j≠0) :
    3 ≤ (Finset.univ.filter fun p : Cell => g p.1 p.2≠0).card := by
  let S := Finset.univ.filter fun p : Cell => g p.1 p.2≠0
  by_contra! few
  have emptyRow : ∃ i, ∀ j, g i j=0 := by
    by_contra! h
    choose col nz using h
    let f : Fin 3 → Cell := fun i => (i,col i)
    have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
    have sub : Finset.univ.image f ⊆ S := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz i⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj] at card
    have : 3≤S.card := by simpa using card
    exact (not_le_of_gt few) this
  obtain ⟨r,zero⟩ := emptyRow
  obtain ⟨i,j,nz⟩ := nonzero
  have same (k : Fin 3) : g i k=g i j := by
    simpa [zero] using additive i k r j
  let f : Fin 3 → Cell := fun k => (i,k)
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.snd e
  have sub : Finset.univ.image f ⊆ S := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f,same k] using nz⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at card
  have : 3≤S.card := by simpa using card
  exact (not_le_of_gt few) this

/-- Disjoint nonzero additive directions fit at most three times in nine cells. -/
theorem at_most_three_directions {I : Type*} [Fintype I] [DecidableEq I]
    (S : I → Finset Cell) (disjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (size : ∀ i, 3≤(S i).card) : Fintype.card I≤3 := by
  classical
  have hcard : (Finset.univ.biUnion S).card = ∑ i, (S i).card :=
    Finset.card_biUnion (fun i _ j _ e => disjoint e)
  have top : (Finset.univ.biUnion S).card≤9 := by
    simpa using Finset.card_le_univ (Finset.univ.biUnion S)
  have lower : (∑ _ : I, 3)≤∑ i, (S i).card := Finset.sum_le_sum (fun i _ => size i)
  have lower' : Fintype.card I * 3 ≤ ∑ i, (S i).card := by
    simpa [Finset.sum_const,nsmul_eq_mul] using lower
  have result : Fintype.card I * 3 ≤ 9 := lower'.trans (hcard ▸ top)
  omega

/-- The Khovanskii–Teissier inputs are hypotheses on four mixed intersection numbers. -/
theorem nonexceptional_canonical_degree (a b c d : ℕ) (ha : 2≤a) (hd : 1≤d)
    (hb : a^2*d≤b^3) (hc : a*d^2≤c^3) : 15≤a+3*b+3*c+d := by
  have lowerB : 4≤a^2*d := by
    calc 4 = (2:ℕ)^2*1 := by norm_num
      _ ≤ a^2*d := by gcongr
  have lowerC : 2≤a*d^2 := by
    calc 2 = (2:ℕ)*1^2 := by norm_num
      _ ≤ a*d^2 := by gcongr
  have hb' : 2≤b := by
    by_contra! n
    have one : b≤1 := by omega
    have up : b^3 ≤ (1:ℕ)^3 := by gcongr
    have bound : b^3 ≤ 1 := by simpa only [one_pow] using up
    exact (by decide : ¬ (4:ℕ)≤1) (lowerB.trans (hb.trans bound))
  have hc' : 2≤c := by
    by_contra! n
    have one : c≤1 := by omega
    have up : c^3 ≤ (1:ℕ)^3 := by gcongr
    have bound : c^3 ≤ 1 := by simpa only [one_pow] using up
    exact (by decide : ¬ (2:ℕ)≤1) (lowerC.trans (hc.trans bound))
  omega

theorem canonical_volume_arithmetic : (3:ℕ)^4 * 3^4 - 54*(3^2) = 6075 := by norm_num

def rectangle (i i' j j' : Fin 3) : Finset Cell := {(i,j),(i,j'),(i',j),(i',j')}

theorem rectangle_separates_cells : ∀ a b : Cell, a≠b → ∃ i i' j j' : Fin 3,
    i≠i' ∧ j≠j' ∧ a∈rectangle i i' j j' ∧ b∉rectangle i i' j j' := by
  decide +kernel

theorem rectangle_connects_cells : ∀ a b : Cell, ∃ i i' j j' : Fin 3,
    i≠i' ∧ j≠j' ∧ a∈rectangle i i' j j' ∧ b∈rectangle i i' j j' := by
  decide +kernel

/-- Matrix multipliers of a monomial action have one common absolute scale
    once each rectangular cubic is again a rectangular cubic up to scalar. -/
theorem common_absolute_scale (weights : Cell → ℚ) (nz : ∀ c, weights c≠0)
    (onRectangle : ∀ i i' j j', i≠i' → j≠j' → ∀ a b,
      a∈rectangle i i' j j' → b∈rectangle i i' j j' → |weights a|^3=|weights b|^3) :
    ∃ s : ℚ, 0<s ∧ ∀ c, weights c=s ∨ weights c= -s := by
  let base : Cell := (0,0)
  refine ⟨|weights base|,abs_pos.mpr (nz base),?_⟩
  intro c
  obtain ⟨i,i',j,j',hi,hj,mem,bmem⟩ := rectangle_connects_cells c base
  have cubes := onRectangle i i' j j' hi hj c base mem bmem
  have eq := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective cubes
  rcases le_total (weights c) 0 with neg|pos
  · right
    rw [abs_of_nonpos neg] at eq
    linarith
  · left
    rwa [abs_of_nonneg pos] at eq

/-- A signed cell permutation preserves the height of the primitive integral representative. -/
theorem height_of_signed_permutation (p : Equiv.Perm Cell) (u v : Cell → ℤ)
    (same : ∀ c, (v c).natAbs=(u (p c)).natAbs) :
    Finset.univ.sup (fun c => (v c).natAbs) = Finset.univ.sup (fun c => (u c).natAbs) := by
  apply le_antisymm <;> apply Finset.sup_le <;> intro c _
  · rw [same]
    exact Finset.le_sup (f := fun c => (u c).natAbs) (Finset.mem_univ (p c))
  · rw [← p.apply_symm_apply c, ← same]
    exact Finset.le_sup (f := fun c => (v c).natAbs) (Finset.mem_univ (p.symm c))

private def forms (k : ℚ) : Finset (List ℚ) :=
  Finset.univ.image fun c : Cell =>
    [1, if c.1=1 then k else 0, if c.1=2 then 1 else 0,
      if c.2=1 then k else 0, if c.2=2 then 1 else 0]

/-- The original and the half-step hyperplane arrangements overlap in four forms. -/
theorem halving_overlap : ((forms 1) ∩ forms (1/2)).card=4 ∧
    ((forms 1) ∪ forms (1/2)).card=14 := by
  decide +kernel

theorem correspondence_degree_arithmetic : (3:ℕ)^13=3^8*243 := by norm_num

/-- Halving a nonconstant positive gap at the fixed pivot cannot lift rationally. -/
theorem halving_no_rational_lift {x : ℚ} (pos : 0<x) (neq : x≠1) :
    ¬ CubeProgressions.CubeValue ((1+x^3)/2) := by
  rintro ⟨z,hz⟩
  have zpos : 0<z := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by
    norm_num only [zero_pow (by decide : (3:ℕ)≠0)]; linarith [pow_pos pos 3])
  have prog : (1:ℚ)^3+x^3=2*z^3 := by norm_num; linarith
  rcases CubeProgressions.rational_cube_progression.mp prog with e|e
  · exact neq (e.2.symm.trans e.1.symm)
  · exact zpos.ne' e.1

/-- A bounded additive change of logarithmic height cannot give a uniform
    strict power contraction along an unbounded set. -/
theorem bounded_change_height_cap {h h' C B θ : ℝ} (θl : θ<1)
    (change : h≤h'+C) (contract : h'≤θ*h+B) : h≤(B+C)/(1-θ) := by
  apply (le_div_iff₀ (sub_pos.mpr θl)).mpr
  linarith

#print axioms support_in_line
#print axioms quadrics_count
#print axioms generator_at_row
#print axioms generator_at_column
#print axioms common_neighbor_survives
#print axioms rook_path_survives
#print axioms products_recover_ratios
#print axioms additive_support_at_least_three
#print axioms at_most_three_directions
#print axioms nonexceptional_canonical_degree
#print axioms canonical_volume_arithmetic
#print axioms rectangle_separates_cells
#print axioms rectangle_connects_cells
#print axioms common_absolute_scale
#print axioms height_of_signed_permutation
#print axioms halving_overlap
#print axioms correspondence_degree_arithmetic
#print axioms halving_no_rational_lift
#print axioms bounded_change_height_cap

end OMA.SemiMagicCubes.WholeSquareCanonicalRigidity
