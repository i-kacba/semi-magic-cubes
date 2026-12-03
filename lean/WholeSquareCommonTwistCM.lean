import Mathlib

/-! Signed pushforward of the two flex fibres on a CM elliptic line.
The source is one finite kernel (translated to the origin). -/
namespace OMA.SemiMagicCubes.WholeSquareCommonTwistCM

open scoped Classical
variable {F G : Type*} [AddCommGroup F] [Fintype F] [AddCommGroup G]

noncomputable def imageSet (b : F →+ G) : Finset G := Finset.univ.image b
noncomputable def count (b : F →+ G) (u : G) : ℕ :=
  (Finset.univ.filter fun p => b p = u).card

theorem mem_image (b : F →+ G) (u : G) : u ∈ imageSet b ↔ ∃ x, b x = u := by
  simp [imageSet]

theorem count_move (b : F →+ G) (u : G) (v : F) : count b (u+b v)=count b u := by
  unfold count
  apply Finset.card_bij (fun p _ => p-v)
  · intro p hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
    rw [map_sub,hp,add_sub_cancel_right]
  · intro p _ q _ h
    exact sub_left_inj.mp h
  · intro q hq
    refine ⟨q+v,?_,add_sub_cancel_right q v⟩
    simpa using Finset.mem_filter.mp hq |>.2

theorem count_values (b : F →+ G) (u : G) :
    count b u=0 ∨ count b u=count b 0 := by
  by_cases h : ∃ v, b v=u
  · obtain ⟨v,rfl⟩ := h
    exact Or.inr (by simpa using count_move b 0 v)
  · left
    simp [count,not_exists.mp h]

theorem count_total (b : F →+ G) : (imageSet b).card * count b 0 = Fintype.card F := by
  have split := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=imageSet b)
    (f:=fun x : F => b x) (fun x _ => (mem_image b _).2 ⟨x,rfl⟩)
  symm
  rw [← Finset.card_univ,split]
  calc _ = ∑ _u ∈ imageSet b, count b 0 := by
            apply Finset.sum_congr rfl
            intro u hu
            obtain ⟨v,rfl⟩ := (mem_image b u).1 hu
            simpa [count] using count_move b 0 v
       _ = _ := by simp

/-- A nonzero stable image with fewer than four points is the flex subgroup.
The other possibility contains the entire orbit of a nonfixed point and zero. -/
theorem small_image (b : F →+ G) (rho : G →+ G) (S : G)
    (period : ∀ x, rho (rho (rho x))=x)
    (fixed : ∀ x, rho x=x → x=0 ∨ x=S ∨ x= -S)
    (stable : ∀ x ∈ imageSet b, rho x ∈ imageSet b)
    (nonzero : ∃ x ∈ imageSet b, x≠0) :
    4 ≤ (imageSet b).card ∨ S ∈ imageSet b := by
  obtain ⟨x,hx,xn⟩ := nonzero
  by_cases eq : rho x=x
  · right
    rcases fixed x eq with h|rfl|rfl
    · exact (xn h).elim
    · exact hx
    · obtain ⟨v,hv⟩ := (mem_image b _).1 hx
      exact (mem_image b _).2 ⟨-v,by rw [map_neg,hv,neg_neg]⟩
  · left
    have inj : Function.Injective rho := fun u v h => by
      simpa only [period] using congrArg (fun z => rho (rho z)) h
    have hn : rho x≠0 := fun h => xn (inj (h.trans (map_zero rho).symm))
    have hnn : rho (rho x)≠0 := fun h => hn (inj (h.trans (map_zero rho).symm))
    have hx2 : rho (rho x)≠x := fun h => eq ((congrArg rho h).symm.trans (period x))
    have h21 : rho (rho x)≠rho x := fun h => eq (inj h)
    have sub : ({0,x,rho x,rho (rho x)} : Finset G) ⊆ imageSet b := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact (mem_image b _).2 ⟨0,map_zero b⟩
      · exact hx
      · exact stable _ hx
      · exact stable _ (stable _ hx)
    have sz := Finset.card_le_card sub
    simpa [xn.symm,hn.symm,hnn.symm,Ne.symm eq,hx2.symm,h21.symm] using sz

theorem signed_quarter (b : F →+ G) (rho : G →+ G) (S u v : G)
    (period : ∀ x, rho (rho (rho x))=x)
    (fixed : ∀ x, rho x=x → x=0 ∨ x=S ∨ x= -S)
    (stable : ∀ x ∈ imageSet b, rho x ∈ imageSet b)
    (nonzero : ∃ x ∈ imageSet b, x≠0)
    (flex : u-v=S ∨ u-v= -S) :
    4*|(count b u : ℤ)-count b v| ≤ Fintype.card F := by
  rcases small_image b rho S period fixed stable nonzero with big | small
  · have total := count_total b
    have bound := Nat.mul_le_mul_right (count b 0) big
    rw [total] at bound
    have bd : 4*(count b 0 : ℤ) ≤ Fintype.card F := by exact_mod_cast bound
    rcases count_values b u with h|h <;> rcases count_values b v with k|k <;> simp [h,k] <;> exact_mod_cast bd
  · obtain ⟨z,hz⟩ := (mem_image b _).1 small
    have eq : count b u=count b v := by
      rcases flex with e|e
      · rw [show u=v+b z by rw [hz,add_comm]; exact sub_eq_iff_eq_add.mp e, count_move]
      · rw [show u=v+b (-z) by rw [map_neg,hz,add_comm]; exact sub_eq_iff_eq_add.mp e, count_move]
    rw [eq]; simp

/-- One nonzero integral edge imbalance costs a full fibre; three other
signed edges with quarter-fibre bounds cannot cancel it. -/
theorem four_balance {M z a b c : ℤ} (pos : 0<M)
    (ha : 4*|a|≤M) (hb : 4*|b|≤M) (hc : 4*|c|≤M)
    (sum : M*z+a+b+c=0) : z=0 := by
  have alo := neg_le_abs a
  have blo := neg_le_abs b
  have clo := neg_le_abs c
  have ahi := le_abs_self a
  have bhi := le_abs_self b
  have chi := le_abs_self c
  by_cases hp : 0<z
  · have prod : M≤M*z := by nlinarith only [mul_nonneg pos.le (show 0≤z-1 by omega)]
    omega
  · by_contra hn
    have prod : M*z≤ -M := by nlinarith only [mul_nonneg pos.le (show 0≤ -z-1 by omega)]
    omega

#print axioms mem_image
#print axioms count_move
#print axioms count_values
#print axioms count_total
#print axioms small_image
#print axioms signed_quarter
#print axioms four_balance
end OMA.SemiMagicCubes.WholeSquareCommonTwistCM
