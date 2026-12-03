import RowPrimePatternControl
import WholeSquareJointReciprocityReduction

/-! A common additive pivot makes the two given offset triples locally
cubical at any sufficiently large inert prime. -/
namespace OMA.SemiMagicCubes.WholeSquareAxisPairingLocal

/-- Every pair of integral offset triples has a pivot residue admitting
nine unit cube roots over an inert local field. -/
theorem inert_pivot {p : ℕ} [Fact p.Prime] (large : 9<p) (inert : p%3=2)
    (u v : Fin 3 → ℤ) :
    ∃ b : ℤ, ∀ b' : ℤ, (b' : ZMod p)=b →
      ∃ g : Fin 3 → Fin 3 → ℤ_[p], ∀ i j,
        g i j^3=((b'+u i+v j : ℤ):ℤ_[p]) ∧ PadicInt.toZMod (g i j)≠0 := by
  let bad := Finset.univ.image (fun z : Fin 3 × Fin 3 => -((u z.1:ZMod p)+v z.2))
  have size : bad.card≤9 := (Finset.card_image_le).trans (by simp [Fintype.card_prod])
  have existsGood : ∃ t : ZMod p, t∉bad := by
    by_contra! h
    have e : bad=Finset.univ := Finset.eq_univ_of_forall h
    rw [e,Finset.card_univ,ZMod.card] at size
    omega
  obtain ⟨t,ht⟩ := existsGood
  refine ⟨(t.val : ℤ),?_⟩
  intro b' b_eq
  have elem (i j : Fin 3) : (((b'+u i+v j : ℤ):ZMod p))≠0 := by
    intro eq
    push_cast at eq
    rw [b_eq] at eq
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at eq
    apply ht
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
    change -((u i:ZMod p)+v j)=t
    linear_combination -eq
  have three : (3:ZMod p)≠0 := by
    intro z
    exact (by omega : ¬p≤3) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp z))
  have root (i j : Fin 3) : ∃ r : ℤ_[p],
      r^3=((b'+u i+v j : ℤ):ℤ_[p]) ∧ PadicInt.toZMod r≠0 := by
    let m : ℤ := b'+u i+v j
    obtain ⟨a,ha⟩ := (WholeSquareJointReciprocity.inert_cubing inert).2 (m:ZMod p)
    change a^3=(m:ZMod p) at ha
    have a0 : a≠0 := by
      intro eq
      exact elem i j (show (m:ZMod p)=0 by simpa [eq] using ha.symm)
    let A : ℤ := a.val
    have Ac : (A:ZMod p)=a := by simp [A]
    have h3 : ((3*A^2:ℤ):ZMod p)≠0 := by
      push_cast
      rw [Ac]
      exact mul_ne_zero three (pow_ne_zero _ a0)
    have e : ((A^3-m:ℤ):ZMod p)=0 := by
      push_cast
      rw [Ac,ha,sub_self]
    obtain ⟨r,rr,red⟩ := RowPrimePatternControl.root_near h3 e
    exact ⟨r,rr,by rwa [red,Ac]⟩
  choose g eg using root
  exact ⟨g,eg⟩

#print axioms inert_pivot

end OMA.SemiMagicCubes.WholeSquareAxisPairingLocal
