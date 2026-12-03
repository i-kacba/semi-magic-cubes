import Mathlib
import Mathlib.GroupTheory.IndexNSmul
import WholeSquareSexticLogGrid

/-! Exact Mordell–Weil index accounting for the two three-isogenies. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticIsogenyRankAudit

open scoped DirectSum

private theorem finite_index_nsmul (T : Type*) [AddCommGroup T] [Finite T] (n : ℕ) :
    (nsmulAddMonoidHom (α:=T) n).range.index = Nat.card (nsmulAddMonoidHom (α:=T) n).ker := by
  let m := nsmulAddMonoidHom (α:=T) n
  have x := AddSubgroup.card_mul_index m.range
  have y := AddSubgroup.card_mul_index m.ker
  rw [AddSubgroup.index_ker] at y
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=m.range))
    (x.trans (by rw [mul_comm]; exact y.symm))

private theorem ker_equiv_nsmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α:=A) n).ker =
      Nat.card (nsmulAddMonoidHom (α:=B) n).ker := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv fun a => by
    change n • a=0 ↔ n • e a=0
    rw [← map_nsmul, ← map_zero e, EmbeddingLike.apply_eq_iff_eq]

private theorem split_index_nsmul {F T : Type*} [AddCommGroup F] [AddCommGroup T]
    [Module.Free ℤ F] [Module.Finite ℤ F] [Module.IsTorsionFree ℤ F] [Finite T]
    {n : ℕ} (nn : n≠0) :
    (nsmulAddMonoidHom (α:=F×T) n).range.index =
      n ^ Module.finrank ℤ F * Nat.card (nsmulAddMonoidHom (α:=F×T) n).ker := by
  let f := nsmulAddMonoidHom (α:=F) n
  let t := nsmulAddMonoidHom (α:=T) n
  have link : nsmulAddMonoidHom (α:=F×T) n=f.prodMap t := rfl
  have fk : f.ker=⊥ :=
    f.ker_eq_bot (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree nn)
  have kc : Nat.card (f.prodMap t).ker=Nat.card t.ker := by
    rw [AddMonoidHom.ker_prodMap, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
      Nat.card_prod, fk, AddSubgroup.card_bot, one_mul]
  rw [link, kc, AddMonoidHom.range_prodMap, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul F n, finite_index_nsmul T n]

/-- In a finitely generated abelian group the correction is its actual
n-torsion cardinal, even when the group has higher prime-power torsion. -/
theorem nsmul_index {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] {n : ℕ}
    (nn : n≠0) :
    (nsmulAddMonoidHom (α:=A) n).range.index =
      n ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α:=A) n).ker := by
  let _ : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨r, I, fI, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let _ := fI
  let T := ⨁ i : I, ZMod (p i ^ k i)
  have z (i : I) : NeZero (p i ^ k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let F := Fin r → ℤ
  let e' : A ≃+ F×T :=
    e.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv.prodCongr (.refl T))
  have tf : Module.IsTorsion ℤ T := by
    intro x
    refine ⟨⟨(Nat.card T : ℤ), mem_nonZeroDivisors_of_ne_zero ?_⟩,?_⟩
    · exact_mod_cast (Nat.card_pos (α:=T)).ne'
    · change (Nat.card T : ℤ) • x=0
      simpa only [natCast_zsmul] using (card_nsmul_eq_zero' (x:=x))
  have rk : Module.finrank ℤ A = Module.finrank ℤ F := by
    have ret := LinearMap.rank_eq_of_surjective (f:=LinearMap.fst ℤ F T)
      (fun x => ⟨(x,0),rfl⟩)
    let eT := LinearEquiv.ofInjective (LinearMap.inr ℤ F T)
      (fun _ _ h => congrArg Prod.snd h)
    rw [LinearMap.ker_fst,eT.symm.rank_eq,tf.rank_eq_zero,add_zero] at ret
    exact e'.toIntLinearEquiv.finrank_eq.trans (congrArg Cardinal.toNat ret)
  have ix : (nsmulAddMonoidHom (α:=A) n).range.index =
      (nsmulAddMonoidHom (α:=F×T) n).range.index := by
    simpa only [AddEquiv.map_range_nsmulAddMonoidHom] using
      (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α:=A) n).range e').symm
  rw [ix, rk, ker_equiv_nsmul e' n]
  exact split_index_nsmul nn

/-- Composition accounts for both descent images. Injectivity is required
only for the dual map on rational points. -/
theorem isogeny_index {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (forward : A →+ B) (dual : B →+ A) (inj : Function.Injective dual)
    (comp : dual.comp forward=nsmulAddMonoidHom (α:=A) 3) :
    (nsmulAddMonoidHom (α:=A) 3).range.index = forward.range.index * dual.range.index := by
  rw [← comp, ← AddMonoidHom.map_range]
  exact AddSubgroup.index_map_of_injective forward.range inj

theorem rank_from_isogeny_indices {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (forward : A →+ B) (dual : B →+ A)
    (inj : Function.Injective dual) (comp : dual.comp forward=nsmulAddMonoidHom (α:=A) 3)
    (torsion : Nat.card (nsmulAddMonoidHom (α:=A) 3).ker=9)
    {d₁ d₂ : ℕ} (i₁ : forward.range.index ≤ 3^d₁) (i₂ : dual.range.index ≤ 3^d₂) :
    Module.finrank ℤ A+2≤d₁+d₂ := by
  have ix := isogeny_index forward dual inj comp
  rw [nsmul_index (by decide),torsion,show (9:ℕ)=3^2 by decide, ← pow_add] at ix
  have le : 3^(Module.finrank ℤ A+2) ≤ 3^(d₁+d₂) := by
    rw [ix,pow_add]
    exact Nat.mul_le_mul i₁ i₂
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp le

theorem exact_rank_from_isogeny_indices {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (forward : A →+ B) (dual : B →+ A)
    (inj : Function.Injective dual) (comp : dual.comp forward=nsmulAddMonoidHom (α:=A) 3)
    (torsion : Nat.card (nsmulAddMonoidHom (α:=A) 3).ker=9)
    {d₁ d₂ : ℕ} (i₁ : forward.range.index=3^d₁) (i₂ : dual.range.index=3^d₂) :
    Module.finrank ℤ A+2=d₁+d₂ := by
  have ix := isogeny_index forward dual inj comp
  rw [nsmul_index (by decide),torsion,show (9:ℕ)=3^2 by decide, ← pow_add,
    i₁,i₂, ← pow_add] at ix
  exact (pow_right_strictMono₀ (by decide : 1<(3:ℕ))).injective ix

theorem rank_from_support_bounds {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (forward : A →+ B) (dual : B →+ A)
    (inj : Function.Injective dual) (comp : dual.comp forward=nsmulAddMonoidHom (α:=A) 3)
    (torsion : Nat.card (nsmulAddMonoidHom (α:=A) 3).ker=9)
    {n₁ n₃ s : ℕ} (forward_cap : forward.range.index≤3^(2*s+2))
    (dual_cap : dual.range.index≤3^(n₁+2*n₃)) :
    Module.finrank ℤ A≤n₁+2*n₃+2*s := by
  have cap := rank_from_isogeny_indices forward dual inj comp torsion forward_cap dual_cap
  omega

private theorem index_of_character {A : Type*} [AddCommGroup A] {d : ℕ}
    (f : A →+ (Fin d → ZMod 3)) : f.ker.index≤3^d := by
  rw [AddSubgroup.index_ker]
  have le := Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective
  simpa [Nat.card_fun,Nat.card_zmod] using le

/-- Faithful coordinates of the two Kummer images give the rank bound.
Only the kernels of the character maps are required. -/
theorem rank_from_character_images {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (forward : A →+ B) (dual : B →+ A)
    (inj : Function.Injective dual) (comp : dual.comp forward=nsmulAddMonoidHom (α:=A) 3)
    (torsion : Nat.card (nsmulAddMonoidHom (α:=A) 3).ker=9)
    {d₁ d₂ : ℕ} (fwd : B →+ (Fin d₁ → ZMod 3)) (bwd : A →+ (Fin d₂ → ZMod 3))
    (fker : fwd.ker=forward.range) (bker : bwd.ker=dual.range) :
    Module.finrank ℤ A+2≤d₁+d₂ :=
  rank_from_isogeny_indices forward dual inj comp torsion
    (fker ▸ index_of_character fwd) (bker ▸ index_of_character bwd)

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight WholeSquareSexticLogGrid

/-- A bound of three on the two image dimensions together actually
suffices for the coprime-overlap consequence on the marked grid. -/
theorem overlap_one_of_index_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {a b c : I} {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A]
    {P Q : A} (logs : MarkedLogIdentification L a b c P Q)
    (forward : A →+ B) (dual : B →+ A) (inj : Function.Injective dual)
    (comp : dual.comp forward=nsmulAddMonoidHom (α:=A) 3)
    (torsion : Nat.card (nsmulAddMonoidHom (α:=A) 3).ker=9)
    {d₁ d₂ : ℕ} (i₁ : forward.range.index ≤ 3^d₁) (i₂ : dual.range.index ≤ 3^d₂)
    (small : d₁+d₂≤3) : WholeSquareSexticCrossOverlap.overlap L=1 := by
  apply overlap_one_of_rank hg L logs
  have cap := rank_from_isogeny_indices forward dual inj comp torsion i₁ i₂
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show Module.finrank ℤ A ≤ 1 by omega)

#print axioms nsmul_index
#print axioms isogeny_index
#print axioms rank_from_isogeny_indices
#print axioms exact_rank_from_isogeny_indices
#print axioms rank_from_support_bounds
#print axioms rank_from_character_images
#print axioms overlap_one_of_index_bounds

end OMA.SemiMagicCubes.WholeSquareSexticIsogenyRankAudit
