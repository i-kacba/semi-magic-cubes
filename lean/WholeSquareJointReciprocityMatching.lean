import Mathlib

namespace OMA.SemiMagicCubes.WholeSquareJointReciprocity
abbrev Cell := Fin 3 × Fin 3

private theorem three_sum {K : Type*} [AddCommGroup K] (F : Fin 3 → K) {i j : Fin 3}
    (hne : i≠j) : ∃ k, k≠i ∧ k≠j ∧ ∑ t, F t = F i + F j + F k := by
  obtain ⟨k,ki,kj⟩ := (show ∀ i j : Fin 3, i≠j → ∃ k, k≠i ∧ k≠j by decide) i j hne
  refine ⟨k,ki,kj,?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [Fin.sum_univ_three] <;> abel

private def Partial (S : Finset Cell) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a.1=b.1 → a=b) ∧ (∀ a ∈ S, ∀ b ∈ S, a.2=b.2 → a=b)

private def Hits (a b : Cell) : Prop := a.1=b.1 ∨ a.2=b.2

private theorem partial_card {S : Finset Cell} (h : Partial S) : S.card ≤ 3 := by
  simpa using Finset.card_le_card_of_injOn Prod.fst (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun a ha b hb => h.1 a ha b hb)

private theorem partial_hits_card {S : Finset Cell} (h : Partial S) (w : Cell)
    (hits : ∀ a ∈ S, Hits a w) : S.card ≤ 2 := by
  apply le_trans (Finset.card_le_card_of_injOn (fun a : Cell => decide (a.1=w.1))
    (t:=Finset.univ) (fun _ _ => Finset.mem_univ _) ?_) (by decide)
  intro a ha b hb eq
  by_cases e : a.1=w.1
  · have f : b.1=w.1 := by simpa [e] using eq.symm
    exact h.1 a ha b hb (e.trans f.symm)
  · have f : b.1≠w.1 := by simpa [e] using eq.symm
    exact h.2 a ha b hb (((hits a ha).resolve_left e).trans ((hits b hb).resolve_left f).symm)

variable {K : Type*} [Field K]
def hor (A B : Fin 3 → K) (v : Cell) : Prop :=
  2*A v.1 - B v.2 + ∑ j,B j = 0
def ver (A B : Fin 3 → K) (v : Cell) : Prop :=
  2*B v.2 - A v.1 + ∑ i,A i = 0

/-- A horizontal mark is indexed by the column it omits. -/
theorem horizontal_iff (A B : Fin 3 → K) (v : Cell) {j l : Fin 3}
    (hj : j≠v.2) (hl : l≠v.2) (hjl : j≠l) :
    hor A B v ↔ (A v.1+B j)+(A v.1+B l)=0 := by
  obtain ⟨k,hk,hkj,hs⟩ := three_sum B (Ne.symm hj)
  have kl : k=l := (show ∀ i j k l : Fin 3, i≠j → k≠i → k≠j → l≠i → j≠l → k=l by decide)
    v.2 j k l hj.symm hk hkj hl hjl
  subst k
  unfold hor
  rw [hs]
  constructor <;> intro e <;> linear_combination e

theorem vertical_iff (A B : Fin 3 → K) (v : Cell) {i k : Fin 3}
    (hi : i≠v.1) (hk : k≠v.1) (hik : i≠k) :
    ver A B v ↔ (A i+B v.2)+(A k+B v.2)=0 := by
  simpa [ver,hor,add_comm] using horizontal_iff B A (v.swap) hi hk hik

private theorem partial_hor {A B : Fin 3 → K} {S : Finset Cell} (h2 : (2:K)≠0)
    (ai : Function.Injective A) (bi : Function.Injective B) (h : ∀ a ∈ S, hor A B a) :
    Partial S := by
  constructor <;> intro a ha b hb eq
  · have p := h a ha
    have q := h b hb
    unfold hor at p q
    rw [eq] at p
    exact Prod.ext eq (bi (by linear_combination q-p))
  · have p := h a ha
    have q := h b hb
    unfold hor at p q
    rw [eq] at p
    apply Prod.ext _ eq
    apply ai
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2:K)*(A a.1-A b.1)=0 by linear_combination p-q)).resolve_left h2

private theorem cross_agreement {A B : Fin 3 → K}
    (hinj : Function.Injective (fun c : Cell => A c.1+B c.2))
    {h v : Cell} (hh : hor A B h) (hv : ver A B v) : Hits h v := by
  by_contra! e
  have nr : h.1≠v.1 := fun r => e (Or.inl r)
  have nc : h.2≠v.2 := fun c => e (Or.inr c)
  obtain ⟨l,lj,ll,_⟩ := three_sum B nc
  obtain ⟨k,ki,kk,_⟩ := three_sum A nr
  have s := (horizontal_iff A B h nc.symm lj ll.symm).mp hh
  have t := (vertical_iff A B v nr kk ki.symm).mp hv
  have same := @hinj (h.1,l) (k,v.2) (by change A h.1+B l=A k+B v.2; linear_combination s-t)
  exact ki (congrArg Prod.fst same.symm)

private theorem cross_cells {a b v : Cell} (nr : a.1≠b.1) (nc : a.2≠b.2)
    (av : Hits a v) (bv : Hits b v) :
    v=(a.1,b.2) ∨ v=(b.1,a.2) := by
  rcases av with ar|ac <;> rcases bv with br|bc
  · exact (nr (ar.trans br.symm)).elim
  · exact Or.inl (Prod.ext ar.symm bc.symm)
  · exact Or.inr (Prod.ext br.symm ac.symm)
  · exact (nc (ac.trans bc.symm)).elim

/-- At most three of the eighteen axial pairs of an injective additive 3 × 3 grid
have opposite values, even when both directions occur. -/
theorem opposite_pairs_le_three (A B : Fin 3 → K) (h2 : (2:K)≠0) (h5 : (5:K)≠0)
    (hinj : Function.Injective (fun c : Cell => A c.1+B c.2))
    (H V : Finset Cell) (hH : ∀ c ∈ H, hor A B c) (hV : ∀ c ∈ V, ver A B c) :
    H.card+V.card≤3 := by
  have ai : Function.Injective A := fun i j e =>
    congrArg Prod.fst (@hinj (i,0) (j,0) (by simp [e]))
  have bi : Function.Injective B := fun i j e =>
    congrArg Prod.snd (@hinj (0,i) (0,j) (by simp [e]))
  have ph := partial_hor h2 ai bi hH
  have pv : Partial V := by
    constructor <;> intro a ha b hb eq
    · have p := hV a ha
      have q := hV b hb
      unfold ver at p q
      rw [eq] at p
      apply Prod.ext eq
      apply bi
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (2:K)*(B a.2-B b.2)=0 by linear_combination p-q)).resolve_left h2
    · have p := hV a ha
      have q := hV b hb
      unfold ver at p q
      rw [eq] at p
      exact Prod.ext (ai (by linear_combination q-p)) eq
  have cross := fun h mh v mv => cross_agreement hinj (hH h mh) (hV v mv)
  by_contra! big
  have h3 := partial_card ph
  have v3 := partial_card pv
  obtain ⟨h,mh⟩ := Finset.card_pos.mp (show 0<H.card by omega)
  obtain ⟨v,mv⟩ := Finset.card_pos.mp (show 0<V.card by omega)
  have hle := partial_hits_card ph v (fun a ma => cross a ma v mv)
  have vle := partial_hits_card pv h (fun b mb => (cross h mh b mb).imp Eq.symm Eq.symm)
  obtain ⟨a,ma,b,mb,ab⟩ := Finset.one_lt_card.mp (show 1<H.card by omega)
  obtain ⟨c,mc,d,md,cd⟩ := Finset.one_lt_card.mp (show 1<V.card by omega)
  have nr : a.1≠b.1 := fun e => ab (ph.1 a ma b mb e)
  have nc : a.2≠b.2 := fun e => ab (ph.2 a ma b mb e)
  have shape := fun v' m => cross_cells nr nc (cross a ma v' m) (cross b mb v' m)
  have two : ver A B (a.1,b.2) ∧ ver A B (b.1,a.2) := by
    rcases shape c mc with hc|hc <;> rcases shape d md with hd|hd
    · exact (cd (hc.trans hd.symm)).elim
    · exact ⟨hc ▸ hV c mc, hd ▸ hV d md⟩
    · exact ⟨hd ▸ hV d md, hc ▸ hV c mc⟩
    · exact (cd (hc.trans hd.symm)).elim
  obtain ⟨v1,v2⟩ := two
  have h1 := hH a ma
  have h' := hH b mb
  unfold hor at h1 h'
  simp only [ver] at v1 v2
  apply nr
  apply ai
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (5:K)*(A a.1-A b.1)=0 by linear_combination 2*(h1-h')-(v1-v2))).resolve_left h5

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Attainment over the residue field for the second 3-level. -/
theorem sharp_seventeen :
    let A : Fin 3 → ZMod 17 := ![-5,-4,-1]
    let B : Fin 3 → ZMod 17 := ![0,2,8]
    (∀ a b : Cell, A a.1+B a.2=A b.1+B b.2 → a=b) ∧
    hor A B (0,0) ∧ hor A B (1,1) ∧ hor A B (2,2) := by
  dsimp [hor,Fin.sum_univ_three]
  decide +kernel

#print axioms horizontal_iff
#print axioms vertical_iff
#print axioms opposite_pairs_le_three
#print axioms sharp_seventeen
end OMA.SemiMagicCubes.WholeSquareJointReciprocity
