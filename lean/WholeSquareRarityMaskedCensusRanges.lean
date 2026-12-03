import WholeSquareRarityMaskedCensusCore

/-! Binary cuts and disjoint interval counts, used to avoid enumerating the pairs. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

def first (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, l, u => if l < u ∧ p l = true then l else u
  | n+1, l, u =>
    if l < u then
      let m := (l+u)/2
      if p m = true then first p n l m else first p n (m+1) u
    else l

def Increasing (p : ℕ → Bool) (bound : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < bound → p i = true → p j = true

theorem first_spec (p : ℕ → Bool) (bound fuel l u : ℕ)
    (up : Increasing p bound) (lu : l ≤ u) (ub : u ≤ bound) (hlen : u-l ≤ 2^fuel) :
    l ≤ first p fuel l u ∧ first p fuel l u ≤ u ∧
      ∀ i, l ≤ i → i < u → (p i = true ↔ first p fuel l u ≤ i) := by
  induction fuel generalizing l u with
  | zero =>
    simp only [pow_zero] at hlen
    by_cases h : l < u ∧ p l = true
    · simp only [first, if_pos h]
      refine ⟨le_rfl,lu,fun i il iu => ?_⟩
      have ei : i = l := by omega
      subst i
      simp [h.2]
    · simp only [first, if_neg h]
      refine ⟨lu,le_rfl,fun i il iu => ?_⟩
      have ei : i = l := by omega
      subst i
      simp [show p l ≠ true from fun hp => h ⟨iu,hp⟩, Nat.not_le_of_lt iu]
  | succ fuel ih =>
    by_cases hlu : l < u
    · let m := (l+u)/2
      have lm : l ≤ m := by dsimp [m]; omega
      have mu : m < u := by dsimp [m]; omega
      have hlen' : u-l ≤ 2^fuel * 2 := by simpa [pow_succ] using hlen
      by_cases hp : p m = true
      · have hb : m-l ≤ 2^fuel := by dsimp [m]; omega
        obtain ⟨hl,hu,hs⟩ := ih l m lm (by omega) hb
        have eq : first p (fuel+1) l u = first p fuel l m := by simp [first, hlu, ← show m = (l+u)/2 from rfl, hp]
        rw [eq]
        refine ⟨hl, by omega,fun i il iu => ?_⟩
        by_cases im : i < m
        · exact hs i il im
        · simp [up m i (by omega) (by omega) hp, show first p fuel l m ≤ i by omega]
      · have hb : u-(m+1) ≤ 2^fuel := by dsimp [m]; omega
        obtain ⟨hl,hu,hs⟩ := ih (m+1) u (by omega) ub hb
        have eq : first p (fuel+1) l u = first p fuel (m+1) u := by simp [first, hlu, ← show m = (l+u)/2 from rfl, hp]
        rw [eq]
        refine ⟨by omega,hu,fun i il iu => ?_⟩
        by_cases im : m < i
        · exact hs i (by omega) iu
        · have hf : p i ≠ true := fun h =>
            hp (up i m (by omega) (by omega) h)
          simp [hf, show ¬ first p fuel (m+1) u ≤ i by omega]
    · have eq : u = l := by omega
      subst u
      simp only [first, lt_irrefl, if_false, le_refl, true_and]
      intro i il iu
      omega

def cut (n : ℕ) (p : ℕ → Bool) : ℕ := first p 10 0 n

theorem cut_spec {n : ℕ} {p : ℕ → Bool} (nb : n ≤ 701) (hp : Increasing p n) :
    cut n p ≤ n ∧ ∀ i<n, p i = true ↔ cut n p ≤ i := by
  have h := first_spec p n 10 0 n hp (Nat.zero_le n) le_rfl (by omega)
  exact ⟨h.2.1,fun i hi => h.2.2 i (Nat.zero_le i) hi⟩

def Avoids (bad : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  bad.all fun (a,b) => decide (i < a ∨ max a b ≤ i)

def pieces : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], l, u => u-l
  | (a,b)::rest, l, u =>
    pieces rest l (min u a) + pieces rest (max l (max a b)) u

theorem pieces_exact (bad : List (ℕ × ℕ)) (l u : ℕ) :
    pieces bad l u = ((Finset.Ico l u).filter fun i => Avoids bad i).card := by
  induction bad generalizing l u with
  | nil => simp [pieces, Avoids, Nat.card_Ico]
  | cons hole rest ih =>
    obtain ⟨a,b⟩ := hole
    let L := (Finset.Ico l (min u a)).filter fun i => Avoids rest i
    let R := (Finset.Ico (max l (max a b)) u).filter fun i => Avoids rest i
    have eq : (Finset.Ico l u).filter (fun i => Avoids ((a,b)::rest) i) = L∪R := by
      ext i
      have ho : Avoids ((a,b)::rest) i = true ↔
          (i < a ∨ max a b ≤ i) ∧ Avoids rest i = true := by simp [Avoids]
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, L, R, ho,
        lt_min_iff, max_le_iff]
      by_cases good : Avoids rest i = true
      · simp only [good, and_true]
        omega
      · simp [good]
    have hd : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro i
      simp only [L,R,Finset.mem_filter,Finset.mem_Ico,lt_min_iff,max_le_iff]
      omega
    rw [eq, Finset.card_union_of_disjoint hd]
    simp only [pieces, L, R, ← ih]

#print axioms first_spec
#print axioms cut_spec
#print axioms pieces_exact

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus
