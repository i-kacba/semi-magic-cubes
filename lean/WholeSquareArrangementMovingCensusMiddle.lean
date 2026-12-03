import WholeSquareArrangementMovingCensus

/-! The two masks with parallel difference pairs in an all-mixed rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open WholeSquareArrangementConics (Cell bit)
open WholeSquareArrangementCubicStationary (pack localPatterns)
open WholeSquareArrangementMovingCubics (diffPair)

deriving instance DecidableEq for Guard

private theorem pair_labels : ∀ a b : Fin 15, diffPair a.val b.val →
    (a.val,b.val) ∈ ([(2,7),(7,2),(4,14),(14,4)] : List (ℕ×ℕ)) := by decide +kernel

private theorem no_parallel_differences {a b c d : Fin 15}
    (ab : diffPair a.val b.val) (cd : diffPair c.val d.val) :
    pack a.val b.val c.val d.val ∉ localPatterns := by
  have h := pair_labels a b ab
  have k := pair_labels c d cd
  simp at h k
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases k with ⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩ <;>
    rw [ha,hb,hc,hd] <;> decide +kernel

private theorem labelOn {m : ℕ} {p : Profile} (shape : Shape m p)
    {i : Cell} (hb : bit m i) :
    ∃ n : Fin 15, label (p i) = n.val ∧ n.val ≠ 0 := by
  obtain ⟨n,hn,eq⟩ : ∃ n ∈ mixedLabels, p i = .mixed n := by
    simpa [hb] using shape i
  have limits : n < 15 ∧ n ≠ 0 := by
    simp [mixedLabels] at hn
    omega
  exact ⟨⟨n,limits.1⟩,by simp [eq,label,limits.2]⟩

theorem parallel_mask_excluded {m : ℕ} (hm : m=119 ∨ m=127)
    {p : Profile} (shape : Shape m p) (ok : RespectsTests m p) : False := by
  have g12 : Guard.pair 1 2 false ∈ guards m := by rcases hm with rfl|rfl <;> decide
  have g45 : Guard.pair 4 5 false ∈ guards m := by rcases hm with rfl|rfl <;> decide
  have box : Guard.rectangle (1,2,4,5) ∈ guards m := by rcases hm with rfl|rfl <;> decide
  have b1 : bit m 1 := by rcases hm with rfl|rfl <;> decide
  have b2 : bit m 2 := by rcases hm with rfl|rfl <;> decide
  have b4 : bit m 4 := by rcases hm with rfl|rfl <;> decide
  have b5 : bit m 5 := by rcases hm with rfl|rfl <;> decide
  obtain ⟨a,ha,an⟩ := labelOn shape b1
  obtain ⟨b,hb,bn⟩ := labelOn shape b2
  obtain ⟨c,hc,cn⟩ := labelOn shape b4
  obtain ⟨d,hd,dn⟩ := labelOn shape b5
  have ab : diffPair a.val b.val := by simpa [Guard.test,ha,hb] using ok _ g12
  have cd : diffPair c.val d.val := by simpa [Guard.test,hc,hd] using ok _ g45
  have inside : pack a.val b.val c.val d.val ∈ localPatterns := by
    simpa [Guard.test,corners,ha,hb,hc,hd,an,bn,cn,dn,List.contains_iff_mem] using ok _ box
  exact no_parallel_differences ab cd inside

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
