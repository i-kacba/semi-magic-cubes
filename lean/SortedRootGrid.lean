import AdditiveGrid
import ResearchClaims

/-! Relate the event statement to the ordered integer roots used by the axial searches. -/

namespace OMA.SemiMagicCubes

open ResearchClaims

/-- Sorting the two axes is lossless, including positivity and distinctness across axes. -/
theorem semiMagic_iff_sortedRootGrid :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ g : Grid ℤ, SortedRootGrid g := by
  constructor
  · intro h
    obtain ⟨x, p, q, hp, hpq, hc⟩ := semiMagic_iff_translated.mp h
    let σ := Tuple.sort x
    have hx : Function.Injective x := by
      intro a b hab
      apply (hc.1.left 0)
      simp [translatedGrid, hab]
    have hsort : StrictMono (x ∘ σ) :=
      (Tuple.monotone_sort x).strictMono_iff_injective.mpr (hx.comp σ.injective)
    let shift : Fin 3 → ℕ := ![0, p, q]
    have hs : StrictMono shift := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> simp_all [shift]
    choose r hr he using hc.2
    have cube_eq (i j : Fin 3) : (r (σ i) j)^3 = x (σ i) + shift j :=
      (he (σ i) j).symm
    have root_lt {u v a b : ℕ} (hu : u^3 = a) (hv : v^3 = b) (hab : a < b) : u < v := by
      by_contra! hle
      have : v^3 ≤ u^3 := by gcongr
      omega
    refine ⟨fun i j => (r (σ i) j : ℤ), ?_, ?_, ?_, ?_, ?_⟩
    · intro i k j l hij
      change (r (σ i) j : ℤ) = (r (σ k) l : ℤ) at hij
      have heq : r (σ i) j = r (σ k) l := by exact_mod_cast hij
      have hidx := hc.1 (show translatedGrid x p q (σ i) j = translatedGrid x p q (σ k) l by
        rw [he, he, heq])
      exact ⟨σ.injective hidx.1, hidx.2⟩
    · intro i j
      change 0 < (r (σ i) j : ℤ)
      exact_mod_cast hr (σ i) j
    · intro i j k hjk
      change (r (σ i) j : ℤ) < (r (σ i) k : ℤ)
      exact_mod_cast root_lt (cube_eq i j) (cube_eq i k) (Nat.add_lt_add_left (hs hjk) _)
    · intro j i k hik
      change (r (σ i) j : ℤ) < (r (σ k) j : ℤ)
      exact_mod_cast root_lt (cube_eq i j) (cube_eq k j) (Nat.add_lt_add_right (hsort hik) _)
    · intro i j
      change (r (σ i) j : ℤ)^3 + (r (σ 0) 0 : ℤ)^3 = (r (σ i) 0 : ℤ)^3 + (r (σ 0) j : ℤ)^3
      exact_mod_cast (show (r (σ i) j)^3 + (r (σ 0) 0)^3 = (r (σ i) 0)^3 + (r (σ 0) j)^3 by
        simp only [cube_eq]
        omega)
  · rintro ⟨g, hinj, hpos, _, _, hadd⟩
    let n (i j : Fin 3) := (g i j).toNat
    have hn (i j : Fin 3) : (n i j : ℤ) = g i j := Int.toNat_of_nonneg (hpos i j).le
    apply semiMagic_iff_additive.mpr
    refine ⟨fun i j => n i j ^ 3, ⟨?_, ?_⟩, ?_⟩
    · intro i k j l hpow
      change n i j ^ 3 = n k l ^ 3 at hpow
      have he : n i j = n k l := by
        rcases lt_trichotomy (n i j) (n k l) with h | h | h
        · have : n i j ^ 3 < n k l ^ 3 := by gcongr
          omega
        · exact h
        · have : n k l ^ 3 < n i j ^ 3 := by gcongr
          omega
      apply hinj
      rw [← hn i j, ← hn k l, he]
    · intro i j
      exact ⟨n i j, by have := hn i j; have := hpos i j; omega, rfl⟩
    · intro i j
      have h := hadd i j
      rw [← hn i j, ← hn 0 0, ← hn i 0, ← hn 0 j] at h
      exact_mod_cast h

#print axioms semiMagic_iff_sortedRootGrid

end OMA.SemiMagicCubes
