import WholeSquareRootStepProduct

/-! The six strips are indexed by their omitted row or column. Two
distinct strips cover all but at most one cell, so their contents cannot
share a prime in a primitive full grid. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip

open ResearchClaims PrimitiveRoots

abbrev StripIndex := Fin 3 ⊕ Fin 3

def retains : StripIndex → Fin 3 → Fin 3 → Prop
  | .inl r, i, _ => i ≠ r
  | .inr c, _, j => j ≠ c

instance (s : StripIndex) (i j : Fin 3) : Decidable (retains s i j) := by
  cases s <;> unfold retains <;> infer_instance

abbrev covered (a b : StripIndex) (i j : Fin 3) : Prop :=
  retains a i j ∨ retains b i j

private theorem overlap : ∀ a b : StripIndex, ∃ i j, retains a i j ∧ retains b i j := by
  decide +kernel

private theorem three_corners : ∀ (a b : StripIndex) (i j : Fin 3),
    a ≠ b → ¬ covered a b i j →
      ∃ k l, covered a b k j ∧ covered a b i l ∧ covered a b k l := by
  decide +kernel

def stripContent (g : Grid ℤ) (a : StripIndex) (d : ℤ) : Prop :=
  ∀ i j, retains a i j → d ∣ g i j

/-- Every pair of distinct strips has coprime root contents in the full
primitive grid, including pairs whose union omits a corner. -/
theorem strip_contents_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {a b : StripIndex} (ab : a ≠ b) {d e : ℤ}
    (hd : stripContent g a d) (he : stripContent g b e) : IsCoprime d e := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pd pe
  apply prim p hp
  have mark (i j : Fin 3) (isMark : covered a b i j) : (p:ℤ) ∣ g i j := by
    rcases isMark with h | h
    · exact pd.trans (hd i j h)
    · exact pe.trans (he i j h)
  intro i j
  by_cases h : covered a b i j
  · exact mark i j h
  obtain ⟨k,l,ki,jl,kl⟩ := three_corners a b i j ab h
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  rw [show g i j^3 = g k j^3 + g i l^3 - g k l^3 by
    linarith only [AxialSearch.rectangle hg i k j l]]
  exact dvd_sub (dvd_add (dvd_pow (mark k j ki) (by decide)) (dvd_pow (mark i l jl) (by decide)))
    (dvd_pow (mark k l kl) (by decide))

private theorem scale_le_other {d e u X : ℤ} (cop : IsCoprime d e)
    (dp : 0 < d) (up : 0 < u) (du : d ∣ u) (eu : e ∣ u) (bound : u ≤ d*X) :
    e ≤ X := by
  obtain ⟨v,hv⟩ := du
  have vup : v ≤ X := (mul_le_mul_iff_right₀ dp).mp (by rwa [← hv])
  have vp : 0 < v := pos_of_mul_pos_right (hv ▸ up) dp.le
  apply (Int.le_of_dvd vp _).trans vup
  apply cop.symm.dvd_of_dvd_mul_left
  rwa [← hv]

/-- Two bounded primitive strip heights imply a bound for the full height.
The covered roots have height at most the product. For an omitted root,
the final cube equality supplies a factor less than three halves. -/
theorem height_of_two_strips {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {a b : StripIndex} (ab : a ≠ b) {d e X Y : ℤ} (dp : 0 < d) (ep : 0 < e)
    (adiv : stripContent g a d) (bdiv : stripContent g b e)
    (A : ∀ i j, retains a i j → g i j ≤ d*X)
    (B : ∀ i j, retains b i j → g i j ≤ e*Y) :
    (∀ i j, covered a b i j → g i j ≤ X*Y) ∧ 2*g 2 2 < 3*X*Y := by
  have cop := strip_contents_coprime hg prim ab adiv bdiv
  obtain ⟨i,j,ai,bi⟩ := overlap a b
  have ex := scale_le_other cop dp (hg.2.1 i j) (adiv i j ai) (bdiv i j bi) (A i j ai)
  have dy := scale_le_other cop.symm ep (hg.2.1 i j) (bdiv i j bi) (adiv i j ai) (B i j bi)
  have xp := ep.trans_le ex
  have yp := dp.trans_le dy
  have xy := mul_pos xp yp
  have mark (i j : Fin 3) (h : covered a b i j) : g i j ≤ X*Y := by
    rcases h with ha | hb
    · have step := mul_le_mul_of_nonneg_right dy xp.le
      linarith only [step,A i j ha]
    · exact (B i j hb).trans (mul_le_mul_of_nonneg_right ex yp.le)
  refine ⟨mark,?_⟩
  have cub (i j : Fin 3) (h : covered a b i j) : g i j^3 ≤ (X*Y)^3 :=
    pow_le_pow_left₀ (hg.2.1 i j).le (mark i j h) 3
  have z : g 2 2^3 < 2*(X*Y)^3 := by
    by_cases h : covered a b 2 2
    · nlinarith only [cub 2 2 h,pow_pos xy 3]
    · obtain ⟨k,l,h₁,h₂,h₃⟩ := three_corners a b 2 2 ab h
      nlinarith only [AxialSearch.rectangle hg 2 k 2 l,cub k 2 h₁,cub 2 l h₂,
        pow_pos (hg.2.1 k l) 3]
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
  nlinarith only [z,pow_pos xy 3]

#print axioms strip_contents_coprime
#print axioms height_of_two_strips

end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip
