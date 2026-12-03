import WholeSquareMomentWidth

/-! Large common-content primes are detected by ordinary root determinants. -/
namespace OMA.SemiMagicCubes.WholeSquareMomentPrimeWidth

open ResearchClaims WholeSquareMomentResultant

private theorem pair_of_quadratics {F : Type} [Field F] {r : Fin 3 → F}
    (h : ∀ i, r i^2+r i+1=0) :
    ∃ i j : Fin 3, i < j ∧ r i=r j := by
  by_cases e₁ : r 0=r 1
  · exact ⟨0, 1, by decide, e₁⟩
  by_cases e₂ : r 0=r 2
  · exact ⟨0, 2, by decide, e₂⟩
  have f₁ : (r 0-r 1)*(r 0+r 1+1)=0 := by linear_combination h 0-h 1
  have f₂ : (r 0-r 2)*(r 0+r 2+1)=0 := by linear_combination h 0-h 2
  exact ⟨1, 2, by decide, by
    linear_combination (mul_eq_zero.mp f₁).resolve_left (sub_ne_zero.mpr e₁) -
      (mul_eq_zero.mp f₂).resolve_left (sub_ne_zero.mpr e₂)⟩

private theorem row_pair {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (big : g 2 2-g 0 0 < (p:ℤ)) {i k : Fin 3} (ik : i < k)
    (cube : ∀ j, (g i j:ZMod p)^3=(g k j:ZMod p)^3) :
    ∃ j l : Fin 3, j < l ∧
      (p:ℤ) ∣ g i l*g k j-g i j*g k l ∧
      0 < g i l*g k j-g i j*g k l ∧
      g i l*g k j-g i j*g k l < 3*(g 2 2-g 0 0)^2 := by
  let r (j : Fin 3) : ZMod p := (g k j:ZMod p)/(g i j:ZMod p)
  have span (s t u v : Fin 3) : g s t-g u v ≤ g 2 2-g 0 0 := by
    have lo := ((hg.2.2.2.1 0).monotone (Fin.zero_le u)).trans
      ((hg.2.2.1 u).monotone (Fin.zero_le v))
    have hi := ((hg.2.2.1 s).monotone (Fin.le_last t)).trans
      ((hg.2.2.2.1 2).monotone (Fin.le_last s))
    change g s t ≤ g 2 2 at hi
    linarith only [lo, hi]
  have neq (j : Fin 3) : (g k j:ZMod p) ≠ (g i j:ZMod p) := by
    intro e
    have dv : (p:ℤ) ∣ g k j-g i j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact sub_eq_zero.mpr e
    exact (not_le_of_gt ((span k j i j).trans_lt big))
      (Int.le_of_dvd (sub_pos.mpr (hg.2.2.2.1 j ik)) dv)
  have nz (j : Fin 3) : (g i j:ZMod p) ≠ 0 := by
    intro e
    have z := cube j
    rw [e, zero_pow (by decide : 3 ≠ 0)] at z
    exact neq j ((eq_zero_of_pow_eq_zero z.symm).trans e.symm)
  have rone (j : Fin 3) : r j ≠ 1 := by
    intro e
    exact neq j ((div_eq_one_iff_eq (nz j)).mp e)
  have eq (j : Fin 3) : r j^2+r j+1=0 := by
    have e : (r j)^3=1 := by
      dsimp [r]
      rw [div_pow, ← cube j, div_self (pow_ne_zero _ (nz j))]
    have f : (r j-1)*(r j^2+r j+1)=0 := by linear_combination e
    exact (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr (rone j))
  obtain ⟨j,l,jl,e⟩ := pair_of_quadratics eq
  have d : (p:ℤ) ∣ g i l*g k j-g i j*g k l := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr (by simpa only [r, mul_comm] using (div_eq_div_iff (nz j) (nz l)).mp e)
  let u := g i j
  let v := g k j
  let s := g i l
  let t := g k l
  have up : 0 < u := hg.2.1 i j
  have us : u < s := hg.2.2.1 i jl
  have uv : u < v := hg.2.2.2.1 j ik
  have st : s < t := hg.2.2.2.1 l ik
  have add : u^3+t^3=s^3+v^3 := by
    linear_combination AxialSearch.rectangle hg i k j l
  have mp := mixed_difference_pos u s v t up us uv add
  have bd := WholeSquareCoupledSecants.rectangle_mixed_upper up us uv st add
  have tr : 0 ≤ t-u := (us.trans st).le |> sub_nonneg.mpr
  have pr : 0 ≤ (t-u)*(s+v-u-t) := mul_nonneg tr mp.le
  have area : (s-u)*(v-u) ≤ (g 2 2-g 0 0)^2 := by
    rw [pow_two]
    exact mul_le_mul (span i l i j) (span k j i j) (sub_nonneg.mpr uv.le)
      ((sub_nonneg.mpr uv.le).trans (span k j i j))
  have pos : 0 < s*v-u*t := by
    nlinarith only [mul_pos (sub_pos.mpr us) (sub_pos.mpr uv), mul_pos up mp]
  have small : s*v-u*t < 3*(g 2 2-g 0 0)^2 := by
    nlinarith only [bd,pr,area]
  exact ⟨j,l,jl,d,pos,small⟩

private theorem pair_of_noninjective {A : Type} {f : Fin 3 → A}
    (h : ¬Function.Injective f) : ∃ i j, i < j ∧ f i=f j := by
  by_contra! h'
  apply h
  intro i j e
  rcases lt_trichotomy i j with ij | ij | ji
  · exact (h' i j ij e).elim
  · exact ij
  · exact (h' j i ji e.symm).elim

/-- Every common-content prime above the ordinary width divides a nonzero
crossed determinant of one of the colliding parallel pairs. -/
theorem large_prime_carrier {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (large : 3 < p) (dv : p ∣ content g 1 2) (big : g 2 2-g 0 0 < (p:ℤ)) :
    ∃ D : ℤ, (p:ℤ) ∣ D ∧ 0 < D ∧ D < 3*(g 2 2-g 0 0)^2 := by
  have bad := prime_collision hg large dv
  have go {f : Grid ℤ} (hf : SortedRootGrid f) (w : f 2 2-f 0 0 < (p:ℤ))
      (h : ¬ Function.Injective (fun i => (f i 0:ZMod p)^3)) :
      ∃ D : ℤ, (p:ℤ) ∣ D ∧ 0 < D ∧ D < 3*(f 2 2-f 0 0)^2 := by
    obtain ⟨i,k,ik,e⟩ := pair_of_noninjective h
    have row (j : Fin 3) : (f i j:ZMod p)^3=(f k j:ZMod p)^3 := by
      have cast (s : Fin 3) :
          (f s j:ZMod p)^3+(f 0 0:ZMod p)^3=(f s 0:ZMod p)^3+(f 0 j:ZMod p)^3 := by
        simpa only [Int.cast_add, Int.cast_pow] using
          congrArg (fun z : ℤ => (z:ZMod p)) (hf.2.2.2.2 s j)
      exact add_right_cancel ((cast i).trans ((congrArg (·+(f 0 j:ZMod p)^3) e).trans (cast k).symm))
    obtain ⟨j,l,_,d,hD,bD⟩ := row_pair hf w ik row
    exact ⟨_,d,hD,bD⟩
  by_cases r : Function.Injective (fun i => (g i 0:ZMod p)^3)
  · exact go (f := fun i j => g j i) (AxialSearch.transpose_grid hg) big (fun c => bad ⟨r,c⟩)
  · exact go hg big r

#print axioms large_prime_carrier

end OMA.SemiMagicCubes.WholeSquareMomentPrimeWidth
