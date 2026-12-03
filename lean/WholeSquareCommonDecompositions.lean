import WholeSquareHeightCorner

/-! Two common-summand fibers at a marked maximal corner, with a finite divisor code. -/
namespace OMA.SemiMagicCubes.WholeSquareCommonDecompositions

open ResearchClaims WholeSquareHeightLayers WholeSquareHeightCorner AxialSearch
open WholeSquareThirdStarts (I)

/-- The ninth cube turns the two outer sums into sums with the same summand. -/
theorem common_decompositions_iff (a u v z x b w y n : ℤ) :
    let g := cornerArray a u v z x b w y n
    (∀ i j, g i j^3 + g 0 0^3 = g i 0^3 + g 0 j^3) ↔
      v^3+w^3 = a^3+n^3 ∧ v^3+z^3 = a^3+b^3 ∧
      y^3-u^3 = n^3-v^3 ∧ y^3-x^3 = n^3-b^3 := by
  have r := corner_rectangles_iff a u v z x b w y n
  dsimp only at r ⊢
  rw [r]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;>
    exact ⟨by linarith only [h₁,h₂,h₃,h₄],by linarith only [h₁,h₂,h₃,h₄],
      by linarith only [h₁,h₂,h₃,h₄],by linarith only [h₁,h₂,h₃,h₄]⟩

/-- At each first-fiber point the curve for the second fiber contains both
known columns. The sorted middle column must be a third point. -/
theorem second_fiber_marks (a b n v z w : ℤ)
    (outer : v^3+w^3=a^3+n^3) (middle : v^3+z^3=a^3+b^3) :
    let D := n^3-b^3
    let K := n^3-v^3
    (b^3-v^3=K-D ∧ n^3-v^3=K) ∧ (z^3-a^3=K-D ∧ w^3-a^3=K) := by
  dsimp only
  exact ⟨⟨by ring,rfl⟩,⟨by linarith only [middle],by linarith only [outer]⟩⟩

theorem sum_polar (x y : ℤ) : (x+y) ∣ x^3+y^3 ∧
    4*(x^3+y^3) = (x+y)*((x+y)^2+3*(x-y)^2) := by
  exact ⟨⟨x^2-x*y+y^2,by ring⟩,by ring⟩

theorem difference_polar (x y : ℤ) : (y-x) ∣ y^3-x^3 ∧
    4*(y^3-x^3) = (y-x)*((y-x)^2+3*(x+y)^2) := by
  exact ⟨⟨y^2+x*y+x^2,by ring⟩,by ring⟩

/-- The polar square, parity and positivity conditions reconstruct a positive
integral pair. Keeping either cubic value free gives the test for the other. -/
theorem polar_pair_iff (P Q U V : ℤ) :
    (∃ r s : ℤ, 0 < r ∧ 0 < s ∧ r+s=P ∧ s-r=Q ∧
      r^3+s^3=U ∧ s^3-r^3=V) ↔
      0 < P-Q ∧ 0 < P+Q ∧ 2 ∣ P-Q ∧
      4*U=P*(P^2+3*Q^2) ∧ 4*V=Q*(Q^2+3*P^2) := by
  constructor
  · rintro ⟨r,s,rp,sp,hP,hQ,hU,hV⟩
    have sq : (r-s)^2=Q^2 := by rw [show r-s = -Q by omega]; ring
    refine ⟨by omega,by omega,⟨r,by omega⟩,?_,?_⟩
    · simpa only [hU,hP,sq] using (sum_polar r s).2
    · simpa only [hV,hP,hQ] using (difference_polar r s).2
  · rintro ⟨hp,hs,⟨r,hr⟩,hU,hV⟩
    let s := r + Q
    have hP : r+s=P := by dsimp [s]; omega
    have hQ : s-r=Q := by dsimp [s]; omega
    have sq : (r-s)^2=Q^2 := by rw [show r-s = -Q by omega]; ring
    refine ⟨r,s,by omega,by omega,hP,hQ,?_,?_⟩
    · have h := (sum_polar r s).2
      rw [hP,sq] at h
      linarith only [h,hU]
    · have h := (difference_polar r s).2
      rw [hP,hQ] at h
      linarith only [h,hV]

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem step_unique {x y u v : ℤ} (xp : 0 < x) (up : 0 < u) (xy : x < y)
    (gap : y^3-x^3 = v^3-u^3) (step : y-x = v-u) : x = u ∧ y = v := by
  have e₁ : x+(y-x)=y := by omega
  have e₂ : u+(y-x)=v := by omega
  have eq := WholeSquareSumsetAmplification.gap_step_injective xp up (sub_pos.mpr xy)
    (show (x+(y-x))^3-x^3=(u+(y-x))^3-u^3 by rwa [e₁,e₂])
  have low := eq.2
  exact ⟨low,by omega⟩

/-- The two sums with one common root are determined by the ordinary step between
their other roots. This gives a one-coordinate code for the first common-summand fiber. -/
theorem shared_sum_step_unique {v w z v' w' z' S T : ℤ}
    (zp : 0 < z) (zp' : 0 < z') (zw : z < w)
    (hS : v^3+w^3=S) (hT : v^3+z^3=T) (hS' : v'^3+w'^3=S) (hT' : v'^3+z'^3=T)
    (step : w-z=w'-z') : v=v' ∧ w=w' ∧ z=z' := by
  obtain ⟨ez,ew⟩ := step_unique zp zp' zw (by linarith only [hS,hT,hS',hT']) step
  refine ⟨cube_mono.injective ?_,ew,ez⟩
  rw [ew] at hS
  linarith only [hS,hS']

/-- The two differences with one common upper root are determined by the ordinary
step for the smaller gap. -/
theorem shared_difference_step_unique {u x y u' x' y' K D : ℤ}
    (xp : 0 < x) (xp' : 0 < x') (xy : x < y)
    (hK : y^3-u^3=K) (hD : y^3-x^3=D) (hK' : y'^3-u'^3=K) (hD' : y'^3-x'^3=D)
    (step : y-x=y'-x') : u=u' ∧ x=x' ∧ y=y' := by
  obtain ⟨ex,ey⟩ := step_unique xp xp' xy (hD.trans hD'.symm) step
  refine ⟨cube_mono.injective ?_,ex,ey⟩
  rw [ey] at hK
  linarith only [hK,hK']

private theorem step_mem {x y D : ℤ} (xy : x < y) (gap : y^3-x^3 = D) :
    (y-x).toNat ∈ D.toNat.divisors := by
  have pos : 0 < D := gap ▸ sub_pos.mpr (cube_mono xy)
  have d := (difference_polar x y).1
  rw [gap] at d
  have dv : ((y-x).toNat : ℤ) ∣ (D.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (sub_pos.mpr xy).le,Int.toNat_of_nonneg pos.le]
    exact d
  exact Nat.mem_divisors.mpr ⟨by exact_mod_cast dv,by omega⟩

/-- Fix the physical maximum, the smallest corner, and the adjacent root in the last column. -/
def MarkedGrid (N : ℕ) (a b : ℤ) :=
  {G : ExactGrid N // G.val 0 0 = a ∧ G.val 1 2 = b}

private theorem gap_at {N a b} (G : MarkedGrid N a b) (j : I) :
    G.val.val 2 j^3-G.val.val 1 j^3 = (N:ℤ)^3-b^3 := by
  have e₁ : G.val.val 2 2^3 = (N:ℤ)^3 := congrArg (fun x : ℤ => x^3) G.val.property.2
  have e₂ : G.val.val 1 2^3 = b^3 := congrArg (fun x : ℤ => x^3) G.property.2
  linarith only [e₁,e₂,rectangle G.val.property.1 2 1 j 2]

private theorem column_lt {N a b} (G : MarkedGrid N a b) (j : I) :
    G.val.val 1 j < G.val.val 2 j := G.val.property.1.2.2.2.1 j (by decide)

private def stepTag {N a b} (G : MarkedGrid N a b) (j : I) : ℕ :=
  (G.val.val 2 j-G.val.val 1 j).toNat

private theorem stepTag_injective {N a b} (G : MarkedGrid N a b) :
    Function.Injective (stepTag G) := by
  intro j k eq
  have hj := column_lt G j
  have hk := column_lt G k
  unfold stepTag at eq
  obtain ⟨h,_⟩ := step_unique (G.val.property.1.2.1 1 j) (G.val.property.1.2.1 1 k) hj
    ((gap_at G j).trans (gap_at G k).symm) (by omega)
  exact (G.val.property.1.1 h).2

/-- With the three marked roots fixed, the two non-anchor steps already determine
all nine roots. The two steps are distinct divisors of the same gap. -/
theorem marked_fiber_le (N : ℕ) (a b : ℤ) (hb : b < (N:ℤ)) :
    let t := (((N:ℤ)^3-b^3).toNat).divisors.card
    Nat.card (MarkedGrid N a b) ≤ (t-1)*(t-2) := by
  let D := (N:ℤ)^3-b^3
  let anchor := ((N:ℤ)-b).toNat
  let divisors := D.toNat.divisors
  let allowed := divisors.erase anchor
  have anchor_mem : anchor ∈ divisors := step_mem hb rfl
  have hanchor (G : MarkedGrid N a b) : stepTag G 2 = anchor := by
    have e₁ := G.val.property.2
    have e₂ := G.property.2
    exact congrArg Int.toNat (show G.val.val 2 2-G.val.val 1 2 = (N:ℤ)-b by omega)
  have good (G : MarkedGrid N a b) (j : I) (hj : j ≠ 2) : stepTag G j ∈ allowed := by
    apply Finset.mem_erase.mpr
    refine ⟨fun h => hj (stepTag_injective G (h.trans (hanchor G).symm)),?_⟩
    exact step_mem (column_lt G j) (gap_at G j)
  let code (G : MarkedGrid N a b) : ↥(allowed.offDiag) :=
    ⟨(stepTag G 0,stepTag G 1), Finset.mem_offDiag.mpr
      ⟨good G 0 (by decide),good G 1 (by decide),(stepTag_injective G).ne (by decide)⟩⟩
  have injective : Function.Injective code := by
    intro G H eq
    have pairs (j : I) (tag : stepTag G j = stepTag H j) :
        G.val.val 1 j = H.val.val 1 j ∧ G.val.val 2 j = H.val.val 2 j := by
      have hG := column_lt G j
      have hH := column_lt H j
      unfold stepTag at tag
      exact step_unique (G.val.property.1.2.1 1 j) (H.val.property.1.2.1 1 j) hG
        ((gap_at G j).trans (gap_at H j).symm) (by omega)
    have p₀ := pairs 0 (congrArg (fun c : ↥(allowed.offDiag) => c.val.1) eq)
    have p₁ := pairs 1 (congrArg (fun c : ↥(allowed.offDiag) => c.val.2) eq)
    have p₂ := pairs 2 ((hanchor G).trans (hanchor H).symm)
    have top (j : I) : G.val.val 0 j = H.val.val 0 j := by
      have bottom : G.val.val 2 j = H.val.val 2 j := by
        fin_cases j <;> first | exact p₀.2 | exact p₁.2 | exact p₂.2
      have r := rectangle G.val.property.1 0 2 j 0
      have s := rectangle H.val.property.1 0 2 j 0
      have low := p₀.2
      rw [low,bottom,G.property.1] at r
      rw [H.property.1] at s
      apply cube_mono.injective
      linarith only [r,s]
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    fin_cases i
    · exact top j
    · fin_cases j <;> first | exact p₀.1 | exact p₁.1 | exact p₂.1
    · fin_cases j <;> first | exact p₀.2 | exact p₁.2 | exact p₂.2
  calc
    Nat.card (MarkedGrid N a b) ≤ Nat.card ↥(allowed.offDiag) :=
      Nat.card_le_card_of_injective code injective
    _ = _ := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.offDiag_card]
      have h : allowed.card = divisors.card-1 := Finset.card_erase_of_mem anchor_mem
      calc
        _ = allowed.card * (allowed.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        _ = _ := by rw [h,Nat.sub_sub]

#print axioms common_decompositions_iff
#print axioms second_fiber_marks
#print axioms sum_polar
#print axioms difference_polar
#print axioms polar_pair_iff
#print axioms shared_sum_step_unique
#print axioms shared_difference_step_unique
#print axioms marked_fiber_le
#print axioms WholeSquareHeightCorner.corner_rectangles_iff
#print axioms WholeSquareHeightCorner.layer_le_divisor_cube
#print axioms WholeSquareSumsetAmplification.gap_step_injective
#print axioms AxialSearch.rectangle

end OMA.SemiMagicCubes.WholeSquareCommonDecompositions
