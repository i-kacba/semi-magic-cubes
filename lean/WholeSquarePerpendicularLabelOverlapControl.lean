import WitnessTripleContact

/-! Arithmetic certificates on the μ = 3/4 eight-cube fiber. -/
namespace OMA.SemiMagicCubes.WholeSquarePerpendicularLabelOverlapControl

open OMA.WitnessTripleContact Polynomial

def pivot (n : ℤ) : ℤ := 26048*n^2+26048*n-21904
def leftEdge (n : ℤ) : ℤ := 113220*n^2+178932*n+45177
def topEdge (n : ℤ) : ℤ := 103452*n^2+80364*n-12321

/-- Three corners of the ellipse specialization with t=(n+1)/n and
common scale 2368*n². -/
theorem scaled_edges (n : ℤ) (hn : n ≠ 0) :
    (pivot n : ℚ) = 2368*(n:ℚ)^2*aF (((n:ℚ)+1)/n) ∧
    (leftEdge n : ℚ) = 2368*(n:ℚ)^2*cF (((n:ℚ)+1)/n) ∧
    (topEdge n : ℚ) = 2368*(n:ℚ)^2*dF (((n:ℚ)+1)/n) := by
  have h : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩ <;> simp only [pivot, leftEdge, topEdge, aF, cF, dF] <;>
    push_cast <;> field_simp [h] <;> ring

/-- A crossed rectangle containing the pivot and left boundary has
uniformly bounded content in this integer presentation. -/
theorem left_content_dvd {n d : ℤ} (h₁ : d ∣ pivot n) (h₂ : d ∣ leftEdge n) :
    d ∣ 403734528 := by
  have h := dvd_add (dvd_mul_of_dvd_right h₁ (16830*n-9357))
    (dvd_mul_of_dvd_right h₂ (-3872*n+4400))
  rwa [show (16830*n-9357)*pivot n+(-3872*n+4400)*leftEdge n=403734528 by
    simp only [pivot, leftEdge]; ring] at h

/-- The other crossed rectangle has a separate uniform content bound. -/
theorem top_content_dvd {n d : ℤ} (h₁ : d ∣ pivot n) (h₂ : d ∣ topEdge n) :
    d ∣ 14938177536 := by
  have h := dvd_add (dvd_mul_of_dvd_right h₁ (-199914*n-801873))
    (dvd_mul_of_dvd_right h₂ (50336*n+213136))
  rwa [show (-199914*n-801873)*pivot n+(50336*n+213136)*topEdge n=14938177536 by
    simp only [pivot, topEdge]; ring] at h

/-- Primitive height of either crossed rectangle grows quadratically
even though all eight known cube values share the same additive grid. -/
theorem crossed_height_growth {n d e M N : ℤ} (hn : 1 ≤ n) (dp : 0 < d) (ep : 0 < e)
    (d₀ : d ∣ pivot n) (d₁ : d ∣ leftEdge n) (e₀ : e ∣ pivot n) (e₁ : e ∣ topEdge n)
    (hM : pivot n ≤ d*M) (hN : pivot n ≤ e*N) :
    n^2 ≤ 403734528*M ∧ n^2 ≤ 14938177536*N := by
  have base : n^2 ≤ pivot n := by
    dsimp [pivot]
    nlinarith only [hn, sq_nonneg n]
  have pp : 0 < pivot n := (sq_pos_of_pos (by omega : 0 < n)).trans_le base
  have mp := pos_of_mul_pos_right (pp.trans_le hM) dp.le
  have np := pos_of_mul_pos_right (pp.trans_le hN) ep.le
  exact ⟨base.trans (hM.trans (mul_le_mul_of_nonneg_right
    (Int.le_of_dvd (by decide) (left_content_dvd d₀ d₁)) mp.le)),
    base.trans (hN.trans (mul_le_mul_of_nonneg_right
      (Int.le_of_dvd (by decide) (top_content_dvd e₀ e₁)) np.le))⟩

/-- Along n ≡ -1 mod 31 the homogeneous ninth equation reduces to a
noncube modulo 31. This gives an explicit infinite eight-only progression. -/
theorem progression_no_ninth {n : ℕ} (hn : n ≠ 0) (h31 : (n : ZMod 31) = -1) :
    let t := ((n:ℚ)+1)/n
    ¬ ∃ w : ℚ, uF t ^ 3 + sF t ^ 3 - aF t ^ 3 = w ^ 3 := by
  dsimp only
  let t : ℚ := ((n:ℚ)+1)/n
  change ¬ ∃ w : ℚ, uF t ^ 3 + sF t ^ 3 - aF t ^ 3 = w ^ 3
  have obstruction : ¬ ∃ w : ℚ, (fFh ((n:ℤ)+1) n : ℚ) = w ^ 3 := by
    apply not_rat_cube_of_zmod (p := 31)
    have hmod : (fFh ((n:ℤ)+1) n : ZMod 31) = 12 := by
      unfold fFh
      push_cast
      rw [h31]
      decide +kernel
    rw [hmod]
    decide +kernel
  rintro ⟨w, hw⟩
  have eq := fiber_ninth t
  rw [ninth_scale, hw] at eq
  have yf : fF t = (1184*w) ^ 3 := by
    rw [← (eq_div_iff (by norm_num : (1184:ℚ)^3 ≠ 0)).mp eq]
    ring
  have fh : fF t * (n:ℚ)^6 = (fFh ((n:ℤ)+1) n : ℚ) := by
    simpa only [t, Int.cast_add, Int.cast_natCast, Int.cast_one] using fFh_hom ((n:ℤ)+1) hn
  apply obstruction
  refine ⟨1184*w*(n:ℚ)^2, ?_⟩
  rw [← fh, yf]
  ring

noncomputable def ninthPoly : ℚ[X] :=
  C 1337320749354533*X^6-C 486811393011186*X^5-C 117675907324197*X^4-
    C 84321881134652*X^3+C 24747729560715*X^2+C 210375916609998*X+C 210712070571029

theorem ninth_evaluation (t : ℚ) : ninthPoly.eval t = fF t := by
  simp [ninthPoly, fF]
  ring

theorem ninth_degree : ninthPoly.natDegree = 6 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h (k : ℕ) (hk : k ≤ 6) : n ≠ k := by omega
    simp only [ninthPoly, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), if_false, add_zero, sub_zero]
  · apply le_natDegree_of_ne_zero
    simp only [ninthPoly, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num

/-- Exact Bézout certificate over ℚ for the six simple branch roots. -/
theorem ninth_coprime_derivative : IsCoprime ninthPoly ninthPoly.derivative := by
  let L : ℚ[X] := 1091596634999787140874790015152263108322*X^4-
    1243904736675384188923653120308151570360*X^3+
    3148028371122251016126860045851821901452*X^2-
    4269872246862953658932400353045197600824*X+5158868600572730162511674883494209485474
  let M : ℚ[X] := -181932772499964523479131669192043851387*X^5+
    218355315012886730703043246634236499969*X^4-
    528564691308317097420764302743059789486*X^3+
    742598466063996819391021592057011130146*X^2-
    886868941071584052455037103068663670087*X+19956943579177943039662405444665577069
  let D : ℕ := 1091234344928750310174093135611445806830671002345668608
  have cert : L*ninthPoly+M*ninthPoly.derivative = (D : ℚ[X]) := by
    simp [L, M, D, ninthPoly, map_ofNat]
    ring
  refine ⟨C (1/(D:ℚ))*L, C (1/(D:ℚ))*M, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, cert, ← map_natCast C D, ← map_mul]
  norm_num [D]

#print axioms scaled_edges
#print axioms left_content_dvd
#print axioms top_content_dvd
#print axioms crossed_height_growth
#print axioms progression_no_ninth
#print axioms ninth_evaluation
#print axioms ninth_degree
#print axioms ninth_coprime_derivative

end OMA.SemiMagicCubes.WholeSquarePerpendicularLabelOverlapControl
