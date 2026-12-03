import TripleUniversal
import PrimitiveShapeScale

/-! Primitive rows with fixed relative offsets 0,m,n. The reduced denominator
of a row base identifies the cube class of every admissible scale. -/

namespace OMA.SemiMagicCubes.PrimitiveRowFibers

open CommonBaseDenominator FourRectangles ThreeRationalTranslates

private theorem row_gcd {m n : ℕ} (h : m.Coprime n) :
    ([0, m, n] : List ℕ).toFinset.gcd id = 1 := by
  simpa [Nat.Coprime, gcd_eq_nat_gcd] using h

/-- All integral cube checks for a row at its canonical scale. -/
theorem row_test {m n : ℕ} (h : m.Coprime n) {T : ℚ} (ht : 0 < T) :
    AtBase [0,m,n] T ↔ ∀ d ∈ [0,m,n], ∃ k : ℕ, T.num.natAbs + T.den*d = k^3 :=
  PrimitiveShapeBase.primitive_iff (by simp) (row_gcd h) ht

/-- A raw starting value and its normalized base at positive scale s. -/
theorem scaled_row {m n : ℕ} (h : m.Coprime n) {s T : ℚ} (hs : 0 < s) :
    s*T ∈ starts (s*m) (s*n) ↔ AtBase [0,m,n] T ∧ Cube (s/T.den) := by
  have cells_iff : (∀ d ∈ [0,m,n], Cube (s*(T+(d:ℕ)))) ↔
      Cube (s*T) ∧ Cube (s*T+s*m) ∧ Cube (s*T+s*n) := by simp [mul_add]
  constructor
  · rintro ⟨hp, h0, hm, hn⟩
    have ht := pos_of_mul_pos_right hp hs.le
    exact (PrimitiveShapeScale.rational_scale_iff (by simp) (row_gcd h) ht hs).mp
      (cells_iff.mpr ⟨h0, hm, hn⟩)
  · intro hrow
    obtain ⟨h0, hm, hn⟩ := cells_iff.mp
      ((PrimitiveShapeScale.rational_scale_iff (by simp) (row_gcd h) hrow.1.1 hs).mpr hrow)
    exact ⟨mul_pos hs hrow.1.1, h0, hm, hn⟩

/-- For every primitive non-progression row, positive normalized bases are unbounded. -/
theorem bases_unbounded {m n : ℕ} (hm : 0 < m) (hmn : m < n) (h : m.Coprime n)
    (hAP : n ≠ 2*m) (M : ℚ) : ∃ T : ℚ, M < T ∧ AtBase [0,m,n] T := by
  let k := max M 0
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hn' : (m : ℚ) < n := by exact_mod_cast hmn
  have hap' : (n : ℚ) ≠ 2*m := by exact_mod_cast hAP
  obtain ⟨b,s,hb,hs,hc⟩ := TripleUniversal.nonap_realizable
    (d1 := k) (d2 := k+m) (d3 := k+n) (by linarith) (by linarith) (by intro eq; apply hap'; linarith)
  let T := b/s+k
  have hbt : 0 < b/s := div_pos hb hs
  have ht : 0 < T := add_pos_of_pos_of_nonneg hbt (le_max_right _ _)
  have he (d : ℕ) : s * (T+d) = b + s*(k+d) := by dsimp [T]; field_simp; ring
  have cells : ∀ d ∈ [0,m,n], Cube (s*(T+(d:ℕ))) := by
    intro d hd
    have hd' : k + d ∈ ({k,k+m,k+n} : Set ℚ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp
    obtain ⟨y, _, hy⟩ := hc _ hd'
    exact ⟨y, hy.trans (he d).symm⟩
  refine ⟨T, lt_of_le_of_lt (le_max_left M 0) ?_,
    ((PrimitiveShapeScale.rational_scale_iff (by simp) (row_gcd h) ht hs).mp cells).1⟩
  dsimp only [T,k]
  linarith

/-- The official square exists exactly when three distinct normalized rows for
one primitive shape have reduced denominators in a common rational cube class. -/
theorem official_iff_three_denominators :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) ↔
      ∃ m n : ℕ, 0 < m ∧ m < n ∧ m.Coprime n ∧ ∃ T : Fin 3 → ℚ,
        Function.Injective T ∧ (∀ i, AtBase [0,m,n] (T i)) ∧
        ∀ i, Cube (((T 0).den : ℚ) / (T i).den) := by
  rw [official_iff_three_starts]
  constructor
  · rintro ⟨H,K,hH,hK,a,hi,ha⟩
    obtain ⟨m,n,s,hm,hmn,hcop,hs,rfl,rfl⟩ := primitive_shape hH hK
    let T (i : Fin 3) := a i / s
    have eq (i : Fin 3) : s*T i = a i := by dsimp only [T]; field_simp
    have rows (i : Fin 3) := (scaled_row hcop (T := T i) hs).mp ((eq i) ▸ ha i)
    refine ⟨m,n,hm,hmn,hcop,T, fun i j he => hi ((eq i).symm.trans
      ((congrArg (s*·) he).trans (eq j))), fun i => (rows i).1, ?_⟩
    intro i
    obtain ⟨x,hx⟩ := (rows i).2
    obtain ⟨y,hy⟩ := (rows 0).2
    refine ⟨x/y, ?_⟩
    rw [div_pow,hx,hy]
    have hn0 : ((T 0).den : ℚ) ≠ 0 := by exact_mod_cast (T 0).den_nz
    have hni : ((T i).den : ℚ) ≠ 0 := by exact_mod_cast (T i).den_nz
    field_simp
  · rintro ⟨m,n,hm,hmn,hcop,T,hinj,hadm,hclass⟩
    let s : ℚ := (T 0).den
    have hs : 0 < s := by dsimp [s]; exact_mod_cast (T 0).den_pos
    refine ⟨s*m,s*n,mul_pos hs (by exact_mod_cast hm),
      mul_lt_mul_of_pos_left (by exact_mod_cast hmn) hs,fun i => s*T i,
      (mul_right_injective₀ hs.ne').comp hinj,fun i => ?_⟩
    exact (scaled_row hcop hs).mpr ⟨hadm i,hclass i⟩

set_option maxRecDepth 8192 in
/-- Two different reduced denominators in the same class actually occur.
The canonical integer roots are (24,55,206) and (115,178,619). -/
theorem two_bases :
    AtBase [0,1147,65624] (13824/133) ∧ AtBase [0,1147,65624] (1520875/3591) ∧
      (13824/133 : ℚ) ≠ 1520875/3591 ∧ (13824/133 : ℚ).den = 133 ∧
      (1520875/3591 : ℚ).den = 3591 ∧ 3591 = 133*(3:ℕ)^3 := by
  have cop : Nat.Coprime 1147 65624 := by decide +kernel
  refine ⟨(row_test cop (by norm_num)).mpr ?_, (row_test cop (by norm_num)).mpr ?_, by decide +kernel⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨24, by decide +kernel⟩
    · exact ⟨55, by decide +kernel⟩
    · exact ⟨206, by decide +kernel⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨115, by decide +kernel⟩
    · exact ⟨178, by decide +kernel⟩
    · exact ⟨619, by decide +kernel⟩

#print axioms row_test
#print axioms scaled_row
#print axioms bases_unbounded
#print axioms official_iff_three_denominators
#print axioms two_bases

end OMA.SemiMagicCubes.PrimitiveRowFibers
