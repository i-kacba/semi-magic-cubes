import WholeSquareWideArithmeticExplicit

/-! Endpoint step contrasts on the entire wide real chart. -/
namespace OMA.SemiMagicCubes.WholeSquareWideEndpoint

open ResearchClaims

abbrev I := Fin 3

def chord (a b : ℝ) : ℝ := a ^ 2 + a*b + b ^ 2

theorem cube_gap (a b : ℝ) : b ^ 3 - a ^ 3 = (b-a)*chord a b := by
  unfold chord
  ring

private theorem chord_min {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) :
    3*a^2 ≤ chord a b := by
  unfold chord
  nlinarith only [mul_nonneg a0 (sub_nonneg.mpr ab),
    mul_nonneg (a0.trans ab) (sub_nonneg.mpr ab)]

private theorem chord_max {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) :
    chord a b ≤ 3*b^2 := by
  unfold chord
  nlinarith only [mul_nonneg a0 (sub_nonneg.mpr ab),
    mul_nonneg (a0.trans ab) (sub_nonneg.mpr ab)]

/-- Expansion in the small parameter H/b³ at the upper endpoint. -/
theorem endpoint_remainder {a b : ℝ} (ap : 0 < a) (ab : a < b) :
    let H := b^3-a^3
    0 < (b-a)-H/(3*b^2) ∧ (b-a)-H/(3*b^2) ≤ H^2/b^5 := by
  let H := b^3-a^3
  let h := b-a
  have bp := ap.trans ab
  have hp : 0 < h := sub_pos.mpr ab
  have hb : h ≤ b := by dsimp [h]; linarith only [ap]
  have factor : H = h*chord a b := cube_gap a b
  have hH : h*b^2 ≤ H := by
    rw [factor]
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold chord
    nlinarith only [sq_nonneg a, mul_nonneg ap.le bp.le]
  have rem : h-H/(3*b^2) = h^2/b-h^3/(3*b^2) := by
    dsimp [h,H]
    field_simp [bp.ne']
    ring
  have rp : h-H/(3*b^2) = h^2*(3*b-h)/(3*b^2) := by
    rw [rem]
    field_simp [bp.ne']
  refine ⟨?_, ?_⟩
  · rw [rp]
    exact div_pos (mul_pos (pow_pos hp _) (by linarith only [bp,hb])) (by positivity)
  have he : h ≤ H/b^2 := (le_div_iff₀ (pow_pos bp 2)).mpr hH
  calc
    _ ≤ h^2/b := by rw [rem]; exact sub_le_self _ (by positivity)
    _ ≤ (H/b^2)^2/b := div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le he 2) bp.le
    _ = _ := by
      field_simp [bp.ne']
      ring

private theorem step_mono {a b c d : ℝ} (ap : 0 < a) (ab : a < b)
    (ac : a < c) (eq : a^3+d^3=b^3+c^3) :
    d-c < b-a := by
  have p := mul_pos
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) (sub_pos.mpr ab)) (sub_pos.mpr ac))
    (add_pos (ap.trans ab) (ap.trans ac))
  have e : (b+c-a)^3-d^3 = 3*(b-a)*(c-a)*(b+c) := by linear_combination -eq
  have h : d^3 < (b+c-a)^3 := sub_pos.mp (e.symm ▸ p)
  have lt := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).lt_iff_lt.mp h
  linarith only [lt]

/-- The endpoint discrepancy differs from the difference of the quadratic
chord approximations by at most the low-end second-power error. -/
theorem endpoint_crosscheck {a b c d : ℝ} (ap : 0 < a) (ab : a < b)
    (ac : a < c) (bd : b < d) (cd : c < d) (eq : a^3+d^3=b^3+c^3) :
    let H := b^3-a^3
    |((b-a)-(d-c)) - (H/(3*b^2)-H/(3*d^2))| ≤ H^2/b^5 := by
  let H := b^3-a^3
  have bp := ap.trans ab
  have r := endpoint_remainder ap ab
  have s := endpoint_remainder (ap.trans ac) cd
  have same : d^3-c^3 = H := by dsimp [H]; linear_combination eq
  dsimp only at r s
  rw [same] at s
  have hb : (0:ℝ) < b^5 := pow_pos bp _
  have small : H^2/d^5 ≤ H^2/b^5 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hb (pow_le_pow_left₀ bp.le bd.le 5)
  exact abs_le.mpr ⟨by linarith only [r.1,s.2,small], by linarith only [r.2,s.1]⟩

/-- On a transverse span of at least 7/16 of Z³, the low-end step is at
most four times the integer discrepancy. The least root can be small. -/
theorem long_discrepancy {a b c d Z : ℝ} (ap : 0 < a) (ab : a < b)
    (ac : a < c) (bd : b < d) (cd : c < d) (dz : d ≤ Z)
    (eq : a^3+d^3=b^3+c^3) (long : 7*Z^3 ≤ 16*(c^3-a^3)) :
    b-a ≤ 4*((b-a)-(d-c)) := by
  have cp := ap.trans ac
  have dp := (ap.trans ab).trans bd
  let V := c^3-a^3
  have av : a ≤ (41/48)*c := by
    have low : 7*c^3 ≤ 16*V :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le (cd.le.trans dz) 3) (by norm_num)).trans long
    have high : V ≤ (c-a)*(3*c^2) := by
      rw [show V = c^3-a^3 from rfl, cube_gap]
      exact mul_le_mul_of_nonneg_left (chord_max ap.le ac.le) (sub_nonneg.mpr ac.le)
    have h : (7*c) * c^2 ≤ (48*(c-a)) * c^2 := by linear_combination low + 16*high
    have r := le_of_mul_le_mul_right h (sq_pos_of_pos cp)
    linarith only [r]
  have bv : b ≤ (41/48)*d := by
    have same : V = d^3-b^3 := by dsimp [V]; linear_combination -eq
    have low : 7*d^3 ≤ 16*V :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le dz 3) (by norm_num)).trans long
    have high : V ≤ (d-b)*(3*d^2) := by
      rw [same, cube_gap]
      exact mul_le_mul_of_nonneg_left (chord_max (ap.trans ab).le bd.le) (sub_nonneg.mpr bd.le)
    have h : (7*d) * d^2 ≤ (48*(d-b)) * d^2 := by linear_combination low + 16*high
    have r := le_of_mul_le_mul_right h (sq_pos_of_pos dp)
    linarith only [r]
  have aa := mul_le_mul av av ap.le (by positivity : 0 ≤ (41/48:ℝ)*c)
  have bb := mul_le_mul bv bv (ap.trans ab).le (by positivity : 0 ≤ (41/48:ℝ)*d)
  have cross := mul_le_mul av bv (ap.trans ab).le (by positivity : 0 ≤ (41/48:ℝ)*c)
  have nonneg : 0 ≤ c*d := mul_nonneg cp.le dp.le
  have small : chord a b ≤ (3/4)*chord c d := by
    unfold chord
    nlinarith only [aa, bb, cross, nonneg, sq_nonneg c, sq_nonneg d]
  have cc : 0 < chord c d := by unfold chord; positivity
  have common : (d-c)*chord c d = (b-a)*chord a b := by
    rw [← cube_gap, ← cube_gap]
    linear_combination eq
  have mul := common.le.trans (mul_le_mul_of_nonneg_left small (sub_nonneg.mpr ab.le))
  have hit : (d-c)*chord c d ≤ ((3/4)*(b-a))*chord c d := by
    apply mul.trans_eq
    ring
  linarith only [le_of_mul_le_mul_right hit cc]

/-- All four endpoints can vary. The same positive root step contrast
has a lower and upper bound in terms of the two perpendicular cube gaps. -/
theorem contrast_band {a b c d : ℝ} (ap : 0 < a) (ab : a < b)
    (ac : a < c) (bd : b < d) (cd : c < d) (eq : a^3+d^3=b^3+c^3) :
    let H := b^3-a^3
    let V := c^3-a^3
    let E := (b-a)-(d-c)
    2*a*H*V ≤ 9*d^6*E ∧ 9*a^6*E ≤ 2*d*H*V := by
  let H := b^3-a^3
  let V := c^3-a^3
  let E := (b-a)-(d-c)
  let A := chord a b
  let B := chord c d
  let w := (c-a)+(d-b)
  have bp := ap.trans ab
  have cp := ap.trans ac
  have dp := cp.trans cd
  have hp : 0 < H := sub_pos.mpr ((Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) ab)
  have ep : 0 < E := sub_pos.mpr (step_mono ap ab ac eq)
  have e1 : H = (b-a)*A := cube_gap a b
  have e2 : H = (d-c)*B := by
    dsimp [H,B]
    rw [←cube_gap]
    linear_combination -eq
  have id : E*(A*B) = H*(B-A) := by
    unfold E
    linear_combination -B*e1 + A*e2
  have v1 : V = (c-a)*chord a c := cube_gap a c
  have v2 : V = (d-b)*chord b d := by
    dsimp [V]
    rw [←cube_gap]
    linear_combination -eq
  have aam : 3*a^2 ≤ 3*b^2 := by gcongr
  have ccd : 3*c^2 ≤ 3*d^2 := by gcongr
  have wlow : 3*a^2*w ≤ 2*V := by
    have l := mul_le_mul_of_nonneg_left (chord_min ap.le ac.le) (sub_nonneg.mpr ac.le)
    have r := mul_le_mul_of_nonneg_left (aam.trans (chord_min bp.le bd.le))
      (sub_nonneg.mpr bd.le)
    rw [←v1] at l
    rw [←v2] at r
    unfold w
    linarith only [l,r]
  have whigh : 2*V ≤ 3*d^2*w := by
    have l := mul_le_mul_of_nonneg_left ((chord_max ap.le ac.le).trans ccd)
      (sub_nonneg.mpr ac.le)
    have r := mul_le_mul_of_nonneg_left (chord_max bp.le bd.le) (sub_nonneg.mpr bd.le)
    rw [←v1] at l
    rw [←v2] at r
    unfold w
    linarith only [l,r]
  have tlo : 3*a*w ≤ B-A := by
    have l := mul_le_mul_of_nonneg_left (show 3*a ≤ c+a+d by linarith only [ac,ab,bd])
      (sub_nonneg.mpr ac.le)
    have r := mul_le_mul_of_nonneg_left (show 3*a ≤ a+d+b by linarith only [ab,bd])
      (sub_nonneg.mpr bd.le)
    unfold w A B chord
    linarith only [l,r]
  have thi : B-A ≤ 3*d*w := by
    have l := mul_le_mul_of_nonneg_left (show c+a+d ≤ 3*d by linarith only [cd,ab,bd])
      (sub_nonneg.mpr ac.le)
    have r := mul_le_mul_of_nonneg_left (show a+d+b ≤ 3*d by linarith only [ab,bd])
      (sub_nonneg.mpr bd.le)
    unfold w A B chord
    linarith only [l,r]
  have ttlo : 2*a*V ≤ d^2*(B-A) := calc
    _ ≤ a*(3*d^2*w) := by have h := mul_le_mul_of_nonneg_left whigh ap.le; linarith only [h]
    _ = d^2*(3*a*w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left tlo (sq_nonneg d)
  have tthi : a^2*(B-A) ≤ 2*d*V := calc
    _ ≤ a^2*(3*d*w) := mul_le_mul_of_nonneg_left thi (sq_nonneg a)
    _ = d*(3*a^2*w) := by ring
    _ ≤ _ := by have h := mul_le_mul_of_nonneg_left wlow dp.le; linarith only [h]
  have Alo : 3*a^2 ≤ A := chord_min ap.le ab.le
  have Blo : 3*a^2 ≤ B :=
    (show 3*a^2 ≤ 3*c^2 by gcongr).trans (chord_min cp.le cd.le)
  have Ahi : A ≤ 3*d^2 :=
    (chord_max ap.le ab.le).trans (show 3*b^2 ≤ 3*d^2 by gcongr)
  have Bhi : B ≤ 3*d^2 := chord_max cp.le cd.le
  have A0 : 0 ≤ A := (by positivity : 0 ≤ 3*a^2).trans Alo
  have B0 : 0 ≤ B := (by positivity : 0 ≤ 3*a^2).trans Blo
  have denlo : 9*a^4 ≤ A*B := by
    have h := mul_le_mul Alo Blo (by positivity : 0 ≤ 3*a^2) A0
    linarith only [h]
  have denhi : A*B ≤ 9*d^4 := by
    have h := mul_le_mul Ahi Bhi B0 (by positivity : 0 ≤ 3*d^2)
    linarith only [h]
  constructor
  · calc
      _ ≤ H*(d^2*(B-A)) := by
        have h := mul_le_mul_of_nonneg_left ttlo hp.le
        linarith only [h]
      _ = d^2*(E*(A*B)) := by rw [id]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left denhi (mul_nonneg (sq_nonneg d) ep.le)
        linarith only [h]
  · calc
      _ ≤ a^2*(E*(A*B)) := by
        have h := mul_le_mul_of_nonneg_left denlo (mul_nonneg (sq_nonneg a) ep.le)
        linarith only [h]
      _ = H*(a^2*(B-A)) := by rw [id]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left tthi hp.le
        linarith only [h]

private theorem box_identity {g : Grid ℝ} (hg : SortedRootGrid g) (i k j l : I) :
    g i j ^ 3 + g k l ^ 3 = g i l ^ 3 + g k j ^ 3 := by
  have a := hg.2.2.2.2
  linear_combination a i j + a k l - a i l - a k j

private theorem max_bound {g : Grid ℝ} (hg : SortedRootGrid g) (i j : I) :
    g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (Fin.le_last j)).trans ((hg.2.2.2.1 2).monotone (Fin.le_last i))

private theorem min_bound {g : Grid ℝ} (hg : SortedRootGrid g) (i j : I) :
    g 0 0 ≤ g i j :=
  ((hg.2.2.1 0).monotone (Nat.zero_le j.val)).trans
    ((hg.2.2.2.1 j).monotone (Nat.zero_le i.val))

/-- The wide branch always admits transport along an axis of length at
least 7/16 of the maximum cube. Transposition exchanges the two results. -/
theorem wide_long_axis {g : Grid ℝ} (hg : SortedRootGrid g) (wide : 2*g 0 0 < g 2 2) :
    7*g 2 2^3 ≤ 16*(g 2 0^3-g 0 0^3) ∨
    7*g 2 2^3 ≤ 16*(g 0 2^3-g 0 0^3) := by
  have w := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) wide
  have e := box_identity hg 0 2 0 2
  by_contra ht
  push Not at ht
  nlinarith only [w, e, ht.1, ht.2]

private theorem cast_grid {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l e
    change (g i k : ℝ) = (g j l : ℝ) at e
    exact hg.1 (by exact_mod_cast e)
  · intro i j
    change (0 : ℝ) < (g i j : ℝ)
    exact_mod_cast hg.2.1 i j
  · intro i j l jl
    change (g i j : ℝ) < (g i l : ℝ)
    exact_mod_cast hg.2.2.1 i jl
  · intro j i k ik
    change (g i j : ℝ) < (g k j : ℝ)
    exact_mod_cast hg.2.2.2.1 j ik
  · intro i j
    change (g i j : ℝ)^3 + (g 0 0 : ℝ)^3 = (g i 0 : ℝ)^3 + (g 0 j : ℝ)^3
    exact_mod_cast hg.2.2.2.2 i j

/-- A bounded discrepancy over the long axis gives an explicit common
height cap from the three parallel steps. -/
theorem height_of_long_discrepancy (beg : WholeSquareParallelExplicit.BEGCubic)
    {g : Grid ℤ} (hg : SortedRootGrid g) {j l : I} (jl : j < l) {K : ℕ}
    (long : 7*g 2 2^3 ≤ 16*(g 2 0^3-g 0 0^3))
    (cap : (g 0 l-g 0 j)-(g 2 l-g 2 j) ≤ (K:ℤ)) :
    g 2 2 ≤ (WholeSquareParallelExplicit.parallelBound (4*K) : ℤ) := by
  let G : Grid ℝ := fun i j => (g i j : ℝ)
  have hs : SortedRootGrid G := cast_grid hg
  have v : G 2 j^3-G 0 j^3 = G 2 0^3-G 0 0^3 := by
    have a := box_identity hs 0 2 0 j
    linear_combination a
  have long' : 7*G 2 2^3 ≤ 16*(G 2 j^3-G 0 j^3) := by
    rw [v]
    dsimp [G]
    exact_mod_cast long
  have h := long_discrepancy (hs.2.1 0 j) (hs.2.2.1 0 jl)
    (hs.2.2.2.1 j (by decide : (0:I)<2)) (hs.2.2.2.1 l (by decide : (0:I)<2))
    (hs.2.2.1 2 jl) (max_bound hs 2 l) (box_identity hs 0 2 j l) long'
  have step : g 0 l-g 0 j ≤ (4:ℤ)*(K:ℤ) := by
    have h' : (G 0 l-G 0 j)-(G 2 l-G 2 j) ≤ (K:ℝ) := by
      dsimp [G]
      exact_mod_cast cap
    exact_mod_cast (show (g 0 l:ℝ) - (g 0 j:ℝ) ≤ 4*(K:ℝ) by
      change G 0 l-G 0 j ≤ _
      linarith only [h,h'])
  apply WholeSquareParallelExplicit.height_of_parallel_steps beg hg jl
  intro i
  have top : g i l-g i j ≤ g 0 l-g 0 j := by
    by_cases e : i = 0
    · simp [e]
    have p : (0:I) < i := lt_of_le_of_ne (show (0:I) ≤ i from Nat.zero_le i.val) (Ne.symm e)
    have h := step_mono (hs.2.1 0 j) (hs.2.2.1 0 jl) (hs.2.2.2.1 j p)
      (box_identity hs 0 i j l)
    exact_mod_cast (show (g i l:ℝ)-(g i j:ℝ) ≤ (g 0 l:ℝ)-(g 0 j:ℝ) from h.le)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using top.trans step

/-- This covers the two choices of long axis at every wide grid. Beyond
the explicit cap every contrast transported across each long axis exceeds K. -/
theorem wide_long_contrasts (beg : WholeSquareParallelExplicit.BEGCubic)
    {g : Grid ℤ} (hg : SortedRootGrid g) (wide : 2*g 0 0 < g 2 2) (K : ℕ) :
    g 2 2 ≤ (WholeSquareParallelExplicit.parallelBound (4*K) : ℤ) ∨
      (7*g 2 2^3 ≤ 16*(g 2 0^3-g 0 0^3) ∧
        ∀ j l : I, j < l → (K:ℤ) < (g 0 l-g 0 j)-(g 2 l-g 2 j)) ∨
      (7*g 2 2^3 ≤ 16*(g 0 2^3-g 0 0^3) ∧
        ∀ i k : I, i < k → (K:ℤ) < (g k 0-g i 0)-(g k 2-g i 2)) := by
  by_cases low : g 2 2 ≤ (WholeSquareParallelExplicit.parallelBound (4*K) : ℤ)
  · exact Or.inl low
  right
  have large := wide_long_axis (cast_grid hg)
    (show (2:ℝ)*(g 0 0:ℝ) < (g 2 2:ℝ) by exact_mod_cast wide)
  rcases large with v | h
  · have v' : 7*g 2 2^3 ≤ 16*(g 2 0^3-g 0 0^3) := by
      exact_mod_cast (show (7:ℝ)*(g 2 2:ℝ)^3 ≤ 16*((g 2 0:ℝ)^3-(g 0 0:ℝ)^3) from v)
    exact Or.inl ⟨v',fun j l jl => lt_of_not_ge
      (fun small => low (height_of_long_discrepancy beg hg jl v' small))⟩
  · have h' : 7*g 2 2^3 ≤ 16*(g 0 2^3-g 0 0^3) := by
      exact_mod_cast (show (7:ℝ)*(g 2 2:ℝ)^3 ≤ 16*((g 0 2:ℝ)^3-(g 0 0:ℝ)^3) from h)
    exact Or.inr ⟨h',fun i k ik => lt_of_not_ge
      (fun small => low (height_of_long_discrepancy beg (AxialSearch.transpose_grid hg)
        ik h' small))⟩

abbrev Profile := Fin 4 → ℝ

def lastGap (p : Profile) : ℝ := 1 - (p 0 + p 1 + p 2 + p 3)

def gaps (p : Profile) (i : Fin 4) : ℝ := (![p 1,p 2,p 3,lastGap p] : Fin 4 → ℝ) i

def rowOffset (p : Profile) (i : I) : ℝ := (![0,p 1,p 1+p 2] : I → ℝ) i

def colOffset (p : Profile) (j : I) : ℝ := (![0,p 3,p 3+lastGap p] : I → ℝ) j

def cubeValue (p : Profile) (i j : I) : ℝ := p 0 + rowOffset p i + colOffset p j

def chamber : Set Profile :=
  {p | 0 < p 0 ∧ p 0 < 1/8 ∧ (∀ i, 0 < gaps p i) ∧ Function.Injective2 (cubeValue p)}

def interior : Set Profile :=
  {p | 1/64 < p 0 ∧ p 0 < 3/32 ∧ (∀ i, 1/100 < gaps p i) ∧
    ∀ i j k l : I, (i,j) ≠ (k,l) → 1/100 < |cubeValue p i j-cubeValue p k l|}

private theorem cont_value (i j : I) : Continuous (fun p => cubeValue p i j) := by
  fin_cases i <;> fin_cases j <;> simp only [cubeValue,rowOffset,colOffset,lastGap]
  all_goals fun_prop

theorem interior_open : IsOpen interior := by
  classical
  have g : IsOpen {p : Profile | ∀ i, 1/100 < gaps p i} := by
    have eq : {p : Profile | ∀ i, 1/100 < gaps p i} =
        ⋂ i, {p : Profile | 1/100 < gaps p i} := by ext; simp
    rw [eq]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    fin_cases i <;> simp only [gaps,lastGap]
    all_goals fun_prop
  have s : IsOpen {p : Profile | ∀ i j k l : I, (i,j) ≠ (k,l) →
      1/100 < |cubeValue p i j-cubeValue p k l|} := by
    have eq : {p : Profile | ∀ i j k l : I, (i,j) ≠ (k,l) →
        1/100 < |cubeValue p i j-cubeValue p k l|} =
        ⋂ i : I, ⋂ j : I, ⋂ k : I, ⋂ l : I, {p : Profile |
          (i,j) ≠ (k,l) → 1/100 < |cubeValue p i j-cubeValue p k l|} := by
      ext
      simp
    rw [eq]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro k
    apply isOpen_iInter_of_finite
    intro l
    by_cases h : (i,j) = (k,l)
    · simp [h]
    · simpa [h] using isOpen_lt (f := fun _ : Profile => (1/100:ℝ))
        continuous_const (((cont_value i j).sub (cont_value k l)).abs)
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter (g.inter s))

theorem interior_nonempty : interior.Nonempty := by
  let p : Profile := ![1/16,135/448,240/448,15/448]
  have p0 : p 0 = (1:ℝ)/16 := rfl
  have p1 : p 1 = (135:ℝ)/448 := rfl
  have p2 : p 2 = (240:ℝ)/448 := rfl
  have p3 : p 3 = (15:ℝ)/448 := rfl
  let q : Grid ℤ := ![![28,43,73],![163,178,208],![403,418,448]]
  have tab : ∀ i j : I, cubeValue p i j = (q i j:ℝ)/448 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cubeValue,rowOffset,colOffset,lastGap,p0,p1,p2,p3,q,Matrix.cons_val_two]
  have sep : ∀ i j k l : I, (i,j) ≠ (k,l) → (15:ℤ) ≤ |q i j-q k l| := by
    decide +kernel
  have first : 1/64 < p 0 ∧ p 0 < 3/32 := by rw [p0]; norm_num
  refine ⟨p, first.1, first.2, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (1:ℝ)/100 < p 1
      rw [p1]
      norm_num
    · change (1:ℝ)/100 < p 2
      rw [p2]
      norm_num
    · change (1:ℝ)/100 < p 3
      rw [p3]
      norm_num
    · change (1:ℝ)/100 < lastGap p
      norm_num [lastGap,p0,p1,p2,p3]
  · intro i j k l h
    have d : (15:ℝ) ≤ |(q i j:ℝ)-(q k l:ℝ)| := by exact_mod_cast sep i j k l h
    rw [tab, tab, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 448)]
    exact (by norm_num : (1:ℝ)/100 < 15/448).trans_le
      (div_le_div_of_nonneg_right d (by norm_num))

theorem interior_subset : interior ⊆ chamber := by
  rintro p ⟨p0,p1,g,s⟩
  refine ⟨(by norm_num : (0:ℝ) < 1/64).trans p0,p1.trans (by norm_num),
    fun i => (by norm_num : (0:ℝ) < 1/100).trans (g i),?_⟩
  intro i k j l e
  by_contra h
  have ne : (i,j) ≠ (k,l) := fun z => h ⟨congrArg Prod.fst z,congrArg Prod.snd z⟩
  have p := s i j k l ne
  rw [e,sub_self,abs_zero] at p
  norm_num at p

private theorem offsets_row {p : Profile} (hp : p ∈ chamber) : StrictMono (rowOffset p) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h1 := hp.2.2.1 0
  have h2 := hp.2.2.1 1
  change 0 < p 1 at h1
  change 0 < p 2 at h2
  fin_cases i
  · exact h1
  · change p 1 < p 1 + p 2
    linarith only [h2]

private theorem offsets_col {p : Profile} (hp : p ∈ chamber) : StrictMono (colOffset p) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h1 := hp.2.2.1 2
  have h2 := hp.2.2.1 3
  change 0 < p 3 at h1
  change 0 < lastGap p at h2
  fin_cases i
  · exact h1
  · change p 3 < p 3 + lastGap p
    linarith only [h2]

private theorem value_pos {p : Profile} (hp : p ∈ chamber) (i j : I) :
    0 < cubeValue p i j := by
  have h1 : 0 ≤ rowOffset p i := (offsets_row hp).monotone (show (0:I) ≤ i from Nat.zero_le _)
  have h2 : 0 ≤ colOffset p j := (offsets_col hp).monotone (show (0:I) ≤ j from Nat.zero_le _)
  unfold cubeValue
  linarith only [hp.1,h1,h2]

noncomputable def realGrid (p : Profile) (Z : ℝ) (i j : I) : ℝ :=
  Z * (cubeValue p i j) ^ ((3:ℝ)⁻¹)

theorem realGrid_cube {p : Profile} (hp : p ∈ chamber) (Z : ℝ) (i j : I) :
    realGrid p Z i j ^ 3 = Z^3*cubeValue p i j := by
  rw [realGrid,mul_pow]
  congr 1
  exact Real.rpow_inv_natCast_pow (value_pos hp i j).le (by decide : (3:ℕ) ≠ 0)

theorem realGrid_sorted {p : Profile} (hp : p ∈ chamber) {Z : ℝ} (Zp : 0 < Z) :
    SortedRootGrid (realGrid p Z) := by
  let mono := Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)
  have zp := pow_pos Zp 3
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j k l e
    have c := congrArg (fun x : ℝ => x^3) e
    rw [realGrid_cube hp,realGrid_cube hp] at c
    exact hp.2.2.2 (mul_left_cancel₀ zp.ne' c)
  · intro i j
    exact mul_pos Zp (Real.rpow_pos_of_pos (value_pos hp i j) _)
  · intro i j l jl
    apply mono.lt_iff_lt.mp
    rw [realGrid_cube hp,realGrid_cube hp]
    apply mul_lt_mul_of_pos_left _ zp
    unfold cubeValue
    linarith only [offsets_col hp jl]
  · intro j i k ik
    apply mono.lt_iff_lt.mp
    change realGrid p Z i j ^ 3 < realGrid p Z k j ^ 3
    rw [realGrid_cube hp,realGrid_cube hp]
    apply mul_lt_mul_of_pos_left _ zp
    unfold cubeValue
    linarith only [offsets_row hp ik]
  · intro i j
    simp only [realGrid_cube hp,cubeValue,rowOffset,colOffset]
    ring

private theorem value_top (p : Profile) : cubeValue p 2 2 = 1 := by
  simp [cubeValue,rowOffset,colOffset,lastGap]
  ring

theorem realGrid_top {p : Profile} (hp : p ∈ chamber) {Z : ℝ} :
    realGrid p Z 2 2 = Z := by
  apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
  change realGrid p Z 2 2 ^ 3 = Z ^ 3
  rw [realGrid_cube hp, value_top, mul_one]

private theorem wide_from_profile {p : Profile} (hp : p ∈ chamber) {Z : ℝ} (Zp : 0 < Z) :
    2*realGrid p Z 0 0 < Z := by
  apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).lt_iff_lt.mp
  rw [mul_pow,realGrid_cube hp]
  have t : cubeValue p 0 0 < 1/8 := by simpa [cubeValue,rowOffset,colOffset] using hp.2.1
  nlinarith only [mul_lt_mul_of_pos_left t (pow_pos Zp 3)]

private theorem interior_anchor {p : Profile} (hp : p ∈ interior) {Z : ℝ} (Zp : 0 < Z) :
    Z/4 ≤ realGrid p Z 0 0 := by
  apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).le_iff_le.mp
  rw [realGrid_cube (interior_subset hp)]
  have t : (1:ℝ)/64 < cubeValue p 0 0 := by
    simpa [cubeValue,rowOffset,colOffset] using hp.1
  nlinarith only [mul_lt_mul_of_pos_left t (pow_pos Zp 3)]

private theorem interior_gap {p : Profile} (hp : p ∈ interior) {Z : ℝ} (Zp : 0 < Z)
    {i j k l : I} (ordered : realGrid p Z i j < realGrid p Z k l)
    (ne : (i,j) ≠ (k,l)) :
    Z^3/100 ≤ realGrid p Z k l ^ 3 - realGrid p Z i j ^ 3 := by
  have c := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) ordered
  change realGrid p Z i j ^ 3 < realGrid p Z k l ^ 3 at c
  rw [realGrid_cube (interior_subset hp), realGrid_cube (interior_subset hp)] at c
  have r := lt_of_mul_lt_mul_left c (pow_nonneg Zp.le 3)
  have s := hp.2.2.2 k l i j (Ne.symm ne)
  rw [abs_of_pos (sub_pos.mpr r)] at s
  rw [realGrid_cube (interior_subset hp), realGrid_cube (interior_subset hp), ←mul_sub]
  have h := mul_lt_mul_of_pos_left s (pow_pos Zp 3)
  linarith only [h]

/-- Every physical choice of anchor and normalizer in the interior misses
an anchor saving. Every endpoint discrepancy is at least linear in Z. -/
theorem interior_all_cards {p : Profile} (hp : p ∈ interior) {Z : ℝ} (Zp : 0 < Z) :
    let g := realGrid p Z
    SortedRootGrid g ∧ g 2 2 = Z ∧ 2*g 0 0 < Z ∧
    (∀ i j k l : I, (1:ℝ)/4 ≤ g i j / g k l) ∧
    ∀ {i k j l : I}, i < k → j < l → Z/180000 ≤ (g i l-g i j)-(g k l-g k j) := by
  let g := realGrid p Z
  have gp := interior_subset hp
  have gs := realGrid_sorted gp Zp
  have top : realGrid p Z 2 2 = Z := realGrid_top gp
  have upper (i j : I) : g i j ≤ Z := (max_bound gs i j).trans_eq top
  have lower (i j : I) : Z/4 ≤ g i j := (interior_anchor hp Zp).trans (min_bound gs i j)
  refine ⟨gs,top,wide_from_profile gp Zp,?_,?_⟩
  · intro i j k l
    apply (le_div_iff₀ (gs.2.1 k l)).mpr
    linarith only [upper k l,lower i j]
  · intro i k j l ik jl
    let a := g i j
    let b := g i l
    let c := g k j
    let d := g k l
    let H := b^3-a^3
    let V := c^3-a^3
    let E := (b-a)-(d-c)
    have ap : 0 < a := gs.2.1 _ _
    have ab : a < b := gs.2.2.1 i jl
    have ac : a < c := gs.2.2.2.1 j ik
    have bd : b < d := gs.2.2.2.1 l ik
    have cd : c < d := gs.2.2.1 k jl
    have e := box_identity gs i k j l
    have loH : Z^3/100 ≤ H := interior_gap hp Zp ab (fun h => jl.ne (congrArg Prod.snd h))
    have loV : Z^3/100 ≤ V := interior_gap hp Zp ac (fun h => ik.ne (congrArg Prod.fst h))
    have loA : Z/4 ≤ a := lower i j
    have leD : d ≤ Z := upper k l
    have ep : 0 ≤ E := sub_nonneg.mpr (step_mono ap ab ac e).le
    have l : 2*a*H*V ≤ 9*d^6*E := (contrast_band ap ab ac bd cd e).1
    have low : 2*(Z/4)*(Z^3/100)*(Z^3/100) ≤ 2*a*H*V := by
      have l1 : 2*(Z/4)*(Z^3/100) ≤ 2*a*H :=
        mul_le_mul (by linarith only [loA]) loH (by positivity) (by positivity)
      exact mul_le_mul l1 loV (by positivity) ((by positivity : 0 ≤ 2*(Z/4)*(Z^3/100)).trans l1)
    have hi : 9*d^6*E ≤ 9*Z^6*E := by
      have dp : 0 < d := gs.2.1 _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le leD 6) (by norm_num)) ep
    have cancelled : (Z/180000)*Z^6 ≤ E*Z^6 := by
      have h := low.trans (l.trans hi)
      linarith only [h]
    exact le_of_mul_le_mul_right cancelled (pow_pos Zp 6)

noncomputable def profileOf (g : Grid ℝ) : Profile :=
  ![g 0 0^3/g 2 2^3, (g 1 0^3-g 0 0^3)/g 2 2^3,
    (g 2 0^3-g 1 0^3)/g 2 2^3, (g 0 1^3-g 0 0^3)/g 2 2^3]

private theorem profile_row (g : Grid ℝ) (i : I) :
    rowOffset (profileOf g) i = (g i 0^3-g 0 0^3)/g 2 2^3 := by
  fin_cases i
  · simp [rowOffset]
  · rfl
  · simp [rowOffset,profileOf]
    ring

private theorem profile_col {g : Grid ℝ} (hg : SortedRootGrid g) (j : I) :
    colOffset (profileOf g) j = (g 0 j^3-g 0 0^3)/g 2 2^3 := by
  have zp : g 2 2 ≠ 0 := (hg.2.1 2 2).ne'
  fin_cases j
  · simp [colOffset]
  · rfl
  · have eq := box_identity hg 0 2 0 2
    simp [colOffset, profileOf,lastGap]
    field_simp [zp]
    linear_combination eq

theorem profile_values {g : Grid ℝ} (hg : SortedRootGrid g) (i j : I) :
    cubeValue (profileOf g) i j = g i j^3/g 2 2^3 := by
  unfold cubeValue
  rw [profile_row, profile_col hg]
  change g 0 0^3/g 2 2^3 + (g i 0^3-g 0 0^3)/g 2 2^3 +
    (g 0 j^3-g 0 0^3)/g 2 2^3 = _
  rw [←add_div,←add_div]
  congr 1
  linear_combination -(hg.2.2.2.2 i j)

/-- Every sorted full wide grid is represented in the entire real chart. -/
theorem profile_mem {g : Grid ℝ} (hg : SortedRootGrid g) (wide : 2*g 0 0 < g 2 2) :
    profileOf g ∈ chamber := by
  let mono := Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)
  have Zp := hg.2.1 2 2
  have p := pow_pos Zp 3
  have up : g 0 0^3/g 2 2^3 < 1/8 := (div_lt_iff₀ p).mpr (by
    have e := mono wide
    change (2*g 0 0)^3 < g 2 2^3 at e
    nlinarith only [e])
  have endGap : lastGap (profileOf g) = (g 0 2^3-g 0 1^3)/g 2 2^3 := by
    have h := profile_col hg 2
    change (g 0 1^3-g 0 0^3)/g 2 2^3 + lastGap (profileOf g) =
      (g 0 2^3-g 0 0^3)/g 2 2^3 at h
    linear_combination h
  refine ⟨div_pos (pow_pos (hg.2.1 0 0) 3) p, up, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact div_pos (sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (0:I)<1)))) p
    · exact div_pos (sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (1:I)<2)))) p
    · exact div_pos (sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (0:I)<1)))) p
    · change 0 < lastGap (profileOf g)
      rw [endGap]
      exact div_pos (sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (1:I)<2)))) p
  · intro i j k l e
    rw [profile_values hg, profile_values hg] at e
    exact hg.1 (mono.injective ((div_left_inj' p.ne').mp e))

theorem recover_grid {g : Grid ℝ} (hg : SortedRootGrid g) (wide : 2*g 0 0 < g 2 2) :
    realGrid (profileOf g) (g 2 2) = g := by
  funext i j
  apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
  change realGrid (profileOf g) (g 2 2) i j^3 = g i j^3
  rw [realGrid_cube (profile_mem hg wide),profile_values hg]
  rw [mul_comm,div_mul_cancel₀ _ (pow_pos (hg.2.1 2 2) 3).ne']

#print axioms endpoint_remainder
#print axioms endpoint_crosscheck
#print axioms contrast_band
#print axioms long_discrepancy
#print axioms wide_long_axis
#print axioms height_of_long_discrepancy
#print axioms wide_long_contrasts
#print axioms interior_open
#print axioms interior_nonempty
#print axioms realGrid_sorted
#print axioms profile_mem
#print axioms recover_grid
#print axioms interior_all_cards

end OMA.SemiMagicCubes.WholeSquareWideEndpoint
