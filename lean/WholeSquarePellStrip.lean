import WholeSquarePellStripChord

/-! Primitive positive (3\times2) additive cube strips with unbounded axial
gaps and trivial common inert gap content. -/
namespace OMA.SemiMagicCubes.WholeSquarePellStrip

open WholeSquarePellRectangle (a c InertSupported)

abbrev Strip := Fin 3 → Fin 2 → ℤ

def SortedAdditive (g : Strip) : Prop :=
  g.Injective2 ∧ (∀ i j, 0 < g i j) ∧ (∀ i, StrictMono (g i)) ∧
    (∀ j, StrictMono (fun i => g i j)) ∧
    ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3

def Primitive (g : Strip) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ∀ i j, (p : ℤ) ∣ g i j

/-- Additivity permits either unused axis coordinate to be fixed to zero. -/
def Axial (g : Strip) (H : ℤ) : Prop :=
  H = g 0 1^3-g 0 0^3 ∨ ∃ i j : Fin 3, i < j ∧ H = g j 0^3-g i 0^3

theorem rectangle_identity {g : Strip} (hg : SortedAdditive g) (i k : Fin 3) (j l : Fin 2) :
    g i j^3+g k l^3=g i l^3+g k j^3 := by
  have add := hg.2.2.2.2
  linear_combination add i j + add k l - add i l - add k j

theorem horizontal_axial {g : Strip} (hg : SortedAdditive g) (i : Fin 3) :
    Axial g (g i 1^3-g i 0^3) := by
  left
  linear_combination rectangle_identity hg i 0 1 0

theorem vertical_axial {g : Strip} (hg : SortedAdditive g) (j : Fin 2)
    {r s : Fin 3} (h : r < s) : Axial g (g s j^3-g r j^3) := by
  right
  refine ⟨r,s,h,?_⟩
  linear_combination rectangle_identity hg s r j 0

/-- The numerators of the third row use its common reduced denominator. -/
theorem integral_third (n : ℕ) (hn : 200 ≤ n) :
    ∃ L X Y : ℤ, 0 < L ∧ 0 < X ∧ X < Y ∧ 4*Y ≤ L*(3*a n+168) ∧
      IsCoprime L X ∧ Y^3-X^3=L^3*WholeSquarePellRectangle.horizontal n := by
  obtain ⟨x,y,hx,hxy,hy,hgap⟩ := third_rational_row n hn
  have eq : y^3=x^3+(WholeSquarePellRectangle.horizontal n : ℚ) := by linarith only [hgap]
  have den_eq := congrArg Rat.den eq
  rw [Rat.den_pow,Rat.add_intCast_den,Rat.den_pow] at den_eq
  have hd := Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) den_eq
  let L : ℤ := x.den
  let X := x.num
  let Y := y.num
  have hL : 0 < L := by dsimp [L]; exact_mod_cast x.den_pos
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hX : (X : ℚ)=(L : ℚ)*x := by
    change (x.num : ℚ) = (x.den : ℚ)*x
    rw [mul_comm, Rat.mul_den_eq_num]
  have hY : (Y : ℚ)=(L : ℚ)*y := by
    have := (Rat.mul_den_eq_num y).symm
    rw [hd] at this
    simpa [L,Y,mul_comm] using this
  refine ⟨L,X,Y,hL,?_,?_,?_,(Rat.isCoprime_num_den x).symm,?_⟩
  · have e : (0 : ℚ)<X := by rw [hX]; exact mul_pos hLq hx
    exact_mod_cast e
  · have e : (X : ℚ)<Y := by rw [hX,hY]; exact mul_lt_mul_of_pos_left hxy hLq
    exact_mod_cast e
  · have e : (4 : ℚ)*(Y : ℚ) ≤ (L : ℚ)*(3*(a n : ℚ)+168) := by
      have hh := mul_le_mul_of_nonneg_left hy hLq.le
      rw [← hY] at hh
      nlinarith only [hh]
    exact_mod_cast e
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hX,hY]
    linear_combination (L : ℚ)^3*hgap

def pellStrip (n : ℕ) (L X Y : ℤ) : Strip :=
  ![![X,Y],![L*a n,L*(a n+9)],![L*c n,L*(c n+3)]]

theorem pellStrip_primitive (n : ℕ) (L X Y : ℤ) (cop : IsCoprime L X) :
    Primitive (pellStrip n L X Y) := by
  intro p hp all
  have pp := Nat.prime_iff_prime_int.mp hp
  have pX : (p : ℤ) ∣ X := by simpa [pellStrip] using all 0 0
  have pa : (p : ℤ) ∣ L*a n := by simpa [pellStrip] using all 1 0
  have pb : (p : ℤ) ∣ L*(a n+9) := by simpa [pellStrip] using all 1 1
  by_cases pL : (p : ℤ) ∣ L
  · exact pp.not_isUnit (cop.isUnit_of_dvd' pL pX)
  · exact pp.not_isUnit ((WholeSquarePellRectangle.primitive n).isUnit_of_dvd'
      ((pp.dvd_or_dvd pa).resolve_left pL) ((pp.dvd_or_dvd pb).resolve_left pL))

theorem pellStrip_inert_common_divisor_eq_one {n : ℕ} {L X Y q : ℤ}
    (cop : IsCoprime L X) (scaled_gap : Y^3-X^3=L^3*WholeSquarePellRectangle.horizontal n)
    (hq : 0 < q) (support : InertSupported q)
    (divides : ∀ H, Axial (pellStrip n L X Y) H → q ∣ H) : q=1 := by
  by_contra hq1
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show q.toNat ≠ 1 by omega)
  have pd' : (p : ℤ) ∣ q := by
    have e : (q.toNat : ℤ)=q := Int.toNat_of_nonneg hq.le
    rw [← e]
    exact_mod_cast pd
  have pp := Nat.prime_iff_prime_int.mp hp
  have inert := support p hp pd'
  have pH : (p : ℤ) ∣ Y^3-X^3 := pd'.trans (divides _ (.inl rfl))
  have pV : (p : ℤ) ∣ (L*c n)^3-(L*a n)^3 :=
    pd'.trans (divides _ (.inr ⟨1,2,by decide,rfl⟩))
  by_cases pL : (p : ℤ) ∣ L
  · have pV' : (p : ℤ) ∣ (L*a n)^3-X^3 :=
      pd'.trans (divides _ (.inr ⟨0,1,by decide,rfl⟩))
    have pA : (p : ℤ) ∣ (L*a n)^3 := dvd_pow (pL.mul_right _) (by decide)
    have pX : (p : ℤ) ∣ X^3 := by simpa using dvd_sub pA pV'
    exact pp.not_isUnit (cop.isUnit_of_dvd' pL (pp.dvd_of_dvd_pow pX))
  · have vert : (L*c n)^3-(L*a n)^3=L^3*WholeSquarePellRectangle.vertical n := by
      unfold WholeSquarePellRectangle.vertical
      ring
    rw [scaled_gap] at pH
    rw [vert] at pV
    have remove {e : ℤ} (h : (p : ℤ) ∣ L^3*e) : (p : ℤ) ∣ e :=
      (pp.dvd_or_dvd h).resolve_left (fun h => pL (pp.dvd_of_dvd_pow h))
    have ps : InertSupported (p : ℤ) := by
      intro r hr hrp
      have e : r=p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (by exact_mod_cast hrp)
      simpa [e] using inert
    have e := WholeSquarePellRectangle.inert_divisor_eq_one n p (by exact_mod_cast hp.pos)
      ps (remove pH) (remove pV)
    exact hp.ne_one (by exact_mod_cast e)

private theorem step_le_gap {x y : ℤ} (hx : 0 < x) (hxy : x < y) : y-x ≤ y^3-x^3 := by
  have hy : 0 < y := hx.trans hxy
  have hs : 1 ≤ y^2 := by
    simpa using pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 1) (show (1 : ℤ) ≤ y by omega) 2
  have h : 1 ≤ y^2+x*y+x^2 := by nlinarith only [hs,mul_pos hx hy,sq_nonneg x]
  calc
    _ ≤ (y-x)*(y^2+x*y+x^2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy.le)
    _ = _ := by ring

/-- Every threshold is exceeded by every axial gap of some primitive strip.
Its only positive common inert gap divisor is one. -/
theorem arbitrarily_large_gaps (M : ℤ) :
    ∃ g : Strip, SortedAdditive g ∧ Primitive g ∧ (∀ H, Axial g H → M < H) ∧
      ∀ q : ℤ, (0 < q ∧ InertSupported q ∧ (∀ H, Axial g H → q ∣ H)) ↔ q=1 := by
  let n := 4*M.toNat+200
  have hn : 200 ≤ n := by dsimp [n]; omega
  obtain ⟨L,X,Y,hL,hX,hXY,hY,cop,hgap⟩ := integral_third n hn
  let g := pellStrip n L X Y
  have ha := (WholeSquarePellRectangle.growth_and_units n).1
  have ha200 : 200 ≤ a n := by omega
  have hLarge : 4*M+168 < a n := by
    have eq : (n : ℤ)=4*(M.toNat : ℤ)+200 := by dsimp [n]
    omega
  obtain ⟨hspan,_⟩ := span_ratio (by omega : 4 ≤ n)
  have hMul {x y : ℤ} (h : x < y) : L*x < L*y := mul_lt_mul_of_pos_left h hL
  have hAB : L*a n<L*(a n+9) := hMul (by omega)
  have hBC : L*(a n+9)<L*c n := hMul (by omega)
  have hCD : L*c n<L*(c n+3) := hMul (by omega)
  have hMin {d : ℤ} (hd : 0 ≤ d) : d ≤ L*d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ L by omega) hd
  have hAY : M < L*a n-Y := by
    have h := hMin (show 0 ≤ a n-168 by omega)
    nlinarith only [h,hLarge,hY]
  have hYA : Y<L*a n := by
    have h := hMul (show 3*a n+168<4*a n by omega)
    nlinarith only [h,hY]
  have hAC := hAB.trans hBC
  have hXR : M < L*a n-X := by linarith only [hXY,hAY]
  have hZ : M < L*c n-L*a n := by
    have hca : M<c n-a n := by omega
    have h := hMin (show 0≤c n-a n by omega)
    nlinarith only [h,hca]
  have rowGap (i : Fin 3) : g i 1^3-g i 0^3=L^3*WholeSquarePellRectangle.horizontal n := by
    fin_cases i
    · simpa [g,pellStrip] using hgap
    · simp [g,pellStrip,WholeSquarePellRectangle.horizontal]
      ring
    · simp [g,pellStrip,WholeSquarePellRectangle.horizontal]
      linear_combination L^3*WholeSquarePellRectangle.cube_rectangle n
  have gPos (i : Fin 3) (j : Fin 2) : 0<g i j := by
    fin_cases i <;> fin_cases j <;> simp [g,pellStrip] <;> omega
  have cols (j : Fin 2) : StrictMono (fun i => g i j) := by
    intro i k h
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      norm_num at h <;> simp [g,pellStrip] <;> omega
  have hg : SortedAdditive g := by
    refine ⟨?_,gPos,?_,cols,?_⟩
    · intro i j k l h
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [g,pellStrip] at h <;> norm_num <;> omega
    · intro i j k h
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num at h <;> simp [g,pellStrip] <;> omega
    · intro i j
      fin_cases j
      · rfl
      · change g i 1^3+g 0 0^3=g i 0^3+g 0 1^3
        linear_combination rowGap i - rowGap 0
  refine ⟨g,hg,pellStrip_primitive n L X Y cop,?_,?_⟩
  · intro H h
    rcases h with rfl | ⟨i,j,hij,rfl⟩
    · rw [rowGap]
      have hD : M < WholeSquarePellRectangle.horizontal n := by
        unfold WholeSquarePellRectangle.horizontal
        have hrel : M<a n := by omega
        nlinarith only [hrel,ha200,sq_nonneg (a n)]
      have hD0 : 0 ≤ WholeSquarePellRectangle.horizontal n := by
        unfold WholeSquarePellRectangle.horizontal
        nlinarith only [ha200,sq_nonneg (a n)]
      have hL3 : 1 ≤ L^3 := by
        simpa using pow_le_pow_left₀ (by decide : (0 : ℤ)≤1) (show (1 : ℤ)≤L by omega) 3
      exact hD.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL3 hD0)
    · apply lt_of_lt_of_le _ (step_le_gap (gPos i 0) (cols 0 hij))
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> simp [g,pellStrip] <;>
        linarith only [hXR,hZ,hAC]
  · intro q
    constructor
    · rintro ⟨hq,support,divides⟩
      exact pellStrip_inert_common_divisor_eq_one cop hgap hq support divides
    · rintro rfl
      refine ⟨by decide,?_,fun _ _ => one_dvd _⟩
      intro p hp h
      exact ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one h)).elim

theorem no_quartic_gap_bound :
    ¬ ∃ K : ℝ, ∀ (g : Strip) (q : ℤ), SortedAdditive g → Primitive g →
      0 < q → InertSupported q → (∀ H, Axial g H → q ∣ H) →
      ∃ H, Axial g H ∧ (H : ℝ) ≤ K*(q : ℝ)^4 := by
  rintro ⟨K,bound⟩
  obtain ⟨M,hM⟩ := exists_int_gt K
  obtain ⟨g,hg,hp,big,content⟩ := arbitrarily_large_gaps M
  obtain ⟨hq,support,divides⟩ := (content 1).mpr rfl
  obtain ⟨H,axis,saving⟩ := bound g 1 hg hp hq support divides
  have large : (M : ℝ) < H := by exact_mod_cast big H axis
  exact (hM.trans large).not_ge (by simpa using saving)

#print axioms rectangle_identity
#print axioms horizontal_axial
#print axioms vertical_axial
#print axioms integral_third
#print axioms pellStrip_primitive
#print axioms pellStrip_inert_common_divisor_eq_one
#print axioms arbitrarily_large_gaps
#print axioms no_quartic_gap_bound

end OMA.SemiMagicCubes.WholeSquarePellStrip
