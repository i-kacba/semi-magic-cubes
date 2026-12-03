import WholeSquareSixShiftSaturation

/-! Height bounds for the reduced abscissa denominators of actual flex translates. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftDenominators

open WholeSquareSixShiftArithmetic
open WholeSquareSixShiftSaturation
open WholeSquareSixShiftBands
open ExclusiveDiagonalHeight (H)

def delta (P : E.Point) : ℕ := (X P).den.sqrt

theorem delta_sq (P : E.Point) : (X P).den=delta P^2 := by
  by_cases z : P=0
  · subst P; decide
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero z
  obtain ⟨D,_,sq⟩ := den_powers e
  change x.den=x.den.sqrt^2
  rw [sq,Nat.sqrt_eq']

theorem delta_pos (P : E.Point) : 0<delta P := by
  have pos := (X P).den_pos
  rw [delta_sq] at pos; by_contra! h; have z : delta P=0 := by omega
  simp [z] at pos

theorem delta_upper (h : HeightLaw) (P : E.Point) :
    Real.logb 2 (delta P)≤h.value P+7/6 := by
  have bd : delta P^2≤H (X P) := by rw [←delta_sq]; exact le_max_right _ _
  have g := Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num)
    (pow_pos (show (0:ℝ)<delta P by exact_mod_cast delta_pos P) 2)
    (show (delta P:ℝ)^2≤H (X P) by exact_mod_cast bd)
  rw [Real.logb_pow] at g
  have acc := (abs_le.mp (h.precise P)).2
  unfold naive at acc; norm_num at g; linarith

theorem delta_lower (h : HeightLaw) {P : E.Point} (small : |X P|≤10) :
    h.value P-19/6≤Real.logb 2 (delta P) := by
  let x := X P
  have m := congrArg abs x.mul_den_eq_num
  rw [abs_mul,abs_of_nonneg (show (0:ℚ)≤x.den by positivity)] at m
  have mb : x.num.natAbs≤16*x.den := by
    have cap : |x|≤16 := small.trans (by norm_num)
    have z := mul_le_mul_of_nonneg_right cap (show (0:ℚ)≤x.den by positivity)
    rw [m] at z
    have zi : |x.num|≤16*(x.den:ℤ) := by exact_mod_cast z
    rw [←Int.natCast_natAbs] at zi
    exact_mod_cast zi
  have bd : H (X P)≤16*(delta P)^2 := by
    rw [←delta_sq]; exact max_le mb (by dsimp [x] at *; omega)
  have pd : 0<(delta P:ℝ) := by exact_mod_cast delta_pos P
  have mh : 0<(H (X P):ℝ) := by exact_mod_cast (show 0<H (X P) from ExclusiveDiagonalHeight.one_le_H _)
  have g := Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) mh
    (show (H (X P):ℝ)≤2^4*(delta P:ℝ)^2 by exact_mod_cast bd)
  rw [Real.logb_mul (by norm_num) (pow_pos pd 2).ne',Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at g
  have acc := (abs_le.mp (h.precise P)).1
  unfold naive at acc; norm_num at g; linarith

theorem small_translate (P : E.Point) : ∃ j : ℤ, (j=0 ∨ j=1) ∧ |X (P-j • T)|≤10 := by
  by_cases sm : |X P|≤10
  · exact ⟨0,Or.inl rfl,by simpa using sm⟩
  have nz : P≠0 := by rintro rfl; exact sm (by decide)
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero nz
  change ¬|x|≤10 at sm
  have big : 10≤x := by
    rw [abs_le] at sm
    have lo : -10≤x := by
      by_contra! bad
      have rr := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) bad
      norm_num at rr; nlinarith [sq_nonneg y]
    exact le_of_not_ge (fun z => sm ⟨lo,z⟩)
  have xn : x≠0 := by linarith
  obtain ⟨g,ch⟩ := chord_chart e (a:=0) (b:= -3) (by norm_num) xn
  refine ⟨1,Or.inr rfl,?_⟩
  rw [one_zsmul,sub_eq_add_neg,show -T=point 0 (-3) (by norm_num) from neg_chart _,ch]
  change |((-3-y)/(0-x))^2-x-0|≤10
  have den : (-3-y)/(0-x)=(y+3)/x := by field_simp; ring
  rw [den,sub_zero,translate_x e xn]
  exact_mod_cast real_translate_small (x:=(x:ℝ)) (y:=(y:ℝ)) (by exact_mod_cast e) (by exact_mod_cast big)

def pointRead (m : ℤ) : ℚ := (Y (m • B)-3)/3

def pointSeparates (n : ℤ) (p : ℕ) : Prop :=
  padicValRat p (pointRead n)≠0 ∧
  ∀ m : ℤ, m%3=1 → m.natAbs<n.natAbs → padicValRat p (pointRead m)=0

/-- The only remaining denominator input concerns a single prime power on
the actual translates. The exponent j*l is inverse to division by l modulo 3. -/
def LocalDigit : Prop := ∀ (n j : ℤ), n%3=1 → 16≤n.natAbs → (j=0 ∨ j=1) →
  |X (n • B-j • T)|≤10 → ∀ p k : ℕ, p.Prime → 0<k → p^k∣delta (n • B-j • T) →
  pointSeparates n p ∨ ∃ l ∈ n.natAbs.primeFactors,
    p^k∣l*delta ((n/(l:ℤ)) • B-(j*(l:ℤ)) • T)

theorem orbital_height (h : HeightLaw) (n i : ℤ) :
    h.value (n • B-i • T)=(n:ℝ)^2*h.value B := by
  rw [sub_eq_add_neg,←neg_zsmul,value_translate,h.scale]

theorem concrete_denominators (h : HeightLaw) (localInput : LocalDigit)
    (reads : ∀ m : ℤ, m%3=1 → readValue m=pointRead m) {n : ℤ}
    (ad : n%3=1) (big : 16≤n.natAbs) : Nonempty (Denominators n (h.value B)) := by
  obtain ⟨j,hj,bound⟩ := small_translate (n • B)
  have abs_sq (t : ℤ) : (t.natAbs:ℝ)^2=(t:ℝ)^2 := by
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  refine ⟨{ D := delta (n • B-j • T), d := fun l => delta ((n/(l:ℤ)) • B-(j*(l:ℤ)) • T),
            pos := delta_pos _, smaller := fun _ _ => delta_pos _,
            lower := ?_, upper := ?_, local_digit := ?_ }⟩
  · rw [abs_sq,←orbital_height h n j]
    exact delta_lower h bound
  · intro l hl
    have p := Nat.prime_of_mem_primeFactors hl
    have dvd : (l:ℤ)∣n := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hl)
    have eq := Int.ediv_mul_cancel dvd
    have rat : ((n/(l:ℤ):ℤ):ℝ)*(l:ℝ)=n := by exact_mod_cast eq
    have lp : (l:ℝ)≠0 := by exact_mod_cast p.ne_zero
    have upper := delta_upper h ((n/(l:ℤ)) • B-(j*(l:ℤ)) • T)
    rw [orbital_height] at upper
    rw [abs_sq,inverseSquare,if_neg (by have := p.two_le; omega)]
    convert upper using 1
    rw [←rat]; field_simp
  · intro p k prime kp divisor
    rcases localInput n j ad big hj bound p k prime kp divisor with sep|child
    · exact Or.inl ⟨by rw [reads n ad]; exact sep.1,fun m hm lt => by rw [reads m hm]; exact sep.2 m hm lt⟩
    · exact Or.inr child

#print axioms delta_sq
#print axioms delta_pos
#print axioms delta_upper
#print axioms delta_lower
#print axioms small_translate
#print axioms orbital_height
#print axioms concrete_denominators

end OMA.SemiMagicCubes.WholeSquareSixShiftDenominators
