import WholeSquareQuarticReadingDenominators

/-! The minimum positive integral square cover of the split quartic numerator. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticSquareCover

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareQuarticReadingDenominators (splitNumerator residual_depth)
open WholeSquareQuarticNumerator WholeSquareRamifiedCofactor
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquareGapRemainder (remainder)
open WholeSquareBlackboard (padicValInt_pow)
open WholeSquareLineContentHeight (allRootSteps)
open WholeSquarePhasePartition (factorization_natAbs)

def scale (g : Grid ℤ) (h : ℕ) : ℤ :=
  3^9 * minor g * (Matrix.of g).det * h

def chart (g : Grid ℤ) (h : ℕ) : ℚ := Rat.divInt (SixGaps.gapProduct g) (scale g h)

theorem scale_pos {g : Grid ℤ} (hg : SortedRootGrid g) {h : ℕ} (hh : 0<h) :
    0 < scale g h :=
  mul_pos (mul_pos (mul_pos (by decide) (minor_pos_int hg))
    (RootDeterminant.det_pos_int hg)) (by exact_mod_cast hh)

theorem step_square {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ h s : ℕ, 0<h ∧ 0<s ∧ Squarefree s ∧ rootSteps g = (h:ℤ)^2*s := by
  have jp := steps_pos hg
  obtain ⟨s,h,sp,hp,e,sf⟩ :=
    Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr jp.ne')
  refine ⟨h,s,hp,sp,sf,?_⟩
  rw [← Int.natAbs_of_nonneg jp.le, ←e]
  push_cast
  ring

private theorem num_pos {g : Grid ℤ} (hg : SortedRootGrid g) {h : ℕ} (hh : 0<h) :
    0 < (chart g h).num := by
  apply Rat.num_pos.mpr
  rw [chart,Rat.divInt_eq_div]
  exact div_pos (by exact_mod_cast ResidualGapProduct.gapProduct_pos hg)
    (by exact_mod_cast scale_pos hg hh)

private theorem square_gcd {a b s : ℕ} (ap : 0<a) (bp : 0<b) (sf : Squarefree s)
    (ab : a.Coprime b) : Nat.gcd (a^2) (b^2*s) = Nat.gcd a s := by
  have s0 := sf.ne_zero
  apply Nat.factorization_inj (Nat.gcd_ne_zero_left (pow_ne_zero _ ap.ne'))
    (Nat.gcd_ne_zero_left ap.ne')
  ext p
  have cop := congrArg (fun n : ℕ => n.factorization p) ab.gcd_eq_one
  rw [Nat.factorization_gcd ap.ne' bp.ne',Finsupp.inf_apply] at cop
  have e := sf.natFactorization_le_one p
  simp only [Nat.factorization_gcd (pow_ne_zero _ ap.ne')
    (mul_ne_zero (pow_ne_zero _ bp.ne') s0), Nat.factorization_gcd ap.ne' s0,
    Nat.factorization_mul (pow_ne_zero _ bp.ne') s0, Nat.factorization_pow,
    Finsupp.inf_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  simp only [Nat.factorization_one,Finsupp.zero_apply] at cop
  omega

private theorem weight_square {g : Grid ℤ} {h s : ℕ} (J : rootSteps g = (h:ℤ)^2*s) :
    3^18 * weight g = (scale g h)^2*s := by
  unfold weight scale
  rw [J]
  ring

/-- In the reduced chart, the only cancellation in the squared numerator
is one copy of each prime shared with the squarefree factor of the steps. -/
theorem numerator_eq {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ}
    (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    splitNumerator g = (chart g h).num^2 / (Int.gcd (chart g h).num s : ℤ) := by
  let r := chart g h
  let a := r.num
  let b := r.den
  have ap : 0<a := num_pos hg hh
  have sp : 0<s := Nat.pos_of_ne_zero sf.ne_zero
  have w : 0 < (scale g h)^2 * (s:ℤ) := mul_pos
    (pow_pos (scale_pos hg hh) _) (by exact_mod_cast sp)
  have z : ((b:ℤ)^2*(s:ℤ)) > 0 :=
    mul_pos (pow_pos (by exact_mod_cast r.den_pos) _) (by exact_mod_cast sp)
  have eq : Rat.divInt ((SixGaps.gapProduct g)^2) ((scale g h)^2*s) =
      Rat.divInt (a^2) ((b:ℤ)^2*s) := by
    have rad : (SixGaps.gapProduct g:ℚ)/(scale g h:ℚ) = (a:ℚ)/(b:ℚ) :=
      (Rat.divInt_eq_div _ _).symm.trans (Rat.num_div_den r).symm
    have poweq := congrArg (fun x : ℚ => x^2 / s) rad
    rw [Rat.divInt_eq_div,Rat.divInt_eq_div]
    push_cast
    simpa only [div_pow,div_mul_eq_div_div] using poweq
  have ne := congrArg Rat.num eq
  rw [Rat.num_divInt,Rat.num_divInt,Int.sign_eq_one_of_pos w,Int.sign_eq_one_of_pos z,
    one_mul,one_mul] at ne
  rw [Int.gcd_comm ((scale g h)^2*s),Int.gcd_comm ((b:ℤ)^2*s)] at ne
  have gcd : Int.gcd (a^2) ((b:ℤ)^2*s) = Int.gcd a s := by
    simpa only [Int.gcd,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using
      square_gcd (Int.natAbs_pos.mpr ap.ne') r.den_pos sf r.reduced
  unfold splitNumerator numerator remainder
  rw [weight_square J, ne, gcd]

private theorem nat_square_cover {a s v : ℕ} (ap : 0<a) (sf : Squarefree s) :
    a^2 / a.gcd s ∣ v^2 ↔ a ∣ v := by
  have d : a.gcd s ∣ a^2 := (Nat.gcd_dvd_left _ _).trans (dvd_pow (dvd_refl _) (by decide))
  by_cases v0 : v=0
  · simp [v0]
  have pos : 0 < a^2 / a.gcd s := Nat.div_pos
    (Nat.le_of_dvd (pow_pos ap _) d) (Nat.gcd_pos_of_pos_left _ ap)
  rw [←Nat.factorization_le_iff_dvd pos.ne' (pow_ne_zero _ v0),
    ←Nat.factorization_le_iff_dvd ap.ne' v0]
  have calc_depth (p : ℕ) : (a^2 / a.gcd s).factorization p =
      2*a.factorization p - min (a.factorization p) (s.factorization p) := by
    rw [Nat.factorization_div d,Finsupp.tsub_apply,Nat.factorization_pow,
      Nat.factorization_gcd ap.ne' sf.ne_zero,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  constructor <;> intro H p
  · have e := H p
    rw [calc_depth,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
    have u := sf.natFactorization_le_one p
    omega
  · rw [calc_depth,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have e := H p
    omega

theorem square_cover_iff {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ}
    (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) (V : ℤ) :
    splitNumerator g ∣ V^2 ↔ (chart g h).num ∣ V := by
  let a := (chart g h).num
  have ap : 0<a := num_pos hg hh
  rw [numerator_eq hg hh sf J]
  have cast : a^2 / (Int.gcd a s : ℤ) = ((a.natAbs^2 / a.natAbs.gcd s : ℕ) : ℤ) := by
    rw [Int.natCast_ediv,Nat.cast_pow,Int.natAbs_of_nonneg ap.le]
    simp only [Int.gcd,Int.natAbs_natCast]
  change a^2 / (Int.gcd a s : ℤ) ∣ V^2 ↔ a ∣ V
  rw [cast,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_pow,
    ←Int.natAbs_dvd_natAbs (a:=a)]
  exact nat_square_cover (Int.natAbs_pos.mpr ap.ne') sf

theorem least_cover {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ}
    (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    IsLeast {V : ℤ | 0<V ∧ splitNumerator g ∣ V^2} (chart g h).num := by
  have e := square_cover_iff hg hh sf J
  exact ⟨⟨num_pos hg hh,(e _).mpr (dvd_refl _)⟩,fun _ hv => Int.le_of_dvd hv.1 ((e _).mp hv.2)⟩

theorem dvd_split_cofactor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {h s : ℕ} (hh : 0<h) (sf : Squarefree s)
    (J : rootSteps g = (h:ℤ)^2*s) {S : Finset ℕ} (hs : Eligible g S) :
    (chart g h).num ∣ splitCofactor g S :=
  (square_cover_iff hg hh sf J _).mp (split_numerator_dvd hg prim hs)

theorem height {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ}
    (hh : 0<h) (J : rootSteps g = (h:ℤ)^2*s) :
    (4*g 2 2^4*(chart g h).den)^2*(s:ℤ) < (3^9*(chart g h).num)^2 := by
  let r := chart g h
  let d := SixGaps.gapProduct g
  let M := scale g h
  have Mp := scale_pos hg hh
  have bp : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have eq : (r.den:ℤ)*d = r.num*M := by
    have mQ : (M:ℚ)≠0 := by exact_mod_cast Mp.ne'
    have q : r = (d:ℚ)/(M:ℚ) := Rat.divInt_eq_div _ _
    have e := (eq_div_iff mQ).mp q
    have f := Rat.mul_den_eq_num r
    exact_mod_cast (show (r.den:ℚ)*(d:ℚ)=(r.num:ℚ)*(M:ℚ) by
      rw [←e,←f]
      ring)
  have low := mul_lt_mul_of_pos_left (real_bound hg) (show (0:ℤ)<3^18 by decide)
  have l : (4*g 2 2^4)^2 * (M^2*s) < (3^9*d)^2 := by
    calc
      _ = 3^18 * ((4*g 2 2^4)^2 * weight g) := by
        change (4*g 2 2^4)^2 * ((scale g h)^2*s) = _
        rw [←weight_square J]
        ring
      _ < 3^18*d^2 := low
      _ = _ := by ring
  apply lt_of_mul_lt_mul_right (a:=M^2) _ (pow_nonneg Mp.le 2)
  calc
    _ = (r.den:ℤ)^2 * ((4*g 2 2^4)^2 * (M^2*s)) := by ring
    _ < (r.den:ℤ)^2 * (3^9*d)^2 := mul_lt_mul_of_pos_left l (pow_pos bp 2)
    _ = (3^9*((r.den:ℤ)*d))^2 := by ring
    _ = _ := by rw [eq]; ring

theorem depth {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) (p : ℕ) [Fact p.Prime] :
    padicValInt p (chart g h).num = padicValInt p (SixGaps.gapProduct g) -
      (9*padicValInt p 3 + padicValInt p (minor g) + padicValInt p (Matrix.of g).det +
        padicValInt p (rootSteps g)/2) := by
  have d := ResidualGapProduct.gapProduct_pos hg
  have m := scale_pos hg hh
  have H : (h:ℤ)≠0 := by exact_mod_cast hh.ne'
  have S : (s:ℤ)≠0 := by exact_mod_cast sf.ne_zero
  have ph : padicValInt p (s:ℤ) ≤ 1 := by
    rw [padicValInt.of_nat,←Nat.factorization_def _ (Fact.out : p.Prime)]
    exact sf.natFactorization_le_one p
  have j := congrArg (padicValInt p) J
  rw [padicValInt.mul (pow_ne_zero _ H) S,padicValInt_pow H] at j
  have jhalf : padicValInt p (rootSteps g)/2 = padicValInt p (h:ℤ) := by omega
  have eq : (chart g h).num = remainder (SixGaps.gapProduct g) (scale g h) := by
    rw [chart,Rat.num_divInt,Int.sign_eq_one_of_pos m,one_mul,remainder,Int.gcd_comm]
  rw [eq,residual_depth d m.ne',jhalf]
  unfold scale
  rw [padicValInt.mul (mul_ne_zero (mul_ne_zero (by decide) (minor_pos_int hg).ne')
      (RootDeterminant.det_pos_int hg).ne') H,
    padicValInt.mul (mul_ne_zero (by decide) (minor_pos_int hg).ne') (RootDeterminant.det_pos_int hg).ne',
    padicValInt.mul (by decide : (3:ℤ)^9≠0) (minor_pos_int hg).ne',
    padicValInt_pow (by decide : (3:ℤ)≠0)]

private theorem step_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    verticalStep g i j ∣ SixGaps.gap g i := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  change g b j - g a j ∣ g b 0^3 - g a 0^3
  rw [show g b 0^3 - g a 0^3 = g b j^3 - g a j^3 by
    linarith only [AxialSearch.rectangle hg a b j 0]]
  exact ⟨g b j^2 + g b j*g a j + g a j^2, by ring⟩

private theorem steps_dvd_cube {g : Grid ℤ} (hg : SortedRootGrid g) :
    rootSteps g ∣ (SixGaps.gapProduct g)^3 := by
  have f {g' : Grid ℤ} (hs : SortedRootGrid g') :
      allRootSteps g' ∣ (∏ i, SixGaps.gap g' i)^3 := by
    rw [← Finset.prod_pow]
    have a : allRootSteps g' = ∏ i, ∏ j, verticalStep g' i j := by
      symm
      exact Fin.prod_univ_three _
    rw [a]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    rw [← show (∏ _j : Fin 3, SixGaps.gap g' i) = (SixGaps.gap g' i)^3 by simp]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => step_dvd hs i j
  rw [rootSteps, SixGaps.gapProduct, mul_pow]
  exact mul_dvd_mul (f hg) (f (AxialSearch.transpose_grid hg))

/-- Every prime contributes to the same global upper budget, including
nonunit and ramified primes, before any choice of diagonal. -/
theorem upper_divisibility {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    (chart g h).num^3*rootSteps g ∣
      (SixGaps.gapProduct g)^3*(Int.gcd (chart g h).num s : ℤ) := by
  let a := (chart g h).num
  let d := SixGaps.gapProduct g
  have ap : 0<a := num_pos hg hh
  have dp : 0<d := ResidualGapProduct.gapProduct_pos hg
  have jp := steps_pos hg
  have cp : 0 < (Int.gcd a s:ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_left (s:ℤ) ap.ne'
  have dp' : (d^3).natAbs≠0 := Int.natAbs_ne_zero.mpr (pow_pos dp 3).ne'
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd
    (Int.natAbs_ne_zero.mpr (mul_pos (pow_pos ap 3) jp).ne')
    (Int.natAbs_ne_zero.mpr (mul_pos (pow_pos dp 3) cp).ne')).mp
  intro p
  by_cases pr : p.Prime
  · let : Fact p.Prime := ⟨pr⟩
    have jdp := ((Nat.factorization_le_iff_dvd
      (Int.natAbs_ne_zero.mpr jp.ne') dp').mpr
      (Int.natAbs_dvd_natAbs.mpr (steps_dvd_cube hg))) p
    rw [factorization_natAbs,factorization_natAbs,padicValInt_pow dp.ne'] at jdp
    have hn : (h:ℤ)≠0 := by exact_mod_cast hh.ne'
    have sn : (s:ℤ)≠0 := by exact_mod_cast sf.ne_zero
    have j := congrArg (padicValInt p) J
    rw [padicValInt.mul (pow_ne_zero _ hn) sn, padicValInt_pow hn] at j
    have adepth := depth hg hh sf J p
    change padicValInt p a = padicValInt p d - _ at adepth
    have sfdepth : padicValInt p (s:ℤ) ≤ 1 := by
      rw [padicValInt.of_nat,←Nat.factorization_def _ pr]
      exact sf.natFactorization_le_one p
    have gcddepth : padicValInt p (Int.gcd a s:ℤ) =
        min (padicValInt p a) (padicValInt p (s:ℤ)) := by
      rw [padicValInt.of_nat,←Nat.factorization_def _ pr]
      change (a.natAbs.gcd (s:ℤ).natAbs).factorization p = _
      rw [Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ap.ne') (Int.natAbs_ne_zero.mpr sn),
        Finsupp.inf_apply,factorization_natAbs,factorization_natAbs]
    rw [factorization_natAbs,factorization_natAbs,
      padicValInt.mul (pow_ne_zero _ ap.ne') jp.ne',
      padicValInt.mul (pow_ne_zero _ dp.ne') cp.ne',
      padicValInt_pow ap.ne',padicValInt_pow dp.ne',gcddepth]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

theorem upper_step_bound {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    (chart g h).num^3 * rootSteps g ≤
      (SixGaps.gapProduct g)^3*(Int.gcd (chart g h).num s : ℤ) := by
  have cp : 0 < (Int.gcd (chart g h).num s:ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (s:ℤ) (num_pos hg hh).ne'
  exact Int.le_of_dvd (mul_pos (pow_pos (ResidualGapProduct.gapProduct_pos hg) 3) cp)
    (upper_divisibility hg hh sf J)

/-- Every common prime power of the two perpendicular cube gaps divides
the four-root Vandermonde, regardless of the residue phases. -/
theorem crossed_vandermonde {a b c d : ℤ} (add : a^3+d^3=b^3+c^3) :
    (Int.gcd (b^3-a^3) (c^3-a^3):ℤ) ∣
      (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) := by
  let H := b^3-a^3
  let V := c^3-a^3
  let E := (Int.gcd H V:ℤ)
  have hd : E ∣ d^3-a^3 := by
    rw [show d^3-a^3=H+V by dsimp [H,V]; linear_combination add]
    exact dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have e : (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) =
      H*((c-a)*(d-a)*(d-c)) - V*((b-a)*(d-a)*(d-b)) +
      (d^3-a^3)*((b-a)*(c-a)*(c-b)) := by
    dsimp [H,V]
    ring
  rw [e]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left H V) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right H V) _)) (dvd_mul_of_dvd_left hd _)

theorem diagonal_residual_depth {g : Grid ℤ} (hg : SortedRootGrid g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) (p : ℕ) [Fact p.Prime]
    {L : ℤ} (Ln : L≠0) :
    padicValInt p (remainder (chart g h).num (L^2)) =
      padicValInt p (SixGaps.gapProduct g) -
        (9*padicValInt p 3 + padicValInt p (minor g) + padicValInt p (Matrix.of g).det +
          padicValInt p (rootSteps g)/2 + 2*padicValInt p L) := by
  rw [residual_depth (num_pos hg hh) (pow_ne_zero _ Ln),depth hg hh sf J p,padicValInt_pow Ln]
  omega

#print axioms step_square
#print axioms numerator_eq
#print axioms square_cover_iff
#print axioms least_cover
#print axioms dvd_split_cofactor
#print axioms height
#print axioms depth
#print axioms upper_divisibility
#print axioms upper_step_bound
#print axioms crossed_vandermonde
#print axioms diagonal_residual_depth

end OMA.SemiMagicCubes.WholeSquareQuarticSquareCover
