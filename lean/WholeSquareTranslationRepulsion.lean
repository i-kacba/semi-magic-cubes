import WholeSquareFixedRowMordell
import WholeSquareRungeJointGrid

/-! Quantitative gap and deck-averaging transfers on the actual two axes.
The geometric height and intersection estimates are named premises. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslationRepulsion
open ResearchClaims WholeSquareSingleLineHeight WholeSquareTwoShiftEffectivity
open WholeSquareFixedRowMordell (Fits)
open WholeSquareRunge (I)
open scoped BigOperators

theorem difference_lower {g a b P D c M L : ℝ}
    (diff : D = a+b-2*P) (gap : c*L ≤ a+b-2*g*P+M) :
    (g-1)*(a+b)+c*L ≤ g*D+M := by
  rw [diff]
  nlinarith only [gap]

/-- A strictly subcritical upper estimate for the difference height
forces an absolute bound on the two point heights. -/
theorem difference_cutoff {g a b P D M μ B : ℝ}
    (gp : 0 < g) (margin : 0 < g-1-g*μ) (diff : D = a+b-2*P)
    (gap : 0 ≤ a+b-2*g*P+M) (upper : D ≤ μ*(a+b)+B) :
    a+b ≤ (g*B+M)/(g-1-g*μ) := by
  have lower := difference_lower (c := 0) (L := 0) diff (by simpa using gap)
  have up := mul_le_mul_of_nonneg_left upper gp.le
  apply (le_div_iff₀ margin).mpr
  nlinarith only [lower,up]

/-- The angular estimate has a strict margin for equal or comparable norm
ratios precisely below the positive upper root of its quadratic. -/
theorem norm_ratio_threshold {G r : ℝ} (g : 1 < G) (r1 : 1 ≤ r) :
    r + r⁻¹ < 2*G ↔ r < G+Real.sqrt (G^2-1) := by
  have rp : 0 < r := zero_lt_one.trans_le r1
  have Gn : 0 ≤ G^2-1 := by nlinarith only [sq_nonneg (G-1),g]
  have sq := Real.sq_sqrt Gn
  have sn := Real.sqrt_nonneg (G^2-1)
  have below : G-Real.sqrt (G^2-1) < r := by
    have hs : (G-1)^2 < (Real.sqrt (G^2-1))^2 := by
      rw [sq]
      nlinarith only [g]
    have gt : G-1 < Real.sqrt (G^2-1) := by
      by_contra! h
      exact hs.not_ge (pow_le_pow_left₀ sn h 2)
    linarith
  have e : (r+ r⁻¹)*r = r^2+1 := by rw [add_mul, inv_mul_cancel₀ rp.ne', pow_two]
  have fact : r^2-2*G*r+1 =
      (r-(G-Real.sqrt (G^2-1)))*(r-(G+Real.sqrt (G^2-1))) := by
    linear_combination sq
  constructor
  · intro h
    have times := mul_lt_mul_of_pos_right h rp
    rw [e] at times
    have p : (r-(G-Real.sqrt (G^2-1)))*(r-(G+Real.sqrt (G^2-1))) < 0 := by
      rw [←fact]
      linarith
    exact sub_neg.mp (neg_of_mul_neg_right p (sub_nonneg.mpr below.le))
  · intro h
    have p := mul_neg_of_pos_of_neg (sub_pos.mpr below) (sub_neg.mpr h)
    rw [←fact] at p
    apply (mul_lt_mul_iff_right₀ rp).mp
    rw [mul_comm r (r+r⁻¹), e]
    linarith

theorem angle_margin {g r M S κ : ℝ} (gp : 0 < g) (sp : 0 < S) :
    (r+r⁻¹+M/S)/(2*g) ≤ κ ↔ M ≤ (2*g*κ-r-r⁻¹)*S := by
  rw [div_le_iff₀ (by positivity : 0 < 2*g), ←div_le_iff₀ sp]
  constructor <;> intro h <;> linarith

theorem cycle_ratios {a b c : ℝ} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) :
    (b/a)*(c/b)*(a/c)=1 := by field_simp

theorem three_difference_sum {a b c p q r X Y Z S : ℝ}
    (x : X=a+b-2*p) (y : Y=a+c-2*q) (z : Z=b+c-2*r)
    (s : S=a+b+c+2*(p+q+r)) : X+Y+Z=3*(a+b+c)-S := by
  linarith only [x,y,z,s]

/-- Averaging over the deck group kills the inner product. With the
degree-correct point-height comparison, the leading coefficient is one. -/
theorem averaged_deck_contact {n : ℕ} {a b u v M C d g : ℝ} (dp : 0 < d)
    (contact pairing : Fin n → ℝ)
    (gap : ∀ σ, d*contact σ ≤ a+b+M-2*g*pairing σ)
    (trace_zero : ∑ σ, pairing σ=0)
    (point_cmp : (n:ℝ)*(a+b) ≤ d*(u+v)+(n:ℝ)*C) :
    (∑ σ, contact σ) ≤ u+v+(n:ℝ)*(M+C)/d := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun σ (_ : σ ∈ (Finset.univ : Finset (Fin n))) => gap σ)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, trace_zero,
    mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have e : (((n:ℝ)*(M+C))/d)*d = (n:ℝ)*(M+C) := div_mul_cancel₀ _ dp.ne'
  apply (mul_le_mul_iff_right₀ dp).mp
  rw [mul_add, mul_comm d (((n:ℝ)*(M+C))/d), e]
  nlinarith only [h,point_cmp]

/-- The resulting leading budget already holds for the cross determinant
of any two positive rational readings measured in lowest terms. -/
theorem positive_cross_det {A B C D : ℤ} (ap : 0<A) (bp : 0<B) (cp : 0<C) (dp : 0<D) :
    |A*D-C*B| < max A B * max C D := by
  have p := mul_le_mul (le_max_left A B) (le_max_right C D) dp.le
    (ap.le.trans (le_max_left A B))
  have q := mul_le_mul (le_max_right A B) (le_max_left C D) cp.le
    (bp.le.trans (le_max_right A B))
  rw [abs_lt]
  constructor <;> nlinarith only [p,q,mul_pos ap dp,mul_pos cp bp]

/-- The pre-averaging genus-ten contact bound has coefficient 11/27
in the two start heights when the Cauchy bound is used. -/
theorem genus_ten_single_contact {a b P L h₁ h₂ M E : ℝ}
    (gap : 6480*L ≤ a+b-20*P+M)
    (cauchy : -2*P ≤ a+b)
    (points : a+b ≤ 240*(h₁+h₂)+E) :
    L ≤ (11/27)*(h₁+h₂)+(11*E+M)/6480 := by
  linarith only [gap,cauchy,points]

/-- A matching part at relative logarithmic depth above 11/18 gives a
conditional common-width cutoff in the genus-ten calculation. -/
theorem concentrated_width_cutoff {L θ U B C : ℝ}
    (critical : (11/18 : ℝ)<θ) (contact : 4*θ*U ≤ L)
    (height : L ≤ (11/27)*(6*U+B)+C) :
    U ≤ ((11/27)*B+C)/(4*θ-22/9) := by
  have pos : 0<4*θ-22/9 := by linarith
  apply (le_div_iff₀ pos).mpr
  nlinarith only [contact,height]

/-- Hyperelliptic conjugation supplies the opposite pairing inequality
and the critical coefficient 2/3 on the genus-two fibre. -/
theorem genus_two_signed_contact {a b P L h₁ h₂ M E : ℝ}
    (gap : 16*L ≤ a+b-4*P+M)
    (partner : 0 ≤ a+b+4*P+M)
    (points : a+b ≤ (16/3)*(h₁+h₂)+E) :
    L ≤ (2/3)*(h₁+h₂)+(E+M)/8 := by
  linarith only [gap,partner,points]

/-- The reciprocal sextic parameters keep the actual shift difference
and one additional numerator factor. -/
theorem reciprocal_cube_difference {F : Type*} [Field F] {s t H K : F}
    (s0 : s≠0) (t0 : t≠0) (sh : s+H≠0) (th : t+H≠0) :
    (s+K)/(s*(s+H))-(t+K)/(t*(t+H))=
      (t-s)*(s*t+K*(s+t)+H*K)/(s*(s+H)*t*(t+H)) := by
  field_simp
  ring

/-- All three rows belong to a single fibre with their actual starting
values and actual reduced denominators. -/
theorem row_fibre {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    (∀ i, Fits L.a (root g L.d i)) ∧ StrictMono (start g L.d) ∧
    ∀ i, (start g L.d i).den=(width g L.d i)^3 := by
  have dp : (0:ℚ)<L.d := by exact_mod_cast L.pos
  refine ⟨fun i => ⟨fun j => div_pos (by exact_mod_cast hg.2.1 i j) dp,
    fun j => cubed_gap hg L i j⟩, ?_, fun _ => Rat.den_pow ..⟩
  intro i j ij
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
  exact div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.2.1 0 ij) dp

theorem both_axis_fibres {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    (M : Line (SixGaps.transpose g)) :
    (∀ i, Fits L.a (root g L.d i)) ∧
    (∀ i, Fits M.a (root (SixGaps.transpose g) M.d i)) ∧
    StrictMono (start g L.d) ∧ StrictMono (start (SixGaps.transpose g) M.d) := by
  have h := row_fibre hg L
  have v := row_fibre (AxialSearch.transpose_grid hg) M
  exact ⟨h.1,v.1,h.2.1,v.2.1⟩

def startCross (x y : ℚ) : ℤ := y.num*(x.den : ℤ)-x.num*(y.den : ℤ)

theorem start_cross_eq (x y : ℚ) :
    (startCross x y : ℚ) = (y-x)*(x.den : ℚ)*(y.den : ℚ) := by
  unfold startCross
  push_cast
  rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
  ring

/-- The contact determinant on the start line retains the real
physical cube gap and both reduced row widths. -/
theorem grid_start_cross {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) (i j : I) :
    (L.d:ℚ)^3*(startCross (start g L.d i) (start g L.d j) : ℚ) =
      ((g j 0:ℚ)^3-(g i 0:ℚ)^3)*(width g L.d i : ℚ)^3*(width g L.d j : ℚ)^3 := by
  rw [start_cross_eq, (row_fibre hg L).2.2 i, (row_fibre hg L).2.2 j]
  push_cast
  unfold start root
  have d0 : (L.d:ℚ)≠0 := by exact_mod_cast L.pos.ne'
  field_simp [d0]

/-- The product over the three pairs on an axis. Applying this same
identity after transposition gives the product over all six pairs. -/
theorem grid_start_cross_product {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    let t := start g L.d
    let w (i : I) := (width g L.d i : ℚ)
    let x (i : I) := (g i 0 : ℚ)^3
    (L.d:ℚ)^9*(startCross (t 0) (t 1) : ℚ)*(startCross (t 0) (t 2) : ℚ)*
      (startCross (t 1) (t 2) : ℚ) = (x 1-x 0)*(x 2-x 0)*(x 2-x 1)*(w 0*w 1*w 2)^6 := by
  dsimp only
  calc
    _ = ((L.d:ℚ)^3*(startCross (start g L.d 0) (start g L.d 1) : ℚ))*
        ((L.d:ℚ)^3*(startCross (start g L.d 0) (start g L.d 2) : ℚ))*
        ((L.d:ℚ)^3*(startCross (start g L.d 1) (start g L.d 2) : ℚ)) := by ring
    _ = _ := by rw [grid_start_cross hg L 0 1, grid_start_cross hg L 0 2,
      grid_start_cross hg L 1 2]; ring

/-- At a prime of the marked row scale, an integral perpendicular
shift difference charges the branch difference of the other axis. -/
theorem transverse_branch_gap {g : Grid ℤ} (hg : SortedRootGrid g)
    (pg : PrimitiveRoots.Primitive g) (L : Line g) (M : Line (SixGaps.transpose g))
    {D : ℤ} (sd : D∣L.d) (gap : D^3∣g 2 0^3-g 1 0^3) : D^3∣M.a 2^3-M.a 1^3 := by
  have col (i : I) : M.d∣g i M.r := by
    have e := M.eq i
    change g i M.r=M.d*M.a i at e
    exact ⟨M.a i,e⟩
  have cp := (WholeSquareRunge.Joint.perpendicular_divides hg pg L col).1
  have cop : IsCoprime (D^3) (M.d^3) := (cp.symm.of_isCoprime_of_dvd_left sd).pow_left.pow_right
  apply cop.dvd_of_dvd_mul_left
  have eq : g 2 0^3-g 1 0^3=M.d^3*(M.a 2^3-M.a 1^3) := by
    have e₁ := M.eq 1
    have e₂ := M.eq 2
    change g 1 M.r=M.d*M.a 1 at e₁
    change g 2 M.r=M.d*M.a 2 at e₂
    calc
      _ = g 2 M.r^3-g 1 M.r^3 := by linarith only [AxialSearch.rectangle hg 2 1 M.r 0]
      _ = _ := by rw [e₁,e₂]; ring
  rwa [←eq]

/-- Exact Weil-height comparison for the integral starts in the two
complete exterior rows of the eight-cube control. -/
theorem integral_start_logs {w k : ℕ} (wp : 0<w) (kp : 0<k) :
    Real.log (((k*w)^3 : ℕ):ℝ) = Real.log (((w)^3):ℝ)+3*Real.log k := by
  have w0 : (w:ℝ)≠0 := by exact_mod_cast wp.ne'
  have k0 : (k:ℝ)≠0 := by exact_mod_cast kp.ne'
  push_cast
  rw [Real.log_pow, Real.log_pow, Real.log_mul k0 w0]
  ring

theorem exterior_relative_gaps {L : ℚ} (lp : L ≠ 0) :
    ((9*L)^3-L^3)/L^3=728 ∧ ((10*L)^3-L^3)/L^3=999 := by
  constructor <;> field_simp <;> ring

#print axioms difference_lower
#print axioms difference_cutoff
#print axioms norm_ratio_threshold
#print axioms angle_margin
#print axioms cycle_ratios
#print axioms three_difference_sum
#print axioms averaged_deck_contact
#print axioms positive_cross_det
#print axioms genus_ten_single_contact
#print axioms concentrated_width_cutoff
#print axioms genus_two_signed_contact
#print axioms reciprocal_cube_difference
#print axioms row_fibre
#print axioms both_axis_fibres
#print axioms start_cross_eq
#print axioms grid_start_cross
#print axioms grid_start_cross_product
#print axioms transverse_branch_gap
#print axioms integral_start_logs
#print axioms exterior_relative_gaps
end OMA.SemiMagicCubes.WholeSquareTranslationRepulsion
