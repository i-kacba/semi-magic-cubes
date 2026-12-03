import WholeSquareMixedVandermondeArithmetic
import NonunitGapDeterminant
import MixedGapObstruction
import WholeSquareBlackboard

/-! Local credit for the mixed minor with a rectangular nonunit block. -/
namespace OMA.SemiMagicCubes.WholeSquareInertRectangleLoss

open ResearchClaims NonunitGapDeterminant WholeSquareMixedMinor
open MixedGapObstruction (quad)

structure Block (p : ℕ) (g : Grid ℤ) : Prop where
  inside : ∀ i j : Fin 2, (p : ℤ) ∣ g i.castSucc j.castSucc
  top : ∀ i : Fin 2, ¬ (p : ℤ) ∣ g i.castSucc 2
  left : ∀ j : Fin 2, ¬ (p : ℤ) ∣ g 2 j.castSucc

section
variable (p : ℕ) (g : Grid ℤ)

def leastDepth : ℕ :=
  min (min (padicValInt p (g 0 0)) (padicValInt p (g 0 1)))
    (min (padicValInt p (g 1 0)) (padicValInt p (g 1 1)))

def diagonalDepth : ℕ :=
  min (padicValInt p (g 0 0*g 1 1)) (padicValInt p (g 0 1*g 1 0))

def oppositeDepth : ℕ := padicValInt p (g 2 2)

def diagonalDiff : ℤ := g 0 1*g 1 0-g 0 0*g 1 1

def horizontal : ℤ := g 0 1^3-g 0 0^3

def vertical : ℤ := g 1 0^3-g 0 0^3
end

private theorem four_norm_identity {a b c d : ℤ} (cube : a^3+d^3=b^3+c^3) :
    (b+c-a-d)*(quad a b*quad c d*quad a c*quad b d) =
      (b^3-a^3)*(c^3-a^3)*((a+c+d)*quad b d+(a+b+d)*quad a c) := by
  have ab : (b-a)*quad a b = b^3-a^3 := by unfold quad; ring
  have cd : (d-c)*quad c d = b^3-a^3 := by unfold quad; linear_combination cube
  have ac : (c-a)*quad a c = c^3-a^3 := by unfold quad; ring
  have bd : (d-b)*quad b d = c^3-a^3 := by unfold quad; linear_combination cube
  have diff : quad c d-quad a b = (c-a)*(a+c+d)+(d-b)*(a+b+d) := by
    unfold quad
    ring
  have first : (b+c-a-d)*(quad a b*quad c d) = (b^3-a^3)*(quad c d-quad a b) := by
    linear_combination quad c d * ab - quad a b * cd
  have second : (quad c d-quad a b)*quad a c*quad b d =
      (c^3-a^3)*((a+c+d)*quad b d+(a+b+d)*quad a c) := by
    rw [diff]
    linear_combination ((a+c+d)*quad b d)*ac + ((a+b+d)*quad a c)*bd
  linear_combination (quad a c*quad b d)*first + (b^3-a^3)*second

private theorem minor_identity (g : Grid ℤ) :
    minor g = (g 0 2+g 2 0-g 2 2)*(g 0 1+g 1 0-g 0 0-g 1 1) - diagonalDiff g +
      (g 0 1-g 0 0)*(g 1 2-g 0 2) + (g 1 0-g 0 0)*(g 2 1-g 2 0) -
      (g 1 2-g 0 2)*(g 2 1-g 2 0) := by
  simp only [minor, m, diagonalDiff,
    show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ring

variable {p : ℕ} [hp : Fact p.Prime]

local notation "v" => padicValInt p
local notation "π" => (p : ℤ)

private theorem depth_le {z : ℤ} (hz : z ≠ 0) {n : ℕ} (d : π^n ∣ z) : n ≤ v z :=
  ((padicValInt_dvd_iff _ _).mp d).resolve_left hz

omit hp in
private theorem power_dvd {z : ℤ} {n : ℕ} (h : n ≤ v z) : π^n ∣ z :=
  (pow_dvd_pow _ h).trans (padicValInt_dvd _)

private theorem cube_power_dvd {z : ℤ} {n : ℕ} (h : n ≤ v z) : π^(3*n) ∣ z^3 := by
  rw [Nat.mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd (power_dvd h) _

private theorem no_unique_minimum {a b c d : ℤ} (ha : a ≠ 0)
    (cube : a^3+d^3=b^3+c^3) (hab : v a < v b) (hac : v a < v c) (had : v a < v d) : False := by
  have eq : a^3 = b^3+c^3-d^3 := by linear_combination cube
  have div : π^(3*(v a+1)) ∣ a^3 := by
    rw [eq]
    exact dvd_sub (dvd_add (cube_power_dvd hab) (cube_power_dvd hac)) (cube_power_dvd had)
  have impossible := depth_le (pow_ne_zero 3 ha) div
  rw [WholeSquareBlackboard.padicValInt_pow ha] at impossible
  omega

private theorem edge_depths {a b c d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (cube : a^3+d^3=b^3+c^3) :
    min (v a) (v b) + min (v c) (v d) + min (v a) (v c) + min (v b) (v d) =
      2 * min (min (v a) (v b)) (min (v c) (v d)) + min (v a+v d) (v b+v c) := by
  have na : ¬ (v a < v b ∧ v a < v c ∧ v a < v d) :=
    fun h => no_unique_minimum ha cube h.1 h.2.1 h.2.2
  have nb : ¬ (v b < v a ∧ v b < v c ∧ v b < v d) :=
    fun h => no_unique_minimum hb cube.symm h.1 h.2.2 h.2.1
  have nc : ¬ (v c < v a ∧ v c < v b ∧ v c < v d) :=
    fun h => no_unique_minimum hc (by linear_combination -cube) h.2.2 h.1 h.2.1
  have nd : ¬ (v d < v a ∧ v d < v b ∧ v d < v c) :=
    fun h => no_unique_minimum hd (by linear_combination cube) h.2.2 h.2.1 h.1
  omega

private theorem positive_quad {a b : ℤ} (ha : a ≠ 0) : quad a b ≠ 0 :=
  (form_pos (y := b) ha).ne'

private theorem mul_val_three {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    v (a*b*c) = v a+v b+v c := by rw [padicValInt.mul (mul_ne_zero ha hb) hc, padicValInt.mul ha hb]

private theorem horizontal_vertical {g : Grid ℤ} (hadd : SixGaps.AdditiveCubes g)
    (hpos : ∀ i j, 0 < g i j) (hinj : g.Injective2) (hi : p % 3 = 2) :
    diagonalDiff g ≠ 0 ∧
    v (horizontal g)+v (vertical g) = v (diagonalDiff g)+2*diagonalDepth p g := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  have e : (b^3-a^3)*(c^3-a^3) = (b*c-a*d)*quad (b*c) (a*d) := by
    have e := hadd 1 1
    change d^3+a^3=c^3+b^3 at e
    unfold quad
    linear_combination (a^3)*e
  have cub : Function.Injective (fun y : ℤ => y^3) :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective
  have u : b^3-a^3 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 3) ≠ 0) (hinj (cub h)).2)
  have w : c^3-a^3 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 3) ≠ 0) (hinj (cub h)).1)
  have bc : b*c ≠ 0 := mul_ne_zero (hpos 0 1).ne' (hpos 1 0).ne'
  have ad : a*d ≠ 0 := mul_ne_zero (hpos 0 0).ne' (hpos 1 1).ne'
  have np : b*c-a*d ≠ 0 := fun h => (mul_ne_zero u w) (by rw [e,h,zero_mul])
  have val := congrArg (padicValInt p) e
  rw [padicValInt.mul u w, padicValInt.mul np (positive_quad bc), quad, form_val hi bc ad,
    min_comm (v (b*c)) (v (a*d))] at val
  exact ⟨np, val⟩

private theorem delta_credit {a b c d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (cube : a^3+d^3=b^3+c^3) (hi : p % 3 = 2)
    (uv : v (b^3-a^3)+v (c^3-a^3) = v (b*c-a*d)+2*min (v (a*d)) (v (b*c))) :
    π^(v (b*c-a*d)-min (min (v a) (v b)) (min (v c) (v d))) ∣ b+c-a-d := by
  let t := min (min (v a) (v b)) (min (v c) (v d))
  let m := min (v (a*d)) (v (b*c))
  let Q := quad a b*quad c d*quad a c*quad b d
  have hQ : Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (positive_quad ha) (positive_quad hc)) (positive_quad ha))
      (positive_quad hb)
  have hval : v Q = 4*t+2*m := by
    have h := edge_depths (p := p) ha hb hc hd cube
    dsimp [Q, t, m]
    rw [padicValInt.mul (mul_ne_zero (mul_ne_zero (positive_quad ha) (positive_quad hc)) (positive_quad ha))
      (positive_quad hb), mul_val_three (positive_quad ha) (positive_quad hc) (positive_quad ha),
      quad, quad, quad, quad, form_val hi ha hb, form_val hi hc hd,
      form_val hi ha hc, form_val hi hb hd, padicValInt.mul ha hd, padicValInt.mul hb hc]
    omega
  have ta : t ≤ v a := by dsimp [t]; omega
  have tb : t ≤ v b := by dsimp [t]; omega
  have tc : t ≤ v c := by dsimp [t]; omega
  have td : t ≤ v d := by dsimp [t]; omega
  have qab : π^(2*t) ∣ quad b d := by
    unfold quad
    apply power_dvd
    rw [form_val hi hb hd]
    omega
  have qac : π^(2*t) ∣ quad a c := by
    unfold quad
    apply power_dvd
    rw [form_val hi ha hc]
    omega
  have ds : π^(3*t) ∣ (a+c+d)*quad b d+(a+b+d)*quad a c := by
    rw [show 3*t=t+2*t by omega, pow_add]
    exact dvd_add (mul_dvd_mul (dvd_add (dvd_add (power_dvd ta) (power_dvd tc)) (power_dvd td)) qab)
      (mul_dvd_mul (dvd_add (dvd_add (power_dvd ta) (power_dvd tb)) (power_dvd td)) qac)
  by_cases delta : b+c-a-d = 0
  · rw [delta]
    exact dvd_zero _
  have comb : π^(v (b*c-a*d)+2*m+3*t) ∣ (b+c-a-d)*Q := by
    rw [four_norm_identity cube, ← uv, pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _)) ds
  have h := depth_le (mul_ne_zero delta hQ) comb
  rw [padicValInt.mul delta hQ, hval] at h
  exact power_dvd (show v (b*c-a*d)-t ≤ v (b+c-a-d) by omega)

private theorem outside_sum_dvd {a e j g : ℤ} (hi : p % 3 = 2)
    (unit : ¬ π ∣ e) (cube : e^3+g^3=a^3+j^3) {n : ℕ} (ha : n ≤ v a) (hj : n ≤ v j) :
    π^(3*n) ∣ e+g := by
  have h : π^(3*n) ∣ (e+g)*quad e (-g) := by
    rw [show (e+g)*quad e (-g)=e^3+g^3 by unfold quad; ring, cube]
    exact dvd_add (cube_power_dvd ha) (cube_power_dvd hj)
  have cop : IsCoprime (π^(3*n)) (quad e (-g)) := by
    apply IsCoprime.pow_left
    apply (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp.out)).mpr
    intro hd
    exact unit (inert_form_dvd hi hd).1
  exact cop.dvd_of_dvd_mul_right h

/-- The gap product on the two nonunit edges gives the valuation of the diagonal difference. -/
theorem diagonal_gap_valuation {g : Grid ℤ} (hadd : SixGaps.AdditiveCubes g)
    (hpos : ∀ i j, 0 < g i j) (hinj : g.Injective2) (hi : p % 3 = 2) :
    diagonalDiff g ≠ 0 ∧
    v (horizontal g)+v (vertical g) = v (diagonalDiff g)+2*diagonalDepth p g :=
  horizontal_vertical hadd hpos hinj hi

/-- The mixed minor is congruent to minus the diagonal difference at the claimed precision. -/
theorem minor_congruence {g : Grid ℤ} (hadd : SixGaps.AdditiveCubes g)
    (hpos : ∀ i j, 0 < g i j) (hinj : g.Injective2) (hi : p % 3 = 2) (h : Block p g) :
    let n := v (diagonalDiff g)
    let t := leastDepth p g
    let τ := oppositeDepth p g
    (π^(n-(t-τ)) ∣ minor g+diagonalDiff g) ∧
      (t < τ → π^(n+1) ∣ minor g+diagonalDiff g) := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let e := g 0 2
  let f := g 1 2
  let G := g 2 0
  let H := g 2 1
  let i := g 2 2
  let t := leastDepth p g
  let τ := oppositeDepth p g
  let m := diagonalDepth p g
  let n := v (diagonalDiff g)
  let U := horizontal g
  let V := vertical g
  have ha : a ≠ 0 := (hpos 0 0).ne'
  have hb : b ≠ 0 := (hpos 0 1).ne'
  have hc : c ≠ 0 := (hpos 1 0).ne'
  have hd : d ≠ 0 := (hpos 1 1).ne'
  have ta : t ≤ v a := by dsimp [t, leastDepth, a]; omega
  have tb : t ≤ v b := by dsimp [t, leastDepth, b]; omega
  have tc : t ≤ v c := by dsimp [t, leastDepth, c]; omega
  have td : t ≤ v d := by dsimp [t, leastDepth, d]; omega
  have pos : 0 < t := by
    have ha1 := depth_le ha (show π^1 ∣ a by rw [pow_one]; exact h.inside 0 0)
    have hb1 := depth_le hb (show π^1 ∣ b by rw [pow_one]; exact h.inside 0 1)
    have hc1 := depth_le hc (show π^1 ∣ c by rw [pow_one]; exact h.inside 1 0)
    have hd1 := depth_le hd (show π^1 ∣ d by rw [pow_one]; exact h.inside 1 1)
    dsimp [t, leastDepth, a, b, c, d] at *
    omega
  obtain ⟨np, uv⟩ := diagonal_gap_valuation hadd hpos hinj hi
  change v U + v V = n+2*m at uv
  have dm : m = min (v a+v d) (v b+v c) := by
    dsimp [m, diagonalDepth, a, b, c, d]
    rw [padicValInt.mul ha hd, padicValInt.mul hb hc]
  have nt : t ≤ n := by
    have hQ : π^m ∣ b*c-a*d := by
      change π^m ∣ b*c-a*d
      exact dvd_sub (power_dvd (min_le_right (v (a*d)) _)) (power_dvd (min_le_left _ (v (b*c))))
    have h := depth_le np hQ
    omega
  have cube : a^3+d^3=b^3+c^3 := by
    dsimp only [a,b,c,d]
    have e := hadd 1 1
    change g 1 1^3+g 0 0^3 = g 1 0^3+g 0 1^3 at e
    linear_combination e
  have δ : π^(n-t) ∣ b+c-a-d := delta_credit ha hb hc hd cube hi uv
  have e0 : ¬ π ∣ e := h.top 0
  have g0 : ¬ π ∣ G := h.left 0
  have vf : v (f-e) = v V := by
    have rho := diff_val hi (hpos 0 2).ne' (hpos 1 2).ne'
      (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he).1)
    have gap : f^3-e^3 = V := by
      dsimp [V, vertical, f, e]
      linear_combination hadd 1 2
    change v (f-e)+2*min (v e) (v f) = v (f^3-e^3) at rho
    simpa [gap, padicValInt.eq_zero_of_not_dvd e0] using rho
  have vh : v (H-G) = v U := by
    have rho := diff_val hi (hpos 2 0).ne' (hpos 2 1).ne'
      (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he).2)
    have gap : H^3-G^3 = U := by
      dsimp [U, horizontal, H, G]
      linear_combination hadd 2 1
    change v (H-G)+2*min (v G) (v H) = v (H^3-G^3) at rho
    simpa [gap, padicValInt.eq_zero_of_not_dvd g0] using rho
  have vb : v (b-a)+2*min (v a) (v b) = v U :=
    diff_val hi ha hb (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he).2)
  have vc : v (c-a)+2*min (v a) (v c) = v V :=
    diff_val hi ha hc (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he).1)
  have err1 : π^(n+2*t) ∣ (b-a)*(f-e) := by
    have bound : n+2*t ≤ v (b-a)+v (f-e) := by omega
    exact (pow_dvd_pow _ bound).trans (by rw [pow_add]; exact mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _))
  have err2 : π^(n+2*t) ∣ (c-a)*(H-G) := by
    have bound : n+2*t ≤ v (c-a)+v (H-G) := by omega
    exact (pow_dvd_pow _ bound).trans (by rw [pow_add]; exact mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _))
  have err3 : π^(n+2*t) ∣ (f-e)*(H-G) := by
    have bound : n+2*t ≤ v (f-e)+v (H-G) := by omega
    exact (pow_dvd_pow _ bound).trans (by rw [pow_add]; exact mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _))
  have sum : π^(3*min t τ) ∣ e+G := by
    apply outside_sum_dvd hi e0 _ ((min_le_left _ _).trans ta) (min_le_right _ _)
    change g 0 2^3 + g 2 0^3 = g 0 0^3+g 2 2^3
    linear_combination -(hadd 2 2)
  have offset {k : ℕ} (es : k ≤ 3 * min t τ) (ei : k ≤ τ) : π^k ∣ e+G-i :=
    dvd_sub ((pow_dvd_pow _ es).trans sum) (power_dvd ei)
  have finish {k : ℕ} (ho : π^k ∣ e+G-i) (he : n-t+k ≤ n+2*t) :
      π^(n-t+k) ∣ minor g+diagonalDiff g := by
    have off : π^(n-t+k) ∣ (e+G-i)*(b+c-a-d) := by
      rw [pow_add, mul_comm (π^(n-t))]
      exact mul_dvd_mul ho δ
    have h := dvd_sub (dvd_add (dvd_add off ((pow_dvd_pow _ he).trans err1))
      ((pow_dvd_pow _ he).trans err2)) ((pow_dvd_pow _ he).trans err3)
    have e' : minor g + diagonalDiff g =
        (e+G-i)*(b+c-a-d)+(b-a)*(f-e)+(c-a)*(H-G)-(f-e)*(H-G) := by
      rw [minor_identity]
      dsimp only [a,b,c,d,e,f,G,H,i]
      ring
    rwa [← e'] at h
  dsimp only
  change (π^(n-(t-τ)) ∣ minor g+diagonalDiff g) ∧
    (t < τ → π^(n+1) ∣ minor g+diagonalDiff g)
  constructor
  · have eq : n-t+min t τ = n-(t-τ) := by omega
    rw [← eq]
    exact finish (offset (by omega) (min_le_right _ _)) (by omega)
  · intro ht
    have eq : n-t+(t+1) = n+1 := by omega
    rw [← eq]
    exact finish (offset (by omega) ht) (by omega)

#print axioms diagonal_gap_valuation
#print axioms minor_congruence

end OMA.SemiMagicCubes.WholeSquareInertRectangleLoss
