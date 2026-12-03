import WholeSquareIntegralTwistContent
import Mathlib.Data.Nat.ModEq

/-! Cubical scales on the complementary branch of the axial short-vector test. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialWindowComplement

open ThreeRationalTranslates

def windowConstant : ℕ := 3^6 * 12^10

theorem window_iff {D s d : ℕ} (sp : 0 < s) (dp : 0 < d) (hD : D = s^3*d) :
    (windowConstant * D^9 ≤ d^10 ↔ windowConstant * s^27 ≤ d) ∧
    (windowConstant * D^9 ≤ d^10 ↔ windowConstant * s^30 ≤ D) := by
  have first : windowConstant * D^9 ≤ d^10 ↔ windowConstant * s^27 ≤ d := by
    rw [hD, show windowConstant * (s^3*d)^9 = d^9*(windowConstant*s^27) by ring,
      show d^10 = d^9*d by ring]
    exact Nat.mul_le_mul_left_iff (pow_pos dp 9)
  refine ⟨first, first.trans ?_⟩
  rw [hD, show windowConstant*s^30 = s^3*(windowConstant*s^27) by ring]
  exact (Nat.mul_le_mul_left_iff (pow_pos sp 3)).symm

/-- The amount of cubical scale is independent of the chosen cube-free model. -/
theorem oversized_divisor_no_window {D s d k : ℕ} (sp : 0 < s) (dp : 0 < d)
    (df : CubeFree d) (hD : D = s^3*d) (hk : k^3 ∣ D)
    (large : D < windowConstant*k^30) : d^10 < windowConstant*D^9 := by
  have ks : k ∣ s := by
    apply WholeSquareIntegralTwistContent.cube_div sp dp df
    simpa [hD, mul_comm] using hk
  have ls : D < windowConstant*s^30 := large.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd sp ks) _))
  apply lt_of_not_ge
  exact fun h => (Nat.not_le_of_lt ls) ((window_iff sp dp hD).2.mp h)

/-- The cube-root depth after removing a gap gcd can have one carry. -/
theorem pruned_depth {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (p : ℕ) :
    (u*v).factorization p / 3 = u.factorization p / 3 + v.factorization p / 3 +
      (u.factorization p % 3 + v.factorization p % 3) / 3 ∧
    (u.factorization p % 3 + v.factorization p % 3) / 3 ≤ 1 := by
  simp only [Nat.factorization_mul hu hv, Finsupp.add_apply]
  omega

/-- Three adjacent/outer gap cube scales that fail all three windows have
an aggregate lower bound retaining the true product of the gaps. -/
theorem no_windows_product {D s : Fin 3 → ℕ} (hp : ∀ i, 0 < D i)
    (h : ∀ i, D i < windowConstant*s i^30) :
    ∏ i, D i < windowConstant^3*(∏ i, s i)^30 := by
  simp only [Fin.prod_univ_three]
  calc
    _ < (windowConstant*s 0^30)*(windowConstant*s 1^30)*(windowConstant*s 2^30) := by
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (h 0) (h 1).le ((hp 1).trans (h 1))) (h 2).le ((hp 2).trans (h 2))
    _ = _ := by ring

/-- All six closed windows consume a product of scales of degree at least
4/9 in the largest root, using the whole-grid lower bound for the gap product. -/
theorem no_windows_height {z : ℕ} {D H s t : Fin 3 → ℕ}
    (dp : ∀ i, 0 < D i) (hp : ∀ i, 0 < H i)
    (d : ∀ i, D i < windowConstant*s i^30) (h : ∀ i, H i < windowConstant*t i^30)
    (height : z^40 < ((∏ i, D i)*(∏ i, H i))^3) :
    z^40 < windowConstant^18*((∏ i, s i)*(∏ i, t i))^90 := by
  have right : 0 < ∏ i, H i := Finset.prod_pos fun i _ => hp i
  have hd := no_windows_product dp d
  have hh := no_windows_product hp h
  have ht := Nat.mul_lt_mul_of_lt_of_le hd hh.le (right.trans hh)
  have ht' := Nat.pow_lt_pow_left ht (by decide : 3 ≠ 0)
  refine height.trans (ht'.trans_le ?_)
  exact le_of_eq (by ring)

def gaps (x : ℕ) : Fin 3 → ℕ := ![x, 2*x+1, 3*x+1]

private theorem coprime_gaps (x : ℕ) :
    (gaps x 0).Coprime (gaps x 1) ∧
    (gaps x 0).Coprime (gaps x 2) ∧
    (gaps x 1).Coprime (gaps x 2) := by
  change x.Coprime (2*x+1) ∧ x.Coprime (3*x+1) ∧ (2*x+1).Coprime (3*x+1)
  have h : x.Coprime (2*x+1) := by simp
  exact ⟨h, by simp, by
    rw [show 3*x+1 = x+(2*x+1) by omega, Nat.coprime_add_self_right]
    exact h.symm⟩

private theorem triple_crt (k : ℕ) (kp : 0 < k) :
    let n := 6*k
    let m := n^3*(n+1)^3*(2*n+1)^3
    ∃ r : ℕ, r < m ∧ ∀ t : ℕ,
      n^3 ∣ r+t*m ∧ (n+1)^3 ∣ 2*(r+t*m)+1 ∧ (2*n+1)^3 ∣ 3*(r+t*m)+1 := by
  let n := 6*k
  let a := n^3
  let b := (n+1)^3
  let c := (2*n+1)^3
  have np : 0 < n := by omega
  have ap : a ≠ 0 := pow_ne_zero _ np.ne'
  have bp : b ≠ 0 := by positivity
  have cp : c ≠ 0 := by positivity
  have ab : a.Coprime b := (show n.Coprime (n+1) by simp).pow 3 3
  have ac : a.Coprime c := (coprime_gaps n).1.pow 3 3
  have bc : b.Coprime c := (show (n+1).Coprime (2*n+1) from by
    rw [show 2*n+1 = n+(n+1) by omega, Nat.coprime_add_self_right]
    simp).pow 3 3
  have abc : (a*b).Coprime c := ac.mul_left bc
  let bRep := 108*k^3 + 54*k^2 + 9*k
  let cRep := 576*k^3 + 144*k^2 + 12*k
  have bre : 2*bRep+1=b := by dsimp [bRep,b,n]; ring
  have cre : 3*cRep+1=c := by dsimp [cRep,c,n]; ring
  let h := Nat.chineseRemainder ab 0 bRep
  let r := Nat.chineseRemainder abc h cRep
  have rm : (r:ℕ)<a*b*c := Nat.chineseRemainder_lt_mul abc _ _ (mul_ne_zero ap bp) cp
  refine ⟨r,rm,fun t => ?_⟩
  have lift (q z : ℕ) (hd : q ∣ a*b*c) (hh : (r:ℕ) ≡ z [MOD q]) :
      (r:ℕ)+t*(a*b*c) ≡ z [MOD q] := by
    have t0 := Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_mul_left _ t))
    simpa using hh.add t0
  have da : a ∣ a*b*c := (dvd_mul_right a b).trans (dvd_mul_right (a*b) c)
  have db : b ∣ a*b*c := (dvd_mul_left b a).trans (dvd_mul_right (a*b) c)
  have dc : c ∣ a*b*c := dvd_mul_left c (a*b)
  have ha := lift a 0 da ((r.prop.1.of_dvd (dvd_mul_right a b)).trans h.prop.1)
  have hb := lift b bRep db ((r.prop.1.of_dvd (dvd_mul_left b a)).trans h.prop.2)
  have hc := lift c cRep dc r.prop.2
  refine ⟨Nat.modEq_zero_iff_dvd.mp ha, ?_, ?_⟩
  · have hh := (hb.mul_left 2).add (Nat.ModEq.refl 1)
    rw [bre] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  · have hh := (hc.mul_left 3).add (Nat.ModEq.refl 1)
    rw [cre] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

/-- Two separated, primitive additive triples of comparable size fail all
six windows, regardless of any extra prime factors of the gaps. -/
theorem six_closed_windows (k : ℕ) (kp : 0 < k) :
    let n := 6*k
    let m := n^3*(n+1)^3*(2*n+1)^3
    ∃ x y : ℕ, m ≤ x ∧ x < 2*m ∧ 8*m ≤ y ∧ y < 9*m ∧
      3*x+1 < y ∧
      ∀ a ∈ ({x,y} : Finset ℕ),
        (gaps a 0).Coprime (gaps a 1) ∧ (gaps a 0).Coprime (gaps a 2) ∧
        (gaps a 1).Coprime (gaps a 2) ∧ gaps a 0 + gaps a 1 = gaps a 2 ∧
        ∀ i, m ≤ gaps a i ∧ gaps a i ≤ 28*m ∧
          ∀ s d : ℕ, 0 < s → 0 < d → CubeFree d → gaps a i = s^3*d →
            d^10 < windowConstant*(gaps a i)^9 := by
  let n := 6*k
  let m := n^3*(n+1)^3*(2*n+1)^3
  have np : 0 < n := by omega
  have mp : 0 < m := by positivity
  have mb : m ≤ 216*n^9 := by
    have b : n+1 ≤ 2*n := by omega
    have c : 2*n+1 ≤ 3*n := by omega
    calc
      _ ≤ n^3*(2*n)^3*(3*n)^3 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 3)) (Nat.pow_le_pow_left c 3)
      _ = _ := by ring
  obtain ⟨r,hr,lift⟩ := triple_crt k kp
  change r < m at hr
  let x := r+1*m
  let y := r+8*m
  have xlo : m ≤ x := by dsimp [x]; omega
  have xhi : x < 2*m := by dsimp [x]; omega
  have ylo : 8*m ≤ y := by dsimp [y]; omega
  have yhi : y < 9*m := by dsimp [y]; omega
  refine ⟨x,y,xlo,xhi,ylo,yhi,by omega,?_⟩
  intro a ha
  have ha' : a=x ∨ a=y := by simpa using ha
  have lo : m ≤ a := by rcases ha' with rfl | rfl <;> omega
  have hi : a < 9*m := by rcases ha' with rfl | rfl <;> omega
  have divs : n^3 ∣ a ∧ (n+1)^3 ∣ 2*a+1 ∧ (2*n+1)^3 ∣ 3*a+1 := by
    rcases ha' with rfl | rfl
    · exact lift 1
    · exact lift 8
  obtain ⟨p,q,z⟩ := coprime_gaps a
  refine ⟨p,q,z,by change a+(2*a+1)=3*a+1; omega,?_⟩
  intro i
  have low : m ≤ gaps a i := by fin_cases i <;> simp [gaps,Matrix.cons_val_two] <;> omega
  have high : gaps a i ≤ 28*m := by fin_cases i <;> simp [gaps,Matrix.cons_val_two] <;> omega
  let u : Fin 3 → ℕ := ![n,n+1,2*n+1]
  have us : n ≤ u i := by
    fin_cases i <;> simp [u,Matrix.cons_val_two]
    omega
  have ud : (u i)^3 ∣ gaps a i := by
    fin_cases i
    · exact divs.1
    · exact divs.2.1
    · exact divs.2.2
  have large : gaps a i < windowConstant * (u i)^30 := by
    calc
      _ ≤ 28*m := high
      _ ≤ 28*(216*n^9) := Nat.mul_le_mul_left _ mb
      _ < windowConstant*n^9 := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 28*216<windowConstant) (pow_pos np _)
      _ ≤ windowConstant*(u i)^30 := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right np (by decide : 9 ≤ 30)).trans (Nat.pow_le_pow_left us 30))
  exact ⟨low,high,fun s d sp dp df eq => oversized_divisor_no_window sp dp df eq ud large⟩

namespace Profile

/-- Uniform distribution of the six double-line placements, six single-gap
placements, and both marked gaps of the crossing profile. Units are log Z. -/
theorem pruned_cube_scales :
    let L : ℚ := 3/22
    let A : ℚ := 5/11
    let B : ℚ := 13/22
    let F : ℚ := 5/22
    let J : ℚ := 1/11
    12*L+A+B+F+J = 3 ∧ 6*L+A/3+J/3 = 1 ∧
    8*L+2*(B/3+F)+2*J/3 = 2 ∧ 13*L+F = 2 ∧
    6*(2*L+F) = 3 ∧ 6*(2*L) < 2 ∧ 4*L < 1 ∧
    6*(4*L+F) + 6*(8*L) + 6*(A+B+J) = 18 ∧
    6*(A+B+J) - (5-6*(4*L+F)) = 71/11 ∧
    6*(A+B+J) = 6*(B+J)+6*A ∧
    3 < 30*(A/3) ∧ 3 < 30*(B/3) := by decide +kernel

end Profile

#print axioms window_iff
#print axioms oversized_divisor_no_window
#print axioms pruned_depth
#print axioms no_windows_product
#print axioms no_windows_height
#print axioms six_closed_windows
#print axioms Profile.pruned_cube_scales

end OMA.SemiMagicCubes.WholeSquareAxialWindowComplement
