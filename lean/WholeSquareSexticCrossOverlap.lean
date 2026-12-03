import WholeSquareOneLineGridHeight
import SpreadHeight

/-! Savings on common denominator powers from a complementary rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticCrossOverlap

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight OneGapDenominator

def overlap {g : Grid ℤ} (L : Line g) : ℕ :=
  Nat.gcd (width g L.d (leftCol L.r)) (width g L.d (rightCol L.r))

def mixed (g : Grid ℤ) (r c : I) : ℤ :=
  g (leftCol r) (rightCol c)+g (rightCol r) (leftCol c)-
    g (leftCol r) (leftCol c)-g (rightCol r) (rightCol c)

private theorem width_dvd {g : Grid ℤ} (L : Line g) (i : I) :
    (width g L.d i : ℤ) ∣ L.d := by
  unfold width root
  rw [←Rat.divInt_eq_div]
  exact Rat.den_dvd _ _

private theorem units_for_width {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {i j : I} {p : ℕ} (hp : p.Prime) (pd : p ∣ width g L.d i) :
    ¬ (p:ℤ) ∣ (root g L.d i j).num := by
  apply not_dvd_of_coprime (root g L.d i j).reduced hp
  rwa [same_width hg L i j]

private theorem width_cube_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {i j l : I} {D : ℕ} (dw : D ∣ width g L.d i) :
    (D:ℤ)^3 ∣ (root g L.d i l).num^3-(root g L.d i j).num^3 := by
  let w := width g L.d i
  let x := root g L.d i j
  let y := root g L.d i l
  have gap : y^3-x^3 = ((L.a l)^3-(L.a j)^3 : ℤ) := by
    push_cast
    dsimp only [x,y]
    have a := cubed_gap hg L i l
    have b := cubed_gap hg L i j
    push_cast at a b
    linear_combination a-b
  have cube : y.num^3-x.num^3 = ((L.a l)^3-(L.a j)^3)*(w:ℤ)^3 := by
    have xw : x*(w:ℚ) = x.num := by
      rw [←show x.den=w from same_width hg L i j]
      exact Rat.mul_den_eq_num x
    have yw : y*(w:ℚ) = y.num := by
      rw [←show y.den=w from same_width hg L i l]
      exact Rat.mul_den_eq_num y
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←xw,←yw,mul_pow,mul_pow,←sub_mul,gap]
    push_cast
    rfl
  have dw' : (D:ℤ) ∣ (w:ℤ) := by exact_mod_cast dw
  change (D:ℤ)^3 ∣ y.num^3-x.num^3
  rw [cube]
  exact (pow_dvd_pow_of_dvd dw' 3).mul_left _

private theorem scale_step {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {i j l : I} {D c : ℤ}
    (num : D ∣ c*((root g L.d i l).num-(root g L.d i j).num)) :
    D ∣ c*(g i l-g i j) := by
  let w := width g L.d i
  obtain ⟨m, hm⟩ := width_dvd L i
  change L.d=(w:ℤ)*m at hm
  have wp : 0 < (w:ℤ) := by
    dsimp [w,width]
    exact_mod_cast (root g L.d i 0).den_pos
  have physical (s : I) : g i s = m*(root g L.d i s).num := by
    have e : g i s*(w:ℤ)=((w:ℤ)*m)*(root g L.d i s).num :=
      (raw_step hg L i s).trans (congrArg (fun z : ℤ => z*(root g L.d i s).num) hm)
    apply mul_right_cancel₀ wp.ne'
    linear_combination e
  rw [physical l,physical j,←mul_sub,←mul_assoc,mul_comm c m,mul_assoc]
  exact num.mul_left _

/-- Every selected nonsplit power in the reduced width contributes three
powers to a physical root step, with at most one power lost at three. -/
theorem nonsplit_step {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {i j l : I} {D : ℕ} (dw : D ∣ width g L.d i)
    (ns : ∀ p : ℕ, p.Prime → p ∣ D → p%3 ≠ 1) :
    (D:ℤ)^3 ∣ 3*(g i l-g i j) := by
  let x := root g L.d i j
  let y := root g L.d i l
  let c : ℤ := cN D
  let M : ℤ := (D^3/cN D : ℕ)
  have cs := cN_spec D
  have cm : c*M=(D:ℤ)^3 := by dsimp [c,M]; exact_mod_cast cs.1
  have roots : M ∣ y.num-x.num :=
    inert_dvd ns (fun p hp pd => ⟨units_for_width hg L hp (pd.trans dw),
      units_for_width hg L hp (pd.trans dw)⟩) (width_cube_dvd hg L dw) cm cs.2.2
  have c3 : c ∣ 3 := by
    change (cN D:ℤ) ∣ 3
    rcases cs.2.2 with ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e]
  apply scale_step hg L
  rw [←cm]
  exact mul_dvd_mul c3 roots

/-- A split factor gets full credit if the two reduced numerators
agree modulo every one of its primes. -/
theorem split_step {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {i j l : I} {D : ℕ} (dw : D ∣ width g L.d i)
    (spl : ∀ p : ℕ, p.Prime → p ∣ D → p%3 = 1)
    (agree : ∀ p : ℕ, p.Prime → p ∣ D → (p:ℤ) ∣
      (root g L.d i l).num-(root g L.d i j).num) :
    (D:ℤ)^3 ∣ g i l-g i j := by
  let u := (root g L.d i l).num
  let v := (root g L.d i j).num
  let Q := RationalGapDenominator.Q u v
  have co : IsCoprime ((D:ℤ)^3) Q := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp hpow
    have pd : p ∣ D := by exact_mod_cast (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpow
    have s := spl p hp pd
    exact RationalGapDenominator.Q_not_dvd hp (by omega)
      (units_for_width hg L hp (pd.trans dw)) (agree p hp pd)
  have d : (D:ℤ)^3 ∣ u-v := co.dvd_of_dvd_mul_right (by
    rw [show (u-v)*Q=u^3-v^3 by dsimp [Q,RationalGapDenominator.Q]; ring]
    exact width_cube_dvd hg L dw)
  simpa only [one_mul] using (scale_step hg L (i:=i) (j:=j) (l:=l) (D:=(D:ℤ)^3) (c:=1)
    (by simpa only [one_mul] using d))

private theorem index_order (p : I) : leftCol p < rightCol p := by
  fin_cases p <;> decide

/-- The two axes spend their ordinary factors on the same complementary
root difference. The marked row and column have coprime divisors. -/
theorem crossed_mixed {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) (T : Line (fun i j => g j i)) {D E : ℕ}
    (dD : D ∣ overlap L) (dE : E ∣ overlap T)
    (hor : ∀ i, i=leftCol L.r ∨ i=rightCol L.r →
      (D:ℤ)^3 ∣ 3*(g i (rightCol T.r)-g i (leftCol T.r)))
    (ver : ∀ j, j=leftCol T.r ∨ j=rightCol T.r →
      (E:ℤ)^3 ∣ 3*(g (rightCol L.r) j-g (leftCol L.r) j)) :
    ((D:ℤ)*(E:ℤ))^3 ∣ 3*mixed g L.r T.r := by
  have hD : (D:ℤ) ∣ L.d :=
    (show (D:ℤ) ∣ (width g L.d (leftCol L.r):ℤ) from
      by exact_mod_cast dD.trans (Nat.gcd_dvd_left ..)).trans (width_dvd L _)
  have hE : (E:ℤ) ∣ T.d :=
    (show (E:ℤ) ∣ (width _ T.d (leftCol T.r):ℤ) from
      by exact_mod_cast dE.trans (Nat.gcd_dvd_left ..)).trans (width_dvd T _)
  have cop : D.Coprime E := WholeSquareOneLineHeight.transverse_coprime hg prim
    (r:=L.r) (c:=T.r) (fun j => (L.eq j).symm ▸ hD.mul_right (L.a j))
    (fun i => (T.eq i).symm ▸ hE.mul_right (T.a i))
  have hh : (D:ℤ)^3 ∣ 3*mixed g L.r T.r := by
    rw [show 3*mixed g L.r T.r =
      3*(g (leftCol L.r) (rightCol T.r)-g (leftCol L.r) (leftCol T.r))-
      3*(g (rightCol L.r) (rightCol T.r)-g (rightCol L.r) (leftCol T.r)) by unfold mixed; ring]
    exact dvd_sub (hor _ (Or.inl rfl)) (hor _ (Or.inr rfl))
  have vv : (E:ℤ)^3 ∣ 3*mixed g L.r T.r := by
    rw [show 3*mixed g L.r T.r =
      3*(g (rightCol L.r) (leftCol T.r)-g (leftCol L.r) (leftCol T.r))-
      3*(g (rightCol L.r) (rightCol T.r)-g (leftCol L.r) (rightCol T.r)) by unfold mixed; ring]
    exact dvd_sub (ver _ (Or.inl rfl)) (ver _ (Or.inr rfl))
  rw [mul_pow]
  exact ((cop.isCoprime.pow_left (m:=3)).pow_right (n:=3)).mul_dvd hh vv

theorem crossed_nonsplit_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) (T : Line (fun i j => g j i)) {D E : ℕ}
    (dD : D ∣ overlap L) (dE : E ∣ overlap T)
    (nsD : ∀ p : ℕ, p.Prime → p ∣ D → p%3 ≠ 1)
    (nsE : ∀ p : ℕ, p.Prime → p ∣ E → p%3 ≠ 1) :
    ((D:ℤ)*(E:ℤ))^3 ∣ 3*mixed g L.r T.r := by
  apply crossed_mixed hg prim L T dD dE
  · intro i hi
    apply nonsplit_step hg L _ nsD
    rcases hi with rfl | rfl
    · exact dD.trans (Nat.gcd_dvd_left ..)
    · exact dD.trans (Nat.gcd_dvd_right ..)
  · intro j hj
    apply nonsplit_step (AxialSearch.transpose_grid hg) T _ nsE
    rcases hj with rfl | rfl
    · exact dE.trans (Nat.gcd_dvd_left ..)
    · exact dE.trans (Nat.gcd_dvd_right ..)

/-- A sublinear joint bound on the selected parts of the two overlaps. -/
theorem overlap_height {g : Grid ℤ} (hg : SortedRootGrid g) (r c : I) {D E : ℕ}
    (dvd : ((D:ℤ)*(E:ℤ))^3 ∣ 3*mixed g r c) :
    ((D:ℤ)*(E:ℤ))^3 < 3*g 2 2 := by
  have pos : 0 < mixed g r c := by
    have e := SpreadHeight.rectangle_mixed_at_least_six hg (index_order r) (index_order c)
    unfold mixed
    omega
  have b : g (leftCol r) (rightCol c) ≤ g 2 2 :=
    ((hg.2.2.2.1 _).monotone (Fin.le_last (leftCol r))).trans
      ((hg.2.2.1 _).monotone (Fin.le_last (rightCol c)))
  have s := hg.2.2.1 (rightCol r) (index_order c)
  have a := hg.2.1 (leftCol r) (leftCol c)
  have small : mixed g r c < g 2 2 := by unfold mixed; omega
  exact (Int.le_of_dvd (by positivity : 0 < 3*mixed g r c) dvd).trans_lt
    (mul_lt_mul_of_pos_left small (by decide))

/-- Clearing a shared width forces cube agreement of the two opposite
products in the cleared complementary rectangle. -/
theorem crossed_products_cube_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {i k j l : I} {D : ℕ} (a : D ∣ width g L.d i) (b : D ∣ width g L.d k) :
    (D:ℤ)^3 ∣ ((root g L.d i l).num*(root g L.d k j).num)^3 -
      ((root g L.d i j).num*(root g L.d k l).num)^3 := by
  let x := (root g L.d i j).num
  let y := (root g L.d i l).num
  let z := (root g L.d k j).num
  let t := (root g L.d k l).num
  have ab : (D:ℤ)^3 ∣ y^3-x^3 := width_cube_dvd hg L a
  have cd : (D:ℤ)^3 ∣ t^3-z^3 := width_cube_dvd hg L b
  change (D:ℤ)^3 ∣ (y*z)^3-(x*t)^3
  rw [show (y*z)^3-(x*t)^3 = (y^3-x^3)*z^3-(t^3-z^3)*x^3 by ring]
  exact dvd_sub (ab.mul_right _) (cd.mul_right _)

/-- At an unramified prime the two alternatives retain the full depth
in the linear or the quadratic factor, respectively. -/
theorem corner_phase_factors {p n : ℕ} (hp : p.Prime) (p3 : p ≠ 3)
    {a b : ℤ} (unit : ¬ (p:ℤ) ∣ a) (cube : (p:ℤ)^n ∣ a^3-b^3) :
    ((p:ℤ) ∣ a-b → (p:ℤ)^n ∣ a-b) ∧
      (¬ (p:ℤ) ∣ a-b → (p:ℤ)^n ∣ RationalGapDenominator.Q a b) := by
  let Q := RationalGapDenominator.Q a b
  rw [show a^3-b^3=(a-b)*Q by dsimp [Q,RationalGapDenominator.Q]; ring] at cube
  constructor
  · intro same
    have co : IsCoprime (p:ℤ) Q := by
      apply RationalGapDenominator.isCoprime_of_primes
      intro q hq hqd
      have rel : q ∣ p := by exact_mod_cast hqd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp rel
      exact RationalGapDenominator.Q_not_dvd hp p3 unit same
    exact (co.pow_left (m:=n)).dvd_of_dvd_mul_right cube
  · intro different
    have co : IsCoprime (p:ℤ) (a-b) := by
      apply RationalGapDenominator.isCoprime_of_primes
      intro q hq hqd
      have rel : q ∣ p := by exact_mod_cast hqd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp rel
      exact different
    exact (co.pow_left (m:=n)).dvd_of_dvd_mul_left cube

/-- Combine the quadratic size of the matched minor with the two-line
height comparison. Only the unmatched overlap remains on the right. -/
theorem matched_overlap_cutoff {Z X Y N U W : ℤ} (zp : 0 < Z)
    (xp : 0 < X) (yp : 0 < Y) (up : 0 < U) (wp : 0 ≤ W)
    (transverse : W*Z < 81*(X*Y)^4*N*U) (minor : N^3 < 3*Z^2) :
    W^3*Z < 3*81^3*(X*Y)^12*U^3 := by
  let C := 81*(X*Y)^4*U
  have cp : 0 < C := by dsimp [C]; positivity
  have tr : W*Z < C*N := by
    calc
      W*Z < 81*(X*Y)^4*N*U := transverse
      _ = C*N := by dsimp [C]; ring
  apply lt_of_mul_lt_mul_right (a:=Z^2) _ (sq_nonneg Z)
  calc
    (W^3*Z)*Z^2 = (W*Z)^3 := by ring
    _ < (C*N)^3 := pow_lt_pow_left₀ tr (mul_nonneg wp zp.le) (by decide)
    _ = C^3*N^3 := by ring
    _ < C^3*(3*Z^2) := mul_lt_mul_of_pos_left minor (pow_pos cp 3)
    _ = (3*81^3*(X*Y)^12*U^3)*Z^2 := by dsimp [C]; ring

#print axioms nonsplit_step
#print axioms split_step
#print axioms crossed_mixed
#print axioms crossed_nonsplit_dvd
#print axioms overlap_height
#print axioms crossed_products_cube_dvd
#print axioms corner_phase_factors
#print axioms matched_overlap_cutoff

end OMA.SemiMagicCubes.WholeSquareSexticCrossOverlap
