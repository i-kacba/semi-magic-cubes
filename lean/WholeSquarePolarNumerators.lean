import WholeSquareShiftFinitenessBridge
import RootDeterminantDivisibility

/-! Polar content from the three reduced numerator discrepancies. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarNumerators

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale WholeSquarePolarHeight
open WholeSquareReverseRowConjugate WholeSquarePrimitiveFiniteness

private theorem dvd_content {d x y z : ℤ} (h : d ∣ x) (j : d ∣ y) (k : d ∣ z) :
    d ∣ content x y z := by
  change d ∣ (Int.gcd x (Int.gcd y z : ℤ) : ℤ)
  exact Int.dvd_coe_gcd h (Int.dvd_coe_gcd j k)

private theorem content_dvds (x y z : ℤ) :
    content x y z ∣ x ∧ content x y z ∣ y ∧ content x y z ∣ z := by
  simp only [content,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact ⟨Nat.gcd_dvd_left ..,(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..),
    (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)⟩

private theorem content_cycle (x y z : ℤ) : content y z x = content x y z := by
  unfold content
  rw [← Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd y.natAbs z.natAbs)]

private theorem polar_cycle (x y z : ℤ) : polarContent y z x = polarContent x y z :=
  content_cycle ..

private theorem coprime_first {x y z : ℤ} (prim : content x y z = 1) :
    IsCoprime (polarContent x y z) x := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp a b
  have d : (p:ℤ) ∣ polarContent x y z := Int.ofNat_dvd_left.mpr a
  have hx : (p:ℤ) ∣ x := Int.ofNat_dvd_left.mpr b
  obtain ⟨_, hy, hz⟩ := content_dvds (polar x y z) (polar y z x) (polar z x y)
  have hy2 : (p:ℤ) ∣ y^2 := by
    have e := dvd_add (d.trans hy) (dvd_mul_of_dvd_right hx z)
    simpa [polar] using e
  have hz2 : (p:ℤ) ∣ z^2 := by
    have e := dvd_add (d.trans hz) (dvd_mul_of_dvd_left hx y)
    simpa [polar] using e
  have hpi := Nat.prime_iff_prime_int.mp hp
  have one : (p:ℤ) ∣ 1 := prim ▸ dvd_content hx (hpi.dvd_of_dvd_pow hy2) (hpi.dvd_of_dvd_pow hz2)
  exact hp.not_dvd_one (by exact_mod_cast one)

/-- The three simultaneous polar differences are supported away from
every root of a primitive triple, including at the bad prime 3. -/
theorem coprime_product {x y z : ℤ} (prim : content x y z = 1) :
    IsCoprime (polarContent x y z) (x*y*z) := by
  have xh := coprime_first prim
  have yh := coprime_first ((content_cycle x y z).trans prim)
  have zh := coprime_first ((content_cycle y z x).trans ((content_cycle x y z).trans prim))
  rw [polar_cycle] at yh
  rw [polar_cycle,polar_cycle] at zh
  exact (xh.mul_right yh).mul_right zh

/-- Subtract the cyclic quotient abscissa from its omitted root. -/
def discrepancy (x y z : ℤ) : ℚ := (x : ℚ) - (y : ℚ)*z/x

private theorem discrepancy_fraction {x y z : ℤ} (xp : 0 < x) :
    discrepancy x y z = Rat.divInt (polar x y z) x := by
  rw [Rat.divInt_eq_div]
  unfold discrepancy polar
  push_cast
  field_simp [show (x:ℚ)≠0 by exact_mod_cast xp.ne']

private theorem numerator_dvd {x y z : ℤ} (xp : 0 < x) :
    (discrepancy x y z).num ∣ polar x y z := by
  rw [discrepancy_fraction xp]
  exact Rat.num_dvd _ xp.ne'

private theorem dvd_numerator {d x y z : ℤ} (xp : 0 < x) (cp : IsCoprime d x)
    (h : d ∣ polar x y z) : d ∣ (discrepancy x y z).num := by
  rw [discrepancy_fraction xp, Rat.num_divInt, Int.sign_eq_one_of_pos xp, one_mul]
  let e : ℤ := Int.gcd x (polar x y z)
  have eq : e * (polar x y z / e) = polar x y z := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  exact (cp.of_isCoprime_of_dvd_right (Int.gcd_dvd_left ..)).dvd_of_dvd_mul_left (eq ▸ h)

/-- The three reduced numerators preserve the entire common polar
content, even when individual discrepancies cancel a denominator. -/
theorem exact_reduced_content {x y z : ℤ} (xp : 0 < x) (yp : 0 < y) (zp : 0 < z)
    (prim : content x y z = 1) :
    content (discrepancy x y z).num (discrepancy y z x).num (discrepancy z x y).num =
      polarContent x y z := by
  obtain ⟨u,v,w⟩ := content_dvds (discrepancy x y z).num (discrepancy y z x).num (discrepancy z x y).num
  obtain ⟨a,b,c⟩ := content_dvds (polar x y z) (polar y z x) (polar z x y)
  have px := coprime_first prim
  have py := coprime_first ((content_cycle x y z).trans prim)
  have pz := coprime_first ((content_cycle y z x).trans ((content_cycle x y z).trans prim))
  rw [polar_cycle] at py
  rw [polar_cycle,polar_cycle] at pz
  apply Int.dvd_antisymm (by unfold content; positivity) (by unfold polarContent content; positivity)
  · exact dvd_content (u.trans (numerator_dvd xp)) (v.trans (numerator_dvd yp)) (w.trans (numerator_dvd zp))
  · exact dvd_content (dvd_numerator xp px a) (dvd_numerator yp py b) (dvd_numerator zp pz c)

private theorem scale_content (s x y z : ℤ) (sp : 0 ≤ s) :
    content (s*x) (s*y) (s*z)=s*content x y z := by
  simp [content,Int.natAbs_mul,Nat.gcd_mul_left,Int.natAbs_of_nonneg sp]

private theorem scale_polar_content {s : ℤ} (x y z : ℤ) :
    polarContent (s*x) (s*y) (s*z) = s^2*polarContent x y z := by
  have e (a b c : ℤ) : polar (s*a) (s*b) (s*c) = s^2*polar a b c := by unfold polar; ring
  unfold polarContent
  rw [e,e,e,scale_content _ _ _ _ (sq_nonneg _)]

private theorem scale_last {s : ℤ} (sn : s ≠ 0) (x y z : ℤ) :
    polarLast (s*x) (s*y) (s*z) = polarLast x y z := by
  unfold polarLast
  rw [scale_polar_content,show polar (s*z) (s*x) (s*y)=s^2*polar z x y by unfold polar; ring]
  exact Int.mul_ediv_mul_of_pos _ _ (sq_pos_of_ne_zero sn)

/-- On a physical line, the polar coordinate is strictly below the
square of the height of the primitive line. -/
theorem line_window {x y z : ℤ} (xp : 0 < x) (xy : x < y) (yz : y < z) :
    let X := z/content x y z
    let V := polarLast x y z
    0 < V ∧ X < 3*V^2 ∧ V < X^2 := by
  let d := content x y z
  let a := x/d
  let b := y/d
  let c := z/d
  obtain ⟨hdx,hdy,hdz⟩ := content_dvds x y z
  have dp : 0 < d := by
    unfold d content
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr xp.ne')
  have ax : d*a=x := Int.mul_ediv_cancel' hdx
  have by' : d*b=y := Int.mul_ediv_cancel' hdy
  have cz : d*c=z := Int.mul_ediv_cancel' hdz
  have ap : 0 < a := pos_of_mul_pos_right (ax ▸ xp) dp.le
  have ab : a < b := (mul_lt_mul_iff_right₀ dp).mp (by rwa [ax,by'])
  have bc : b < c := (mul_lt_mul_iff_right₀ dp).mp (by rwa [by',cz])
  have bp := ap.trans ab
  have V : polarLast x y z = polarLast a b c := by
    rw [←ax,←by',←cz,scale_last dp.ne']
  obtain ⟨vp,_,inv,lim,_⟩ := inverse_height xp xy yz
  refine ⟨vp,inv.trans_lt lim,?_⟩
  change polarLast x y z < c^2
  rw [V]
  have pc : 0 < polar c a b := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_right (ab.trans bc) bp,
      mul_lt_mul_of_pos_left bc (ap.trans (ab.trans bc))]
  have kp : 0 < polarContent a b c := by
    unfold polarContent content
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr pc.ne'))
  have h := (content_dvds (polar a b c) (polar b c a) (polar c a b)).2.2
  have e : polarContent a b c * polarLast a b c = polar c a b := Int.mul_ediv_cancel' h
  have q : polarLast a b c ≤ polar c a b :=
    Int.le_of_dvd pc ⟨polarContent a b c, by simpa only [mul_comm] using e.symm⟩
  exact q.trans_lt (by unfold polar; linarith only [mul_pos ap bp])

private theorem row_window {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (rowHeight g i : ℤ) < 3*(lineLast g i)^2 ∧
      lineLast g i < (rowHeight g i : ℤ)^2 := by
  have q := (line_window (hg.2.1 i 0) (hg.2.2.1 i (by decide : (0:Fin 3)<1))
    (hg.2.2.1 i (by decide : (1:Fin 3)<2))).2
  have e : (rowHeight g i : ℤ) = g i 2/content (g i 0) (g i 1) (g i 2) := by
    change ((_ / _ : ℕ) : ℤ) = _
    rw [← Int.natAbs_of_nonneg (hg.2.1 i 2).le] at ⊢
    simp only [content]
    norm_cast
  simpa only [e,lineLast] using q

/-- An absolute bound on the minimum among the six polar coordinates
is equivalent to one on the minimum among the six primitive heights. -/
theorem uniform_min_iff :
    (∃ M : ℤ, ∀ g ∈ candidates, ∃ i : Fin 3,
      lineLast g i ≤ M ∨ lineLast (fun a b => g b a) i ≤ M) ↔
    (∃ N : ℤ, ∀ g ∈ candidates, ∃ i : Fin 3,
      (rowHeight g i : ℤ) ≤ N ∨ (colHeight g i : ℤ) ≤ N) := by
  constructor
  · rintro ⟨M,cap⟩
    refine ⟨3*(max M 0)^2,?_⟩
    intro g hg
    obtain ⟨i,h|h⟩ := cap g hg
    · have hp := (inverse_height (hg.1.2.1 i 0) (hg.1.2.2.1 i (by decide : (0:Fin 3)<1))
        (hg.1.2.2.1 i (by decide : (1:Fin 3)<2))).1
      exact ⟨i,Or.inl ((row_window hg.1 i).1.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.le (h.trans (le_max_left ..)) 2) (by decide)))⟩
    · have gt := AxialSearch.transpose_grid hg.1
      have hp := (inverse_height (gt.2.1 i 0) (gt.2.2.1 i (by decide : (0:Fin 3)<1))
        (gt.2.2.1 i (by decide : (1:Fin 3)<2))).1
      exact ⟨i,Or.inr ((row_window gt i).1.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.le (h.trans (le_max_left ..)) 2) (by decide)))⟩
  · rintro ⟨N,cap⟩
    refine ⟨(max N 0)^2,?_⟩
    intro g hg
    obtain ⟨i,h|h⟩ := cap g hg
    · exact ⟨i,Or.inl ((row_window hg.1 i).2.le.trans
        (pow_le_pow_left₀ (by positivity) (h.trans (le_max_left ..)) 2))⟩
    · exact ⟨i,Or.inr ((row_window (AxialSearch.transpose_grid hg.1) i).2.le.trans
        (pow_le_pow_left₀ (by positivity) (h.trans (le_max_left ..)) 2))⟩

/-- The polar criterion gives the corresponding one-line criterion
with precisely the same external sextic finiteness hypothesis. -/
theorem finite_iff_uniform_min_height (f : WholeSquareShiftFinitenessBridge.SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ N : ℤ, ∀ g ∈ candidates, ∃ i : Fin 3,
      (rowHeight g i : ℤ) ≤ N ∨ (colHeight g i : ℤ) ≤ N :=
  (WholeSquareShiftFinitenessBridge.finite_iff_one_polar f).trans uniform_min_iff

/-- If all three reduced numerator discrepancies vanish modulo a modulus
coprime to the roots, the same modulus already divides each cube gap. -/
theorem content_dvd_gaps (x y z : ℤ) :
    polarContent x y z ∣ y^3-x^3 ∧ polarContent x y z ∣ z^3-x^3 := by
  obtain ⟨a,b,c⟩ := content_dvds (polar x y z) (polar y z x) (polar z x y)
  have by' : y * polar y z x - x * polar x y z = y^3-x^3 := by unfold polar; ring
  have cz : z * polar z x y - x * polar x y z = z^3-x^3 := by unfold polar; ring
  exact ⟨by' ▸ dvd_sub (dvd_mul_of_dvd_right b y) (dvd_mul_of_dvd_right a x),
    cz ▸ dvd_sub (dvd_mul_of_dvd_right c z) (dvd_mul_of_dvd_right a x)⟩

/-- Discriminant of the monic sextic with the indicated cube gaps. -/
def discriminantValue (h k : ℤ) : ℤ := 3^6*16^3*h^4*k^3*(k-h)^3

private theorem discriminant_dvd {d h k : ℤ} (hd : d ∣ h) (kd : d ∣ k) :
    d^10 ∣ discriminantValue h k := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := kd
  rw [discriminantValue,ha,hb]
  refine ⟨3^6*16^3*a^4*b^3*(b-a)^3,?_⟩
  ring

/-- The tenth power of the content already divides the sextic
discriminant on a single line. -/
theorem sextic_discriminant_divisor (x y z : ℤ) :
    (polarContent x y z)^10 ∣ discriminantValue (y^3-x^3) (z^3-x^3) :=
  discriminant_dvd (content_dvd_gaps x y z).1 (content_dvd_gaps x y z).2

private theorem row_content_dvd_gap (g : Grid ℤ) (i j : Fin 3) :
    polarContent (g i 0) (g i 1) (g i 2) ∣ (g i j)^3-(g i 0)^3 := by
  obtain ⟨a,b⟩ := content_dvd_gaps (g i 0) (g i 1) (g i 2)
  fin_cases j
  · simp
  · exact a
  · exact b

/-- A common factor carried by perpendicular lines propagates to all
cube gaps. In a primitive full grid it is a unit at every root. The
line divisors can be taken from the primitive or the physical polars. -/
theorem crossed_content_gaps {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r c : Fin 3} {D E : ℤ}
    (dh : D ∣ polarContent (g r 0) (g r 1) (g r 2))
    (dv : E ∣ polarContent (g 0 c) (g 1 c) (g 2 c)) :
    let d : ℤ := Int.gcd D E
    (∀ i j, d ∣ (g i j)^3-(g 0 0)^3) ∧ ∀ i j, IsCoprime d (g i j) := by
  let d : ℤ := Int.gcd D E
  have hd : d ∣ D := Int.gcd_dvd_left ..
  have vd : d ∣ E := Int.gcd_dvd_right ..
  have gap (i j : Fin 3) : d ∣ (g i j)^3-(g 0 0)^3 := by
    have h := hd.trans (dh.trans (row_content_dvd_gap g r j))
    have v := vd.trans (dv.trans (row_content_dvd_gap (fun a b => g b a) c i))
    have e : (g i j)^3-(g 0 0)^3 = ((g r j)^3-(g r 0)^3)+((g i c)^3-(g 0 c)^3) := by
      linear_combination AxialSearch.rectangle hg i r j 0 - AxialSearch.rectangle hg i 0 c 0
    exact e ▸ dvd_add h v
  refine ⟨gap,?_⟩
  intro i j
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp a b
  have pp := Nat.prime_iff_prime_int.mp hp
  have pd : (p:ℤ) ∣ d := Int.ofNat_dvd_left.mpr a
  have root : (p:ℤ) ∣ g i j := Int.ofNat_dvd_left.mpr b
  have anchor : (p:ℤ) ∣ (g 0 0)^3 := by
    rw [show (g 0 0)^3 = (g i j)^3-((g i j)^3-(g 0 0)^3) by ring]
    exact dvd_sub (root.trans (dvd_pow_self _ (by decide))) (pd.trans (gap i j))
  apply prim p hp
  intro a b
  apply pp.dvd_of_dvd_pow (n:=3)
  have e : (g a b)^3 = ((g a b)^3-(g 0 0)^3)+(g 0 0)^3 := by ring
  exact e ▸ dvd_add (pd.trans (gap a b)) anchor

/-- A common factor arriving from both axes stays in the sextic
discriminant of any line after division by its physical content.
Transposition gives the same statement for columns. -/
theorem normalized_discriminant_divisor {g : Grid ℤ} {d : ℤ}
    (gap : ∀ i j, d ∣ (g i j)^3-(g 0 0)^3) (co : ∀ i j, IsCoprime d (g i j))
    {i : Fin 3} {s : ℤ} {a : Fin 3 → ℤ} (scale : ∀ j, g i j=s*a j) :
    d^10 ∣ discriminantValue ((a 1)^3-(a 0)^3) ((a 2)^3-(a 0)^3) := by
  have ds : IsCoprime d s :=
    (co i 0).of_isCoprime_of_dvd_right ⟨a 0,scale 0⟩
  have cp : IsCoprime d (s^3) := ds.pow_right
  have line_gap (j : Fin 3) : d ∣ (a j)^3-(a 0)^3 := by
    apply cp.dvd_of_dvd_mul_left
    have e : s^3*((a j)^3-(a 0)^3) =
        ((g i j)^3-(g 0 0)^3)-((g i 0)^3-(g 0 0)^3) := by
      rw [scale j,scale 0]
      ring
    rw [e]
    exact dvd_sub (gap i j) (gap i 0)
  exact discriminant_dvd (line_gap 1) (line_gap 2)

/-- The factor propagated across both axes does enter the determinant
on moduli where cubing is injective on units. -/
theorem determinant_of_injective_cubes {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r c : Fin 3} {D E : ℤ}
    (dh : D ∣ polarContent (g r 0) (g r 1) (g r 2))
    (dv : E ∣ polarContent (g 0 c) (g 1 c) (g 2 c))
    (injective : ∀ a b : ℤ, IsCoprime (Int.gcd D E : ℤ) a →
      IsCoprime (Int.gcd D E : ℤ) b →
      (Int.gcd D E : ℤ) ∣ a^3-b^3 → (Int.gcd D E : ℤ) ∣ a-b) :
    (Int.gcd D E : ℤ)^2 ∣ (Matrix.of g).det := by
  obtain ⟨gap,co⟩ := crossed_content_gaps hg prim dh dv
  have copies (i j : Fin 3) : (Int.gcd D E : ℤ) ∣ g i j-g i 0 := by
    apply injective _ _ (co i j) (co i 0)
    rw [show (g i j)^3-(g i 0)^3 =
      ((g i j)^3-(g 0 0)^3)-((g i 0)^3-(g 0 0)^3) by ring]
    exact dvd_sub (gap i j) (gap i 0)
  exact RootDeterminant.det_dvd_of_cols (X:=Matrix.of g) (fun i => copies i 1) (fun i => copies i 2)

/-- The selected sextic point reduces to the unit branch v = u^3
when the three polar coordinates vanish. -/
theorem matched_branch {K : Type} [Field K] {x y z : K} (zn : z ≠ 0)
    (px : polar x y z=0) (pz : polar z x y=0) :
    let h := y^3-x^3
    let u := x*y/z
    u=z ∧ 2*x^3+h-u^3=u^3 ∧ u≠0 := by
  have ex : x^2=y*z := sub_eq_zero.mp px
  have ez : z^2=x*y := sub_eq_zero.mp pz
  have ey : y^2=z*x := by
    apply mul_left_cancel₀ zn
    calc
      z*(y^2) = y*(y*z) := by ring
      _ = y*x^2 := by rw [ex]
      _ = x*(x*y) := by ring
      _ = z*(z*x) := by rw [←ez]; ring
  have e : y^3-x^3=0 := by linear_combination y*ey-x*ex
  have a : x*y/z=z := by
    apply (div_eq_iff zn).mpr
    simpa [pow_two] using ez.symm
  have h : x^3-z^3=0 := by
    unfold polar at px pz
    linear_combination x*px-z*pz
  refine ⟨a,?_,fun eq => zn (a.symm.trans eq)⟩
  rw [a,e]
  linear_combination 2*h

private def fourier {K : Type} [Field K] (w : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 1, 1; 1, w, w^2; 1, w^2, w]

/-- At split primes, the vanishing of the six polars is compatible
with a nonsingular root matrix and all nine cubes equal to one. -/
theorem split_phase_matrix {K : Type} [Field K] {w : K}
    (w3 : w^3=1) (wn : w≠1) (char : (3:K)≠0) :
    ∃ G : Matrix (Fin 3) (Fin 3) K, (∀ i j, G i j ^ 3=1) ∧
      (∀ i, polar (G i 0) (G i 1) (G i 2)=0 ∧ polar (G i 1) (G i 2) (G i 0)=0 ∧
        polar (G i 2) (G i 0) (G i 1)=0) ∧
      (∀ j, polar (G 0 j) (G 1 j) (G 2 j)=0 ∧ polar (G 1 j) (G 2 j) (G 0 j)=0 ∧
        polar (G 2 j) (G 0 j) (G 1 j)=0) ∧ G.det ≠ 0 := by
  have w0 : w ≠ 0 := by rintro rfl; norm_num at w3
  have w4 : w^4=w := by rw [pow_succ,w3,one_mul]
  have w6 : w^6=1 := by rw [show 6=3*2 by decide,pow_mul,w3,one_pow]
  have ww : w^2*w=1 := by rw [←pow_succ,w3]
  have ww' : w*w^2=1 := by rw [mul_comm,ww]
  have ww4 : (w^2)^2=w := by rw [←pow_mul,show 2*2=4 by decide,w4]
  let G := fourier w
  have co (i j : Fin 3) : G i j = G j i := by
    fin_cases i <;> fin_cases j <;> rfl
  have px (i : Fin 3) : polar (G i 0) (G i 1) (G i 2)=0 ∧
      polar (G i 1) (G i 2) (G i 0)=0 ∧ polar (G i 2) (G i 0) (G i 1)=0 := by
    fin_cases i <;> simp [G,fourier,polar,ww,ww',ww4]
  refine ⟨G,?_,px,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [G,fourier,←pow_mul,w3,w6]
  · intro j
    rw [co 0 j,co 1 j,co 2 j]
    exact px j
  · have eq : G.det = 3*w*(w-1) := by
      have hh : w^2*w^2=w := by rw [←pow_add,show 2+2=4 by decide,w4]
      simp only [G,Matrix.det_fin_three,fourier,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
        one_mul,mul_one,hh]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero char w0) (sub_ne_zero.mpr wn)

/-- Vanishing polar data on every row do not force that prime into any column. -/
theorem one_axis_phase {K : Type} [Field K] {w : K} (w3 : w^3=1) (wn : w≠1) :
    ∃ G : Grid K, (∀ i j, G i j ^ 3=1) ∧
      (∀ i, polar (G i 0) (G i 1) (G i 2)=0 ∧ polar (G i 1) (G i 2) (G i 0)=0 ∧
        polar (G i 2) (G i 0) (G i 1)=0) ∧
      ∀ j, polar (G 1 j) (G 2 j) (G 0 j) ≠ 0 := by
  let G : Grid K := ![![w,w,w],![1,1,1],![1,1,1]]
  refine ⟨G,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [G,w3]
  · intro i
    fin_cases i <;> simp [G,polar,pow_two]
  · intro j
    fin_cases j <;> simpa [G,polar,sub_ne_zero] using Ne.symm wn

#print axioms coprime_product
#print axioms exact_reduced_content
#print axioms line_window
#print axioms uniform_min_iff
#print axioms finite_iff_uniform_min_height
#print axioms content_dvd_gaps
#print axioms sextic_discriminant_divisor
#print axioms crossed_content_gaps
#print axioms normalized_discriminant_divisor
#print axioms determinant_of_injective_cubes
#print axioms matched_branch
#print axioms split_phase_matrix
#print axioms one_axis_phase

end OMA.SemiMagicCubes.WholeSquarePolarNumerators
