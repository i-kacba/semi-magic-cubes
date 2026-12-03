import WholeSquareSexticDenominators

/-! Retain the integral step next to the largest root in the physical
grid when bounding the scale from three genus-two denominator covers. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarGapCover

open ResearchClaims PrimitiveRoots WholeSquareSingleLineHeight WholeSquarePolarHeight
open WholeSquareSexticDenominators WholeSquareRunge

theorem finite_table_cover {g : Grid ℤ} (L : Line g) (T : I → Finset ℕ)
    (mem : ∀ j, rowDen g L (leftCol L.r) j ∈ T j ∧ rowDen g L (rightCol L.r) j ∈ T j) :
    Covers L (fun j => (T j).lcm id) := by
  intro j
  exact ⟨Finset.dvd_lcm (f:=id) (mem j).1,Finset.dvd_lcm (f:=id) (mem j).2⟩

/-- In the additive cube grid a terminal cube gap is independent of the
row. The actual last root step survives while the marked-line scale is
bounded by the gcd of projection covers. -/
theorem terminal_step {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (reduced : content (L.a 0) (L.a 1) (L.a 2)=1)
    {B : I → ℕ} (bp : ∀ j, 0<B j) (h : Covers L B) :
    let V := polarLast (L.a 0) (L.a 1) (L.a 2)
    (g 2 2)^2*(g 2 2-g 2 1) < 27*V^4*(L.a 2-L.a 1)*(coverGcd B : ℤ)^3 := by
  let Z := g 2 2
  let Y := g 2 1
  let X := L.a 2
  let A := L.a 1
  let V := polarLast (L.a 0) (L.a 1) (L.a 2)
  let G : ℤ := coverGcd B
  have pos (j : I) : 0 < L.a j := by
    have p := hg.2.1 L.r j
    rw [L.eq] at p
    exact pos_of_mul_pos_right p L.pos.le
  have mono {i j : I} (ij : i<j) : L.a i<L.a j := by
    have p := hg.2.2.1 L.r ij
    rw [L.eq,L.eq] at p
    exact (mul_lt_mul_iff_right₀ L.pos).mp p
  have ax : A<X := mono (by decide : (1:I)<2)
  have yz : Y<Z := hg.2.2.1 2 (by decide : (1:I)<2)
  have yp : 0<Y := hg.2.1 2 1
  have zp : 0<Z := hg.2.1 2 2
  have inv := inverse_height (pos 0) (mono (by decide : (0:I)<1)) ax
  have hr : content (L.a 0) (L.a 1) X=1 := reduced
  have xh : X<3*V^2 := by simpa only [hr,Int.ediv_one] using inv.2.2.1.trans_lt inv.2.2.2.1
  have gp : 0<(coverGcd B : ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ (bp 0)
  have dcap : L.d≤G := Int.le_of_dvd gp (scale_dvd_cover hg prim L h)
  have rect := AxialSearch.rectangle hg 2 L.r 2 1
  rw [L.eq,L.eq] at rect
  have eq : Z^3-Y^3=(X^3-A^3)*L.d^3 := by
    dsimp [Z,Y,X,A]
    linear_combination rect
  have top : Z^2*(Z-Y)<Z^3-Y^3 := by
    nlinarith only [mul_pos (sub_pos.mpr yz) (mul_pos yp (add_pos zp yp))]
  have gap : X^3-A^3 ≤ (3*X^2)*(X-A) := by
    have ap : 0<A := pos 1
    nlinarith only [mul_nonneg (sq_nonneg (X-A)) (show 0≤2*X+A by linarith only [ax,ap])]
  have xx := pow_le_pow_left₀ (pos 2).le xh.le 2
  have xcap : 3*X^2 ≤ 27*V^4 := by nlinarith only [xx]
  change Z^2*(Z-Y) < 27*V^4*(X-A)*G^3
  exact (top.trans_eq eq).trans_le (mul_le_mul
    (gap.trans (mul_le_mul_of_nonneg_right xcap (sub_nonneg.mpr ax.le)))
    (pow_le_pow_left₀ L.pos.le dcap 3) (pow_nonneg L.pos.le 3)
    (mul_nonneg (by positivity) (sub_nonneg.mpr ax.le)))

/-- An explicit mixed budget yields an explicit terminal root cutoff. -/
theorem cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (reduced : content (L.a 0) (L.a 1) (L.a 2)=1)
    {B : I → ℕ} (bp : ∀ j, 0<B j) (h : Covers L B) (C : ℤ)
    (cap : 27*(polarLast (L.a 0) (L.a 1) (L.a 2))^4*
      (L.a 2-L.a 1)*(coverGcd B : ℤ)^3 ≤ C*(g 2 2)*(g 2 2-g 2 1)) :
    g 2 2 < C := by
  have e := (terminal_step hg prim L reduced bp h).trans_le cap
  rw [pow_two] at e
  exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right e
    (sub_nonneg.mpr (hg.2.2.1 2 (by decide : (1:I)<2)).le)) (hg.2.1 2 2).le

/-- A single prime power in both transverse covers can pay for only one
actual scale. This works even for nonmaximal choices of the marked divisors. -/
theorem transverse_scale_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (M : Line (fun i j => g j i)) {B F : I → ℕ}
    (hb : Covers L B) (hf : Covers M F) :
    L.d.natAbs*M.d.natAbs ∣ (coverGcd B).lcm (coverGcd F) := by
  have ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => prim p hp (fun i j => all j i)
  have divs {s : Grid ℤ} (J : Line s) (j : I) : J.d.natAbs ∣ (s J.r j).natAbs := by
    rw [J.eq,Int.natAbs_mul]
    exact dvd_mul_right ..
  have parts {s : Grid ℤ} (J : Line s) :
      J.d.natAbs ∣ WholeSquareArrangementCross.lineContent (fun j => (s J.r j).natAbs) :=
    Nat.dvd_gcd (divs J 0) (Nat.dvd_gcd (divs J 1) (divs J 2))
  have cop := WholeSquareArrangementCross.cross_contents_coprime hg prim L.r M.r
  have cm : L.d.natAbs.Coprime M.d.natAbs :=
    (cop.coprime_dvd_left (parts L)).coprime_dvd_right (parts M)
  have dh := Int.natAbs_dvd_natAbs.mpr (scale_dvd_cover hg prim L hb)
  have dv := Int.natAbs_dvd_natAbs.mpr (scale_dvd_cover ht pt M hf)
  simp only [Int.natAbs_natCast] at dh dv
  exact cm.mul_dvd_of_dvd_of_dvd (dh.trans (Nat.dvd_lcm_left ..)) (dv.trans (Nat.dvd_lcm_right ..))

theorem transverse_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (M : Line (fun i j => g j i)) {B F : I → ℕ}
    (bp : ∀ j, 0<B j) (fp : ∀ j, 0<F j) (hb : Covers L B) (hf : Covers M F) :
    (g 2 2)^4 < (L.a 2^3-L.a 0^3)*(M.a 2^3-M.a 0^3)*
      ((coverGcd B).lcm (coverGcd F) : ℤ)^3 := by
  have atScale {s : Grid ℤ} (hs : SortedRootGrid s) (pr : Primitive s) (J : Line s) :
      (s 2 2)^2 < (J.a 2^3-J.a 0^3)*J.d^3 := by
    have v := height_from_abscissas hs pr J
    dsimp only at v
    rwa [←scale_from_abscissas hs pr J] at v
  have ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => prim p hp (fun i j => all j i)
  have a := atScale hg prim L
  have b := atScale ht pt M
  change (g 2 2)^2 < _ at b
  have kL := pos_of_mul_pos_left ((sq_nonneg _).trans_lt a) (pow_nonneg L.pos.le 3)
  have kM := pos_of_mul_pos_left ((sq_nonneg _).trans_lt b) (pow_nonneg M.pos.le 3)
  have divs := transverse_scale_dvd hg prim L M hb hf
  have bg : 0 < coverGcd B := Nat.gcd_pos_of_pos_left _ (bp 0)
  have fg : 0 < coverGcd F := Nat.gcd_pos_of_pos_left _ (fp 0)
  have cap : L.d.natAbs*M.d.natAbs ≤ (coverGcd B).lcm (coverGcd F) :=
    Nat.le_of_dvd (Nat.lcm_pos bg fg) divs
  have le : L.d*M.d ≤ ((coverGcd B).lcm (coverGcd F) : ℤ) := by
    have c := Int.ofNat_le.mpr cap
    simpa only [coverGcd,Int.natCast_mul,Int.natAbs_of_nonneg L.pos.le,
      Int.natAbs_of_nonneg M.pos.le] using c
  have prod := mul_lt_mul'' a b (sq_nonneg _) (sq_nonneg _)
  calc
    _ = (g 2 2)^2*(g 2 2)^2 := by ring
    _ < _ := prod
    _ = (L.a 2^3-L.a 0^3)*(M.a 2^3-M.a 0^3)*(L.d*M.d)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg L.pos.le M.pos.le) le 3)
      (mul_nonneg kL.le kM.le)

#print axioms finite_table_cover
#print axioms terminal_step
#print axioms cutoff
#print axioms transverse_scale_dvd
#print axioms transverse_height
end OMA.SemiMagicCubes.WholeSquarePolarGapCover
