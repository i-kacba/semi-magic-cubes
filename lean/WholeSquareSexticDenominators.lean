import WholeSquareSingleLineHeight
import WholeSquareShiftCurve
import SlopeExcessScale
import WholeSquarePolarHeight

/-! Recover the physical scale from the abscissas of three genus-two quotients. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticDenominators

open WholeSquareSingleLineHeight WholeSquareRunge ResearchClaims PrimitiveRoots

/-- Omit the third root in the numerator of the marked cyclic quotient. -/
def abscissa (x y z : ℚ) := x*y/z

theorem on_sextic (x y z : ℚ) (zn : z ≠ 0) :
    let h := y^3-x^3
    let k := z^3-x^3
    let u := abscissa x y z
    WholeSquareShiftCurve.Sextic h k u (2*x^3+h-u^3) := by
  apply WholeSquareShiftCurve.sextic_iff.mpr
  unfold WholeSquareShiftCurve.QuotientAt abscissa
  field_simp [zn]
  ring

/-- Excess over the common root denominator cannot occur at the same
prime in two of the three quotient abscissas. -/
theorem pair_gcd {x y z : ℚ} (xn : x ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0)
    (xy : x.den=y.den) (xz : x.den=z.den) :
    (abscissa x y z).den.gcd (abscissa x z y).den=x.den := by
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (abscissa x y z).den_pos).ne' x.den_ne_zero
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_gcd (abscissa x y z).den_ne_zero (abscissa x z y).den_ne_zero,
      Finsupp.inf_apply]
    have order (r : ℚ) := SlopeExcessScale.den_order (p:=p) r
    have u := order (abscissa x y z)
    have v := order (abscissa x z y)
    dsimp only [abscissa] at u v
    rw [padicValRat.div (mul_ne_zero xn yn) zn,padicValRat.mul xn yn] at u
    rw [padicValRat.div (mul_ne_zero xn zn) yn,padicValRat.mul xn zn] at v
    have a := order x
    have b := order y
    have c := order z
    rw [←xy] at b
    rw [←xz] at c
    change min ((x*y/z).den.factorization p) ((x*z/y).den.factorization p)=x.den.factorization p
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

def denoms (x y z : ℚ) : I → ℕ :=
  ![(abscissa x y z).den,(abscissa x z y).den,(abscissa y z x).den]

private theorem pair_profile {x y z : ℚ} (xn : x ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0)
    (xy : x.den=y.den) (xz : x.den=z.den) :
    let a := denoms x y z
    (a 0).gcd (a 1)=x.den ∧ (a 0).gcd (a 2)=x.den ∧ (a 1).gcd (a 2)=x.den := by
  refine ⟨pair_gcd xn yn zn xy xz,?_,?_⟩
  · simpa [denoms,abscissa,mul_comm,←xy] using pair_gcd yn xn zn xy.symm (xy.symm.trans xz)
  · simpa [denoms,abscissa,mul_comm,←xz] using pair_gcd zn xn yn xz.symm (xz.symm.trans xy)

def common (a b : I → ℕ) : ℕ :=
  ((a 0).lcm (b 0)).gcd (((a 1).lcm (b 1)).gcd ((a 2).lcm (b 2)))

/-- At any one prime each row can have at most one exceptional projection.
With two rows and three projections one lcm attains the true width. -/
theorem two_rows {a b : I → ℕ} {u v : ℕ} (ap : ∀ i, 0<a i) (bp : ∀ i, 0<b i)
    (u0 : 0<u) (v0 : 0<v)
    (ha : (a 0).gcd (a 1)=u ∧ (a 0).gcd (a 2)=u ∧ (a 1).gcd (a 2)=u)
    (hb : (b 0).gcd (b 1)=v ∧ (b 0).gcd (b 2)=v ∧ (b 1).gcd (b 2)=v) :
    common a b = u.lcm v := by
  let l (i : I) := (a i).lcm (b i)
  have lp (i : I) : 0<l i := Nat.lcm_pos (ap i) (bp i)
  have gp := Nat.gcd_pos_of_pos_left (l 2) (lp 1)
  change (l 0).gcd ((l 1).gcd (l 2))=u.lcm v
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (lp 0)).ne'
    (Nat.lcm_ne_zero u0.ne' v0.ne')
  intro p
  have lo (i : I) : (l i).factorization p=max ((a i).factorization p) ((b i).factorization p) := by
    dsimp only [l]
    rw [Nat.factorization_lcm (ap i).ne' (bp i).ne',Finsupp.sup_apply]
  have meet {x y z : ℕ} (xp : 0<x) (yp : 0<y) (eq : x.gcd y=z) :
      min (x.factorization p) (y.factorization p)=z.factorization p := by
    rw [←eq,Nat.factorization_gcd xp.ne' yp.ne',Finsupp.inf_apply]
  have a01 := meet (ap 0) (ap 1) ha.1
  have a02 := meet (ap 0) (ap 2) ha.2.1
  have a12 := meet (ap 1) (ap 2) ha.2.2
  have b01 := meet (bp 0) (bp 1) hb.1
  have b02 := meet (bp 0) (bp 2) hb.2.1
  have b12 := meet (bp 1) (bp 2) hb.2.2
  rw [Nat.factorization_gcd (lp 0).ne' gp.ne',Finsupp.inf_apply,
    Nat.factorization_gcd (lp 1).ne' (lp 2).ne',Finsupp.inf_apply,
    Nat.factorization_lcm u0.ne' v0.ne',Finsupp.sup_apply,lo,lo,lo]
  change min (max _ _) (min (max _ _) (max _ _))=max _ _
  omega

def rowDen (g : Grid ℤ) (L : Line g) (i : I) :=
  denoms (root g L.d i 0) (root g L.d i 1) (root g L.d i 2)

/-- The marked row may be first, middle or last. -/
theorem scale_from_abscissas {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) :
    L.d = (common (rowDen g L (leftCol L.r)) (rowDen g L (rightCol L.r)) : ℤ) := by
  have pos (i j : I) : 0<root g L.d i j := div_pos
    (by exact_mod_cast hg.2.1 i j) (by exact_mod_cast L.pos)
  have dp (i j : I) : 0<rowDen g L i j := by
    fin_cases j <;> apply Rat.den_pos
  have prof (i : I) := pair_profile (pos i 0).ne' (pos i 1).ne' (pos i 2).ne'
    ((same_width hg L i 1).symm) ((same_width hg L i 2).symm)
  rw [scale_eq_lcm hg L prim]
  have recovered := two_rows (a:=rowDen g L (leftCol L.r)) (b:=rowDen g L (rightCol L.r))
    (u:=width g L.d (leftCol L.r)) (v:=width g L.d (rightCol L.r))
    (dp _) (dp _) (Rat.den_pos _) (Rat.den_pos _) (prof _) (prof _)
  exact_mod_cast recovered.symm

theorem height_from_abscissas {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) :
    let D : ℤ := common (rowDen g L (leftCol L.r)) (rowDen g L (rightCol L.r))
    (g 2 2)^2 < (L.a 2^3-L.a 0^3)*D^3 := by
  dsimp only
  rw [←scale_from_abscissas hg prim L]
  have dw : (width g L.d 2 : ℤ) ∣ L.d := by
    unfold width root
    rw [←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have k : 0 < L.a 2^3-L.a 0^3 := by
    have a := hg.2.2.1 L.r (by decide : (0:I)<2)
    rw [L.eq,L.eq] at a
    exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
      ((mul_lt_mul_iff_right₀ L.pos).mp a))
  exact (height_from_widths hg L).trans_le (by
    rw [pow_succ L.d 2,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (Int.le_of_dvd L.pos dw) (mul_nonneg k.le (sq_nonneg _)))

/-- The two other rows use the same three sextics. Changing which root
goes in the denominator changes the signed coefficients. -/
theorem marked_sextic {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) (i a b c : I) :
    let f := root g L.d i
    let H : ℚ := ((L.a b)^3-(L.a a)^3 : ℤ)
    let K : ℚ := ((L.a c)^3-(L.a a)^3 : ℤ)
    let u := abscissa (f a) (f b) (f c)
    WholeSquareShiftCurve.Sextic H K u (2*(f a)^3+H-u^3) := by
  dsimp only
  have gap (j : I) : (root g L.d i j)^3-(root g L.d i a)^3 =
      (((L.a j)^3-(L.a a)^3 : ℤ):ℚ) := by
    have h := cubed_gap hg L i j
    have t := cubed_gap hg L i a
    push_cast at h t ⊢
    linear_combination h-t
  rw [←gap b,←gap c]
  apply on_sextic
  exact (div_pos (by exact_mod_cast hg.2.1 i c) (by exact_mod_cast L.pos) :
    0 < root g L.d i c).ne'

def coverGcd (B : I → ℕ) := (B 0).gcd ((B 1).gcd (B 2))

def Covers {g : Grid ℤ} (L : Line g) (B : I → ℕ) : Prop :=
  ∀ j, rowDen g L (leftCol L.r) j ∣ B j ∧ rowDen g L (rightCol L.r) j ∣ B j

/-- Every certified projection cover can discard primes and powers
missing in any of the other covers. -/
theorem scale_dvd_cover {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) {B : I → ℕ} (h : Covers L B) : L.d ∣ (coverGcd B : ℤ) := by
  rw [scale_from_abscissas hg prim L]
  let l (j : I) := (rowDen g L (leftCol L.r) j).lcm (rowDen g L (rightCol L.r) j)
  have dv (j : I) : l j ∣ B j := Nat.lcm_dvd (h j).1 (h j).2
  have d0 := Nat.gcd_dvd_left (l 0) ((l 1).gcd (l 2))
  have d12 := Nat.gcd_dvd_right (l 0) ((l 1).gcd (l 2))
  exact_mod_cast Nat.dvd_gcd (d0.trans (dv 0)) (Nat.dvd_gcd
    ((d12.trans (Nat.gcd_dvd_left ..)).trans (dv 1))
    ((d12.trans (Nat.gcd_dvd_right ..)).trans (dv 2)))

theorem height_of_cover {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) {B : I → ℕ} (bp : ∀ j, 0<B j) (h : Covers L B) :
    (g 2 2)^2 < (L.a 2^3-L.a 0^3)*(coverGcd B : ℤ)^3 := by
  have scale := height_from_abscissas hg prim L
  dsimp only at scale
  rw [←scale_from_abscissas hg prim L] at scale
  have k : 0 < L.a 2^3-L.a 0^3 := by
    have m := hg.2.2.1 L.r (by decide : (0:I)<2)
    rw [L.eq,L.eq] at m
    exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
      ((mul_lt_mul_iff_right₀ L.pos).mp m))
  have gp : 0 < (coverGcd B : ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ (bp 0)
  exact scale.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ L.pos.le
    (Int.le_of_dvd gp (scale_dvd_cover hg prim L h)) 3) k.le)

/-- A primitive polar shape and denominator covers on its three quotients
give an effective height inequality without a rational-point finiteness axiom. -/
theorem polar_cover {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (reduced : WholeSquarePolarHeight.content (L.a 0) (L.a 1) (L.a 2)=1)
    {B : I → ℕ} (bp : ∀ j, 0<B j) (h : Covers L B) :
    let V := WholeSquarePolarHeight.polarLast (L.a 0) (L.a 1) (L.a 2)
    (g 2 2)^2 < (3*V^2*(coverGcd B : ℤ))^3 := by
  have pos (j : I) : 0 < L.a j := by
    have p := hg.2.1 L.r j
    rw [L.eq] at p
    exact pos_of_mul_pos_right p L.pos.le
  have mono {i j : I} (ij : i<j) : L.a i<L.a j := by
    have p := hg.2.2.1 L.r ij
    rw [L.eq,L.eq] at p
    exact (mul_lt_mul_iff_right₀ L.pos).mp p
  have inv := WholeSquarePolarHeight.inverse_height (pos 0) (mono (by decide : (0:I)<1))
    (mono (by decide : (1:I)<2))
  have x := inv.2.2.1.trans_lt inv.2.2.2.1
  rw [reduced,Int.ediv_one] at x
  have gap := sub_le_self ((L.a 2)^3) (pow_nonneg (pos 0).le 3)
  dsimp only
  rw [mul_pow (3*_)]
  exact (height_of_cover hg prim L bp h).trans_le (mul_le_mul_of_nonneg_right
    (gap.trans (pow_le_pow_left₀ (pos 2).le x.le 3)) (by positivity))

#print axioms on_sextic
#print axioms pair_gcd
#print axioms two_rows
#print axioms scale_from_abscissas
#print axioms height_from_abscissas
#print axioms marked_sextic
#print axioms scale_dvd_cover
#print axioms height_of_cover
#print axioms polar_cover
end OMA.SemiMagicCubes.WholeSquareSexticDenominators
