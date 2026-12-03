import WholeSquareXiaoHesseWidth
import WholeSquareCanonicalAxialCutoff

/-! Exact numerator of the six-gap quotient and its off-scale part. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHesseNumerator
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight WholeSquareXiaoHesseCharge
open WholeSquareXiaoHesseWeights WholeSquareXiaoHesseFermat WholeSquareXiaoHesseWidth
open scoped BigOperators

def numerator (a b : ℕ) : ℕ := a / a.gcd b

def quotientNumerator (Δ K D J : ℕ) : ℕ :=
  numerator (Δ^2) (3^18*(K*D)^2*J)

theorem numerator_cancel {c : ℕ} (cp : 0<c) (a b : ℕ) :
    numerator (c*a) (c*b)=numerator a b := by
  unfold numerator
  rw [Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ cp]

/-- At scale one the exact formula is the original quotient, without a
Hesse hypothesis. -/
theorem one_scale (δ K D J : ℕ) :
    quotientNumerator (1^6*δ) K (1*D) (1^4*J)=quotientNumerator δ K D J := by
  simp

/-- Cancel the common sixth power in the numerator and its gcd. -/
theorem scale_cancel {t : ℕ} (tp : 0<t) (δ K D₀ J₀ : ℕ) :
    quotientNumerator (t^6*δ) K (t*D₀) (t^4*J₀)=
      numerator (t^6*δ^2) (3^18*(K*D₀)^2*J₀) := by
  unfold quotientNumerator
  rw [show (t^6*δ)^2=t^6*(t^6*δ^2) by ring,
    show 3^18*(K*(t*D₀))^2*(t^4*J₀)=t^6*(3^18*(K*D₀)^2*J₀) by ring]
  exact numerator_cancel (pow_pos tp _) _ _

theorem numerator_factorization {a b : ℕ} (an : a≠0) (bn : b≠0) (p : ℕ) :
    (numerator a b).factorization p=a.factorization p-b.factorization p := by
  unfold numerator
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd an bn,
    Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

theorem quotient_factorization {Δ K D J : ℕ}
    (δn : Δ≠0) (kn : K≠0) (dn : D≠0) (jn : J≠0) (p : ℕ) :
    (quotientNumerator Δ K D J).factorization p =
      2*Δ.factorization p-
        (18*(3:ℕ).factorization p+2*(K.factorization p+D.factorization p)+J.factorization p) := by
  unfold quotientNumerator
  rw [numerator_factorization (pow_ne_zero _ δn)
    (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ (mul_ne_zero kn dn))) jn)]
  simp only [Nat.factorization_pow,
    Nat.factorization_mul (mul_ne_zero (by decide : (3:ℕ)^18≠0) (pow_ne_zero 2 (mul_ne_zero kn dn))) jn,
    Nat.factorization_mul (by decide : (3:ℕ)^18≠0) (pow_ne_zero 2 (mul_ne_zero kn dn)),
    Nat.factorization_mul kn dn,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

/-- Outside the removed scale the precise deficit is unchanged by the
normalization. This also applies at every prime when t is one. -/
theorem off_scale_factorization {t δ h : ℕ} (tp : 0<t) (δn : δ≠0) (hn : h≠0)
    {p : ℕ} (outside : ¬p∣t) :
    (numerator (t^6*δ^2) h).factorization p=2*δ.factorization p-h.factorization p := by
  rw [numerator_factorization (mul_ne_zero (pow_ne_zero _ tp.ne') (pow_ne_zero _ δn)) hn,
    Nat.factorization_mul (pow_ne_zero _ tp.ne') (pow_ne_zero _ δn),Finsupp.add_apply]
  simp [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd outside]

/-- Re-express the quotient using the product of the eighteen quadratic
factors in the difference-of-cubes identities. -/
theorem norm_numerator {Δ K D J R : ℕ} (δp : 0<Δ) (jp : 0<J) (norms : J*R=Δ^3) :
    quotientNumerator Δ K D J=numerator R (3^18*(K*D)^2*Δ) := by
  calc
    _ = numerator (Δ*Δ^2) (Δ*(3^18*(K*D)^2*J)) := (numerator_cancel δp _ _).symm
    _ = numerator (J*R) (J*(3^18*(K*D)^2*Δ)) := by rw [norms]; congr 1 <;> ring
    _ = _ := numerator_cancel jp _ _

/-- With the quartic floor, an upper bound uniform on both branches
at any strict suboctavic power gives a numerical cutoff. -/
theorem suboctavic_cutoff {Z N C m n : ℕ}
    (margin : m<8*n) (floor : 16*Z^8<3^18*N) (upper : N^n≤C*Z^m) :
    16^n*Z^(8*n-m)<(3:ℕ)^(18*n)*C := by
  have cmp := Nat.pow_lt_pow_left floor (by omega : n≠0)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at cmp
  have e : 16^n*Z^(8*n-m)*Z^m<(3:ℕ)^(18*n)*C*Z^m := calc
    _ = 16^n*Z^(8*n) := by rw [mul_assoc,←pow_add,Nat.sub_add_cancel margin.le]
    _ < (3:ℕ)^(18*n)*N^n := cmp
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ upper
  exact Nat.lt_of_mul_lt_mul_right e

/-- The arithmetic of taking the two unique nonunit line contents in either order. -/
theorem two_orders (a b c : ℕ) :
    min a c + min b (c-min a c)=min (a+b) c ∧
    min b c + min a (c-min b c)=min (a+b) c := by omega

def fullNumerator (g : Grid ℤ) : ℕ :=
  quotientNumerator (SixGaps.gapProduct g).natAbs (WholeSquareMixedMinor.minor g).natAbs
    (Matrix.of g).det.natAbs (WholeSquarePairContentHeight.rootSteps g).natAbs

/-- All three normalized quantities come from the original full integer grid. -/
theorem full_scale_cancel {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) :
    let δ := (SixGaps.gapProduct g).natAbs/t^6
    let D₀ := (Matrix.of g).det.natAbs/t
    let J₀ := (WholeSquarePairContentHeight.rootSteps g).natAbs/t^4
    fullNumerator g=numerator (t^6*δ^2)
      (3^18*((WholeSquareMixedMinor.minor g).natAbs*D₀)^2*J₀) := by
  let Δ := (SixGaps.gapProduct g).natAbs
  let K := (WholeSquareMixedMinor.minor g).natAbs
  let D := (Matrix.of g).det.natAbs
  let J := (WholeSquarePairContentHeight.rootSteps g).natAbs
  have pos := WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg)
  change 0<hesseExcess hg at pos
  rw [ht] at pos
  have tp : 0<t := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have dp : t^6∣Δ := by
    simpa only [Δ,Int.natAbs_pow,Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr (six_gap_content hg ht)
  have dd : t∣D := by
    simpa only [D,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (scale_dvd_determinant hg ht F)
  have jp : t^4∣J := by
    simpa only [J,Int.natAbs_pow,Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr (original_step_content hg ht F)
  change quotientNumerator Δ K D J =
    numerator (t^6*(Δ/t^6)^2) (3^18*(K*(D/t))^2*(J/t^4))
  convert scale_cancel tp (Δ/t^6) K (D/t) (J/t^4) using 1
  rw [Nat.mul_div_cancel' dp,Nat.mul_div_cancel' dd,Nat.mul_div_cancel' jp]

/-- At a prime other than three one gap can carry all depth and the three
ordinary steps and both determinants can be units. -/
theorem single_gap_deficit {Δ K D J p e : ℕ}
    (δn : Δ≠0) (kn : K≠0) (dn : D≠0) (jn : J≠0) (p3 : p≠3)
    (gap : Δ.factorization p=e) (minor : K.factorization p=0)
    (det : D.factorization p=0) (steps : J.factorization p=0) :
    (quotientNumerator Δ K D J).factorization p=2*e := by
  rw [quotient_factorization δn kn dn jn p, gap, minor, det, steps,
    Nat.prime_three.factorization]
  simp [p3]

private def residueRoots : Grid (ZMod 31) :=
  ![![1,11,17],![25,24,22],![4,6,8]]

/-- The residue control for a one-gap local family with a smooth Hesse fibre. -/
theorem off_scale_residue_control :
    (∀ i j : I, residueRoots i j≠0) ∧
    (∀ j : I, residueRoots 0 j^3=residueRoots 1 j^3 ∧
      residueRoots 2 j^3=residueRoots 0 j^3+1 ∧ residueRoots 0 j≠residueRoots 1 j) ∧
    (residueRoots 0 0^3≠residueRoots 0 1^3 ∧
     residueRoots 0 0^3≠residueRoots 0 2^3 ∧ residueRoots 0 1^3≠residueRoots 0 2^3) ∧
    (residueRoots 0 0^3+residueRoots 1 1^3+residueRoots 2 2^3=(17:ZMod 31)^3) ∧
    (Matrix.of residueRoots).det≠0 ∧ WholeSquareMixedMinor.minor residueRoots≠0 ∧
    (let S := (residueRoots 0 0*residueRoots 1 1*residueRoots 2 2)^3+
           (residueRoots 0 1*residueRoots 1 2*residueRoots 2 0)^3+
           (residueRoots 0 2*residueRoots 1 0*residueRoots 2 1)^3
     let M := ∏ i : I, ∏ j : I, residueRoots i j
     S^3≠27*M^3) := by
  simp only [Matrix.det_fin_three,WholeSquareMixedMinor.minor,WholeSquareMixedMinor.m,
    Fin.prod_univ_three]
  decide

/-- A height window for the four axial ratios bounds the original numerator,
with no removed scale or Hesse hypothesis. -/
theorem full_numerator_of_four_axes {g : Grid ℤ} (hg : Full g) {H : ℤ}
    (n d : Fin 4 → ℤ) (num : ∀ k, 0<n k ∧ n k≤H) (den : ∀ k, 0<d k ∧ d k≤H)
    (frac : ∀ k, d k*(WholeSquareCanonicalAxialCutoff.axes g k)=n k*g 0 0) :
    (fullNumerator g:ℤ)<(2*H^12)^12 := by
  let Δ := SixGaps.gapProduct g
  let W := g 2 2^3-g 0 0^3
  have pos : 0<Δ := ResidualGapProduct.gapProduct_pos hg.1
  have span : 1024*Δ<W^6 := by
    obtain ⟨a,b⟩ := SixGapBounds.gap_product_span hg.1
    exact a.trans_lt b
  have wp : 0≤W := by
    have e : (root g (0,0):ℤ)≤(largest g:ℤ) := by
      exact_mod_cast root_le_largest hg (0,0)
    change ((g 0 0).natAbs:ℤ)≤((g 2 2).natAbs:ℤ) at e
    rw [Int.natAbs_of_nonneg (hg.1.2.1 0 0).le,
      Int.natAbs_of_nonneg (hg.1.2.1 2 2).le] at e
    exact sub_nonneg.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone e)
  have lim : W<2*H^12 := by
    have h := WholeSquareCanonicalAxialCutoff.effective_four_axes hg n d num den frac
    dsimp only [W]
    linarith only [h,pow_pos (hg.1.2.1 0 0) 3]
  have small : Δ<(2*H^12)^6 := by
    calc
      Δ ≤ 1024*Δ := by omega
      _ < W^6 := span
      _ ≤ _ := pow_le_pow_left₀ wp lim.le 6
  have non : fullNumerator g≤Δ.natAbs^2 := Nat.div_le_self _ _
  have bound : (fullNumerator g:ℤ)≤Δ^2 := by
    have h : (fullNumerator g:ℤ)≤((Δ.natAbs:ℤ)^2) := by exact_mod_cast non
    simpa only [Int.natAbs_of_nonneg pos.le] using h
  exact bound.trans_lt (by
    calc
      Δ^2 < ((2*H^12)^6)^2 := pow_lt_pow_left₀ small pos.le (by decide)
      _ = _ := by ring)

/-- The factorization and linear relation used by the fixed-support
unit equation on each reduced corner gap. -/
theorem corner_gap_factors {R : Type*} [CommRing R] {w : R} (h : w^2+w+1=0)
    (a b : R) :
    (b-a)*(b-w*a)*(b-w^2*a)=b^3-a^3 ∧
    (b-a)+w*(b-w*a)+w^2*(b-w^2*a)=0 := by
  have hc : w^3=1 := by linear_combination (w-1)*h
  have hw : w+w^2=-1 := by linear_combination h
  have hw4 : w^4=w := by rw [pow_succ,hc,one_mul]
  have q : (b-w*a)*(b-w^2*a)=b^2+b*a+a^2 := calc
    _ = b^2-b*a*(w+w^2)+a^2*w^3 := by ring
    _ = _ := by rw [hw,hc]; ring
  constructor
  · rw [mul_assoc,q]
    ring
  · linear_combination (b-a)*h - a*hw4

#print axioms one_scale
#print axioms scale_cancel
#print axioms quotient_factorization
#print axioms off_scale_factorization
#print axioms norm_numerator
#print axioms suboctavic_cutoff
#print axioms two_orders
#print axioms full_scale_cancel
#print axioms single_gap_deficit
#print axioms off_scale_residue_control
#print axioms full_numerator_of_four_axes
#print axioms corner_gap_factors
end OMA.SemiMagicCubes.WholeSquareXiaoHesseNumerator
