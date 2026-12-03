import WholeSquareSplitGaugeInterpolation
import DeterminantCredit
import ResidualGapProduct
import WholeSquareUniformGap
import WholeSquareSharpAxialGap

/-! Full determinant credit after aligning each colliding row and column class. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitGauge

open ResearchClaims CompatibleGap Polynomial

/-- Within a colliding row pair, the ratio of the two unit roots is
independent of the column. The cross-product form avoids division. -/
def RowCross (p : ℕ) (g : Grid ℤ) : Prop :=
  ∀ i k, (g i 0 : ZMod p)^3=(g k 0 : ZMod p)^3 →
    ∀ j, (g i j : ZMod p)*(g k 0 : ZMod p)=(g k j : ZMod p)*(g i 0 : ZMod p)

private theorem row_factors {p : ℕ} [Fact p.Prime] (A : Fin 3 → ZMod p) (x : Grid (ZMod p))
    (nz : ∀ i j, x i j ≠ 0)
    (cube : ∀ i k, A i=A k → (x i 0)^3=(x k 0)^3)
    (cross : ∀ i k, A i=A k → ∀ j, x i j*x k 0=x k j*x i 0) :
    ∃ w : Fin 3 → ZMod p, (∀ i, (w i)^3=1) ∧
      ∀ i k j, A i=A k → w i*x i j=w k*x k j := by
  classical
  let rep (a : ZMod p) : Fin 3 := if h : ∃ i, A i=a then h.choose else 0
  have repr (i : Fin 3) : A (rep (A i))=A i := by
    have h : ∃ k, A k=A i := ⟨i,rfl⟩
    simp only [rep,dif_pos h]
    exact h.choose_spec
  let w (i : Fin 3) := x (rep (A i)) 0 / x i 0
  have normalize (i j : Fin 3) : w i*x i j=x (rep (A i)) j := by
    calc
      _ = (x i j*x (rep (A i)) 0)/x i 0 := by dsimp [w]; ring
      _ = _ := (div_eq_iff (nz i 0)).2 (cross i (rep (A i)) (repr i).symm j)
  refine ⟨w,?_ ,?_⟩
  · intro i
    dsimp [w]
    rw [div_pow,cube (rep (A i)) i (repr i),div_self (pow_ne_zero 3 (nz i 0))]
  · intro i k j same
    rw [normalize,normalize,same]

private theorem vdm_product (g : Grid ℤ) :
    vdm (fun i => g i 0^3)*vdm (fun j => g 0 j^3-g 0 0^3)=SixGaps.gapProduct g := by
  simp only [vdm,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
    indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ring

/-- Full determinant credit at an unramified prime under row and column
cross-product compatibility. Each collision class may have its own twist. -/
theorem det_credit_of_cross {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (unit : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (rows : RowCross p g) (cols : RowCross p (SixGaps.transpose g)) :
    (p : ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det := by
  let : Fact p.Prime := ⟨hp⟩
  let a (i : Fin 3) := g i 0^3
  let b (j : Fin 3) := g 0 j^3-g 0 0^3
  let n := padicValInt p (SixGaps.gapProduct g)
  let x (i j : Fin 3) : ZMod p := g i j
  have nz (i j : Fin 3) : x i j ≠ 0 := fun h =>
    unit i j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have rc (i k : Fin 3) (eq : (a i : ZMod p)=(a k : ZMod p)) :
      (x i 0)^3=(x k 0)^3 := by
    simpa only [a,x,Int.cast_pow] using eq
  have cc (j l : Fin 3) (eq : (b j : ZMod p)=(b l : ZMod p)) :
      (x 0 j)^3=(x 0 l)^3 := by
    simp only [b,Int.cast_pow,Int.cast_sub] at eq
    dsimp [x]
    linear_combination eq
  obtain ⟨w,wcube,wa⟩ := row_factors (fun i => (a i : ZMod p)) x nz rc
    (fun i k eq => rows i k (rc i k eq))
  obtain ⟨z,zcube,zb⟩ := row_factors (fun j => (b j : ZMod p)) (fun j i => x i j)
    (fun j i => nz i j) cc (fun j l eq => cols j l (cc j l eq))
  have lift {u : ZMod p} (h : u^3=1) : ∃ t : ℤ, (t : ZMod p)=u ∧
      (p : ℤ)^(n+1) ∣ t^3-1 := lift_root_of_unity h n
  choose s sRed sCube using fun i => lift (wcube i)
  choose t tRed tCube using fun j => lift (zcube j)
  let Y : Grid ℤ := twist s t (Matrix.of g)
  have yred (i j : Fin 3) : (Y i j : ZMod p)=w i*z j*x i j := by
    simp only [Y,twist,Matrix.of_apply,Int.cast_mul,sRed,tRed,x]
  have wn (i : Fin 3) : w i ≠ 0 := fun h =>
    (zero_ne_one : (0 : ZMod p) ≠ 1) (by simpa [h] using wcube i)
  have zn (j : Fin 3) : z j ≠ 0 := fun h =>
    (zero_ne_one : (0 : ZMod p) ≠ 1) (by simpa [h] using zcube j)
  have nonzero (i j : Fin 3) : ¬ (p : ℤ) ∣ Y i j := by
    intro h
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [yred] at h0
    exact mul_ne_zero (mul_ne_zero (wn i) (zn j)) (nz i j) h0
  have block (i j k l : Fin 3) (ar : (a i : ZMod p)=(a k : ZMod p))
      (bc : (b j : ZMod p)=(b l : ZMod p)) : (Y i j : ZMod p)=(Y k l : ZMod p) := by
    rw [yred,yred]
    calc
      _ = z j*(w i*x i j) := by ring
      _ = z j*(w k*x k j) := by rw [wa i k j ar]
      _ = w k*(z j*x k j) := by ring
      _ = w k*(z l*x k l) := by rw [zb j l k bc]
      _ = _ := by ring
  have yc (i j : Fin 3) : (p : ℤ)^(n+1) ∣ Y i j^3-(a i+b j) := by
    have eq : a i+b j=g i j^3 := by dsimp [a,b]; linarith only [hg i j]
    rw [eq]
    exact twist_cube (X := Matrix.of g) sCube tCube i j
  obtain ⟨P,hP⟩ := interpolation_mod hp3 a b Y nonzero block n yc
  let F : Grid ℤ := fun i j => (P.eval (C (a i))).eval (b j)
  have close (i j : Fin 3) : ((p^n : ℕ) : ℤ) ∣ Y i j-F i j := by
    push_cast
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans (hP i j)
  have dv : (p : ℤ)^n ∣ vdm a * vdm b := by
    change (p : ℤ)^n ∣ vdm (fun i => g i 0^3)*vdm (fun j => g 0 j^3-g 0 0^3)
    rw [vdm_product]
    exact padicValInt_dvd _
  have Pdet : (p : ℤ)^n ∣ (Matrix.of F).det := dv.trans (ThreeGapDeterminant.polynomial_det P a b)
  have dif := det_congr (X := Matrix.of Y) (Y := Matrix.of F) (n := p^n) (c := 1) (d := 1)
    (fun i j => by simpa only [Matrix.of_apply,one_mul] using close i j)
  have closeDet : (p : ℤ)^n ∣ (Matrix.of Y).det-(Matrix.of F).det := by
    push_cast at dif
    simpa only [one_pow,one_mul] using dif
  have ofY : Matrix.of Y = twist s t (Matrix.of g) := by
    ext i j
    rfl
  have det : (p : ℤ)^n ∣ (twist s t (Matrix.of g)).det := by
    rw [← ofY]
    simpa only [sub_add_cancel] using dvd_add closeDet Pdet
  rw [det_twist] at det
  have pp := Nat.prime_iff_prime_int.mp hp
  have ns (i : Fin 3) : ¬ (p : ℤ) ∣ s i :=
    fun h => wn i ((sRed i).symm ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have nt (j : Fin 3) : ¬ (p : ℤ) ∣ t j :=
    fun h => zn j ((tRed j).symm ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have coeff : ¬ (p : ℤ) ∣ (∏ i, s i)*(∏ j, t j) := fun h =>
    (pp.dvd_or_dvd h).elim (not_dvd_prod pp ns) (not_dvd_prod pp nt)
  exact IsCoprime.dvd_of_dvd_mul_left ((pp.coprime_iff_not_dvd.mpr coeff).pow_left) det

theorem credit {p : ℕ} (hp : p.Prime) (split : p % 3=1)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (unit : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (rows : RowCross p g) (cols : RowCross p (SixGaps.transpose g)) :
    (p : ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det :=
  det_credit_of_cross hp (by omega) hg unit rows cols

theorem prime_product_dvd {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3=1)
    (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (hr : ∀ p ∈ S, RowCross p g) (hc : ∀ p ∈ S, RowCross p (SixGaps.transpose g)) :
    DeterminantCredit.credit S g ∣ (Matrix.of g).det := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  exact credit (hp p h) (hs p h) hg (hu p h) (hr p h) (hc p h)

private theorem det_le_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Matrix.of g).det ≤ (g 2 2)^3 := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 2 2
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have gap {f : Grid ℤ} (hf : SortedRootGrid f) (s : Fin 3) :
      SixGaps.gap f s ≤ (f 2 2)^3 := by
    have le : f (indexPair s).2 0 ≤ f 2 2 :=
      ((hf.2.2.1 _).monotone (by decide : (0 : Fin 3) ≤ 2)).trans
        ((hf.2.2.2.1 2).monotone (by omega))
    unfold SixGaps.gap
    linarith only [cube.monotone le,pow_pos (hf.2.1 (indexPair s).1 0) 3]
  have pf := ResidualGapProduct.gap_pos hg
  have h := gap (AxialSearch.transpose_grid hg) 1
  change SixGaps.gap (SixGaps.transpose g) 1 ≤ Z^3 at h
  have prod : SixGaps.gap g 0*SixGaps.gap g 2*SixGaps.gap (SixGaps.transpose g) 1 ≤
      Z^3*Z^3*Z^3 := by
    exact mul_le_mul (mul_le_mul (gap hg 0) (gap hg 2) (pf 2).1.le (pow_nonneg zp.le 3))
      h (pf 1).2.le (mul_nonneg (pow_nonneg zp.le 3) (pow_nonneg zp.le 3))
  apply cube.le_iff_le.mp
  exact ((WholeSquareUniformGap.one_axis hg).trans_le prod).le.trans_eq (by ring)

/-- Every positive axial gap bounds the combined determinant credit. -/
theorem prime_product_height {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3=1)
    (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (hr : ∀ p ∈ S, RowCross p g) (hc : ∀ p ∈ S, RowCross p (SixGaps.transpose g))
    {H : ℤ} (axis : WholeSquarePrimitiveFiniteness.Axial g H) :
    600^3*(DeterminantCredit.credit S g)^4 < H^9 := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 2 2
  have bp : 0 ≤ DeterminantCredit.credit S g := by
    unfold DeterminantCredit.credit
    exact Finset.prod_nonneg fun p _ => pow_nonneg (Int.natCast_nonneg _) _
  have cap : DeterminantCredit.credit S g ≤ Z^3 := (Int.le_of_dvd (RootDeterminant.det_pos_int hg)
    (prime_product_dvd hg.2.2.2.2 S hp hs hu hr hc)).trans (det_le_height hg)
  obtain ⟨lower,upper⟩ := WholeSquareSharpAxialGap.axial_bound hg axis
  have cube : (600*Z^4)^3 < (H^3)^3 :=
    pow_lt_pow_left₀ (upper.trans lower) (by positivity) (by decide)
  calc
    _ ≤ 600^3*(Z^3)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp cap 4) (by norm_num)
    _ = (600*Z^4)^3 := by ring
    _ < (H^3)^3 := cube
    _ = _ := by ring

#print axioms det_credit_of_cross
#print axioms credit
#print axioms prime_product_dvd
#print axioms prime_product_height

end OMA.SemiMagicCubes.WholeSquareSplitGauge
