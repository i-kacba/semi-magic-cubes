import WholeSquareJointReciprocityReduction
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Torsion of `Y² = X³ + K²` via good reduction at primes avoiding the
denominators of a finite rational orbit. -/
namespace OMA.SemiMagicCubes.WholeSquareMordellSquareTorsion

open WeierstrassCurve WeierstrassCurve.Affine
open ExclusiveDiagonalMW (curve)
open ExclusiveDiagonalReduction (Good Intg num_cast redP redHom redP_some_int)

abbrev model {F : Type*} [Field F] (K : F) : WeierstrassCurve F := curve (K^2)
abbrev RatPoint (K : ℚ) := (model K).toAffine.Point

theorem discriminant {F : Type*} [Field F] (K : F) :
    (model K).Δ = -(2:F)^4 * 3^3 * K^4 := by
  simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,curve]
  ring

private theorem disc_ne_zero {F : Type*} [Field F] {K : F}
    (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (hK : K ≠ 0) : (model K).Δ ≠ 0 := by
  rw [discriminant]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h2)) (pow_ne_zero _ h3))
    (pow_ne_zero _ hK)

theorem equation_iff {F : Type*} [Field F] (K x y : F) :
    (model K).toAffine.Equation x y ↔ y^2 = x^3+K^2 := by
  rw [Affine.equation_iff]
  change y^2+0*x*y+0*y = x^3+0*x^2+0*x+K^2 ↔ _
  simp

theorem nonsingular {K x y : ℚ} (hK : K ≠ 0) (eq : y^2 = x^3+K^2) :
    (model K).toAffine.Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero (disc_ne_zero (by norm_num) (by norm_num) hK)).mp
    ((equation_iff K x y).mpr eq)

/-- Two applications of Dirichlet suffice. First eliminate the exceptional
prime 5, then take the residue 5 modulo `3*n`. -/
theorem order_dvd_six_of_local {n : ℕ} (hn : 0 < n) (B : ℕ)
    (h : ∀ p > B, p.Prime → p % 3 = 2 → n ∣ p+1) : n ∣ 6 := by
  have n5 : ¬ 5 ∣ n := by
    intro d
    obtain ⟨p,hp,prime,mod15⟩ := Nat.forall_exists_prime_gt_and_modEq B
      (q:=15) (a:=2) (by decide) (by decide)
    have m3 : p % 3 = 2 := mod15.of_dvd (by decide : 3 ∣ 15)
    have m5 : p % 5 = 2 := mod15.of_dvd (by decide : 5 ∣ 15)
    have bad := Nat.mod_eq_zero_of_dvd (d.trans (h p hp prime m3))
    omega
  have cp : (5:ℕ).Coprime (3*n) := (by decide : (5:ℕ).Coprime 3).mul_right
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5)
  obtain ⟨p,hp,prime,modulus⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (q:=3*n) (a:=5) (mul_ne_zero (by decide) hn.ne') cp
  have m3 : p % 3 = 2 := modulus.of_dvd (dvd_mul_right 3 n)
  have mn : p+1 ≡ 6 [MOD n] := (modulus.of_dvd (dvd_mul_left n 3)).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (mn.symm.trans (Nat.modEq_zero_iff_dvd.mpr (h p hp prime m3)))

private def pointDen {D : ℚ} : (curve D).toAffine.Point → ℕ
  | .zero => 1
  | .some x _ _ => x.den

/-- A bound for the abscissa denominators in the finite cyclic orbit of `P`. -/
noncomputable def orbitDenBound {D : ℚ} (P : (curve D).toAffine.Point) : ℕ :=
  (Finset.range (addOrderOf P)).sup (fun i => pointDen (i • P))

private theorem nat_residue_ne_zero {p m : ℕ} [Fact p.Prime] (mp : 0 < m) (ml : m < p) :
    (m : ZMod p) ≠ 0 := by
  intro e
  exact (not_le_of_gt ml) (Nat.le_of_dvd mp ((ZMod.natCast_eq_zero_iff m p).mp e))

/-- Reduction preserves the order of this point as soon as every nonzero
multiple in its finite orbit has integral abscissa at the good prime. -/
theorem reduction_preserves_order {D : ℚ} {p : ℕ} [Fact p.Prime] {E : ZMod p}
    (good : Good p D E) (P : (curve D).toAffine.Point) (hn : 0 < addOrderOf P)
    (large : orbitDenBound P < p) : addOrderOf (redHom good P) = addOrderOf P := by
  let f := redHom good
  let d := addOrderOf (f P)
  let r := d % addOrderOf P
  have rlt : r < addOrderOf P := Nat.mod_lt _ hn
  have bound : pointDen (r • P) < p :=
    (Finset.le_sup (f:=fun i => pointDen (i • P)) (Finset.mem_range.mpr rlt)).trans_lt large
  have red_zero : f (r • P) = 0 := by
    change f ((d % addOrderOf P) • P) = 0
    rw [mod_addOrderOf_nsmul, map_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  have killed : r • P = 0 := by
    cases hP : r • P with
    | zero => rfl
    | some x y h =>
      have hx : Intg p x := nat_residue_ne_zero x.den_pos (by simpa only [hP,pointDen] using bound)
      have he : redP good (.some x y h) = 0 := by
        change f (.some x y h) = 0
        simpa only [hP] using red_zero
      rw [redP_some_int good h hx] at he
      exact (Point.some_ne_zero _ he).elim
  have hdiv : addOrderOf P ∣ r := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  apply Nat.dvd_antisymm
  · change d ∣ addOrderOf P
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  · exact Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_dvd_of_lt hdiv rlt)

/-- Every rational torsion point on `Y² = X³ + D` has order dividing six. -/
theorem short_torsion_order_dvd_six {D : ℚ} (hD : D ≠ 0) {P : (curve D).toAffine.Point}
    (hP : IsOfFinAddOrder P) : addOrderOf P ∣ 6 := by
  have hn := addOrderOf_pos_iff.mpr hP
  let B := max (max 3 (orbitDenBound P)) (max D.num.natAbs D.den)
  apply order_dvd_six_of_local hn B
  intro p hp prime hm
  let : Fact p.Prime := ⟨prime⟩
  have h3 : 3 < p := (Nat.le_max_left ..).trans_lt ((Nat.le_max_left ..).trans_lt hp)
  have hl : orbitDenBound P < p := (Nat.le_max_right ..).trans_lt ((Nat.le_max_left ..).trans_lt hp)
  have hnum : D.num.natAbs < p := (Nat.le_max_left ..).trans_lt ((Nat.le_max_right ..).trans_lt hp)
  have hden : D.den < p := (Nat.le_max_right ..).trans_lt ((Nat.le_max_right ..).trans_lt hp)
  have intD : Intg p D := nat_residue_ne_zero D.den_pos hden
  have nd : (D : ZMod p) ≠ 0 := by
    intro e
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd D.num p).mp ((num_cast intD).mp e)
    have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
    exact (not_le_of_gt hnum) (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hD)) hd)
  have h2 : (2 : ZMod p) ≠ 0 := nat_residue_ne_zero (p:=p) (m:=2) (by decide) (by omega)
  have h3r : (3 : ZMod p) ≠ 0 := nat_residue_ne_zero (p:=p) (m:=3) (by decide) h3
  let good : Good p D (D : ZMod p) := ⟨intD,rfl,h2,h3r,nd⟩
  rw [← reduction_preserves_order good P hn hl, ← WholeSquareJointReciprocity.inert_curve_order hm good.Δ]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr card_nsmul_eq_zero'

theorem torsion_order_dvd_six {K : ℚ} (hK : K ≠ 0) {P : RatPoint K}
    (hP : IsOfFinAddOrder P) : addOrderOf P ∣ 6 :=
  short_torsion_order_dvd_six (pow_ne_zero 2 hK) hP

private theorem neg_y (K x y : ℚ) : (model K).toAffine.negY x y = -y := by
  change -y-0*x-0 = -y
  ring

theorem affine_two_iff {K x y : ℚ} (h : (model K).toAffine.Nonsingular x y) :
    (2:ℕ) • Point.some x y h = 0 ↔ y = 0 := by
  rw [two_nsmul]
  constructor
  · intro kill
    have eq := eq_neg_of_add_eq_zero_left kill
    rw [Point.neg_some] at eq
    have yy := (Point.some.inj eq).2
    rw [neg_y] at yy
    linarith
  · intro hy
    exact Point.add_self_of_Y_eq (by rw [neg_y,hy,neg_zero])

private theorem two_curve_abscissa {K x : ℚ} (hK : K ≠ 0) (eq : x^3 = -K^2) :
    ∃ t : ℚ, K = t^3 := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact (neg_ne_zero.mpr (pow_ne_zero 2 hK)) (by simpa using eq.symm)
  refine ⟨-K/x,?_⟩
  rw [div_pow,eq]
  field_simp [hK]

theorem two_torsion_trivial {K : ℚ} (hK : K ≠ 0) (nc : ¬ ∃ t : ℚ, K=t^3)
    (P : RatPoint K) (kill : (2:ℕ) • P = 0) : P=0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hy := (affine_two_iff h).mp kill
    have eq := (equation_iff K x y).mp h.1
    rw [hy] at eq
    exact (nc (two_curve_abscissa (x:=x) hK (by linear_combination -eq))).elim

private theorem tangent_slope {K x y : ℚ} (hy : y ≠ (model K).toAffine.negY x y) :
    (model K).toAffine.slope x x y y = 3*x^2/(2*y) := by
  rw [slope_of_Y_ne rfl hy,neg_y]
  change (3*x^2+2*0*x+0-0*y)/(y - -y) = 3*x^2/(2*y)
  ring_nf

/-- Exactly the two affine flexes can be killed by three. -/
theorem affine_three_iff {K x y : ℚ} (hK : K ≠ 0) (h : (model K).toAffine.Nonsingular x y) :
    (3:ℕ) • Point.some x y h = 0 ↔ x=0 ∧ (y=K ∨ y= -K) := by
  let P : RatPoint K := .some x y h
  have plus : (3:ℕ) • P = P+P+P := by rw [show (3:ℕ)=2+1 by decide,add_nsmul,two_nsmul,one_nsmul]
  have ne_of_nonzero (hy : y ≠ 0) : y ≠ (model K).toAffine.negY x y := by
    rw [neg_y]
    intro e
    apply hy
    linarith
  change (3:ℕ) • P = 0 ↔ _
  rw [plus]
  constructor
  · intro kill
    have hy : y ≠ 0 := by
      intro hzero
      have h2 : P+P=0 := by simpa only [two_nsmul] using (affine_two_iff h).mpr hzero
      rw [h2,zero_add] at kill
      exact Point.some_ne_zero h kill
    have ne := ne_of_nonzero hy
    have twice : P+P = -P := eq_neg_of_add_eq_zero_left kill
    change Point.some x y h + Point.some x y h = -Point.some x y h at twice
    rw [Point.add_self_of_Y_ne ne,Point.neg_some] at twice
    have xeq := (Point.some.inj twice).1
    change (model K).toAffine.addX x x ((model K).toAffine.slope x x y y) = x at xeq
    rw [tangent_slope ne] at xeq
    change (3*x^2/(2*y))^2+0*(3*x^2/(2*y))-0-x-x=x at xeq
    have closed : 9*x^4 = 12*x*y^2 := by
      field_simp [hy] at xeq
      linear_combination xeq
    have eq := (equation_iff K x y).mp h.1
    have split : x*(x^3+4*K^2) = 0 := by
      linear_combination -closed/3 - 4*x*eq
    rcases mul_eq_zero.mp split with hx|hx
    · exact ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [hx] using eq)⟩
    · have : y^2 = -3*K^2 := by linear_combination eq + hx
      have pos := sq_pos_of_ne_zero hK
      nlinarith [sq_nonneg y]
  · rintro ⟨hx,hy⟩
    have yn : y ≠ 0 := by rcases hy with eq|eq <;> simp [eq,hK]
    have ne := ne_of_nonzero yn
    have slope : (model K).toAffine.slope x x y y = 0 := by rw [tangent_slope ne,hx]; simp
    have twice : P+P = -P := by
      change Point.some x y h + Point.some x y h = -Point.some x y h
      rw [Point.add_self_of_Y_ne ne,Point.neg_some]
      rw [Point.some.injEq]
      rw [slope]
      simp [addX,addY,hx]
    rw [twice,neg_add_cancel]

/-- The noncubic square twist has only the two affine flexes and the origin in its torsion. -/
theorem affine_torsion_noncube_iff {K x y : ℚ} (hK : K ≠ 0) (nc : ¬ ∃ t : ℚ, K=t^3)
    (h : (model K).toAffine.Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔ x=0 ∧ (y=K ∨ y= -K) := by
  let P : RatPoint K := .some x y h
  rw [← affine_three_iff hK h]
  constructor
  · intro hp
    have six : (6:ℕ) • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (torsion_order_dvd_six hK hp)
    have two : (2:ℕ) • ((3:ℕ) • P) = 0 := by rw [smul_smul]; exact six
    exact two_torsion_trivial hK nc ((3:ℕ) • P) two
  · intro hp
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3,by decide,hp⟩

theorem nontorsion_positive {K x y : ℚ} (hK : K ≠ 0) (nc : ¬ ∃ t : ℚ, K=t^3) (xp : 0 < x)
    (h : (model K).toAffine.Nonsingular x y) : ¬ IsOfFinAddOrder (Point.some x y h) :=
  fun ht => xp.ne' ((affine_torsion_noncube_iff hK nc h).mp ht).1

theorem three_torsion_card {K : ℚ} (hK : K ≠ 0) :
    Nat.card {P : RatPoint K // (3:ℕ) • P = 0} = 3 := by
  let hp := nonsingular (x:=0) (y:=K) hK (by ring)
  let hm := nonsingular (x:=0) (y:=-K) hK (by ring)
  let A : RatPoint K := .some 0 K hp
  let B : RatPoint K := .some 0 (-K) hm
  have ab : A ≠ B := by
    intro e
    have yy := (Point.some.inj e).2
    apply hK
    linarith
  have zero_out : (0 : RatPoint K) ∉ ({A,B} : Set (RatPoint K)) := by
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact fun e => e.elim (fun h => Point.some_ne_zero hp h.symm) (fun h => Point.some_ne_zero hm h.symm)
  have sets : {P : RatPoint K | (3:ℕ) • P = 0} = {0,A,B} := by
    ext P
    change (3:ℕ) • P = 0 ↔ P ∈ ({0,A,B} : Set (RatPoint K))
    cases P with
    | zero =>
      change (3:ℕ) • (0 : RatPoint K) = 0 ↔ (0 : RatPoint K) ∈ ({0,A,B} : Set _)
      simp
    | some x y h =>
      rw [affine_three_iff hK h,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
      simp only [A,B,Point.some_ne_zero,false_or,Point.some.injEq,← and_or_left]
  change ({P : RatPoint K | (3:ℕ) • P = 0}).ncard = 3
  rw [sets, Set.ncard_insert_of_notMem zero_out, Set.ncard_pair ab]

open scoped Classical in
theorem two_torsion_card {K : ℚ} (hK : K ≠ 0) :
    Nat.card {P : RatPoint K // (2:ℕ) • P = 0} = if (∃ t : ℚ, K=t^3) then 2 else 1 := by
  change ({P : RatPoint K | (2:ℕ) • P = 0}).ncard = _
  split_ifs with hc
  · obtain ⟨t,rfl⟩ := hc
    let ht := nonsingular (x:=-(t^2)) (y:=0) hK (by ring)
    let A : RatPoint (t^3) := .some (-(t^2)) 0 ht
    have sets : {P : RatPoint (t^3) | (2:ℕ) • P = 0} = {0,A} := by
      ext P
      change (2:ℕ) • P = 0 ↔ P ∈ ({0,A} : Set (RatPoint (t^3)))
      cases P with
      | zero =>
        change (2:ℕ) • (0 : RatPoint (t^3)) = 0 ↔ (0 : RatPoint (t^3)) ∈ ({0,A} : Set _)
        simp
      | some x y h =>
        rw [affine_two_iff h,Set.mem_insert_iff,Set.mem_singleton_iff]
        simp only [A,Point.some_ne_zero,false_or,Point.some.injEq]
        refine ⟨fun hy => ⟨?_,hy⟩, And.right⟩
        have eq := (equation_iff _ _ _).mp h.1
        rw [hy] at eq
        apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
        linear_combination -eq
    rw [sets, Set.ncard_pair (Point.some_ne_zero ht).symm]
  · have sets : {P : RatPoint K | (2:ℕ) • P = 0} = {0} := by
      ext P
      exact ⟨two_torsion_trivial hK hc P, fun h => (Set.mem_singleton_iff.mp h).symm ▸ nsmul_zero 2⟩
    rw [sets,Set.ncard_singleton]

private def sixEquiv (G : Type*) [AddCommGroup G] :
    {P : G // (6:ℕ) • P = 0} ≃ {P : G // (2:ℕ) • P = 0} × {P : G // (3:ℕ) • P = 0} where
  toFun P := ⟨⟨3 • P.val, by rw [smul_smul]; exact P.property⟩,
    ⟨2 • P.val, by rw [smul_smul]; exact P.property⟩⟩
  invFun QR := ⟨QR.1.val - QR.2.val, by
    have q : (6:ℕ) • QR.1.val = 0 := by
      rw [show (6:ℕ)=3*2 by decide, ← smul_smul, QR.1.property, nsmul_zero]
    have r : (6:ℕ) • QR.2.val = 0 := by
      rw [show (6:ℕ)=2*3 by decide, ← smul_smul, QR.2.property, nsmul_zero]
    rw [nsmul_sub,q,r,sub_zero]⟩
  left_inv P := Subtype.ext (by change (3:ℕ) • P.val - (2:ℕ) • P.val = P.val; abel)
  right_inv QR := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (3:ℕ) • (QR.1.val-QR.2.val) = QR.1.val
      rw [nsmul_sub, QR.2.property, sub_zero]
      calc
        (3:ℕ) • QR.1.val = (2:ℕ) • QR.1.val + QR.1.val := by abel
        _ = QR.1.val := by rw [QR.1.property,zero_add]
    · change (2:ℕ) • (QR.1.val-QR.2.val) = QR.2.val
      have e : (2:ℕ) • QR.2.val + QR.2.val = 0 := by
        simpa only [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul] using QR.2.property
      rw [nsmul_sub, QR.1.property, eq_neg_of_add_eq_zero_left e, zero_sub, neg_neg]

open scoped Classical in
/-- The entire rational torsion subgroup has order six or three according
to the cube class of `K`. -/
theorem torsion_card {K : ℚ} (hK : K ≠ 0) :
    Nat.card (AddCommGroup.torsion (RatPoint K)) = if (∃ t : ℚ, K=t^3) then 6 else 3 := by
  have predicates : (fun P : RatPoint K => P ∈ AddCommGroup.torsion (RatPoint K)) =
      fun P => (6:ℕ) • P = 0 := by
    funext P
    apply propext
    constructor
    · intro h
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (torsion_order_dvd_six hK h)
    · intro h
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨6,by decide,h⟩
  let e := (Equiv.subtypeEquivProp predicates).trans (sixEquiv (RatPoint K))
  rw [Nat.card_congr e,Nat.card_prod,two_torsion_card hK,three_torsion_card hK]
  split <;> decide

theorem torsion_card_dvd_six {K : ℚ} (hK : K ≠ 0) :
    Nat.card (AddCommGroup.torsion (RatPoint K)) ∣ 6 := by
  classical
  rw [torsion_card hK]
  split <;> decide

#print axioms discriminant
#print axioms nonsingular
#print axioms order_dvd_six_of_local
#print axioms reduction_preserves_order
#print axioms short_torsion_order_dvd_six
#print axioms torsion_order_dvd_six
#print axioms affine_two_iff
#print axioms two_torsion_trivial
#print axioms affine_three_iff
#print axioms affine_torsion_noncube_iff
#print axioms nontorsion_positive
#print axioms three_torsion_card
#print axioms two_torsion_card
#print axioms torsion_card
#print axioms torsion_card_dvd_six

end OMA.SemiMagicCubes.WholeSquareMordellSquareTorsion
