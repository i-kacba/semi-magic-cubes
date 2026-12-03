import WholeSquareTieTorusDivisors
import WholeSquareParityMordellRelations
import WholeSquareMordellSquareTorsion

/-! Independent checks for the two-frame coset argument. The geometry uses
three disjoint fibres at each multiplier, indexed by the rational flex
subgroup. These lemmas establish the smaller-fibre cover bound and the
sign obstruction for an individual orbit. -/
namespace OMA.SemiMagicCubes.WholeSquareParityFrameCosetChecks

open WholeSquareMixedCubicDivisors (torsion MultiplicationData)
open WholeSquareTieTorusDivisors (quarter_fibre)

section Fibres

variable {G : Type*} [AddCommGroup G]

/-- After translating a maximal fibre to `G[M]`, at most three strictly
smaller fibres cannot cover it. The estimate uses the gcd even for
multipliers incomparable by divisibility. -/
theorem no_three_kernel_cover {ι : Type*} [Fintype ι] (size : Fintype.card ι ≤ 3)
    (geo : MultiplicationData G) {M : ℕ} (hM : 0 < M) (m : ι → ℤ) (B : ι → G)
    (hm : ∀ i, m i ≠ 0) (smaller : ∀ i, (m i).natAbs < M) :
    ¬ (torsion M : Set G) ⊆ ⋃ i, {k | m i • k = B i} := by
  classical
  intro cover
  let S (i : ι) : Set G := {k | M • k = 0 ∧ m i • k = B i}
  have sub : (torsion M : Set G) ⊆ ⋃ i ∈ (Finset.univ : Finset ι), S i := by
    intro k hk
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover hk)
    exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hk,hi⟩
  have fin : (⋃ i ∈ (Finset.univ : Finset ι), S i).Finite := by
    exact (Finset.univ : Finset ι).finite_toSet.biUnion
      (fun i _ => (geo.finite M hM).subset (fun _ hk => hk.1))
  have count : M^2 ≤ ∑ i, (S i).ncard := by
    rw [← geo.card M hM]
    exact (Set.ncard_le_ncard sub fin).trans ((Finset.univ : Finset ι).set_ncard_biUnion_le _)
  have upper : ∑ i : ι, 4*(S i).ncard ≤ ∑ _ : ι, M^2 :=
    Finset.sum_le_sum (fun i _ => quarter_fibre geo (hm i) (smaller i) (B i))
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at upper
  have chain : 4*M^2 ≤ 3*M^2 := (Nat.mul_le_mul_left 4 count).trans
    (upper.trans (Nat.mul_le_mul_right _ size))
  have hp := pow_pos hM 2
  omega

/-- At the same multiplier, overlapping fibres are equal. Their
translations are in the same class modulo the subgroup of marked images. -/
theorem same_level_orbit (R : AddSubgroup G) {m : ℕ} {P A B U V : G}
    (hu : U ∈ R) (hv : V ∈ R) (first : m • P+A=U) (second : m • P+B=V) :
    A-B ∈ R ∧ ({Q | m • Q+A=U} : Set G) = {Q | m • Q+B=V} := by
  have e : A-B=U-V := by rw [← first,← second]; abel
  refine ⟨e.symm ▸ R.sub_mem hu hv,?_⟩
  ext Q
  change m • Q+A=U ↔ m • Q+B=V
  constructor <;> intro h
  · calc
      _ = (m • Q+A)-(A-B) := by abel
      _ = V := by rw [h,e]; abel
  · calc
      _ = (m • Q+B)+(A-B) := by abel
      _ = U := by rw [h,e]; abel

end Fibres

section Frames

def frame (p q t : ℚ) : ℚ := q*(p-t)/((p-q)*t)

/-- The projective frame sends `a,b,c` to infinity, zero and one. -/
def frameAt (a b c s : ℚ) : ℚ := (c-a)*(b-s)/((b-c)*(s-a))

theorem frameAt_shifted (a b c s : ℚ) :
    frameAt a b c s = frame (b-a) (c-a) (s-a) := by
  unfold frameAt frame
  rw [show b-a-(s-a)=b-s by ring, show b-a-(c-a)=b-c by ring]

/-- The two normalized ordinate frames give all four incidence identities.
The assumptions are the two anchor differences and the five differences
from the two pole anchors. -/
theorem normalized_frame_cross {a b c x y z : ℚ} (bc : b≠c) (xy : x≠y)
    (xa : x≠a) (ya : y≠a) (za : z≠a) (bz : b≠z) (cz : c≠z) :
    let f := frameAt a b c
    let g := frameAt z x y
    let u := f x; let v := f y; let w := f z
    let U := g b; let V := g c; let W := g a
    U*w=u*W ∧ V*(1-w)=(1-u)*W ∧
      (1-U)*w=(1-W)*v ∧ (1-V)*(1-w)=(1-W)*(1-v) := by
  have sub (A B C S : ℚ) (d : B-C ≠ 0) (e : S-A ≠ 0) :
      1-frameAt A B C S = (B-A)*(S-C)/((B-C)*(S-A)) := by
    unfold frameAt
    field_simp [d,e]
    ring
  dsimp only
  rw [sub a b c z (sub_ne_zero.mpr bc) (sub_ne_zero.mpr za),
      sub a b c x (sub_ne_zero.mpr bc) (sub_ne_zero.mpr xa),
      sub a b c y (sub_ne_zero.mpr bc) (sub_ne_zero.mpr ya),
      sub z x y b (sub_ne_zero.mpr xy) (sub_ne_zero.mpr bz),
      sub z x y c (sub_ne_zero.mpr xy) (sub_ne_zero.mpr cz),
      sub z x y a (sub_ne_zero.mpr xy) (sub_ne_zero.mpr za.symm)]
  unfold frameAt
  refine ⟨?_,?_,?_,?_⟩ <;>
    field_simp [sub_ne_zero.mpr bc,sub_ne_zero.mpr xy,sub_ne_zero.mpr xa,
      sub_ne_zero.mpr ya,sub_ne_zero.mpr za,sub_ne_zero.mpr za.symm,
      sub_ne_zero.mpr bz,sub_ne_zero.mpr cz] <;> ring

def OnSide (s : Bool) (x : ℚ) : Prop := if s then 1<x else x<0

theorem frame_ordinate {p q t : ℚ} (hd : p-q≠0) (ht : t≠0) :
    frame p q t = (1+WholeSquareParityMordellRelations.ordinate p q t)/2 ∧
    frame p q t-1 = (p/t)*((q-t)/(p-q)) := by
  unfold frame WholeSquareParityMordellRelations.ordinate
  constructor <;> field_simp [hd,ht] <;> ring

/-- Distinct affine scores off the pole have distinct normalized readings. -/
theorem frame_injective {p q : ℚ} (pn : p≠0) (qn : q≠0) (dn : p-q≠0) :
    Set.InjOn (frame p q) {t : ℚ | t≠0} := by
  intro s sn t tn h
  change s≠0 at sn
  change t≠0 at tn
  unfold frame at h
  have e := (div_eq_div_iff (mul_ne_zero dn sn) (mul_ne_zero dn tn)).mp h
  have eq : q*(p-q)*p*(s-t)=0 := by linear_combination -e
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (mul_ne_zero qn dn) pn))

/-- Both signs of the axial gaps and both anchor orderings are allowed.
The first two arguments are on the same side of both anchor gaps, and
the third is on the other side. -/
theorem physical_frame_signs {p q u v w : ℚ} (hd : p-q≠0)
    (pm : 0<p/u ∧ 0<p/v ∧ 0<p/w) (qm : 0<q/u ∧ 0<q/v ∧ 0<q/w)
    (sep : (u<p ∧ u<q ∧ v<p ∧ v<q ∧ p<w ∧ q<w) ∨
      (p<u ∧ q<u ∧ p<v ∧ q<v ∧ w<p ∧ w<q)) :
    ∃ b : Bool, OnSide b (frame p q u) ∧ OnSide b (frame p q v) ∧ OnSide (!b) (frame p q w) := by
  have high {t : ℚ} (pt : 0<p/t) (h : 0<(q-t)/(p-q)) : 1<frame p q t := by
    have ht : t≠0 := by rintro rfl; simp at pt
    exact sub_pos.mp (by rw [(frame_ordinate hd ht).2]; exact mul_pos pt h)
  have low {t : ℚ} (qt : 0<q/t) (h : (p-t)/(p-q)<0) : frame p q t<0 := by
    have ht : t≠0 := by rintro rfl; simp at qt
    have e : frame p q t=(q/t)*((p-t)/(p-q)) := by unfold frame; field_simp [ht,hd]
    rw [e]
    exact mul_neg_of_pos_of_neg qt h
  rcases lt_or_gt_of_ne hd with d|d
  · rcases sep with ⟨up,uq,vp,vq,pw,qw⟩|⟨pu,qu,pv,qv,wp,wq⟩
    · exact ⟨false,low qm.1 (div_neg_of_pos_of_neg (sub_pos.mpr up) d),
        low qm.2.1 (div_neg_of_pos_of_neg (sub_pos.mpr vp) d),
        high pm.2.2 (div_pos_of_neg_of_neg (sub_neg.mpr qw) d)⟩
    · exact ⟨true,high pm.1 (div_pos_of_neg_of_neg (sub_neg.mpr qu) d),
        high pm.2.1 (div_pos_of_neg_of_neg (sub_neg.mpr qv) d),
        low qm.2.2 (div_neg_of_pos_of_neg (sub_pos.mpr wp) d)⟩
  · rcases sep with ⟨up,uq,vp,vq,pw,qw⟩|⟨pu,qu,pv,qv,wp,wq⟩
    · exact ⟨true,high pm.1 (div_pos (sub_pos.mpr uq) d),
        high pm.2.1 (div_pos (sub_pos.mpr vq) d),
        low qm.2.2 (div_neg_of_neg_of_pos (sub_neg.mpr pw) d)⟩
    · exact ⟨false,low qm.1 (div_neg_of_neg_of_pos (sub_neg.mpr pu) d),
        low qm.2.1 (div_neg_of_neg_of_pos (sub_neg.mpr pv) d),
        high pm.2.2 (div_pos (sub_pos.mpr wq) d)⟩

/-- The four ratios alone admit this nonconstant family. The physical sign
hypothesis excludes it. The equations here are cross-multiplied. -/
theorem unqualified_frame_family {t : ℚ} (h : t≠1) :
    2*(t/(t-1)) = 2*(t/(t-1)) ∧
    t*(1-t/(t-1)) = (1-2)*(t/(t-1)) ∧
    (2-1)*(t/(t-1)) = t*(t/(t-1)-1) ∧
    (t-1)*(1-t/(t-1)) = (1-t)*(t/(t-1)-1) := by
  refine ⟨rfl,?_,?_,?_⟩ <;> field_simp [sub_ne_zero.mpr h] <;> ring

end Frames

section FlexAction

open scoped Classical

open WeierstrassCurve.Affine
open WholeSquareMordellSquareTorsion (model)

variable {F : Type*} [Field F] [CharZero F]

def ordinate01 {K : F} : (model K).toAffine.Point → Option F
  | .zero => none
  | .some _ Y _ => some ((Y/K+1)/2)

/-- Negation interchanges the zero and one fibres of the normalized ordinate. -/
theorem ordinate01_neg {K X Y : F} (h : (model K).toAffine.Nonsingular X Y) :
    ordinate01 (-Point.some X Y h) = some (1-(Y/K+1)/2) := by
  rw [Point.neg_some]
  simp only [ordinate01,Option.some.injEq]
  rw [ExclusiveDiagonalReduction.negY_c,neg_div]
  ring

/-- Translation by the upper flex acts by `t ↦ (t−1)/t` on the normalized
ordinate of an ordinary point. This uses the actual affine group addition. -/
theorem ordinate01_plus_flex {K X Y : F} (hK : K≠0) (hX : X≠0)
    (h : (model K).toAffine.Nonsingular X Y) (hT : (model K).toAffine.Nonsingular 0 K) :
    let t := (Y/K+1)/2
    ordinate01 (Point.some X Y h + Point.some 0 K hT) = some ((t-1)/t) := by
  dsimp only
  have e := (WholeSquareMordellSquareTorsion.equation_iff K X Y).mp h.1
  have factor : X^3=(Y-K)*(Y+K) := by linear_combination -e
  have yn : Y+K≠0 := by intro hz; exact (pow_ne_zero 3 hX) (by simpa [hz] using factor)
  have ym : Y-K≠0 := by intro hz; exact (pow_ne_zero 3 hX) (by simpa [hz] using factor)
  have ratio : ((Y/K+1)/2-1)/((Y/K+1)/2)=(Y-K)/(Y+K) := by
    rw [show (Y/K+1)/2=(Y+K)/(2*K) by field_simp [hK]]
    field_simp [hK,yn]
    ring
  rw [ratio,Point.add_of_X_ne hX]
  simp only [ordinate01,Option.some.injEq]
  rw [ExclusiveDiagonalReduction.addY_c,slope_of_X_ne hX]
  simp only [sub_zero]
  have xadd : ((Y-K)/X)^2-X = -2*K*(Y-K)/X^2 := by
    field_simp [hX]
    linear_combination e
  have collapse : (Y-K)/X*(-2*K*(Y-K)/X^2) = -2*K*(Y-K)/(Y+K) := by
    calc
      _ = -2*K*(Y-K)^2/X^3 := by field_simp [hX]
      _ = _ := by rw [factor]; field_simp [ym,yn]
  rw [xadd,mul_sub,collapse,div_mul_cancel₀ _ hX]
  field_simp [hK,yn]
  ring

end FlexAction

section Orbit

/- Codes 0 to 4 are the absent projection and the four ordinary values
  `t`, `t/(t-1)`, `1-t`, `1/(1-t)`, with `t > 1` at the physical point.
  The other two S₃ values lie in `(0,1)`.
  The two entries record coefficients at 0 and 1, dropping the coefficient
  at infinity since the divisors have degree zero. -/
def zerodiv (j : Fin 5) : ℤ × ℤ :=
  ![(0,0),(1,0),(1,-1),(0,1),(0,-1)] j

def onediv (j : Fin 5) : ℤ × ℤ :=
  ![(0,0),(0,1),(0,-1),(1,0),(1,-1)] j

def Balanced (u v w U V W : Fin 5) : Prop :=
    zerodiv U + zerodiv w = zerodiv u + zerodiv W ∧
    zerodiv V + onediv w = onediv u + zerodiv W ∧
    onediv U + zerodiv w = zerodiv v + onediv W ∧
    onediv V + onediv w = onediv v + onediv W

instance (u v w U V W : Fin 5) : Decidable (Balanced u v w U V W) := by
  unfold Balanced
  infer_instance

def SameSideCode (b : Bool) (i : Fin 3) : Fin 5 :=
  if i=0 then 0 else if b then (if i=1 then 1 else 2) else (if i=1 then 3 else 4)

def Separate (i j : Fin 5) : Prop := i=0 ∨ j=0 ∨ i≠j

instance (i j : Fin 5) : Decidable (Separate i j) := by unfold Separate; infer_instance

def SeparateTriple (i j k : Fin 5) : Prop := Separate i j ∧ Separate i k ∧ Separate j k

instance (i j k : Fin 5) : Decidable (SeparateTriple i j k) := by
  unfold SeparateTriple
  infer_instance

def activeInTriple (u v w : Fin 5) : ℕ :=
    (if u=0 then 0 else 1)+(if v=0 then 0 else 1)+(if w=0 then 0 else 1)

set_option maxHeartbeats 3200000 in
/-- Any nonempty orbit using only exterior values has exactly two active
projections in each triple. Thus there cannot be two nonempty orbits. -/
theorem orbit_sizes : ∀ u v w U V W : Fin 5,
    SeparateTriple u v w → SeparateTriple U V W → Balanced u v w U V W →
      (activeInTriple u v w=0 ∧ activeInTriple U V W=0) ∨
      (activeInTriple u v w=2 ∧ activeInTriple U V W=2) := by decide

set_option maxHeartbeats 1600000 in
/-- On the physical sign pattern, even the two-plus-two orbit is impossible.
A zero slot may be constant or may belong to another orbit. There are two
independent choices of sign, so this covers every order of each anchor pair. -/
theorem no_physical_orbit : ∀ (s t : Bool) (u v w U V W : Fin 3),
    (u=0 ∨ v=0 ∨ u≠v) → (U=0 ∨ V=0 ∨ U≠V) →
    Balanced (SameSideCode s u) (SameSideCode s v) (SameSideCode (!s) w)
      (SameSideCode t U) (SameSideCode t V) (SameSideCode (!t) W) →
    u=0 ∧ v=0 ∧ w=0 ∧ U=0 ∧ V=0 ∧ W=0 := by decide

/-- These are the only allowed transform values when the base coordinate
of an orbit is chosen above 1 at the physical point. -/
theorem s3_exterior {t : ℚ} (ht : 1<t) :
    (0<1/t ∧ 1/t<1) ∧ (0<(t-1)/t ∧ (t-1)/t<1) ∧
    OnSide true t ∧ OnSide true (t/(t-1)) ∧
    OnSide false (1-t) ∧ OnSide false (1/(1-t)) := by
  have tp : 0<t := by linarith
  have dp : 0<t-1 := by linarith
  have dn : 1-t<0 := by linarith
  exact ⟨⟨one_div_pos.mpr tp, (div_lt_one tp).mpr ht⟩,
    ⟨div_pos dp tp,(div_lt_one tp).mpr (by linarith)⟩,
    ht,(lt_div_iff₀ dp).mpr (by linarith),dn,div_neg_of_pos_of_neg (by norm_num) dn⟩

end Orbit

#print axioms no_three_kernel_cover
#print axioms same_level_orbit
#print axioms frameAt_shifted
#print axioms normalized_frame_cross
#print axioms frame_ordinate
#print axioms frame_injective
#print axioms physical_frame_signs
#print axioms unqualified_frame_family
#print axioms ordinate01_neg
#print axioms ordinate01_plus_flex
#print axioms orbit_sizes
#print axioms no_physical_orbit
#print axioms s3_exterior

end OMA.SemiMagicCubes.WholeSquareParityFrameCosetChecks
