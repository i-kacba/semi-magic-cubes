import FixedRatioChart
import CubeProgressions
import WholeSquareProjectiveUniform

/-! Common simple-zero supports of row quotients on an elliptic translate.
The group argument uses only one fixed axis and two different rows. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedAxisSupport

open ResearchClaims
open scoped BigOperators

theorem same_simple_support {P : Type*} {v w : P → ℤ}
    (hv : ∀ p, v p=1 ∨ ∃ n : ℤ, v p=3*n)
    (hw : ∀ p, w p=1 ∨ ∃ n : ℤ, w p=3*n)
    (hdiv : ∀ p, ∃ n : ℤ, v p-w p=3*n) (p : P) :
    v p=1 ↔ w p=1 := by
  obtain ⟨n,hn⟩ := hdiv p
  constructor
  · intro hp
    rcases hw p with h|⟨k,hk⟩
    · exact h
    · omega
  · intro hp
    rcases hv p with h|⟨k,hk⟩
    · exact h
    · omega

section Group

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A symmetry of a zero-sum divisor of degree three has a 3-torsion
translation part, regardless of its linear part. -/
theorem affine_translation_torsion (S : Finset H) (hsize : S.card=3)
    (hsum : ∑ q ∈ S, q = 0) (e : H ≃+ H) (t : H)
    (pres : ∀ q, q∈S ↔ e q+t∈S) : 3 • t = 0 := by
  let τ : H ≃ H := e.toEquiv.trans (Equiv.addRight t)
  have he (q : H) : τ q = e q+t := rfl
  have smap : S.map τ.toEmbedding = S := by
    ext q
    obtain ⟨p,rfl⟩ := τ.surjective q
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z,hz,eq⟩
      have ez : z=p := τ.injective eq
      exact (pres p).mp (ez ▸ hz)
    · intro h
      exact ⟨p,(pres p).mpr h,rfl⟩
  have total : (∑ q ∈ S, (e q+t)) = 0 := by
    calc
      _ = ∑ q ∈ S.map τ.toEmbedding, q := by simp [Finset.sum_map,he]
      _ = 0 := by rw [smap,hsum]
  rw [Finset.sum_add_distrib,← map_sum e,hsum,map_zero,zero_add,Finset.sum_const,hsize] at total
  exact total

theorem no_translation_of_three (S : Finset H) (hsize : S.card=3)
    (hsum : ∑ q ∈ S, q=0) {p : H} (hp : p∈S) (hp3 : 3 • p ≠ 0)
    {t : H} (pres : ∀ q, q∈S ↔ q+t∈S) : t=0 := by
  classical
  have ht3 := affine_translation_torsion S hsize hsum (AddEquiv.refl H) t pres
  by_contra ht
  have ht2 : t+t ≠ 0 := by
    intro e
    have q : t+t+t=0 := by simpa [three_nsmul,add_assoc] using ht3
    exact ht (by simpa [e] using q)
  have ha : p ≠ p+t := by
    intro e
    apply ht
    calc t = (p+t)-p := by abel
      _ = 0 := by rw [←e,sub_self]
  have hb : p ≠ p+t+t := by
    intro e
    apply ht2
    calc t+t = (p+t+t)-p := by abel
      _ = 0 := by rw [←e,sub_self]
  have hc : p+t ≠ p+t+t := by
    intro e
    apply ht
    calc t = (p+t+t)-(p+t) := by abel
      _ = 0 := by rw [←e,sub_self]
  have hp1 := (pres p).mp hp
  have hp2 := (pres (p+t)).mp hp1
  let orbit : Finset H := {p,p+t,p+t+t}
  have sub : orbit ⊆ S := by
    intro q hq
    simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact hp
    · exact hp1
    · exact hp2
  have card : orbit.card=3 := by simp [orbit,ha,hb,hc]
  have eq : orbit = S := Finset.eq_of_subset_of_card_le sub (by rw [hsize,card])
  have total : p+(p+t)+(p+t+t)=0 := by
    rw [←eq] at hsum
    have aout : p ∉ ({p+t,p+t+t} : Finset H) := by simp [ha,hb]
    have bout : p+t ∉ ({p+t+t} : Finset H) := by simp [hc]
    change (∑ q ∈ insert p (insert (p+t) {p+t+t}), q)=0 at hsum
    rw [Finset.sum_insert aout,Finset.sum_insert bout,Finset.sum_singleton] at hsum
    simpa only [add_assoc] using hsum
  have regroup : p+(p+t)+(p+t+t) = 3 • p + 3 • t := by abel
  rw [regroup,ht3,add_zero] at total
  exact hp3 total

private theorem kernel_le {f g : G →+ H} {a b : H} (S : Set H)
    (hg : Function.Surjective g)
    (stab : ∀ t : H, (∀ q, q∈S ↔ q+t∈S) → t=0)
    (same : ∀ z, f z+a∈S ↔ g z+b∈S) :
    f.ker ≤ g.ker := by
  intro u hu
  have hfu : f u=0 := hu
  change g u=0
  apply stab
  intro q
  obtain ⟨z,hz⟩ := hg (q-b)
  have eq : g z+b=q := by rw [hz,sub_add_cancel]
  have step : g (z+u)+b=q+g u := by rw [map_add,←eq]; abel
  rw [←step,←eq,←(same z),←(same (z+u)),map_add,hfu,add_zero]

/-- Shared inverse images of a support with trivial translation stabilizer
force the two translated homomorphisms to differ by an affine symmetry. -/
theorem affine_from_support {f g : G →+ H} {a b : H} (S : Set H)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (stab : ∀ t : H, (∀ q, q∈S ↔ q+t∈S) → t=0)
    (same : ∀ z, f z+a∈S ↔ g z+b∈S) :
    ∃ (e : H ≃+ H) (t : H), (∀ z, e (f z+a)+t=g z+b) ∧
      ∀ q, q∈S ↔ e q+t∈S := by
  have k : f.ker=g.ker := le_antisymm (kernel_le S hg stab same)
    (kernel_le S hf stab fun z => (same z).symm)
  let e := (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq k).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))
  have comp (z : G) : e (f z)=g z := by
    have ke (u : G →+ H) (hu : Function.Surjective u) :
        QuotientAddGroup.quotientKerEquivOfSurjective u hu (QuotientAddGroup.mk z)=u z := rfl
    change QuotientAddGroup.quotientKerEquivOfSurjective g hg
      (QuotientAddGroup.quotientAddEquivOfEq k
        ((QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f z)))=g z
    rw [← ke f hf, AddEquiv.symm_apply_apply, QuotientAddGroup.quotientAddEquivOfEq_mk, ke g hg]
  have align (z : G) : e (f z+a)+(b-e a)=g z+b := by rw [map_add,comp]; abel
  refine ⟨e,b-e a,align,?_⟩
  intro q
  obtain ⟨z,hz⟩ := hf (q-a)
  have eq : f z+a=q := by rw [hz,sub_add_cancel]
  simpa only [←eq,align] using same z

/-- The nonidentity rational affine symmetry of a three-point support
would force the distinguished rational point to be 6-torsion. -/
theorem equal_maps_of_support {f g : G →+ H} {a b : H} (S : Finset H)
    (hsize : S.card=3) (hsum : ∑ q ∈ S, q=0) {p : H} (hp : p∈S) (hp6 : 6 • p ≠ 0)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (same : ∀ z, f z+a∈S ↔ g z+b∈S)
    (rational : ∀ (e : H ≃+ H) (t : H), (∀ z, e (f z+a)+t=g z+b) →
      ((∀ q, e q=q) ∨ (∀ q, e q= -q)) ∧ e p+t=p) :
    ∀ z, f z+a=g z+b := by
  have hp3 : 3 • p ≠ 0 := by
    intro h
    apply hp6
    calc
      6 • p = 2 • (3 • p) := by abel
      _ = 0 := by rw [h,nsmul_zero]
  obtain ⟨e,t,align,pres⟩ := affine_from_support (↑S) hf hg
    (fun t h => no_translation_of_three S hsize hsum hp hp3 h) same
  obtain ⟨sign,fix⟩ := rational e t align
  rcases sign with id | neg
  · have nt : t=0 := by
      rw [id] at fix
      exact add_left_cancel (fix.trans (add_zero p).symm)
    intro z
    simpa only [id,nt,add_zero] using align z
  · have ht3 := affine_translation_torsion S hsize hsum e t pres
    have eq : t = 2 • p := by
      calc
        t = p + (e p+t) := by rw [neg]; abel
        _ = 2 • p := by rw [fix,two_nsmul]
    rw [eq] at ht3
    exact (hp6 (by
      calc
        6 • p = 3 • (2 • p) := by abel
        _ = 0 := ht3)).elim

end Group

/-- Algebra for the doubled point on the real Fermat-quotient model. -/
noncomputable def doubleX (x : ℝ) : ℝ := x*(x^3-8)/(4*(x^3+1))

theorem real_three_torsion_x {x y : ℝ} (hy : y≠0) (curve : y^2=x^3+1)
    (h : doubleX x=x) : x=0 := by
  have hn : x^3+1≠0 := by rw [←curve]; exact pow_ne_zero 2 hy
  unfold doubleX at h
  have eq := (div_eq_iff (mul_ne_zero (by norm_num) hn)).mp h
  have product : x*(x^3+4)=0 := by linear_combination -eq/3
  rcases mul_eq_zero.mp product with x0|c
  · exact x0
  · nlinarith only [c,curve,sq_nonneg y]

theorem six_torsion_midpoint {l x y u v : ℝ} (hl : 1<l)
    (yshape : y=2/(1-1/l)-1) (curve : y^2=x^3+1)
    (hv : v≠0) (curve₂ : v^2=u^3+1)
    (doubling : doubleX x=u) (double_is_three : doubleX u=u) :
    l=2 := by
  have lp : 0<l := by linarith
  have a : 0<1/l := one_div_pos.mpr lp
  have lt : 1/l<1 := (div_lt_one lp).mpr hl
  have den : 0<1-1/l := by linarith
  have yp : 1<y := by
    rw [yshape]
    have e : (2:ℝ)<2/(1-1/l) := (lt_div_iff₀ den).mpr (by linarith)
    linarith
  have xn : x≠0 := by
    intro h
    rw [h] at curve
    nlinarith only [curve,sq_nonneg (y-1),yp]
  have u0 := real_three_torsion_x hv curve₂ double_is_three
  rw [u0] at doubling
  unfold doubleX at doubling
  have nn : x^3+1≠0 := by rw [←curve]; exact pow_ne_zero 2 (by linarith)
  have prod := (div_eq_iff (mul_ne_zero (by norm_num) nn)).mp doubling
  have x8 : x^3=8 := by
    simp only [zero_mul] at prod
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left xn)
  have y3 : y=3 := by
    have h : (y-3)*(y+3)=0 := by nlinarith only [curve,x8]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith))
  rw [y3] at yshape
  have eq : (4:ℝ)=2/(1-1/l) := by linarith
  have h := (eq_div_iff den.ne').mp eq
  field_simp [lp.ne'] at h
  linarith

theorem distinct_row_reads {g : Grid ℚ} (hg : SortedRootGrid g) {i j : Fin 3} (ij : i≠j) :
    (g i 1/g i 0)^3 ≠ (g j 1/g j 0)^3 := by
  intro eq
  let p := g 0 1^3-g 0 0^3
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have pn : p≠0 := (sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))).ne'
  have gap (k : Fin 3) : g k 1^3-g k 0^3=p := by
    dsimp [p]
    linarith only [hg.2.2.2.2 k 1]
  rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero 3 (hg.2.1 i 0).ne')
      (pow_ne_zero 3 (hg.2.1 j 0).ne')] at eq
  have q : p*(g j 0^3-g i 0^3)=0 := by
    linear_combination eq - g j 0^3*gap i + g i 0^3*gap j
  have root : g j 0=g i 0 := mono.injective (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left pn))
  exact ij (hg.1 root.symm).1

theorem no_midpoint {l m : ℚ} {g : Grid ℚ} (hg : g ∈ FixedRatioChart.grids l m) : l≠2 := by
  intro e
  have q := hg.2.2.1
  rw [e] at q
  have prog : g 0 0^3+g 0 2^3=2*g 0 1^3 := by linarith
  exact (CubeProgressions.no_positive_rational_cube_progression (hg.1.2.1 0 0)
    (hg.1.2.2.1 0 (by decide : (0:Fin 3)<1))
    (hg.1.2.2.1 0 (by decide : (1:Fin 3)<2))) prog

/-- The two row maps on the geometric points of an elliptic line. The first
row is nonconstant, while the second is allowed to be constant initially.
The distinguished target point is the unique rational point of the support. -/
structure LineSupportData (G H : Type*) [AddCommGroup G] [AddCommGroup H] where
  first : G →+ H
  second : G →+ H
  a : H
  b : H
  support : Finset H
  point : H
  size : support.card=3
  sum_zero : ∑ q ∈ support, q=0
  point_mem : point∈support
  point_not_six : 6 • point≠0
  first_surjective : Function.Surjective first
  ordFirst : G → ℤ
  ordSecond : G → ℤ
  ord_first : ∀ z, ordFirst z=1 ∨ ∃ n : ℤ, ordFirst z=3*n
  ord_second : ∀ z, ordSecond z=1 ∨ ∃ n : ℤ, ordSecond z=3*n
  cube_quotient : ∀ z, ∃ n : ℤ, ordFirst z-ordSecond z=3*n
  first_support : ∀ z, ordFirst z=1 ↔ first z+a∈support
  second_case : Function.Surjective second ∨ ∀ z, ordSecond z≠1
  second_support : Function.Surjective second →
    ∀ z, ordSecond z=1 ↔ second z+b∈support
  different : ∃ z, first z+a≠second z+b
  rational_symmetries : ∀ (e : H ≃+ H) (t : H),
    (∀ z, e (first z+a)+t=second z+b) →
    ((∀ q, e q=q) ∨ (∀ q, e q= -q)) ∧ e point+t=point

theorem no_line_support {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (D : LineSupportData G H) : False := by
  have same := same_simple_support D.ord_first D.ord_second D.cube_quotient
  have surj : Function.Surjective D.second := by
    rcases D.second_case with surj | constant
    · exact surj
    · obtain ⟨z,hz⟩ := D.first_surjective (D.point-D.a)
      have eq : D.first z+D.a=D.point := by rw [hz,sub_add_cancel]
      have hz1 := (D.first_support z).mpr (eq.symm ▸ D.point_mem)
      exact (constant z ((same z).mp hz1)).elim
  have support (z : G) : D.first z+D.a∈D.support ↔ D.second z+D.b∈D.support :=
    (D.first_support z).symm.trans ((same z).trans (D.second_support surj z))
  have equal := equal_maps_of_support D.support D.size D.sum_zero D.point_mem D.point_not_six
    D.first_surjective surj support D.rational_symmetries
  obtain ⟨z,ne⟩ := D.different
  exact ne (equal z)

/-- Geometric realization on a rational elliptic line in the closure of a
coset. It supplies the row divisors, the rational affine symmetry condition,
and the 6-torsion exclusion via the real doubling formula. -/
def LineSupportRealization (l m : ℚ) : Prop :=
  ∀ (γ : FixedRatioChart.Amb l m) (H : AddSubgroup (FixedRatioChart.Amb l m)),
    (∀ h ∈ H, γ+h∈FixedRatioChart.W l m) →
    (∃ p ∈ FixedRatioChart.eligible l m, FixedRatioChart.lift l m p-γ∈H) →
    l≠2 → ¬ (H : Set (FixedRatioChart.Amb l m)).Finite →
    ∃ (G Q : Type) (gG : AddCommGroup G) (gQ : AddCommGroup Q),
      Nonempty (@LineSupportData G Q gG gQ)

theorem coset_obstruction {l m : ℚ} (line : LineSupportRealization l m) :
    FixedRatioChart.GridCosetObstruction l m := by
  intro γ H sub occurs
  by_contra infinite
  obtain ⟨p,hp,in_coset⟩ := occurs
  have nh := no_midpoint (FixedRatioChart.grid_mem hp)
  obtain ⟨G,Q,gG,gQ,⟨D⟩⟩ := line γ H sub ⟨p,hp,in_coset⟩ nh infinite
  exact @no_line_support G Q gG gQ D

theorem fixed_two_ratios_finite
    (mordellLang : ∀ l m : ℚ, 1 < l → 1 < m → FixedRatioChart.MordellLangInput l m)
    (line : ∀ l m : ℚ, 1 < l → 1 < m → LineSupportRealization l m) :
    FixedTwoRatiosFinite :=
  FixedRatioChart.fixedTwoRatiosFinite_of_inputs fun l m hl hm =>
    ⟨mordellLang l m hl hm,coset_obstruction (line l m hl hm)⟩

open WholeSquarePrimitiveFiniteness
open WholeSquareProjectiveUniform (normalize_mem normalize_inj)

/-- In the inner-gap-over-span convention, primitive grids are finite
for both fixed shapes. The normalization removes the freely varying scale. -/
theorem finite_primitive_fixed_shapes (F : FixedTwoRatiosFinite) {α β : ℚ}
    (ap : 0 < α) (al : α < 1) (bp : 0 < β) (bl : β < 1) :
    {g ∈ candidates |
      (g 0 1 : ℚ)^3-(g 0 0 : ℚ)^3 = α*((g 0 2 : ℚ)^3-(g 0 0 : ℚ)^3) ∧
      (g 1 0 : ℚ)^3-(g 0 0 : ℚ)^3 = β*((g 2 0 : ℚ)^3-(g 0 0 : ℚ)^3)}.Finite := by
  have ha : 1 < 1/α := (lt_div_iff₀ ap).mpr (by simpa using al)
  have hb : 1 < 1/β := (lt_div_iff₀ bp).mpr (by simpa using bl)
  apply Set.Finite.of_injOn (f := WholeSquareProjectiveUniform.normalize) (ht := F _ _ ha hb)
  · rintro g ⟨hg,ea,eb⟩
    have a : (g 0 2 : ℚ)^3-(g 0 0 : ℚ)^3 = (1/α)*((g 0 1 : ℚ)^3-(g 0 0 : ℚ)^3) := by
      field_simp [ap.ne']
      linear_combination -ea
    have b : (g 2 0 : ℚ)^3-(g 0 0 : ℚ)^3 = (1/β)*((g 1 0 : ℚ)^3-(g 0 0 : ℚ)^3) := by
      field_simp [bp.ne']
      linear_combination -eb
    have norm := normalize_mem hg
    refine ⟨norm.1,norm.2,?_,?_⟩
    · simp only [WholeSquareProjectiveUniform.normalize,div_pow,←sub_div,←mul_div_assoc]
      rw [a]
    · simp only [WholeSquareProjectiveUniform.normalize,div_pow,←sub_div,←mul_div_assoc]
      rw [b]
  · exact normalize_inj.mono (fun _ hg => hg.1)

#print axioms same_simple_support
#print axioms affine_translation_torsion
#print axioms no_translation_of_three
#print axioms affine_from_support
#print axioms equal_maps_of_support
#print axioms real_three_torsion_x
#print axioms six_torsion_midpoint
#print axioms distinct_row_reads
#print axioms no_midpoint
#print axioms no_line_support
#print axioms coset_obstruction
#print axioms fixed_two_ratios_finite
#print axioms finite_primitive_fixed_shapes

end OMA.SemiMagicCubes.WholeSquareFixedAxisSupport
