import WholeSquareSexticActualAverage
import WholeSquareSexticPhaseNorm

/-! Recover the prime-power phase tests on the integer cell cores. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticCorePhase

open ResearchClaims WholeSquareRunge WholeSquareSexticWeightedGrid
open WholeSquareSexticWeightedLocal WholeSquareSexticActualAverage WholeSquareSexticPhaseNorm

def core (g : Grid ℤ) (i j : I) : ℤ := WholeSquarePhysicalScale.crossGcd g i j

theorem core_scale {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (i j : I) :
    g i j=scale hg (.inl i)*scale hg (.inr j)*core g i j := by
  have h := WholeSquarePhysicalScale.cell_factors hg prim i j
  have e := congrArg (fun n : ℕ => (n:ℤ)) h
  simp only [Int.natAbs_of_nonneg (hg.2.1 i j).le,Nat.cast_mul] at e
  exact e

theorem core_flip (g : Grid ℤ) (i j : I) : core (fun a b => g b a) i j=core g j i := by
  unfold core WholeSquarePhysicalScale.crossGcd
  congr 1
  apply Nat.gcd_comm

def coreDifference (g : Grid ℤ) (r c : I) : ℤ := difference (core g) r c

theorem difference_factors {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (r c : I) : difference g r c=fCross hg r c*coreDifference g r c := by
  simp only [coreDifference,difference,core_scale hg prim,fCross,comp]
  ring

theorem coreDifference_flip (g : Grid ℤ) (r c : I) :
    coreDifference (fun i j => g j i) r c=coreDifference g c r := by
  simp only [coreDifference,difference,core_flip]
  ring

private theorem scale_pair {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} {r : I} {k f : ℕ} (hp : p.Prime) (Q : Profile g p r k f) :
    ∃ α β : ℤ, ∀ j,
      Q.a j=α*scale hg (.inr j)*core g Q.u j ∧
      Q.b j=β*scale hg (.inr j)*core g Q.v j := by
  have dv : (p:ℤ)^f ∣ scale hg (.inl Q.v) := by
    apply div_content hg Q.v
    intro j
    exact ⟨Q.b j,Q.rowB j⟩
  obtain ⟨q,hq⟩ := dv
  refine ⟨scale hg (.inl Q.u),q,fun j => ⟨(Q.rowA j).symm.trans (core_scale hg prim _ _),?_⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero f (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0))
  have eq := (Q.rowB j).symm.trans (core_scale hg prim Q.v j)
  rw [hq] at eq
  linear_combination eq

theorem pair_on_core {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} {r : I} {k f : ℕ} (hp : p.Prime) (Q : Profile g p r k f) (j l : I) :
    let a := core g Q.u j*core g Q.v l
    let b := core g Q.u l*core g Q.v j
    (¬ (p:ℤ)∣a) ∧ (¬ (p:ℤ)∣b) ∧
      (p:ℤ)^(3*k)∣a^3-b^3 := by
  dsimp only
  obtain ⟨α,β,e⟩ := scale_pair hg prim hp Q
  let C := α*β*scale hg (.inr j)*scale hg (.inr l)
  have ea : Q.b l*Q.a j=C*(core g Q.u j*core g Q.v l) := by
    rw [(e l).2,(e j).1]
    unfold C
    ring
  have eb : Q.b j*Q.a l=C*(core g Q.u l*core g Q.v j) := by
    rw [(e j).2,(e l).1]
    unfold C
    ring
  have pp := Nat.prime_iff_prime_int.mp hp
  have au : ¬ (p:ℤ)∣Q.b l*Q.a j := fun d => (pp.dvd_or_dvd d).elim (Q.bUnit l) (Q.aUnit j)
  have bu : ¬ (p:ℤ)∣Q.b j*Q.a l := fun d => (pp.dvd_or_dvd d).elim (Q.bUnit j) (Q.aUnit l)
  have cn : ¬ (p:ℤ)∣C := fun d => au (ea ▸ d.mul_right _)
  have h := pair_cube hg hp Q j l
  rw [ea,eb,show (C*(core g Q.u j*core g Q.v l))^3-(C*(core g Q.u l*core g Q.v j))^3=
      C^3*((core g Q.u j*core g Q.v l)^3-(core g Q.u l*core g Q.v j)^3) by ring] at h
  exact ⟨fun d => au (ea ▸ d.mul_left C),fun d => bu (eb ▸ d.mul_left C),
    (((pp.coprime_iff_not_dvd.mpr cn).pow_left (m:=3*k)).pow_right (n:=3)).dvd_of_dvd_mul_left h⟩

theorem agrees_on_core {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} {r : I} {k f : ℕ} (hp : p.Prime) (Q : Profile g p r k f) (j l : I) :
    agrees p Q.a Q.b j l ↔ agrees p (core g Q.u) (core g Q.v) j l := by
  obtain ⟨α,β,e⟩ := scale_pair hg prim hp Q
  let C := α*β*scale hg (.inr j)*scale hg (.inr l)
  have eq : Q.b l*Q.a j-Q.b j*Q.a l=
      C*(core g Q.v l*core g Q.u j-core g Q.v j*core g Q.u l) := by
    rw [(e l).2,(e j).1,(e j).2,(e l).1]
    unfold C
    ring
  have ec : Q.b l*Q.a j=C*(core g Q.u j*core g Q.v l) := by
    rw [(e l).2,(e j).1]
    unfold C
    ring
  have pp := Nat.prime_iff_prime_int.mp hp
  have cn : ¬ (p:ℤ)∣C := by
    intro d
    have dd : (p:ℤ)∣Q.b l*Q.a j := ec ▸ d.mul_right _
    exact (pp.dvd_or_dvd dd).elim (Q.bUnit l) (Q.aUnit j)
  unfold agrees
  rw [eq]
  exact ⟨(pp.coprime_iff_not_dvd.mpr cn).dvd_of_dvd_mul_left,fun d => d.mul_left C⟩

private theorem pair_indexes (r u v : I) (ru : r≠u) (rv : r≠v) (uv : u≠v) :
    (u=leftCol r ∧ v=rightCol r) ∨ (u=rightCol r ∧ v=leftCol r) := by
  fin_cases r <;> fin_cases u <;> fin_cases v <;> simp_all [leftCol,rightCol,Matrix.cons_val_two]

theorem matched_local {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} {r : I} {k f : ℕ} (hp : p.Prime) (Q : Profile g p r k f) (c : I)
    (ph : p%3≠1 ∨ agrees p Q.a Q.b (leftCol c) (rightCol c)) :
    (p:ℤ)^(3*k) ∣ 3*coreDifference g r c := by
  let j := leftCol c
  let l := rightCol c
  let a := core g Q.u j*core g Q.v l
  let b := core g Q.u l*core g Q.v j
  obtain ⟨au,bu,h⟩ := pair_on_core hg prim hp Q j l
  have D : (p:ℤ)^(3*k) ∣ 3*(a-b) := by
    rcases ph with ns | m
    · exact nonsplit_lift hp ns au bu h
    · have h3 : p=3 ∨ p≠3 := eq_or_ne _ _
      rcases h3 with rfl | ne
      · exact nonsplit_lift hp (by decide) au bu h
      · have d : (p:ℤ)∣a-b := by
          have m' := (agrees_on_core hg prim hp Q j l).mp m
          unfold agrees at m'
          simpa only [a,b,mul_comm] using m'
        exact ((WholeSquareSexticCrossOverlap.corner_phase_factors hp ne au h).1 d).mul_left _
  rcases pair_indexes r Q.u Q.v Q.ru Q.rv Q.uv with h' | h'
  · have eq : a-b= -coreDifference g r c := by
      simp only [a,b,coreDifference,difference,h'.1,h'.2,j,l]
      ring
    rwa [eq,mul_neg,dvd_neg] at D
  · have eq : a-b=coreDifference g r c := by
      simp only [a,b,coreDifference,difference,h'.1,h'.2,j,l]
      ring
    rwa [eq] at D

private theorem phase_progression {R : Type} [CommRing R] (a b : I → R)
    (ua : ∀ j, IsUnit (a j)) (ub : ∀ j, IsUnit (b j))
    (cube : ∀ j l, (b l*a j)^3=(b j*a l)^3)
    (dif : ∀ j l, j≠l → IsUnit (b l*a j-b j*a l)) :
    ∃ ζ c : R, ζ^3=1 ∧ ζ^2+ζ+1=0 ∧ ∀ j, b j=c*ζ^j.val*a j := by
  choose v hv using fun j => (ua j).exists_right_inv
  let x (j : I) := b j*v j
  have inv (j : I) : IsUnit (v j) := IsUnit.of_mul_eq_one (a j) (by rw [mul_comm,hv])
  have xu (j : I) : IsUnit (x j) := (ub j).mul (inv j)
  have ex (j : I) : x j*a j=b j := by
    rw [show x j*a j=b j*(a j*v j) by unfold x; ring,hv,mul_one]
  have pc (j l : I) : (b l*a j)^3-(b j*a l)^3=
      (x l^3-x j^3)*(a j*a l)^3 := by
    rw [←ex j,←ex l]
    ring
  have cc (j l : I) : x j^3=x l^3 := by
    have e : (x l^3-x j^3)*(a j*a l)^3=0 := by rw [←pc,cube j l,sub_self]
    have h := ((ua j).mul (ua l)).pow 3
    rw [←zero_mul ((a j*a l)^3)] at e
    exact (sub_eq_zero.mp (h.mul_right_cancel e)).symm
  have du (j l : I) (ne : j≠l) : IsUnit (x l-x j) := by
    have e := dif j l ne
    rw [show b l*a j-b j*a l=(x l-x j)*(a j*a l) by rw [←ex j,←ex l]; ring] at e
    exact isUnit_of_mul_isUnit_left e
  have sum := WholeSquareSexticMarkingObstruction.three_phase_sum (cc 0 1) (cc 0 2)
    (du 1 0 (by decide)) (du 2 0 (by decide)) (du 2 1 (by decide))
  obtain ⟨d,hd⟩ := (xu 0).exists_right_inv
  let ζ := x 1*d
  have ze : ζ*x 0=x 1 := by
    rw [show ζ*x 0=x 1*(x 0*d) by unfold ζ; ring,hd,mul_one]
  have zc : ζ^3=1 := by
    apply ((xu 0).pow 3).mul_right_cancel
    rw [←mul_pow,ze,one_mul,cc 1 0]
  have zn : IsUnit (ζ-1) := by
    have h := du 0 1 (by decide)
    rw [show x 1-x 0=(ζ-1)*x 0 by rw [sub_mul,ze,one_mul]] at h
    exact isUnit_of_mul_isUnit_left h
  have cyc : ζ^2+ζ+1=0 := by
    apply zn.mul_right_cancel
    linear_combination zc
  have ez2 : x 2=x 0*ζ^2 := by
    linear_combination sum+ze-x 0*cyc
  refine ⟨ζ,x 0,zc,cyc,?_⟩
  intro j
  fin_cases j
  · change b 0=x 0*ζ^0*a 0
    rw [pow_zero,mul_one,ex]
  · change b 1=x 0*ζ^1*a 1
    rw [pow_one,mul_comm (x 0) ζ,ze,ex]
  · change b 2=x 0*ζ^2*a 2
    rw [←ez2,ex]

private theorem mod_unit {p n : ℕ} (hp : p.Prime) {z : ℤ} (hz : ¬ (p:ℤ)∣z) :
    IsUnit (z:ZMod (p^n)) := by
  have cop := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hz).pow_left (m:=n)
  obtain ⟨a,b,e⟩ := cop
  have ez : ((p:ℤ):ZMod (p^n))^n=0 := by exact_mod_cast ZMod.natCast_self (p^n)
  have h := congrArg (Int.cast : ℤ → ZMod (p^n)) e
  push_cast at h ez
  rw [ez,mul_zero,zero_add,mul_comm] at h
  exact IsUnit.of_mul_eq_one _ h

theorem norm_credit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} {r : I} {k f : ℕ} (hp : p.Prime) (Q : Profile g p r k f)
    (different : ∀ j l, j≠l → ¬ agrees p Q.a Q.b j l) :
    (p:ℤ)^(3*k) ∣ carrier (core g) := by
  let M := p^(3*k)
  let a (j : I) := (core g Q.u j : ZMod M)
  let b (j : I) := (core g Q.v j : ZMod M)
  have au (j : I) : IsUnit (a j) := mod_unit hp
    (fun h => (pair_on_core hg prim hp Q j 0).1 (h.mul_right _))
  have bu (j : I) : IsUnit (b j) := mod_unit hp
    (fun h => (pair_on_core hg prim hp Q 0 j).1 (h.mul_left _))
  have cc (j l : I) : (b l*a j)^3=(b j*a l)^3 := by
    have d := (pair_on_core hg prim hp Q j l).2.2
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr
      (by exact_mod_cast d : (M:ℤ)∣(core g Q.u j*core g Q.v l)^3-(core g Q.u l*core g Q.v j)^3)
    push_cast at h
    simpa only [a,b,mul_comm] using sub_eq_zero.mp h
  have du (j l : I) (ne : j≠l) : IsUnit (b l*a j-b j*a l) := by
    have d := ((agrees_on_core hg prim hp Q j l).not.mp (different j l ne))
    unfold agrees at d
    have h := mod_unit (n:=3*k) hp d
    push_cast at h
    exact h
  obtain ⟨ζ,c,cube,cyc,form⟩ := phase_progression a b au bu cc du
  have z := carrier_zero (fun i j => (core g i j : ZMod M)) ζ c cube cyc Q.uv form
  rw [←Int.natCast_pow]
  change (M:ℤ) ∣ carrier (core g)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
  simpa only [carrier,even,odd,Int.cast_add,Int.cast_mul,Int.cast_pow] using z


#print axioms core_scale
#print axioms difference_factors
#print axioms agrees_on_core
#print axioms matched_local
#print axioms norm_credit

end OMA.SemiMagicCubes.WholeSquareSexticCorePhase
