import WholeSquareUnitaryCubes
import SixGapSharpness
import Mathlib.NumberTheory.Padics.RingHoms

/-! A primitive cubic table at arbitrary local scale with fixed reduced
Heron twist and all reduced Mordell coordinates locally integral. -/
namespace OMA.SemiMagicCubes.WholeSquareUnitaryScaleLocal

open WholeSquareUnitaryCubes (I first second third)
open scoped BigOperators
open Polynomial

abbrev Grid (R : Type*) := I → I → R

def coeff {R : Type*} [CommRing R] (e c : R) : Grid R :=
  ![![1-5*e,1,4], ![c,1-e*(c+7),7], ![5-c,c+6,1-11*e]]

def scaleOff {R : Type*} [CommRing R] (u : R) (a : Grid R) : Grid R :=
  fun i j => if i=j then a i j else u*a i j

def near {R : Type*} [CommRing R] (e c : R) : Grid R := scaleOff e (coeff e c)

def pair {R : Type*} [CommRing R] (a : Grid R) (r i : I) := a (first r) i * a (second r) i
def corner {R : Type*} [CommRing R] (a : Grid R) (r c : I) :=
  pair a r (first c) * pair a r (second c)
def trace {R : Type*} [CommRing R] (a : Grid R) (r c : I) :=
  pair a r (first c) + pair a r (second c) - pair a r (third c)
def localJ {R : Type*} [CommRing R] (a : Grid R) :=
  4*corner a 0 0-(trace a 0 0)^2

private theorem row_pair :
    ∀ i j : I, i≠j →
      ∃ r : I, (first r=i ∧ second r=j) ∨ (first r=j ∧ second r=i) := by
  decide +kernel

/-- In a residue field with zero common discriminant, the absence of a
unit rectangle forces disjoint row supports. -/
theorem disjoint_rows {F : Type*} [Field F] (m : Grid F)
    (zero : ∀ r c, (trace m r c)^2=4*corner m r c)
    (empty : ∀ r c, corner m r c=0) :
    ∀ i j k, i≠j → m i k=0 ∨ m j k=0 := by
  have tr (r c : I) : trace m r c=0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) (by rw [zero,empty,mul_zero])
  have pz (r k : I) : pair m r k=0 := by
    let a := pair m r 0
    let b := pair m r 1
    let c := pair m r 2
    have ab : a*b=0 := empty r 0
    have ac : a*c=0 := empty r 1
    have bc : b*c=0 := empty r 2
    have t0 : a+b-c=0 := tr r 0
    have t1 : a+c-b=0 := tr r 1
    fin_cases k
    · change a=0
      by_contra ha
      have hb := (mul_eq_zero.mp ab).resolve_left ha
      have hc := (mul_eq_zero.mp ac).resolve_left ha
      exact ha (by simpa [hb,hc] using t0)
    · change b=0
      by_contra hb
      have ha := (mul_eq_zero.mp ab).resolve_right hb
      have hc := (mul_eq_zero.mp bc).resolve_left hb
      exact hb (by simpa [ha,hc] using t0)
    · change c=0
      by_contra hc
      have ha := (mul_eq_zero.mp ac).resolve_right hc
      have hb := (mul_eq_zero.mp bc).resolve_right hc
      exact hc (by simpa [ha,hb] using t1)
  intro i j k ij
  obtain ⟨r,h|h⟩ := row_pair i j ij
  · have eq := pz r k
    unfold pair at eq
    rw [h.1,h.2] at eq
    exact mul_eq_zero.mp eq
  · have eq := pz r k
    unfold pair at eq
    rw [h.1,h.2] at eq
    exact (mul_eq_zero.mp eq).symm

/-- A nonzero semi-magic table with disjoint row supports is a nonzero
scalar times a permutation matrix. This includes characteristic two. -/
theorem permutation_reduction {F : Type*} [Field F] (m : Grid F) (S : F)
    (rows : ∀ i, ∑ j, m i j=S) (cols : ∀ j, ∑ i, m i j=S)
    (nonzero : ∃ i j, m i j≠0)
    (disjoint : ∀ i j k, i≠j → m i k=0 ∨ m j k=0) :
    ∃ σ : I ≃ I, S≠0 ∧ ∀ i j, m i j=if j=σ i then S else 0 := by
  have Sn : S≠0 := by
    obtain ⟨i,j,z⟩ := nonzero
    have e : (∑ k, m k j)=m i j :=
      Finset.sum_eq_single i (fun k _ ki => (disjoint k i j ki).resolve_right z)
        (fun hi => (hi (Finset.mem_univ _)).elim)
    rw [cols] at e
    exact e.symm ▸ z
  have marked (i : I) : ∃ j, m i j≠0 := by
    by_contra! h
    exact Sn (by simpa [h] using (rows i).symm)
  choose f nz using marked
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    apply nz b
    rw [←eq]
    exact (disjoint a b (f a) ne).resolve_left (nz a)
  have surj : Function.Surjective f := Finite.surjective_of_injective inj
  have others (i j : I) (h : j≠f i) : m i j=0 := by
    obtain ⟨k,rfl⟩ := surj j
    have ki : i≠k := fun eq => h (by rw [eq])
    exact (disjoint i k (f k) ki).resolve_right (nz k)
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,Sn,fun i j => ?_⟩
  change m i j=if j=f i then S else 0
  split
  · next e =>
      subst j
      rw [←rows i]
      exact (Finset.sum_eq_single (f i) (fun k _ hk => others i k hk)
        (fun hk => (hk (Finset.mem_univ _)).elim)).symm
  · next e => exact others i j e

/-- After dividing three pair products by their minimum common order,
one unit and two nonunits make the reduced Heron expression a unit. -/
theorem heron_unique_order {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c J : ℤ}
    (an : ¬ (p:ℤ) ∣ a) (bp : (p:ℤ) ∣ b) (cp : (p:ℤ) ∣ c)
    (J_eq : J=(p:ℤ)^(2*n)*(4*a*b-(a+b-c)^2)) :
    padicValInt p J=2*n := by
  have nz : ¬ (p:ℤ) ∣ 4*a*b-(a+b-c)^2 := by
    intro d
    have ac : (a:ZMod p)≠0 := by
      intro z
      exact an ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    have bc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr bp
    have cc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr cp
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at e
    exact (pow_ne_zero 2 ac) (by simpa [bc,cc] using e)
  apply SixGapSharpness.padicValInt_eq
  · rw [J_eq]
    exact dvd_mul_right _ _
  · rintro ⟨w,hw⟩
    have pn : (p:ℤ)≠0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply nz
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (2*n) pn)
    calc
      _ = J := J_eq.symm
      _ = (p:ℤ)^(2*n+1)*w := hw
      _ = _ := by
        rw [show (p:ℤ)^(2*n+1)=(p:ℤ)^(2*n)*(p:ℤ) from pow_succ _ _]
        ring

/-- If the minimum off-permutation valuation were below the hidden
scale after the coefficient-four allowance, its opposite and the
third column product would both have strictly larger order. -/
theorem hidden_minimum {k m loss delta opposite third : ℕ}
    (dp : 0<delta) (mk : m≤k)
    (rectangle : 2*m≤delta+opposite+2*loss) (two_off : 2*delta≤third)
    (heron : delta<opposite → delta<third → 6*k≤6*delta) :
    m≤delta+loss := by
  by_contra! h
  have bound := heron (by omega) (by omega)
  omega

theorem near_sums {R : Type*} [CommRing R] (e c : R) :
    (∀ i, ∑ j, near e c i j = 1) ∧ (∀ j, ∑ i, near e c i j = 1) := by
  constructor <;> intro i <;> fin_cases i <;>
    simp [Fin.sum_univ_three,near,scaleOff,coeff] <;> ring

noncomputable def equation {R : Type*} [CommRing R] (e j : R) : R[X] :=
  4*(X*C (1-5*e))*(1-C e*(X+7))-
    (X*C (1-5*e)+(1-C e*(X+7))-C (28*e))^2-C j

theorem near_discriminant {R : Type*} [CommRing R] (e c j : R) :
    localJ (near e c)=e^2*((equation e j).aeval c+j) := by
  simp [localJ,trace,corner,pair,near,scaleOff,coeff,first,second,third,equation]
  ring

theorem near_common {R : Type*} [CommRing R] (e c : R) (r d : I) :
    (trace (near e c) r d)^2+localJ (near e c)=4*corner (near e c) r d := by
  fin_cases r <;> fin_cases d <;>
    simp [localJ,trace,corner,pair,near,scaleOff,coeff,first,second,third] <;> ring

theorem corner_scale {R : Type*} [CommRing R] (u : R) (a : Grid R) (r c : I) :
    corner (scaleOff u a) r c=u^2*((if r=c then 1 else u)*corner a r c) := by
  fin_cases r <;> fin_cases c <;>
    simp [corner,pair,scaleOff,first,second] <;> ring

theorem trace_scale {R : Type*} [CommRing R] (u : R) (a : Grid R) (r c : I) :
    u ∣ trace (scaleOff u a) r c := by
  have pair_dvd (k : I) : u ∣ pair (scaleOff u a) r k := by
    have ne : first r ≠ second r := by fin_cases r <;> decide
    unfold pair scaleOff
    by_cases h : first r=k
    · rw [if_pos h,if_neg (fun e => ne (h.trans e.symm)),mul_left_comm]
      exact dvd_mul_right _ _
    · rw [if_neg h,mul_assoc]
      exact dvd_mul_right _ _
  unfold trace
  exact dvd_sub (dvd_add (pair_dvd _) (pair_dvd _)) (pair_dvd _)

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev O := ℤ_[11]
local notation "red" => PadicInt.toZMod (p:=11)

private theorem norm_small (a : O) : ‖a‖<1 ↔ red a=0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

private theorem norm_unit {a : O} (h : red a≠0) : ‖a‖=1 :=
  le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (fun e => h ((norm_small _).mp e)))

private theorem red_eval (F : O[X]) (a : O) :
    red (F.aeval a) = (F.map red).aeval (red a) :=
  Polynomial.map_aeval_eq_aeval_map (by ext x; simp) F a

theorem local_parameter (e j : O) (ez : red e=0) (jz : red j= -1) :
    ∃ c : O, red c=2 ∧ (equation e j).aeval c=0 := by
  let F := equation e j
  have redF : F.map red=4*X-(X+1)^2+1 := by
    simp [F,equation,ez,jz,sub_neg_eq_add]
  have zero : red (F.aeval (2:O))=0 := by
    rw [red_eval,redF,map_ofNat]
    norm_num
  have deriv : red (F.derivative.aeval (2:O))=(-2:ZMod 11) := by
    rw [red_eval,←Polynomial.derivative_map,redF,map_ofNat]
    norm_num [Polynomial.derivative_mul,Polynomial.derivative_pow]
  have nonzero : red (F.derivative.aeval (2:O))≠0 := by rw [deriv]; decide
  have eq1 := norm_unit nonzero
  have h : ‖F.aeval (2:O)‖ < ‖F.derivative.aeval (2:O)‖^2 := by
    rw [eq1,one_pow]
    exact (norm_small _).mpr zero
  obtain ⟨c,hc,small,_,_⟩ := hensels_lemma h
  rw [eq1] at small
  have c2 := (norm_small _).mp small
  rw [map_sub,map_ofNat,sub_eq_zero] at c2
  exact ⟨c,c2,hc⟩

private theorem residue_cube (a : ZMod 11) :
    a≠0 → ∃ b : ZMod 11, b^3=a ∧ 3*b^2≠0 := by
  revert a
  decide +kernel

theorem unit_cube (a : O) (az : red a≠0) : ∃ b : O, b^3=a := by
  obtain ⟨w,hw,wn⟩ := residue_cube (red a) az
  let t : O := w.val
  have ht : red t=w := by simp [t]
  have hd : red (3*t^2)≠0 := by simpa only [map_mul,map_pow,map_ofNat,ht] using wn
  have hs : red (t^3-a)=0 := by simp [ht,hw]
  exact SixGapSharpness.hensel_cube (a:=t)
    (by rw [norm_unit hd,one_pow]; exact (norm_small _).mpr hs)

private def residueCoeff : Grid (ZMod 11) :=
  ![![1,1,4],![2,1,7],![3,8,1]]

private theorem coeff_residue {e c : O} (ez : red e=0) (hc : red c=2) (i j : I) :
    red (coeff e c i j)=residueCoeff i j := by
  fin_cases i <;> fin_cases j <;> simp [coeff,residueCoeff,ez,hc,map_ofNat] <;> decide

private theorem coeff_unit {e c : O} (ez : red e=0) (hc : red c=2) (i j : I) :
    red (coeff e c i j)≠0 := by
  rw [coeff_residue ez hc]
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def diag (c : O) : I → O := ![5,c+7,11]
private def diagResidue : I → ZMod 11 := ![5,9,0]

private theorem diag_eq (e c : O) (i : I) : near e c i i=1-e*diag c i := by
  fin_cases i <;> simp [near,scaleOff,coeff,diag] <;> ring

private theorem diag_red {c : O} (hc : red c=2) (i : I) : red (diag c i)=diagResidue i := by
  fin_cases i <;> simp [diag,diagResidue,hc,map_ofNat] <;> decide

private theorem diag_injective : Function.Injective diagResidue := by decide +kernel

private theorem off_injective :
    ∀ i j k l : I, i≠j → k≠l → residueCoeff i j=residueCoeff k l → i=k ∧ j=l := by
  decide +kernel

private theorem near_injective {e c : O} (en : e≠0) (ez : red e=0) (hc : red c=2) :
    Function.Injective (fun ij : I × I => near e c ij.1 ij.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change near e c i j=near e c k l at h
  have off (a b : I) (ne : a≠b) : near e c a b=e*coeff e c a b := by simp [near,scaleOff,ne]
  by_cases a : i=j
  · subst j
    by_cases b : k=l
    · subst l
      rw [diag_eq,diag_eq] at h
      have hd := mul_left_cancel₀ en (sub_right_inj.mp h)
      have eq := congrArg red hd
      rw [diag_red hc,diag_red hc] at eq
      have s := diag_injective eq
      subst k
      rfl
    · have eq := congrArg red h
      rw [diag_eq,off k l b] at eq
      simp [ez] at eq
  · by_cases b : k=l
    · subst l
      have eq := congrArg red h
      rw [off i j a,diag_eq] at eq
      simp [ez] at eq
    · rw [off i j a,off k l b] at h
      have eq := congrArg red (mul_left_cancel₀ en h)
      rw [coeff_residue ez hc,coeff_residue ez hc] at eq
      exact Prod.ext_iff.mpr (off_injective i j k l a b eq)

/-- At any nonzero local scale of positive valuation all nine reduced
marks can be integral on the same prescribed twist. -/
theorem fixed_twist_local (u j : O) (un : u≠0) (uz : red u=0) (jz : red j= -1) :
    ∃ (m g : Grid O), (∀ i, ∑ j, m i j=1) ∧ (∀ j, ∑ i, m i j=1) ∧
      Function.Injective (fun ij : I × I => m ij.1 ij.2) ∧
      (∀ i j, (g i j)^3=m i j) ∧ red (g 0 0)≠0 ∧ localJ m=j*u^6 ∧
      (∀ r c, (trace m r c)^2+localJ m=4*(corner g r c)^3) ∧
      (∀ r c, u^2 ∣ corner g r c ∧ u^3 ∣ trace m r c) := by
  let e := u^3
  have ez : red e=0 := by simp [e,uz]
  obtain ⟨c,hc,eq⟩ := local_parameter e j ez jz
  have cube (i j : I) := unit_cube (coeff e c i j) (coeff_unit ez hc i j)
  choose h roots using cube
  let m := near e c
  let g := scaleOff u h
  have hg (i j : I) : (g i j)^3=m i j := by
    dsimp [g,m,near,scaleOff]
    by_cases h : i=j <;> simp [h,roots,e,mul_pow]
  have gp : red (g 0 0)≠0 := by
    intro z
    have e0 := congrArg red (hg 0 0)
    simp [z,m,near,scaleOff,coeff,ez] at e0
  have J : localJ m=j*u^6 := by
    dsimp only [m]
    rw [near_discriminant,eq]
    dsimp [e]
    ring
  refine ⟨m,g,(near_sums e c).1,(near_sums e c).2,
    near_injective (pow_ne_zero _ un) ez hc,hg,gp,J, ?_, ?_⟩
  · intro r d
    have hc : corner m r d=(corner g r d)^3 := by
      unfold corner pair
      simp only [←hg]
      ring
    rw [←hc]
    exact near_common e c _ _
  · intro r d
    exact ⟨⟨_,corner_scale u h r d⟩,trace_scale e (coeff e c) r d⟩

/-- Vary one value at a rational orthogonal seed. The seed squares the nine
entries of an integer matrix with orthogonal rows of norm squared 12321. -/
def visible {R : Type*} [CommRing R] (d : R) : Grid R :=
  ![![10201,4,2116],![1444,d,10877-d],![676,12317-d,d-672]]

theorem visible_sums {R : Type*} [CommRing R] (d : R) :
    (∀ i, ∑ j, visible d i j=12321) ∧ (∀ j, ∑ i, visible d i j=12321) := by
  constructor <;> intro i <;> fin_cases i <;>
    simp [Fin.sum_univ_three,visible] <;> ring

theorem visible_discriminant {R : Type*} [CommRing R] (d : R) :
    localJ (visible d)=16*(10201*1444)*d-((10201*1444-2116*10877)+2120*d)^2 := by
  simp [localJ,trace,corner,pair,visible,first,second,third]
  ring

noncomputable def visiblePolynomial : ℤ[X] :=
  C (16*(10201*1444))*X-(C (10201*1444-2116*10877)+2120*X)^2

theorem visible_seed :
    (∀ i j, 0<visible (3481:ℤ) i j) ∧
      Function.Injective (fun ij : I × I => visible (3481:ℤ) ij.1 ij.2) ∧
      localJ (visible (3481:ℤ))=0 := by
  decide +kernel

theorem visible_derivative : 0 < visiblePolynomial.derivative.aeval (3481:ℤ) := by
  norm_num [visiblePolynomial,Polynomial.derivative_mul,Polynomial.derivative_pow]

#print axioms near_sums
#print axioms disjoint_rows
#print axioms permutation_reduction
#print axioms heron_unique_order
#print axioms hidden_minimum
#print axioms near_discriminant
#print axioms near_common
#print axioms corner_scale
#print axioms trace_scale
#print axioms local_parameter
#print axioms unit_cube
#print axioms fixed_twist_local
#print axioms visible_sums
#print axioms visible_discriminant
#print axioms visible_seed
#print axioms visible_derivative

end OMA.SemiMagicCubes.WholeSquareUnitaryScaleLocal
