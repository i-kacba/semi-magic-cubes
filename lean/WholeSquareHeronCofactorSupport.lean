import WholeSquareRarityHeronFactors
import WholeSquareHeronSexticMenu

/-! Raw physical Heron support and the after-inert cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronCofactorSupport

open ResearchClaims (Grid)
open WholeSquareUnitaryCubes (I first second third)
open WholeSquareValueDeterminant (square square_table)
open WholeSquareUnitaryScaleLocal (localJ trace pair corner)
open WholeSquareMixedMinor (minor m)
open scoped BigOperators

variable {R : Type} [CommRing R]

/-- The raw Heron invariant reads the original semi-magic square, the
input here being the sorted additive reading of its cube values. -/
def rawD (x : Grid R) : R := WholeSquareHeronSexticMenu.D (square x)

def axialProduct (x : Grid R) : R :=
  (x 1 0-x 0 0)*(x 2 0-x 0 0)*(x 2 0-x 1 0)*
    ((x 0 1-x 0 0)*(x 0 2-x 0 0)*(x 0 2-x 0 1))

theorem map_rawD {S : Type} [CommRing S] (f : R →+* S) (x : Grid R) :
    f (rawD x)=rawD (fun i j => f (x i j)) := by
  simp [rawD,WholeSquareHeronSexticMenu.D,localJ,trace,pair,corner,square_table,
    first,second,third,map_ofNat]

theorem map_axialProduct {S : Type} [CommRing S] (f : R →+* S) (x : Grid R) :
    f (axialProduct x)=axialProduct (fun i j => f (x i j)) := by
  simp [axialProduct]

theorem row_constant_rawD (a b c : R) :
    rawD (fun i (_ : I) => (![a,b,c] : I → R) i)=
      (a*b+a*c+b*c)^2-4*a*b*c*(a+b+c) := by
  simp [rawD,WholeSquareHeronSexticMenu.D,localJ,trace,pair,corner,square_table,
    first,second,third]
  ring

theorem constant_rawD (a : R) : rawD (fun _ _ => a)= -3*a^4 := by
  simp [rawD,WholeSquareHeronSexticMenu.D,localJ,trace,pair,corner,square_table,
    first,second,third]
  ring

/-- The old all-unit split lift has raw Heron residue -31 after the
physical cell permutation. -/
theorem fourier_rawD_residue (p s : ℕ) (s0 : 0<s) :
    ((rawD (WholeSquareRarityHeronFactors.splitValues p s):ℤ):ZMod p)=(-31:ZMod p) := by
  have e := map_rawD (Int.castRingHom (ZMod p)) (WholeSquareRarityHeronFactors.splitValues p s)
  have read : (fun i j => (Int.castRingHom (ZMod p))
      (WholeSquareRarityHeronFactors.splitValues p s i j))=
      fun i _ => (![1,1,8] : I → ZMod p) i := by
    funext i j
    fin_cases i <;>
      simp [WholeSquareRarityHeronFactors.splitValues,
        Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,s0.ne']
  rw [read,row_constant_rawD] at e
  convert e using 1 <;> norm_num

/-- The common gap modulus yields the exact raw-discriminant congruence. -/
theorem constant_cube_congruence (g : Grid ℤ) (n : ℕ)
    (same : ∀ i j, (n:ℤ) ∣ g i j^3-g 0 0^3) :
    (n:ℤ) ∣ rawD (fun i j => g i j^3)+3*g 0 0^12 := by
  have same' (i j : I) : ((g i j : ℤ):ZMod n)^3=((g 0 0 : ℤ):ZMod n)^3 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (g i j^3-g 0 0^3) n).mpr (same i j)
    push_cast at e
    exact sub_eq_zero.mp e
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,
    show ((rawD (fun i j => g i j^3):ℤ):ZMod n)=
      rawD (fun i j => ((g i j:ℤ):ZMod n)^3) from by
        have e := map_rawD (Int.castRingHom (ZMod n)) (fun i j => g i j^3)
        have f : (fun i j => (Int.castRingHom (ZMod n)) (g i j^3)) =
            (fun i j => ((g i j:ℤ):ZMod n)^3) := by
          funext i j
          exact map_pow (Int.castRingHom (ZMod n)) (g i j) 3
        rw [f] at e
        exact e]
  simp_rw [same']
  rw [constant_rawD]
  push_cast
  ring

/-- Away from the ramified factor 3, a common cube-gap modulus of a
primitive grid carries no raw Heron support. This statement keeps the
three-adic gcd as well. -/
theorem common_gap_raw_gcd (g : Grid ℤ) (n : ℕ) (prim : PrimitiveRoots.Primitive g)
    (same : ∀ i j, (n:ℤ) ∣ g i j^3-g 0 0^3) :
    Int.gcd (n:ℤ) (rawD (fun i j => g i j^3))=Int.gcd (n:ℤ) 3 := by
  have reduced : Int.gcd (n:ℤ) (g 0 0)=1 := by
    by_contra h
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
    have pi : (p:ℤ) ∣ (Int.gcd (n:ℤ) (g 0 0):ℤ) := Int.natCast_dvd.mpr pd
    have dn := pi.trans (Int.gcd_dvd_left (n:ℤ) (g 0 0))
    have dr := pi.trans (Int.gcd_dvd_right (n:ℤ) (g 0 0))
    apply prim p hp
    intro i j
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    have e := dvd_add (dn.trans (same i j)) (dvd_pow dr (by decide : 3≠0))
    rwa [sub_add_cancel] at e
  have reduced' : Int.gcd (n:ℤ) ((g 0 0)^12)=1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      ((Int.isCoprime_iff_gcd_eq_one.mpr reduced).pow_right (n:=12))
  obtain ⟨k,hk⟩ := constant_cube_congruence g n same
  have eq : rawD (fun i j => g i j^3)=(n:ℤ)*k+(g 0 0)^12*(-3) := by
    linear_combination hk
  calc
    _ = Int.gcd (n:ℤ) (-3) := by
      rw [eq,Int.gcd_mul_left_add_right,Int.gcd_mul_right_right_of_gcd_eq_one reduced']
    _ = _ := rfl

theorem sorted_common_gap_raw_gcd {g : Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) :
    Int.gcd (WholeSquareCofactorContentSplit.G0 g : ℤ) (rawD (fun i j => g i j^3))=
      Int.gcd (WholeSquareCofactorContentSplit.G0 g : ℤ) 3 := by
  let c := (WholeSquareCofactorContentSplit.G0 g : ℤ)
  have supports := (WholeSquareCofactorContentSplit.content_dvd_iff g c).mp dvd_rfl
  have a (i : I) : c ∣ g i 0^3-g 0 0^3 := by
    fin_cases i
    · simp
    · exact supports.1 0
    · exact supports.1 1
  have b (j : I) : c ∣ g 0 j^3-g 0 0^3 := by
    fin_cases j
    · simp
    · exact supports.2 0
    · exact supports.2 1
  apply common_gap_raw_gcd _ _ prim
  intro i j
  have e : g i j^3-g 0 0^3=(g i 0^3-g 0 0^3)+(g 0 j^3-g 0 0^3) := by
    linear_combination hg.2.2.2.2 i j
  rw [e]
  exact dvd_add (a i) (b j)

/-- At a prime of the common gap content primitivity forces all roots to
be units, and the raw Heron value is a unit away from 3. -/
theorem common_gap_units {p : ℕ} [hp : Fact p.Prime] (p3 : p≠3)
    (g : Grid ℤ) (prim : PrimitiveRoots.Primitive g)
    (same : ∀ i j, ((g i j:ℤ):ZMod p)^3=((g 0 0:ℤ):ZMod p)^3) :
    (∀ i j, ((g i j:ℤ):ZMod p)≠0) ∧ rawD (fun i j => ((g i j:ℤ):ZMod p)^3)≠0 := by
  have units (i j : I) : ((g i j:ℤ):ZMod p)≠0 := by
    intro he
    apply prim p hp.out
    intro a b
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (g a b) p).mp
    have e : ((g a b:ℤ):ZMod p)^3=0 := by rw [same a b,←same i j,he]; norm_num
    exact eq_zero_of_pow_eq_zero e
  refine ⟨units,?_⟩
  simp_rw [same]
  rw [constant_rawD]
  have c3 : (3:ZMod p)≠0 := by
    intro h
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  exact mul_ne_zero (neg_ne_zero.mpr c3) (pow_ne_zero _ (pow_ne_zero _ (units 0 0)))

/-- Additive reading of the physical square, given by the inverse cell
permutation. -/
def additiveReading (x : Grid R) : Grid R :=
  ![![x 1 0,x 0 1,x 2 2],![x 2 1,x 1 2,x 0 0],![x 0 2,x 2 0,x 1 1]]

omit [CommRing R] in
theorem additive_reading_square (x : Grid R) : additiveReading (square x)=x := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

open WholeSquareHeronSexticMenu (chart chart_from_sums)

/-- This version also applies modulo prime powers, where the square of a
trace can vanish before the trace does. -/
theorem normalized_zero_trace_chart (v : Grid R)
    (rows : ∀ i, ∑ j,v i j=1) (cols : ∀ j, ∑ i,v i j=1)
    (zero : v 0 0=0) (tr : trace v 0 0=0) :
    v=chart 1 0 (v 0 1) (1-v 2 0) ((1-v 0 1)*v 2 0) := by
  have h10 : v 1 0=1-v 2 0 := by
    have h := cols 0
    simp only [Fin.sum_univ_three,zero,zero_add] at h
    linear_combination h
  have h02 : v 0 2=1-v 0 1 := by
    have h := rows 0
    simp only [Fin.sum_univ_three,zero,zero_add] at h
    linear_combination h
  have h12 : v 1 2=v 2 0-v 1 1 := by
    have h := rows 1
    simp only [Fin.sum_univ_three,h10] at h
    linear_combination h
  have h11 : v 1 1=(1-v 0 1)*v 2 0 := by
    simp [trace,pair,first,second,third,zero,h02,h12] at tr
    linear_combination tr
  calc
    _ = chart 1 (v 0 0) (v 0 1) (v 1 0) (v 1 1) := chart_from_sums v 1 rows cols
    _ = _ := by rw [zero,h10,h11]

theorem zero_trace_gap_product (a b : R) :
    axialProduct (additiveReading (chart 1 0 a (1-b) ((1-a)*b)))=
      -(a*b*(1-a)*(1-b))^2*(a-b)*(1-a-b) := by
  simp [axialProduct,additiveReading,chart]
  ring

theorem zero_chart_gap_product {F : Type} [Field F] (a b : F) :
    axialProduct (additiveReading (WholeSquareHeronSexticMenu.zeroChart a b))=
      -(a*b*(1-a)*(1-b))^2*(a-b)*(1-a-b) := by
  simp [axialProduct,additiveReading,WholeSquareHeronSexticMenu.zeroChart]
  ring

theorem zero_chart_single_nonunit {F : Type} [Field F] {a b : F}
    (ha : a*(1-a)≠0) (hb : b*(1-b)≠0) :
    axialProduct (additiveReading (WholeSquareHeronSexticMenu.zeroChart a b))=0 ↔
      a=b ∨ a+b=1 := by
  have e : a*b*(1-a)*(1-b)=(a*(1-a))*(b*(1-b)) := by ring
  rw [zero_chart_gap_product,e]
  have c : -(a*(1-a)*(b*(1-b)))^2≠0 :=
    neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero ha hb))
  simp only [mul_eq_zero,c,false_or,sub_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)

/-- The two collapsed gaps at the same growing depth. The offset z is the
cube of the sole nonunit root in the mixed local family. -/
def mixedValues (h z : R) (i j : I) : R :=
  (![16,0,16+h] : I → R) i + (![16,16+h,z] : I → R) j

theorem map_mixedValues {S : Type} [CommRing S] (f : R →+* S) (h z : R) (i j : I) :
    f (mixedValues h z i j)=mixedValues (f h) (f z) i j := by
  fin_cases i <;> fin_cases j <;> simp [mixedValues,map_ofNat]

theorem mixed_rawD (h z : R) :
    rawD (mixedValues h z)=z*((64+h)^2*z-128*(32+h)*(16+h+z)) := by
  simp [mixedValues,rawD,WholeSquareHeronSexticMenu.D,localJ,trace,pair,corner,square_table,
    first,second,third]
  ring

theorem mixed_axialProduct (h z : R) :
    axialProduct (mixedValues h z)=h^2*(-16*(16+h)*(z-16)*(z-16-h)) := by
  simp [axialProduct,mixedValues]
  ring

section Local

local instance : Fact (31:ℕ).Prime := ⟨by decide⟩
abbrev P := ℤ_[31]

private def seed : Grid ℤ := ![![1,5,8],![8,14,0],![5,25,14]]

private theorem seed_matches : ∀ i j : I,
    (seed i j : ZMod 31)^3=mixedValues 0 0 i j := by decide +kernel

private theorem seed_zero : ∀ i j : I,
    (seed i j : ZMod 31)=0 ↔ (i,j)=(1,2) := by decide +kernel

private theorem seed_agreements :
    (∀ i j k : I, j≠k → (seed i j : ZMod 31)≠(seed i k : ZMod 31)) ∧
    (∀ i j k : I, i≠k → (seed i j : ZMod 31)≠(seed k j : ZMod 31)) := by decide +kernel

private theorem seed_determinants :
    (Matrix.of (fun i j => (seed i j : ZMod 31))).det=25 ∧
      minor (fun i j => (seed i j : ZMod 31))=27 := by decide +kernel

private theorem red31 : PadicInt.toZMod (31:P)=0 := by
  change PadicInt.toZMod ((31:ℕ):P)=0
  rw [map_natCast,ZMod.natCast_self]

private theorem unit_val {x : P} (h : PadicInt.toZMod x≠0) : x≠0 ∧ x.valuation=0 := by
  have x0 : x≠0 := fun e => h (by rw [e,map_zero])
  refine ⟨x0,?_⟩
  by_contra v
  have d := (PadicInt.mem_span_pow_iff_le_valuation x x0 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at d
  obtain ⟨u,hu⟩ := d
  exact h (by rw [hu,map_mul,map_natCast,ZMod.natCast_self,zero_mul])

private theorem valuation_factor (s : ℕ) {x : P} (h : PadicInt.toZMod x≠0) :
    ((31:P)^s*x).valuation=s := by
  obtain ⟨x0,v⟩ := unit_val h
  have e := PadicInt.valuation_p_pow_mul s x x0
  change ((31:P)^s*x).valuation=s+x.valuation at e
  rwa [v,add_zero] at e

theorem mixed_depths {s : ℕ} (hs : 0<s) :
    (rawD (mixedValues ((31:P)^s) ((31:P)^3))).valuation=3 ∧
    (axialProduct (mixedValues ((31:P)^s) ((31:P)^3))).valuation=2*s := by
  constructor
  · rw [mixed_rawD]
    apply valuation_factor
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat]
    have red : (31:ZMod 31)=0 := by decide
    simp [red,hs.ne']
    decide
  · rw [mixed_axialProduct,←pow_mul,mul_comm 2 s]
    apply valuation_factor
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_neg]
    have red : (31:ZMod 31)=0 := by decide
    simp [red,hs.ne']
    decide

theorem mixed_lift {s : ℕ} (hs : 0<s) :
    ∃ g : Grid P, (∀ i j, g i j^3=mixedValues ((31:P)^s) ((31:P)^3) i j) ∧
      (∀ i j, PadicInt.toZMod (g i j)=(seed i j : ZMod 31)) ∧ g 1 2=31 := by
  let V := mixedValues ((31:ℤ)^s) ((31:ℤ)^3)
  have reduce (i j : I) : (V i j:ZMod 31)=(seed i j:ZMod 31)^3 := by
    rw [seed_matches]
    change (Int.castRingHom (ZMod 31)) (mixedValues ((31:ℤ)^s) ((31:ℤ)^3) i j)=_
    rw [map_mixedValues,map_pow,map_pow,map_ofNat]
    have red : (31:ZMod 31)=0 := by decide
    simp [red,hs.ne']
  have step (i j : I) :
      ∃ x : P, x^3=mixedValues ((31:P)^s) ((31:P)^3) i j ∧
        PadicInt.toZMod x=(seed i j : ZMod 31) ∧ ((i,j)=(1,2) → x=31) := by
    by_cases h : (i,j)=(1,2)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨31,by simp [mixedValues],by rw [red31]; decide,fun _ => rfl⟩
    · have un : (seed i j : ZMod 31)≠0 := fun e => h ((seed_zero i j).mp e)
      obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near
        (p:=31) (u:=V i j) (A:=seed i j)
        (by push_cast; exact mul_ne_zero (by decide : (3:ZMod 31)≠0) (pow_ne_zero 2 un))
        (by push_cast; rw [reduce,sub_self])
      refine ⟨x,?_ ,hr,fun e => (h e).elim⟩
      rw [hx]
      change (Int.castRingHom P) (mixedValues ((31:ℤ)^s) ((31:ℤ)^3) i j)=_
      rw [map_mixedValues,map_pow,map_pow,map_ofNat]
  choose g gc gr gz using step
  exact ⟨g,gc,gr,gz 1 2 rfl⟩

private theorem prod_depth {ι : Type*} (s : Finset ι) (f : ι → P)
    (nonzero : ∀ i ∈ s, f i≠0) :
    (∏ i ∈ s,f i).valuation=∑ i ∈ s,(f i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s an ih =>
    have n : ∀ i ∈ s, f i≠0 := fun i h => nonzero i (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert an,Finset.sum_insert an,
      PadicInt.valuation_mul (nonzero a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr n),ih n]

/-- A full p-adic mixed-support family. The local after-inert depth is
`2*s` because both determinants are units and there are no agreements. -/
theorem mixed_local_ledger {s : ℕ} (hs : 0<s) :
    ∃ g : Grid P,
      (∀ i j, g i j^3=mixedValues ((31:P)^s) ((31:P)^3) i j) ∧
      (rawD (fun i j => g i j^3)).valuation=3 ∧
      (∏ i,∏ j,g i j).valuation=1 ∧
      (axialProduct (fun i j => g i j^3)).valuation=2*s ∧
      PadicInt.toZMod (Matrix.of g).det=25 ∧
      PadicInt.toZMod (minor g)=27 ∧
      (∀ i j k, j≠k → PadicInt.toZMod (g i j)≠PadicInt.toZMod (g i k)) ∧
      (∀ i j k, i≠k → PadicInt.toZMod (g i j)≠PadicInt.toZMod (g k j)) ∧
      (axialProduct (fun i j => g i j^3)).valuation-
        (Matrix.of g).det.valuation-(minor g).valuation=2*s := by
  obtain ⟨g,gc,gr,g12⟩ := mixed_lift hs
  have eq : (fun i j => g i j^3)=mixedValues ((31:P)^s) ((31:P)^3) :=
    funext fun i => funext (gc i)
  have vals (i j : I) : g i j≠0 ∧ (g i j).valuation=if (i,j)=(1,2) then 1 else 0 := by
    by_cases h : (i,j)=(1,2)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [g12,if_pos rfl]
      exact ⟨by norm_num,PadicInt.valuation_p (p:=31)⟩
    · rw [if_neg h]
      apply unit_val
      rw [gr]
      exact fun he => h ((seed_zero i j).mp he)
  have hd : PadicInt.toZMod (Matrix.of g).det=25 := by
    simpa only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,gr]
      using seed_determinants.1
  have hk : PadicInt.toZMod (minor g)=27 := by
    simpa only [minor,m,map_add,map_sub,map_mul,gr] using seed_determinants.2
  refine ⟨g,gc,?_,?_,?_,hd,hk,?_,?_,?_⟩
  · rw [eq]; exact (mixed_depths hs).1
  · rw [prod_depth _ _ (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => (vals i j).1)]
    simp_rw [prod_depth _ _ (fun j _ => (vals _ j).1),(vals _ _).2]
    decide
  · rw [eq]; exact (mixed_depths hs).2
  · intro i j k ne
    simpa only [gr] using seed_agreements.1 i j k ne
  · intro i j k ne
    simpa only [gr] using seed_agreements.2 i j k ne
  · have vd := (unit_val (x:=(Matrix.of g).det) (by rw [hd]; decide)).2
    have vk := (unit_val (x:=minor g) (by rw [hk]; decide)).2
    rw [eq,(mixed_depths hs).2,vd,vk,Nat.sub_zero,Nat.sub_zero]

end Local

#print axioms map_rawD
#print axioms row_constant_rawD
#print axioms fourier_rawD_residue
#print axioms constant_cube_congruence
#print axioms common_gap_raw_gcd
#print axioms sorted_common_gap_raw_gcd
#print axioms common_gap_units
#print axioms additive_reading_square
#print axioms normalized_zero_trace_chart
#print axioms zero_trace_gap_product
#print axioms zero_chart_gap_product
#print axioms zero_chart_single_nonunit
#print axioms mixed_rawD
#print axioms mixed_axialProduct
#print axioms mixed_depths
#print axioms mixed_lift
#print axioms mixed_local_ledger

end OMA.SemiMagicCubes.WholeSquareHeronCofactorSupport
