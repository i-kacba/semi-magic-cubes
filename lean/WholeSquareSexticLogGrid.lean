import WholeSquareSexticLogRank
import WholeSquareTransversalWidths

/-! A rank bound for one sextic forces the exact overlap to be one. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticLogGrid

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareSexticCrossOverlap (overlap)
open WholeSquareSexticLogSeries (radius mem_disk)
open WholeSquareSexticLogBranch (plus_root_unique reciprocalCoeff reciprocalCoeff_zero)
open WholeSquareSexticLogRank (FormalLogIdentification rank_at_least_two)

def reciprocal {g : Grid ℤ} (L : Line g) (i a b c : I) : ℚ :=
  root g L.d i c / (root g L.d i a * root g L.d i b)

def gap {g : Grid ℤ} (L : Line g) (a b : I) : ℤ := L.a b ^ 3 - L.a a ^ 3

section Local

variable {p : ℕ} [hp : Fact p.Prime]

private theorem den_valuation {x : ℚ} (pd : p∣x.den) :
    padicValRat p x = -(x.den.factorization p : ℤ) := by
  have pos := hp.out.factorization_pos_of_dvd x.den_ne_zero pd
  have e := SlopeExcessScale.den_order (p:=p) x
  omega

private theorem pole_data {x y z : ℚ_[p]} (large : 1<‖x‖) (nx : ‖y‖=‖x‖) (ny : ‖z‖=‖x‖)
    (h k : ℤ_[p]) (hy : y^3=x^3+(h:ℚ_[p])) (hz : z^3=x^3+(k:ℚ_[p])) :
    let s := z/(x*y)
    let T := x^3*s^3
    s≠0 ∧ ‖s‖<1 ∧ ‖T-1‖<1 ∧
      T^2+((h:ℚ_[p])*s^3-1)*T-(k:ℚ_[p])*s^3=0 := by
  have xp : 0<‖x‖ := zero_lt_one.trans large
  have xn := norm_pos_iff.mp xp
  have yn : y≠0 := norm_pos_iff.mp (by rw [nx]; exact xp)
  have zn : z≠0 := norm_pos_iff.mp (by rw [ny]; exact xp)
  let s := z/(x*y)
  have sn : s≠0 := div_ne_zero zn (mul_ne_zero xn yn)
  have small : ‖s‖<1 := by
    dsimp [s]
    rw [norm_div,norm_mul,nx,ny,div_lt_iff₀ (mul_pos xp xp),one_mul]
    exact lt_mul_of_one_lt_right xp large
  have T : x^3*s^3=z^3/y^3 := by
    dsimp [s]
    rw [div_pow,mul_pow]
    field_simp [xn,yn]
  have sub : x^3*s^3-1=((k-h : ℤ_[p]):ℚ_[p])/y^3 := by
    rw [T, PadicInt.coe_sub]
    field_simp [yn]
    linear_combination hz-hy
  refine ⟨sn,small,?_ ,?_⟩
  · rw [sub,norm_div,norm_pow,nx]
    have big := one_lt_pow₀ large (by decide : (3:ℕ)≠0)
    exact (div_lt_one (zero_lt_one.trans big)).mpr ((PadicInt.norm_le_one (k-h)).trans_lt big)
  · let u := x*y/z
    have e : x^3*(x^3+(h:ℚ_[p])) = u^3*(x^3+(k:ℚ_[p])) := by
      rw [←hy,←hz]
      dsimp [u]
      rw [div_pow,mul_pow]
      field_simp [zn]
    have chart := (WholeSquareShiftDisk.plus_chart (div_ne_zero (mul_ne_zero xn yn) zn) e).1
    have rev : 1/u=s := by dsimp [u,s]; field_simp [xn,yn,zn]
    dsimp only [u] at rev
    simpa only [u,rev] using chart

variable {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)

include hg

private theorem full_pole {i a b c : I} (pd : p ∣ width g L.d i) :
    let f (j : I) := (root g L.d i j : ℚ_[p])
    let s := (reciprocal L i a b c : ℚ_[p])
    let T := f a^3*s^3
    s≠0 ∧ ‖s‖<1 ∧ ‖T-1‖<1 ∧
      T^2+((gap L a b:ℚ_[p])*s^3-1)*T-(gap L a c:ℚ_[p])*s^3=0 := by
  let f (j : I) := (root g L.d i j : ℚ_[p])
  have pos (j : I) : 0 < root g L.d i j :=
    div_pos (by exact_mod_cast hg.2.1 i j) (by exact_mod_cast L.pos)
  have profile (j : I) : ‖f j‖ = (p : ℝ)^((width g L.d i).factorization p : ℤ) := by
    have d := same_width hg L i j
    have val := den_valuation (p:=p) (d ▸ pd : p ∣ (root g L.d i j).den)
    rw [d] at val
    have nn : f j≠0 := by
      dsimp only [f]
      exact_mod_cast (pos j).ne'
    rw [Padic.norm_eq_zpow_neg_valuation nn]
    dsimp only [f]
    rw [Padic.valuation_ratCast,val,neg_neg]
  have large : 1<‖f a‖ := by
    rw [profile]
    apply one_lt_zpow₀ (by exact_mod_cast hp.out.one_lt)
    exact_mod_cast hp.out.factorization_pos_of_dvd (root g L.d i 0).den_ne_zero pd
  have eq (j : I) : f j^3=f a^3+(gap L a j:ℚ_[p]) := by
    have cg (j : I) := congrArg (fun q : ℚ => (q:ℚ_[p])) (cubed_gap hg L i j)
    simp only [Rat.cast_sub,Rat.cast_pow,Rat.cast_intCast,Int.cast_sub,Int.cast_pow] at cg
    unfold gap
    dsimp only [f]
    push_cast
    linear_combination cg j-cg a
  simpa only [reciprocal,Rat.cast_div,Rat.cast_mul,PadicInt.coe_intCast,f] using
    pole_data large ((profile b).trans (profile a).symm) ((profile c).trans (profile a).symm)
      (gap L a b) (gap L a c) (eq b) (eq c)

/-- Any prime dividing the exact overlap puts both unmarked rows at
distinct parameters of the same plus disk, in every signed chart. -/
theorem overlap_disk {a b c : I} (pd : p∣overlap L) :
    let s := (reciprocal L (leftCol L.r) a b c : ℚ_[p])
    let t := (reciprocal L (rightCol L.r) a b c : ℚ_[p])
    ‖s‖≤radius p ∧ ‖t‖≤radius p ∧ s≠0 ∧ t≠0 ∧ s≠t := by
  let l := leftCol L.r
  let r := rightCol L.r
  let s := (reciprocal L l a b c : ℚ_[p])
  let t := (reciprocal L r a b c : ℚ_[p])
  let x := (root g L.d l a : ℚ_[p])
  let y := (root g L.d r a : ℚ_[p])
  have dl : p∣width g L.d l := pd.trans (Nat.gcd_dvd_left _ _)
  have dr : p∣width g L.d r := pd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨sn,sl,S1,Se⟩ := full_pole (p:=p) hg L (a:=a) (b:=b) (c:=c) dl
  obtain ⟨tn,tl,T1,Te⟩ := full_pole (p:=p) hg L (a:=a) (b:=b) (c:=c) dr
  change s≠0 at sn
  change t≠0 at tn
  change ‖s‖<1 at sl
  change ‖t‖<1 at tl
  refine ⟨(mem_disk s).mp sl,(mem_disk t).mp tl,sn,tn,?_⟩
  intro st
  change s=t at st
  change ‖x^3*s^3-1‖<1 at S1
  change ‖y^3*t^3-1‖<1 at T1
  change (x^3*s^3)^2+((gap L a b:ℚ_[p])*s^3-1)*(x^3*s^3)-(gap L a c:ℚ_[p])*s^3=0 at Se
  change (y^3*t^3)^2+((gap L a b:ℚ_[p])*t^3-1)*(y^3*t^3)-(gap L a c:ℚ_[p])*t^3=0 at Te
  rw [←st] at T1 Te
  have w : ‖s^3‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) sl (by decide)
  have same := plus_root_unique (gap L a b) (gap L a c) w S1 T1
    (by simpa only [PadicInt.coe_intCast] using Se) (by simpa only [PadicInt.coe_intCast] using Te)
  have eq : x^3=y^3 := mul_right_cancel₀ (pow_ne_zero _ sn) same
  have castEq : (root g L.d l a)^3=(root g L.d r a)^3 := by
    apply Rat.cast_injective (α:=ℚ_[p])
    simpa only [Rat.cast_pow,x,y] using eq
  have indices (i : I) : leftCol i<rightCol i := by fin_cases i <;> decide
  have order : l<r := indices L.r
  have qlt : root g L.d l a < root g L.d r a :=
    div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.2.1 a order) (by exact_mod_cast L.pos)
  exact ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) qlt).ne castEq

end Local

/-- At each prime of the exact overlap, identify the two conjugate formal
logarithms for the specified model and its two marked Abel classes. -/
def MarkedLogIdentification {g : Grid ℤ} (L : Line g) (a b c : I)
    {J : Type*} [AddCommGroup J] (P Q : J) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p∣overlap L →
    letI : Fact p.Prime := ⟨hp⟩
    Nonempty (FormalLogIdentification (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])) P Q
      (reciprocalCoeff (gap L a b) (gap L a c))
      (reciprocal L (leftCol L.r) a b c : ℚ_[p])
      (reciprocal L (rightCol L.r) a b c : ℚ_[p]))

theorem overlap_one_of_rank {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) {a b c : I}
    {J : Type*} [AddCommGroup J] {P Q : J} (logs : MarkedLogIdentification L a b c P Q)
    (rank : Module.rank ℤ J ≤ 1) : overlap L=1 := by
  by_contra e
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd e
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨id⟩ := logs p hp pd
  obtain ⟨hs,ht,sn,tn,st⟩ := overlap_disk (a:=a) (b:=b) (c:=c) hg L pd
  have two := rank_at_least_two id (reciprocalCoeff_zero _ _) hs ht sn tn st
  exact (not_le_of_gt (by norm_num : (1 : Cardinal) < 2)) (two.trans rank)

theorem transversal_shared_one {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) {a b c : I}
    {J : Type*} [AddCommGroup J] {P Q : J}
    (logs : MarkedLogIdentification (WholeSquareAdaptiveLineRadical.rowLine hg i) a b c P Q)
    (rank : Module.rank ℤ J ≤ 1) :
    WholeSquareTransversalWidths.shared hg i=1 :=
  overlap_one_of_rank hg _ logs rank

theorem transversal_of_rank {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (i : I) (σ : Equiv.Perm I) {a b c : I}
    {J : Type*} [AddCommGroup J] {P Q : J}
    (logs : MarkedLogIdentification (WholeSquareAdaptiveLineRadical.rowLine hg i) a b c P Q)
    (rank : Module.rank ℤ J ≤ 1) :
    WholeSquareTransversalWidths.normalized g σ =
      ((∏ j ∈ Finset.univ.erase i, (WholeSquareTransversalWidths.shared hg j : ℤ)) *
        ∏ j, (WholeSquareTransversalWidths.shared (AxialSearch.transpose_grid hg) j : ℤ)) *
      ∏ j, (WholeSquarePhysicalScale.crossGcd g j (σ j) : ℤ) := by
  have drop := Finset.mul_prod_erase Finset.univ
    (fun j => (WholeSquareTransversalWidths.shared hg j : ℤ)) (Finset.mem_univ i)
  rw [transversal_shared_one hg i logs rank,Nat.cast_one,one_mul] at drop
  rw [WholeSquareTransversalWidths.transversal_exact hg prim σ]
  unfold WholeSquareTransversalWidths.sharedProduct
  rw [←drop]

#print axioms overlap_disk
#print axioms overlap_one_of_rank
#print axioms transversal_shared_one
#print axioms transversal_of_rank

end OMA.SemiMagicCubes.WholeSquareSexticLogGrid
