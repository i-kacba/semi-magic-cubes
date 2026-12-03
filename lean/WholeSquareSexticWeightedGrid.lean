import WholeSquareSexticWeightedProfile
import WholeSquareAdaptiveLineRadical
import WholeSquareSexticPrivateCredit

/-! The weighted mixed-minor factor on the actual six sextic overlaps. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticWeightedGrid

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight WholeSquareMixedMinor
open WholeSquareSexticWeightedLocal WholeSquareSexticWeightedProfile WholeSquareSexticCrossOverlap
open WholeSquareCanonicalFibres (content)
open scoped Classical

abbrev Axis := Sum I I

def atAxis (g : Grid ℤ) : Axis → Grid ℤ := Sum.elim (fun _ => g) (fun _ i j => g j i)
def index : Axis → I := Sum.elim id id

theorem sortedAxis {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : SortedRootGrid (atAxis g a) := by
  cases a with
  | inl i => exact hg
  | inr j => exact AxialSearch.transpose_grid hg

theorem primitiveAxis {g : Grid ℤ} (prim : PrimitiveRoots.Primitive g) (a : Axis) :
    PrimitiveRoots.Primitive (atAxis g a) := by
  cases a with
  | inl i => exact prim
  | inr j => exact fun p hp d => prim p hp (fun i j => d j i)

def lineAt {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : Line (atAxis g a) :=
  WholeSquareAdaptiveLineRadical.rowLine (sortedAxis hg a) (index a)

def shared {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : ℕ := overlap (lineAt hg a)

def sharedProduct {g : Grid ℤ} (hg : SortedRootGrid g) : ℕ := ∏ a : Axis, shared hg a

theorem shared_pos {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : 0<shared hg a :=
  Nat.gcd_pos_of_pos_left _ (root _ _ _ 0).den_pos

theorem sharedProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<sharedProduct hg :=
  Finset.prod_pos fun i _ => shared_pos hg i

theorem shared_coprime {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) : Pairwise fun a b => (shared hg a).Coprime (shared hg b) := by
  intro a b ne
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      exact WholeSquareSexticMixedCredit.same_axis_overlap_coprime
        (lineAt hg (.inl i)) (lineAt hg (.inl j)) (fun h => ne (congrArg Sum.inl h))
    | inr j =>
      exact WholeSquareSexticMixedCredit.transverse_overlap_coprime hg prim
        (lineAt hg (.inl i)) (lineAt hg (.inr j))
  | inr i =>
    cases b with
    | inl j =>
      exact (WholeSquareSexticMixedCredit.transverse_overlap_coprime hg prim
        (lineAt hg (.inl j)) (lineAt hg (.inr i))).symm
    | inr j =>
      exact WholeSquareSexticMixedCredit.same_axis_overlap_coprime
        (lineAt hg (.inr i)) (lineAt hg (.inr j)) (fun h => ne (congrArg Sum.inr h))

theorem sharedProduct_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) :
    ∃ a : Axis, p∣shared hg a ∧ (shared hg a).factorization p=(sharedProduct hg).factorization p := by
  classical
  have d : 0<(sharedProduct hg).factorization p := hp.factorization_pos_of_dvd (sharedProduct_pos hg).ne' pd
  have eq : (sharedProduct hg).factorization p=∑ a : Axis, (shared hg a).factorization p := by
    unfold sharedProduct
    rw [Nat.factorization_prod fun a _ => (shared_pos hg a).ne',Finsupp.finsetSum_apply]
  obtain ⟨a,ad⟩ : ∃ a : Axis,p∣shared hg a := by
    by_contra! h
    have ez (a : Axis) : (shared hg a).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd (h a)
    simp [eq,ez] at d
  refine ⟨a,ad,?_⟩
  rw [eq,Finset.sum_eq_single a]
  · intro j _ ja
    apply Nat.factorization_eq_zero_of_not_dvd
    intro jd
    have gg := Nat.dvd_gcd jd ad
    rw [(shared_coprime hg prim ja).gcd_eq_one] at gg
    exact hp.not_dvd_one gg
  · simp

theorem content_pos {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    0<content g := by
  exact_mod_cast (WholeSquareCanonicalFibres.computed_budget ⟨hg,prim⟩).1

private theorem content_axis {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (a : Axis) : content (atAxis g a)=content g := by
  cases a with
  | inl r => rfl
  | inr c =>
    let t := fun i j => g j i
    change content t=content g
    rw [←WholeSquareCyclicContent.product_eq_content hg prim,
      ←WholeSquareCyclicContent.product_eq_content (g:=t) (sortedAxis hg (.inr c))
        (primitiveAxis prim (.inr c))]
    exact mul_comm _ _

structure Active (g : Grid ℤ) (hg : SortedRootGrid g) (p : ℕ) where
  loc : Axis
  divides : p ∣ shared hg loc
  depth : (shared hg loc).factorization p=(sharedProduct hg).factorization p
  profile : Profile (atAxis g loc) p (index loc) ((sharedProduct hg).factorization p) ((content g).factorization p)

noncomputable def active {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) : Active g hg p := by
  classical
  let a := Classical.choose (sharedProduct_depth hg prim hp pd)
  have h := Classical.choose_spec (sharedProduct_depth hg prim hp pd)
  have hh := exists_profile (sortedAxis hg a) (primitiveAxis prim a) (lineAt hg a) hp h.1
  change Nonempty (Profile (atAxis g a) p (index a) ((shared hg a).factorization p)
    ((content (atAxis g a)).factorization p)) at hh
  rw [h.2,content_axis hg prim a] at hh
  exact ⟨a,h.1,h.2,Classical.choice hh⟩

noncomputable def supportedPart (n : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact (n.factorization.filter P).prod (· ^ ·)

private theorem supportedPart_le (n : ℕ) (P : ℕ → Prop) :
    n.factorization.filter P ≤ n.factorization := by
  intro q
  rw [Finsupp.filter_apply]
  split <;> simp

theorem supportedPart_depth (n : ℕ) (P : ℕ → Prop) (p : ℕ) :
    (supportedPart n P).factorization p = if P p then n.factorization p else 0 := by
  classical
  unfold supportedPart
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (supportedPart_le n P),
    Finsupp.filter_apply]

theorem supportedPart_pos (n : ℕ) (P : ℕ → Prop) : 0<supportedPart n P := by
  classical
  unfold supportedPart Finsupp.prod
  apply Finset.prod_pos
  intro p h
  have hm : p∈n.primeFactors := Finsupp.support_mono (supportedPart_le n P) h
  exact pow_pos (Nat.prime_of_mem_primeFactors hm).pos _

theorem supportedPart_dvd (n : ℕ) (P : ℕ → Prop) : supportedPart n P ∣ n :=
  Nat.prod_pow_dvd_of_le_factorization (supportedPart_le n P)

def ordinary {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (p : ℕ) : Prop :=
  ∃ (hp : p.Prime) (pd : p∣sharedProduct hg),
    p%3≠1 ∨ flat p (active hg prim hp pd).profile.a ∧ flat p (active hg prim hp pd).profile.b

def onePower {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (p : ℕ) : Prop :=
  ∃ (hp : p.Prime) (pd : p∣sharedProduct hg), p%3=1 ∧
    (flat p (active hg prim hp pd).profile.a ∨ flat p (active hg prim hp pd).profile.b ∨
      ∀ j l, agrees p (active hg prim hp pd).profile.a (active hg prim hp pd).profile.b j l)

noncomputable def ordinaryPart {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :=
  supportedPart (sharedProduct hg) (ordinary hg prim)

noncomputable def onePowerPart {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :=
  supportedPart (sharedProduct hg) (fun p => ¬ ordinary hg prim p ∧ onePower hg prim p)

noncomputable def ordinaryStrip {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :=
  supportedPart (content g) (ordinary hg prim)

theorem minor_axis (g : Grid ℤ) (a : Axis) : minor (atAxis g a)=minor g := by
  cases a with
  | inl i => rfl
  | inr j => exact minor_flip g

/-- All six overlap factors and every private strip depth are assigned
prime by prime on the same mixed minor. -/
theorem weighted_divides {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (ordinaryPart hg prim:ℤ)^4*(onePowerPart hg prim:ℤ)*(content g:ℤ)*
      (ordinaryStrip hg prim:ℤ) ∣ 3*minor g := by
  classical
  let O := ordinaryPart hg prim
  let B := onePowerPart hg prim
  let W := content g
  let F := ordinaryStrip hg prim
  let n := O^4*B*W*F
  have op : 0<O := supportedPart_pos _ _
  have bp : 0<B := supportedPart_pos _ _
  have fp : 0<F := supportedPart_pos _ _
  have wp : 0<W := content_pos hg prim
  have np : 0<n := by dsimp [n]; positivity
  have nz : 3*minor g≠0 := (mul_pos (by decide : (0:ℤ)<3) (minor_pos_int hg)).ne'
  have dd : n ∣ (3*minor g).natAbs := by
    apply (Nat.factorization_prime_le_iff_dvd np.ne' (Int.natAbs_ne_zero.mpr nz)).mp
    intro p hp
    have de : n.factorization p=4*O.factorization p+B.factorization p+W.factorization p+F.factorization p := by
      unfold n
      simp only [Nat.factorization_mul (by positivity : 0 < O^4*B*W).ne' fp.ne',
        Nat.factorization_mul (by positivity : 0 < O^4*B).ne' wp.ne',
        Nat.factorization_mul (pow_pos op 4).ne' bp.ne',Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    rw [de]
    dsimp only [O,B,W,F,ordinaryPart,onePowerPart,ordinaryStrip]
    simp only [supportedPart_depth]
    by_cases h : ordinary hg prim p
    · simp [h]
      obtain ⟨hp',pd,case⟩ := h
      let a := active hg prim hp' pd
      have k := hp'.factorization_pos_of_dvd (sharedProduct_pos hg).ne' pd
      have split : p%3≠1 ∨ p≠3 ∧ flat p a.profile.a ∧ flat p a.profile.b := by
        rcases case with ns | fs
        · exact Or.inl ns
        · by_cases ns : p%3≠1
          · exact Or.inl ns
          · exact Or.inr ⟨by omega,fs⟩
      have H := ordinary_credit (sortedAxis hg a.loc) hp' k a.profile split
      rw [minor_axis] at H
      have l := (power_iff hp nz).mp H
      omega
    · by_cases hb : onePower hg prim p
      · simp [h,hb]
        obtain ⟨hp',pd,sp,case⟩ := hb
        let a := active hg prim hp' pd
        have d := one_power_credit (sortedAxis hg a.loc) hp' (by omega) a.profile case
        rw [minor_axis] at d
        exact (power_iff hp nz).mp (d.trans (dvd_mul_left _ _))
      · simp [h,hb]
        have hW : (W:ℤ) ∣ 3*minor g := (strips_dvd_minor hg prim).trans (dvd_mul_left _ _)
        exact (Nat.factorization_prime_le_iff_dvd wp.ne' (Int.natAbs_ne_zero.mpr nz)).mpr
          (Int.ofNat_dvd_left.mp hW) p hp
  have st : (n:ℤ) ∣ 3*minor g := Int.ofNat_dvd_left.mpr dd
  simpa only [n,Nat.cast_mul,Nat.cast_pow,O,B,W,F] using st

theorem weighted_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    4*((ordinaryPart hg prim:ℤ)^4*(onePowerPart hg prim:ℤ)*(content g:ℤ)*
      (ordinaryStrip hg prim:ℤ)) < 3*g 2 2^2 := by
  have d := Int.le_of_dvd (mul_pos (by decide : (0:ℤ)<3) (minor_pos_int hg)) (weighted_divides hg prim)
  have h := WholeSquareSexticMixedCredit.minor_height hg
  omega

#print axioms sharedProduct_depth
#print axioms active
#print axioms supportedPart_depth
#print axioms weighted_divides
#print axioms weighted_height

end OMA.SemiMagicCubes.WholeSquareSexticWeightedGrid
