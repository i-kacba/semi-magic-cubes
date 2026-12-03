import WholeSquareSpectralCubicBudget
import WholeSquareSpectralOneDirection

/-! Finite cubic representatives for the spectral one-direction reduction. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralOneDirectionSupport

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection
open WholeSquareSpectralCubicBudget
open WholeSquareSpectralDenominator (first second parameter)
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

noncomputable def representative (S : Finset ℕ) (r : S → Fin 3) : ℚ :=
  ((∏ p ∈ S.attach, p.val ^ (r p).val : ℕ) : ℚ)

def cubeMenu (S : Finset ℕ) : Set ℚ := Set.range (representative S)

theorem finite_cubeMenu (S : Finset ℕ) : (cubeMenu S).Finite :=
  Set.finite_range _

theorem cubeMenu_nonzero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {D : ℚ} (hD : D ∈ cubeMenu S) : D ≠ 0 := by
  obtain ⟨r,rfl⟩ := hD
  unfold representative
  have nz : (∏ p ∈ S.attach, p.val ^ (r p).val : ℕ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (hS _ p.property).ne_zero)
  exact_mod_cast nz

theorem cube_representative {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (outside : ∀ p, p ∉ S → 3 ∣ n.factorization p) :
    ∃ D ∈ cubeMenu S, ∃ t : ℚ, t ≠ 0 ∧ (n : ℚ)=D*t^3 := by
  classical
  let r : S → Fin 3 := fun p => ⟨n.factorization p.val % 3, Nat.mod_lt _ (by decide)⟩
  let P := n.primeFactors
  let t : ℕ := ∏ p ∈ P, p^(n.factorization p / 3)
  have tn : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have rem : ∏ p ∈ P, p^(n.factorization p % 3) =
      ∏ p ∈ S, p^(n.factorization p % 3) := by
    calc
      _ = ∏ p ∈ P ∪ S, p^(n.factorization p % 3) := by
        apply Finset.prod_subset Finset.subset_union_left
        intro p _ hp
        have hz : n.factorization p = 0 := by
          simpa [P, ← Nat.support_factorization, Finsupp.mem_support_iff] using hp
        simp [hz]
      _ = _ := by
        symm
        apply Finset.prod_subset Finset.subset_union_right
        intro p _ hp
        simp [Nat.mod_eq_zero_of_dvd (outside p hp)]
  have split : n = (∏ p ∈ S, p^(n.factorization p % 3))*t^3 := by
    calc
      n = ∏ p ∈ P, p^(n.factorization p) := by
        simpa [P, Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hn).symm
      _ = ∏ p ∈ P, p^(n.factorization p % 3)*(p^(n.factorization p / 3))^3 := by
        apply Finset.prod_congr rfl
        intro p _
        rw [← pow_mul, ← pow_add, mul_comm (n.factorization p / 3) 3,
          Nat.mod_add_div]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow, rem]
  refine ⟨representative S r, ⟨r,rfl⟩, (t : ℚ), by exact_mod_cast tn, ?_⟩
  have rep : representative S r = ((∏ p ∈ S, p^(n.factorization p % 3) : ℕ) : ℚ) := by
    exact congrArg (fun n : ℕ => (n : ℚ))
      (Finset.prod_attach S (fun p : ℕ => p^(n.factorization p % 3)))
  rw [rep]
  exact_mod_cast split

def directionPrimes (β : Triple) : Finset ℕ :=
  Finset.univ.biUnion fun ij : I × I =>
    ((β ij.1-β ij.2).num.natAbs * (β ij.1-β ij.2).den).primeFactors

def allPrimes (B : Finset Triple) (S : Finset ℕ) : Finset ℕ :=
  S ∪ B.biUnion directionPrimes

theorem prime_allPrimes {B : Finset Triple} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ p ∈ allPrimes B S, p.Prime := by
  intro p hp
  simp only [allPrimes, Finset.mem_union, Finset.mem_biUnion] at hp
  rcases hp with hs | ⟨β,_,hβ⟩
  · exact hS p hs
  · obtain ⟨ij,_,hp⟩ := Finset.mem_biUnion.mp hβ
    exact Nat.prime_of_mem_primeFactors hp

theorem direction_unit {p : ℕ} [hp : Fact p.Prime] {β : Triple}
    (outside : p ∉ directionPrimes β) {i j : I} (ne : β i ≠ β j) :
    padicValRat p (β i-β j)=0 := by
  let q := β i-β j
  have qn : q ≠ 0 := sub_ne_zero.mpr ne
  have nz : q.num.natAbs * q.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr qn)) q.den_nz
  have np : ¬ p ∣ q.num.natAbs * q.den := by
    intro d
    apply outside
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Nat.mem_primeFactors.mpr ⟨hp.out,d,nz⟩⟩
  have nnum : ¬ (p : ℤ) ∣ q.num := fun d => np (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp d) _)
  have nden : ¬ p ∣ q.den := fun d => np (dvd_mul_of_dvd_right d _)
  change padicValRat p q=0
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd nnum, padicValNat.eq_zero_of_not_dvd nden]
  rfl

private theorem int_unit {p : ℕ} [Fact p.Prime] {x : ℤ} (hn : x ≠ 0) :
    padicValRat p (x : ℚ)=0 ↔ (x : ZMod p) ≠ 0 := by
  rw [padicValRat.of_int]
  constructor
  · intro v hz
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz
    rcases (padicValInt_dvd_iff (p := p) 1 x).mp (by simpa using d) with zero | depth
    · exact hn zero
    · omega
  · intro hz
    have nd := mt (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hz
    simp [padicValInt.eq_zero_of_not_dvd nd]

private theorem int_nonneg {p : ℕ} {x : ℤ} : 0 ≤ padicValRat p (x : ℚ) := by
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private theorem scale_dvd {p : ℕ} [Fact p.Prime] (h : ℕ) {x : ℤ}
    (hx : x=0 ∨ h ≤ padicValRat p (x : ℚ)) : (p : ℤ)^h ∣ x := by
  apply (padicValInt_dvd_iff (p := p) h x).mpr
  rcases hx with rfl | le
  · exact Or.inl rfl
  · rw [padicValRat.of_int] at le
    exact Or.inr (by exact_mod_cast le)

private theorem prime_scale_depth {p : ℕ} [hp : Fact p.Prime] (h : ℕ) :
    padicValRat p ((p : ℚ)^h)=h := by
  rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]

private theorem scaled_depth_of {p : ℕ} [hp : Fact p.Prime] {x : ℤ} (h : ℕ) (hn : x ≠ 0) :
    padicValRat p (((p : ℤ)^h*x : ℤ) : ℚ) = h + padicValRat p (x : ℚ) := by
  push_cast
  rw [padicValRat.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
    (by exact_mod_cast hn), prime_scale_depth]

private theorem gap_depth_iff {p : ℕ} [hp : Fact p.Prime] {a b u v : ℤ} {h : ℕ}
    (eq : a-b=(p : ℤ)^h*(u-v)) (ne : a ≠ b) :
    padicValRat p ((a-b : ℤ) : ℚ)=h ↔ (u : ZMod p) ≠ (v : ZMod p) := by
  have uv : u-v ≠ 0 := by
    intro zero
    exact (sub_ne_zero.mpr ne) (by simp [eq, zero])
  rw [eq, scaled_depth_of h uv]
  have red : padicValRat p ((u-v : ℤ) : ℚ)=0 ↔ (u : ZMod p) ≠ (v : ZMod p) := by
    rw [← sub_ne_zero,← Int.cast_sub]
    exact int_unit uv
  constructor
  · intro equality
    exact red.mp (by omega)
  · intro residue
    rw [red.mpr residue,add_zero]

private theorem zero_mod_of_pos {p : ℕ} [Fact p.Prime] {x : ℤ}
    (h : 0 < padicValRat p (x : ℚ)) : (x : ZMod p)=0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr
  simpa using scale_dvd (p := p) 1 (Or.inr (by omega : (1:ℤ) ≤ padicValRat p (x:ℚ)))

def cubeInt (A : I → ℤ) (i : I) := (A i)^3

def vandermonde {R : Type*} [CommRing R] (A : I → R) : R :=
  (A 1-A 0)*(A 2-A 0)*(A 2-A 1)

def vandermondeRatio (g : Grid ℤ) : ℚ :=
  vandermonde (cubes (roots g false))/vandermonde (cubes (roots g true))

private theorem vandermonde_permute_sq {R : Type*} [CommRing R] (A : I → R)
    (f : Equiv.Perm I) : vandermonde (fun i => A (f i))^2=vandermonde A^2 := by
  have cover : ∀ i j k : I, i≠j → i≠k → j≠k →
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by decide
  rcases cover (f 0) (f 1) (f 2) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) with h|h|h|h|h|h
  all_goals simp only [vandermonde,h.1,h.2.1,h.2.2] <;> ring

private theorem matched_reduction {F : Type*} [Field F] {a b : I → F}
    (inj : Function.Injective a) (eval : ∀ i, (a i-b 0)*(a i-b 1)*(a i-b 2)=0) :
    ∃ f : Equiv.Perm I, ∀ i, a i=b (f i) := by
  have exists_match (i : I) : ∃ k : I, a i=b k := by
    rcases mul_eq_zero.mp (eval i) with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact ⟨0,sub_eq_zero.mp h⟩
      · exact ⟨1,sub_eq_zero.mp h⟩
    · exact ⟨2,sub_eq_zero.mp h⟩
  choose f hf using exists_match
  have fi : Function.Injective f := by
    intro i j e
    apply inj
    rw [hf i,hf j,e]
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi),hf⟩

def evaluates (A B : I → ℤ) (J : ℤ) : Prop :=
  ∀ i, (cubeInt B i-cubeInt A 0)*(cubeInt B i-cubeInt A 1)*
    (cubeInt B i-cubeInt A 2)=J*cubeInt B i

/-- A nonzero cubic digit at a primitive prime transfers a reference
triple of equal gap depths to both triples. -/
theorem deep_vandermonde_of_cubic_digit {p : ℕ} [hp : Fact p.Prime] {A B : I → ℤ} {J : ℤ} {h : ℕ}
    (nzB : ∀ i, B i ≠ 0) (disjoint : ∀ i j, cubeInt B i ≠ cubeInt A j)
    (primitive : (∃ i, (A i : ZMod p) ≠ 0) ∨ ∃ i, (B i : ZMod p) ≠ 0)
    (aEval : evaluates A B J) (bEval : evaluates B A (-J))
    (ref : ∀ i j, i ≠ j → cubeInt A i ≠ cubeInt A j ∧
      padicValRat p ((cubeInt A i-cubeInt A j : ℤ) : ℚ)=h)
    (digit : ¬ 3 ∣ padicValRat p (J : ℚ)) :
    3*(h : ℤ) < padicValRat p (J : ℚ) ∧
    (∀ i j, i ≠ j → cubeInt B i ≠ cubeInt B j ∧
      padicValRat p ((cubeInt B i-cubeInt B j : ℤ) : ℚ)=h) ∧
    ∃ a b : ℤ, vandermonde (cubeInt A)=(p:ℤ)^(3*h)*a ∧
      vandermonde (cubeInt B)=(p:ℤ)^(3*h)*b ∧
      (a : ZMod p) ≠ 0 ∧ (b : ZMod p) ≠ 0 ∧ (a : ZMod p)^2=(b : ZMod p)^2 := by
  have jpos : 0 < padicValRat p (J : ℚ) := by
    have nn := int_nonneg (p := p) (x := J)
    by_contra! h
    have e : padicValRat p (J : ℚ)=0 := le_antisymm h nn
    exact digit (by rw [e]; exact dvd_zero 3)
  have jnz : J ≠ 0 := by rintro rfl; simp at jpos
  let c := cubeInt A 0
  have offset (i : I) : cubeInt A i-c=0 ∨
      (h : ℤ) ≤ padicValRat p ((cubeInt A i-c : ℤ) : ℚ) := by
    by_cases eq : i=0
    · exact Or.inl (by simp [eq,c])
    · exact Or.inr (ref i 0 eq).2.ge
  have units (hc : 0 < h) (i : I) : padicValRat p (B i : ℚ)=0 := by
    have same (r : I) : (A r : ZMod p)^3=(c : ZMod p) := by
      have hd : ((cubeInt A r-c : ℤ) : ZMod p)=0 := by
        rcases offset r with hz | hy
        · simp [hz]
        · exact zero_mod_of_pos (by omega)
      push_cast [cubeInt] at hd
      exact sub_eq_zero.mp hd
    have unitCenter : (c : ZMod p) ≠ 0 ∨ ∃ r, (B r : ZMod p) ≠ 0 := by
      rcases primitive with ⟨r, hr⟩ | he
      · exact Or.inl (same r ▸ pow_ne_zero 3 hr)
      · exact Or.inr he
    have zeros (r : I) : ((B r : ZMod p)^3-(c : ZMod p))^3=0 := by
      have red := congrArg (Int.castRingHom (ZMod p)) (aEval r)
      change ((_:ℤ):ZMod p)=((_:ℤ):ZMod p) at red
      push_cast [cubeInt] at red
      rw [same 0, same 1, same 2, zero_mod_of_pos jpos, zero_mul] at red
      simpa only [pow_succ, pow_zero, one_mul] using red
    exact (int_unit (nzB i)).mpr ((collapsed_units unitCenter zeros).2 i).2
  have strata (hc : 0 < h) (i : I) :
      let t := ((cubeInt B i-c : ℤ) : ℚ)
      (padicValRat p (J : ℚ) < 3*(h : ℤ) → padicValRat p (J : ℚ)=3*padicValRat p t) ∧
      (3*(h : ℤ) ≤ padicValRat p (J : ℚ) → (h : ℤ) ≤ padicValRat p t) := by
    dsimp only
    let t := ((cubeInt B i-c : ℤ) : ℚ)
    let u := ((cubeInt A 1-c : ℤ) : ℚ)
    let v := ((cubeInt A 2-c : ℤ) : ℚ)
    have t0 : t ≠ 0 := by
      dsimp [t,c]
      exact_mod_cast sub_ne_zero.mpr (disjoint i 0)
    have e1 : t-u=((cubeInt B i-cubeInt A 1 : ℤ) : ℚ) := by dsimp [t,u]; push_cast; ring
    have e2 : t-v=((cubeInt B i-cubeInt A 2 : ℤ) : ℚ) := by dsimp [t,v]; push_cast; ring
    have t1 : t-u ≠ 0 := by rw [e1]; exact_mod_cast sub_ne_zero.mpr (disjoint i 1)
    have t2 : t-v ≠ 0 := by rw [e2]; exact_mod_cast sub_ne_zero.mpr (disjoint i 2)
    have ou : u=0 ∨ (h : ℤ) ≤ padicValRat p u := by
      rcases offset 1 with hu | hu
      · exact Or.inl (by dsimp [u]; exact_mod_cast hu)
      · exact Or.inr hu
    have ov : v=0 ∨ (h : ℤ) ≤ padicValRat p v := by
      rcases offset 2 with hv | hv
      · exact Or.inl (by dsimp [v]; exact_mod_cast hv)
      · exact Or.inr hv
    have ev : t*(t-u)*(t-v)=(J : ℚ)*(B i : ℚ)^3 := by
      rw [e1, e2]
      change ((cubeInt B i-cubeInt A 0 : ℤ) : ℚ)*
        ((cubeInt B i-cubeInt A 1 : ℤ) : ℚ)*((cubeInt B i-cubeInt A 2 : ℤ) : ℚ) =
        (J : ℚ)*(cubeInt B i : ℚ)
      exact_mod_cast aEval i
    exact evaluation_strata (by exact_mod_cast jnz) (by exact_mod_cast nzB i)
      (units hc i) t0 t1 t2 ou ov ev
  have high : 3*(h : ℤ) < padicValRat p (J : ℚ) := by
    by_cases hz : h=0
    · simpa [hz] using jpos
    have hc : 0 < h := Nat.pos_of_ne_zero hz
    by_contra! low
    rcases lt_or_eq_of_le low with lt | eq
    · exact digit ⟨_,(strata hc 0).1 lt⟩
    · exact digit ⟨(h : ℤ),eq⟩
  have ad (i : I) : (p : ℤ)^h ∣ cubeInt A i-c := scale_dvd _ (offset i)
  have bd (i : I) : (p : ℤ)^h ∣ cubeInt B i-c := by
    by_cases hz : h=0
    · simp [hz]
    exact scale_dvd _ (Or.inr ((strata (Nat.pos_of_ne_zero hz) i).2 high.le))
  choose U hU using ad
  choose V hV using bd
  have aDiff (i j : I) : cubeInt A i-cubeInt A j=(p : ℤ)^h*(U i-U j) := by
    linear_combination hU i-hU j
  have bDiff (i j : I) : cubeInt B i-cubeInt B j=(p : ℤ)^h*(V i-V j) := by
    linear_combination hV i-hV j
  have cross (i j : I) : cubeInt A i-cubeInt B j=(p : ℤ)^h*(U i-V j) := by
    linear_combination hU i-hV j
  have jdiv : (p : ℤ)^(3*h+1) ∣ -J := by
    apply scale_dvd
    right
    push_cast
    rw [padicValRat.neg]
    omega
  have uj : Function.Injective (fun i => (U i : ZMod p)) := by
    intro i j eq
    by_contra ne
    exact (gap_depth_iff (aDiff i j) (ref i j ne).1).mp (ref i j ne).2 eq
  have evScaled (i : I) : ((U i : ZMod p)-(V 0 : ZMod p))*
      ((U i : ZMod p)-(V 1 : ZMod p))*((U i : ZMod p)-(V 2 : ZMod p))=0 := by
    have ev := bEval i
    rw [cross i 0, cross i 1, cross i 2] at ev
    have sc : (p : ℤ)^(3*h)*((U i-V 0)*(U i-V 1)*(U i-V 2))=(-J)*cubeInt A i := by
      rw [mul_comm 3 h, pow_mul]
      linear_combination ev
    have red := scaled_reduction jdiv sc
    simpa only [Int.cast_sub] using red
  obtain ⟨f,hf⟩ := matched_reduction (b := fun i => (V i : ZMod p)) uj evScaled
  have vj : Function.Injective (fun i => (V i : ZMod p)) := by
    intro i j eq
    apply f.symm.injective
    apply uj
    simpa only [hf,Equiv.apply_symm_apply] using eq
  refine ⟨high,?_, vandermonde U,vandermonde V, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j ne
    have rv : (V i : ZMod p) ≠ (V j : ZMod p) := vj.ne ne
    have dn : cubeInt B i ≠ cubeInt B j := by
      intro eq
      have zero := bDiff i j
      rw [eq,sub_self] at zero
      rcases mul_eq_zero.mp zero.symm with hpz | sub
      · exact (pow_ne_zero h (by exact_mod_cast hp.out.ne_zero)) hpz
      · exact rv (congrArg (Int.castRingHom (ZMod p)) (sub_eq_zero.mp sub))
    exact ⟨dn,(gap_depth_iff (bDiff i j) dn).mpr rv⟩
  · unfold vandermonde
    rw [aDiff 1 0,aDiff 2 0,aDiff 2 1,mul_comm 3 h,pow_mul]
    ring
  · unfold vandermonde
    rw [bDiff 1 0,bDiff 2 0,bDiff 2 1,mul_comm 3 h,pow_mul]
    ring
  · unfold vandermonde
    push_cast
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (uj.ne (by decide)))
      (sub_ne_zero.mpr (uj.ne (by decide)))) (sub_ne_zero.mpr (uj.ne (by decide)))
  · unfold vandermonde
    push_cast
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (vj.ne (by decide)))
      (sub_ne_zero.mpr (vj.ne (by decide)))) (sub_ne_zero.mpr (vj.ne (by decide)))
  · have he : (fun i => (U i : ZMod p))=fun i => (V (f i) : ZMod p) := funext hf
    have cast (X : I → ℤ) :
        (vandermonde (R := ℤ) X : ZMod p)=vandermonde (fun i => (X i : ZMod p)) := by
      unfold vandermonde
      push_cast <;> rfl
    rw [cast U,cast V,he]
    exact vandermonde_permute_sq (fun i => (V i : ZMod p)) f

theorem deep_of_cubic_digit {p : ℕ} [Fact p.Prime] {A B : I → ℤ} {J : ℤ} {h : ℕ}
    (nzB : ∀ i, B i ≠ 0) (disjoint : ∀ i j, cubeInt B i ≠ cubeInt A j)
    (primitive : (∃ i, (A i : ZMod p) ≠ 0) ∨ ∃ i, (B i : ZMod p) ≠ 0)
    (aEval : evaluates A B J) (bEval : evaluates B A (-J))
    (ref : ∀ i j, i ≠ j → cubeInt A i ≠ cubeInt A j ∧
      padicValRat p ((cubeInt A i-cubeInt A j : ℤ) : ℚ)=h)
    (digit : ¬ 3 ∣ padicValRat p (J : ℚ)) :
    3*(h : ℤ) < padicValRat p (J : ℚ) ∧
    ∀ i j, i ≠ j → cubeInt B i ≠ cubeInt B j ∧
      padicValRat p ((cubeInt B i-cubeInt B j : ℤ) : ℚ)=h := by
  obtain ⟨high,opp,_⟩ := deep_vandermonde_of_cubic_digit nzB disjoint primitive aEval bEval ref digit
  exact ⟨high,opp⟩

private theorem local_primitive_scores {p : ℕ} [Fact p.Prime] (f : Bool → I → ℤ)
    (nz : ∀ e i, f e i ≠ 0) :
    ∃ l : ℕ, ∃ v : Bool → I → ℤ,
      (∀ e i, f e i=(p : ℤ)^l*v e i) ∧ ∃ e i, (v e i : ZMod p) ≠ 0 := by
  let w : Bool × I → ℤ := fun s => f s.1 s.2
  obtain ⟨s,_,lowest⟩ := Finset.exists_min_image (Finset.univ : Finset (Bool × I))
    (fun s => padicValInt p (w s)) Finset.univ_nonempty
  let l := padicValInt p (w s)
  have dvd (r : Bool × I) : (p : ℤ)^l ∣ w r :=
    (padicValInt_dvd_iff (p := p) _ _).mpr (Or.inr (lowest r (Finset.mem_univ _)))
  choose v hv using dvd
  have vs : v s ≠ 0 := by
    intro zero
    exact nz s.1 s.2 (by simpa [w,zero] using hv s)
  have ve : padicValRat p (w s : ℚ)=(l : ℤ)+padicValRat p (v s : ℚ) := by
    rw [hv s,scaled_depth_of l vs]
  have vv : padicValRat p (v s : ℚ)=0 := by
    rw [padicValRat.of_int (z := w s)] at ve
    change (l : ℤ) = _ at ve
    omega
  exact ⟨l,fun e i => v (e,i),fun e i => hv (e,i),s.1,s.2,(int_unit vs).mp vv⟩

open WholeSquareCyclicGrowth (a b c x y z comparisons)

def rawScores (g : Grid ℤ) (e : Bool) : I → ℤ :=
  if e then ![a g,b g,c g] else ![x g,y g,z g]

private theorem raw_cast (g : Grid ℤ) (e : Bool) (i : I) :
    (rawScores g e i : ℚ)=roots g e i := by
  cases e <;> fin_cases i <;> rfl

private theorem raw_pos {g : Grid ℤ} (hg : g ∈ candidates) (e : Bool) (i : I) :
    0 < rawScores g e i := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := comparisons hg.1
  cases e <;> fin_cases i <;> dsimp [rawScores] <;> omega

private theorem raw_disjoint {g : Grid ℤ} (hg : g ∈ candidates) (e : Bool) (i j : I) :
    rawScores g (!e) i ≠ rawScores g e j := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := comparisons hg.1
  cases e <;> fin_cases i <;> fin_cases j <;> dsimp [rawScores] <;> omega

private def asCubes (A : I → ℤ) : Triple := fun i => (cubeInt A i : ℚ)

private def intPair (A : I → ℤ) : ℤ :=
  cubeInt A 0*cubeInt A 1+cubeInt A 0*cubeInt A 2+cubeInt A 1*cubeInt A 2

private theorem asCubes_pair (A : I → ℤ) : (intPair A : ℚ)=pair (asCubes A) := by
  simp [intPair,pair,asCubes]

private theorem scale_coefficients (X : Triple) (s : ℚ) :
    total (fun i => s*X i)=s*total X ∧
    prod (fun i => s*X i)=s^3*prod X ∧ pair (fun i => s*X i)=s^2*pair X := by
  simp only [total,prod,pair]
  constructor
  · ring
  constructor <;> ring

private theorem evaluates_of_balance {A B : I → ℤ}
    (s : total (asCubes A)=total (asCubes B)) (p : prod (asCubes A)=prod (asCubes B)) :
    evaluates A B (intPair A-intPair B) := by
  intro i
  let X := asCubes A
  let Y := asCubes B
  have eq : cubic X (Y i)-cubic Y (Y i)=(pair X-pair Y)*Y i :=
    WholeSquareSpectralNorm.characteristic s p (Y i)
  have root : cubic Y (Y i)=0 := by fin_cases i <;> simp [cubic]
  rw [root,sub_zero,← asCubes_pair,← asCubes_pair] at eq
  dsimp [cubic,X,Y,asCubes] at eq
  exact_mod_cast eq

private theorem numerator_dvd {p : ℕ} [Fact p.Prime] {q : ℚ}
    (pos : 0 < padicValRat p q) : (p : ℤ) ∣ q.num := by
  by_contra nd
  rw [padicValRat_def,padicValInt.eq_zero_of_not_dvd nd] at pos
  omega

def commonNumerator (g : Grid ℤ) : ℕ := Int.gcd (first g).num (second g).num

private theorem unit_ratio_num {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (bu : (b : ZMod p) ≠ 0) (eq : (a : ZMod p)^2=(b : ZMod p)^2) :
    (p : ℤ) ∣ (((a : ℚ)/(b : ℚ))^2-1).num := by
  have b0 : b ≠ 0 := by intro h; simp [h] at bu
  have bq : (b : ℚ) ≠ 0 := by exact_mod_cast b0
  let d := a^2-b^2
  have dz : (d : ZMod p)=0 := by
    push_cast [d]
    exact sub_eq_zero.mpr eq
  have fract : ((a : ℚ)/(b : ℚ))^2-1=(d : ℚ)/(b : ℚ)^2 := by
    push_cast [d]
    field_simp [bq]
  by_cases zero : d=0
  · simp [fract,zero]
  have p1 : 0 < padicValRat p (d : ℚ) := by
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp dz
    rcases (padicValInt_dvd_iff (p := p) 1 d).mp (by simpa using dv) with h | h
    · exact (zero h).elim
    · rw [padicValRat.of_int]
      omega
  apply numerator_dvd
  rw [fract,padicValRat.div (by exact_mod_cast zero) (pow_ne_zero 2 bq),
    padicValRat.pow,(int_unit b0).mpr bu,mul_zero,sub_zero]
  exact p1

/-- Every nonzero cubic digit of the physical invariant away from the
chosen direction occurs in both actual reduced numerators. The two
Vandermondes are nonzero and their quotient has square one modulo the prime. -/
theorem physical_digit_data {p : ℕ} [hp : Fact p.Prime] {g : Grid ℤ} (hg : g ∈ candidates)
    {e : Bool} {β : Triple} {m R : ℚ} (rn : R ≠ 0)
    (branch : cubes (roots g e)=affine m R β) (inj : Function.Injective β)
    (outside : p ∉ directionPrimes β)
    (digit : ¬ 3 ∣ padicValRat p (SixGaps.gapProduct g : ℚ)) :
    p ∣ commonNumerator g ∧
      vandermonde (cubes (roots g true)) ≠ 0 ∧ vandermonde (cubes (roots g false)) ≠ 0 ∧
      (p : ℤ) ∣ ((vandermondeRatio g)^2-1).num := by
  let f := rawScores g
  obtain ⟨l,v,scale,unit⟩ := local_primitive_scores (p := p) f (fun k i => (raw_pos hg k i).ne')
  let P : ℚ := (p : ℚ)^l
  have P0 : P ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  let X : Bool → Triple := fun k => asCubes (v k)
  have nz (k : Bool) (i : I) : v k i ≠ 0 := by
    intro zero
    exact (raw_pos hg k i).ne' (by simpa [f,zero] using scale k i)
  have valP : padicValRat p P=l := prime_scale_depth l
  have rawCubes (k : Bool) : asCubes (f k)=cubes (roots g k) := by
    funext i
    simp [asCubes,cubeInt,f,cubes,raw_cast]
  have scaled (k : Bool) : cubes (roots g k)=fun i => P^3*X k i := by
    funext i
    rw [cubes,←raw_cast g k i]
    change (f k i : ℚ)^3 = _
    rw [scale]
    simp [P,X,asCubes,cubeInt,mul_pow]
  obtain ⟨sum,prd,inv⟩ := physical_equations hg e
  change total (cubes (roots g e))=total (cubes (roots g (!e))) at sum
  change prod (cubes (roots g e))=prod (cubes (roots g (!e))) at prd
  change pair (cubes (roots g e))-pair (cubes (roots g (!e)))=oriented g e at inv
  rw [scaled e,scaled (!e),(scale_coefficients (X e) (P^3)).1,
    (scale_coefficients (X (!e)) (P^3)).1] at sum
  rw [scaled e,scaled (!e),(scale_coefficients (X e) (P^3)).2.1,
    (scale_coefficients (X (!e)) (P^3)).2.1] at prd
  rw [scaled e,scaled (!e),(scale_coefficients (X e) (P^3)).2.2,
    (scale_coefficients (X (!e)) (P^3)).2.2] at inv
  have s : total (X e)=total (X (!e)) := mul_left_cancel₀ (pow_ne_zero 3 P0) sum
  have t : prod (X e)=prod (X (!e)) :=
    mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero 3 P0)) prd
  let J : ℤ := intPair (v e)-intPair (v (!e))
  have Jh : oriented g e=P^6*(J : ℚ) := by
    simp only [J,Int.cast_sub,asCubes_pair]
    change oriented g e = P^6*(pair (X e)-pair (X (!e)))
    linear_combination -inv
  let Δ := SixGaps.gapProduct g
  have Δ0 : (Δ : ℚ) ≠ 0 := by
    exact_mod_cast (ResidualGapProduct.gapProduct_pos hg.1).ne'
  have O0 : oriented g e ≠ 0 := by
    cases e <;> simpa [oriented,Δ] using Δ0
  have J0 : (J : ℚ) ≠ 0 := by
    intro zero
    exact O0 (by rw [Jh,zero,mul_zero])
  have eqv : padicValRat p (Δ : ℚ)=6*(l : ℤ)+padicValRat p (J : ℚ) := by
    have vals : padicValRat p (Δ : ℚ)=padicValRat p (oriented g e) := by
      cases e <;> simp [oriented,Δ,padicValRat.neg]
    rw [vals,Jh,padicValRat.mul (pow_ne_zero 6 P0) J0,padicValRat.pow,valP]
    norm_num
  have jdigit : ¬ 3 ∣ padicValRat p (J : ℚ) := by
    rintro ⟨b,hb⟩
    exact digit ⟨2*(l : ℤ)+b,by rw [eqv,hb]; ring⟩
  have aeval : evaluates (v e) (v (!e)) J := evaluates_of_balance s t
  have beval : evaluates (v (!e)) (v e) (-J) := by
    rw [show -J = intPair (v (!e))-intPair (v e) by dsimp [J]; ring]
    exact evaluates_of_balance s.symm t.symm
  have disjoint (i j : I) : cubeInt (v (!e)) i ≠ cubeInt (v e) j := by
    intro eq
    have eq' : v (!e) i=v e j :=
      (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective eq
    apply raw_disjoint hg e i j
    change f (!e) i=f e j
    rw [scale (!e) i, scale e j, eq']
  have prim : (∃ i, (v e i : ZMod p) ≠ 0) ∨ ∃ i, (v (!e) i : ZMod p) ≠ 0 := by
    obtain ⟨k,i,u⟩ := unit
    cases e <;> cases k <;> first | exact Or.inl ⟨i,u⟩ | exact Or.inr ⟨i,u⟩
  have gap (i j : I) (ne : i ≠ j) :
      cubeInt (v e) i ≠ cubeInt (v e) j ∧
      padicValRat p ((cubeInt (v e) i-cubeInt (v e) j : ℤ) : ℚ) =
        padicValRat p R-3*(l : ℤ) := by
    have fac : P^3*(X e i-X e j)=R*(β i-β j) := by
      have h := (scaled e).symm.trans branch
      have hi := congrFun h i
      have hj := congrFun h j
      dsimp [affine] at hi hj
      linear_combination hi-hj
    have d := sub_ne_zero.mpr (inj.ne ne)
    have dq : X e i-X e j ≠ 0 := by
      intro zero
      rw [zero,mul_zero] at fac
      exact (mul_ne_zero rn d) fac.symm
    have dn : cubeInt (v e) i ≠ cubeInt (v e) j := by
      intro zero
      exact dq (by simp [X,asCubes,zero])
    have val := congrArg (padicValRat p) fac
    rw [padicValRat.mul (pow_ne_zero 3 P0) dq,padicValRat.pow,valP,
      padicValRat.mul rn d,direction_unit outside (inj.ne ne),add_zero] at val
    refine ⟨dn,?_⟩
    push_cast
    change padicValRat p (X e i-X e j)=_
    omega
  let h := padicValInt p (cubeInt (v e) 1-cubeInt (v e) 0)
  have ref (i j : I) (ne : i ≠ j) :
      cubeInt (v e) i ≠ cubeInt (v e) j ∧
      padicValRat p ((cubeInt (v e) i-cubeInt (v e) j : ℤ) : ℚ)=h := by
    have v0 := (gap 1 0 (by decide)).2
    rw [padicValRat.of_int] at v0
    exact ⟨(gap i j ne).1,(gap i j ne).2.trans v0.symm⟩
  obtain ⟨high,opp,va,vb,aV,bV,au,bu,dsq⟩ :=
    deep_vandermonde_of_cubic_digit (nz (!e)) disjoint prim aeval beval ref jdigit
  have odds (i j : I) (ne : i ≠ j) :
      cubeInt (v false) i ≠ cubeInt (v false) j ∧
      padicValRat p ((cubeInt (v false) i-cubeInt (v false) j : ℤ) : ℚ)=h := by
    cases e
    · exact ref i j ne
    · exact opp i j ne
  have mark (i : I) (ne : (2 : I) ≠ i) :
      (p : ℤ) ∣ (parameter Δ (cubeInt (f false) 2-cubeInt (f false) i)).num := by
    let d := cubeInt (f false) 2-cubeInt (f false) i
    let d' := cubeInt (v false) 2-cubeInt (v false) i
    have dfactor : (d : ℚ)=P^3*(d' : ℚ) := by
      dsimp only [d,d']
      rw [Int.cast_sub,Int.cast_sub]
      change asCubes (f false) 2-asCubes (f false) i=P^3*(X false 2-X false i)
      rw [rawCubes false,scaled false]
      change P^3*X false 2-P^3*X false i=P^3*(X false 2-X false i)
      ring
    have dp : (d' : ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (odds 2 i ne).1
    have d0 : (d : ℚ) ≠ 0 := dfactor.symm ▸ mul_ne_zero (pow_ne_zero 3 P0) dp
    have dd : padicValRat p (d : ℚ)=3*(l : ℤ)+(h : ℤ) := by
      rw [dfactor,padicValRat.mul (pow_ne_zero 3 P0) dp,padicValRat.pow,valP]
      rw [(odds 2 i ne).2]
      norm_num
    apply numerator_dvd
    change 0 < padicValRat p ((-4*(Δ : ℚ))/(d : ℚ)^2)
    rw [card_depth (mul_ne_zero (by norm_num) Δ0) d0,padicValRat.mul (by norm_num) Δ0,eqv,dd]
    have hn := Int.natCast_nonneg h
    have c : 0 ≤ padicValRat p (-4 : ℚ) := by
      simpa using (int_nonneg (p := p) (x := -4))
    omega
  have one : (p : ℤ) ∣ (first g).num := by
    simpa [f,first,rawScores,cubeInt,Δ] using mark 1 (by decide)
  have two : (p : ℤ) ∣ (second g).num := by
    simpa [f,second,rawScores,cubeInt,Δ] using mark 0 (by decide)
  refine ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp one) (Int.ofNat_dvd_left.mp two),?_⟩
  let W := (P^3)^3*(p : ℚ)^(3*h)
  have W0 : W ≠ 0 := mul_ne_zero (pow_ne_zero 3 (pow_ne_zero 3 P0))
    (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  have a0 : (va : ℚ) ≠ 0 := by
    have nz : va ≠ 0 := by intro z; simp [z] at au
    exact_mod_cast nz
  have b0 : (vb : ℚ) ≠ 0 := by
    have nz : vb ≠ 0 := by intro z; simp [z] at bu
    exact_mod_cast nz
  have vscale (k : Bool) : vandermonde (cubes (roots g k))=
      (P^3)^3*(vandermonde (R := ℤ) (cubeInt (v k)) : ℚ) := by
    rw [scaled k]
    unfold vandermonde
    dsimp [X,asCubes]
    push_cast
    ring
  have vref : vandermonde (cubes (roots g e))=W*(va : ℚ) := by
    rw [vscale e,aV]
    push_cast [W]
    ring
  have vopp : vandermonde (cubes (roots g (!e)))=W*(vb : ℚ) := by
    rw [vscale (!e),bV]
    push_cast [W]
    ring
  have nzref : vandermonde (cubes (roots g e))≠0 := by rw [vref]; exact mul_ne_zero W0 a0
  have nzopp : vandermonde (cubes (roots g (!e)))≠0 := by rw [vopp]; exact mul_ne_zero W0 b0
  have cancel (t s : ℚ) (s0 : s ≠ 0) : (W*t)/(W*s)=t/s := by field_simp [s0,W0]
  cases e
  · refine ⟨nzopp,nzref,?_⟩
    change vandermonde (cubes (roots g true))=W*(vb : ℚ) at vopp
    rw [vandermondeRatio,vref,vopp,cancel _ _ b0]
    exact unit_ratio_num bu dsq
  · refine ⟨nzref,nzopp,?_⟩
    change vandermonde (cubes (roots g false))=W*(vb : ℚ) at vopp
    rw [vandermondeRatio,vopp,vref,cancel _ _ a0]
    exact unit_ratio_num au dsq.symm

theorem physical_digit {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : g ∈ candidates)
    {e : Bool} {β : Triple} {m R : ℚ} (rn : R ≠ 0)
    (branch : cubes (roots g e)=affine m R β) (inj : Function.Injective β)
    (outside : p ∉ directionPrimes β)
    (digit : ¬ 3 ∣ padicValRat p (SixGaps.gapProduct g : ℚ)) :
    p ∣ commonNumerator g :=
  (physical_digit_data hg rn branch inj outside digit).1

def suppliedDirections (B : Finset Triple) (g : Grid ℤ) : Prop :=
  ∃ (e : Bool) (β : Triple) (m R : ℚ),
    β ∈ B ∧ R ≠ 0 ∧ cubes (roots g e)=affine m R β

def numeratorSupport (S : Finset ℕ) (g : Grid ℤ) : Prop :=
  ∀ p, p.Prime → p ∣ commonNumerator g → p ∈ S

/-- Convert a local divisibility statement to a representative in the
explicit finite menu, with the signed orientation of the chosen parity. -/
theorem eligible_from_prime_digits {T : Finset ℕ} {g : Grid ℤ} (hg : g ∈ candidates)
    {β : Triple} {e : Bool} {m R : ℚ} (rn : R ≠ 0)
    (branch : cubes (roots g e)=affine m R β)
    (bound : ∀ p, p.Prime → p ∉ T → 3 ∣ padicValRat p (SixGaps.gapProduct g : ℚ)) :
    ∃ D ∈ cubeMenu T, eligible g β D := by
  let Δ := SixGaps.gapProduct g
  let N := Δ.toNat
  have pos : 0 < Δ := ResidualGapProduct.gapProduct_pos hg.1
  have intN : (N : ℤ)=Δ := Int.toNat_of_nonneg pos.le
  have N0 : N ≠ 0 := by
    intro zero
    have h : Δ=0 := by simpa [zero] using intN.symm
    exact pos.ne' h
  have ratN : (N : ℚ)=(Δ : ℚ) := by exact_mod_cast intN
  have outside (p : ℕ) (hp : p ∉ T) : 3 ∣ N.factorization p := by
    by_cases prime : p.Prime
    · rw [Nat.factorization_def N prime]
      have h := bound p prime hp
      change (3 : ℤ) ∣ padicValRat p (Δ : ℚ) at h
      rw [←ratN,padicValRat.of_nat] at h
      exact_mod_cast h
    · rw [Nat.factorization_eq_zero_of_not_prime N prime]
      exact dvd_zero _
  obtain ⟨D,hD,k,k0,eq⟩ := cube_representative N0 outside
  rw [ratN] at eq
  refine ⟨D,hD,?_⟩
  cases e
  · refine ⟨false,m,R,-k,rn,neg_ne_zero.mpr k0,branch,?_⟩
    change -(Δ : ℚ)=D*(-k)^3
    rw [eq]
    ring
  · exact ⟨true,m,R,k,rn,k0,branch,eq⟩

theorem eligible_from_common_numerator {B : Finset Triple} {S : Finset ℕ}
    (injective : ∀ β ∈ B, Function.Injective β) {g : Grid ℤ} (hg : g ∈ candidates)
    (dir : suppliedDirections B g) (sup : numeratorSupport S g) :
    ∃ β ∈ B, ∃ D ∈ cubeMenu (allPrimes B S), eligible g β D := by
  obtain ⟨e,β,m,R,hβ,rn,branch⟩ := dir
  refine ⟨β,hβ,eligible_from_prime_digits hg rn branch ?_⟩
  intro p prime outside
  let _ : Fact p.Prime := ⟨prime⟩
  by_contra digit
  have pd : p ∉ directionPrimes β := by
    intro h
    apply outside
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨β,hβ,h⟩)
  have d := physical_digit hg rn branch (injective β hβ) pd digit
  exact outside (Finset.mem_union_left _ (sup p prime d))

/-- Only the existing geometric inputs remain. The cubic-class menu
is produced from the prime set and the finite menu of directions. -/
theorem finite_from_common_numerator (G : SpectralFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) (B : Finset Triple) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime) (injective : ∀ β ∈ B, Function.Injective β)
    (cover : ∀ β ∈ B, ∀ D ∈ cubeMenu (allPrimes B S), constantCover β D)
    (fibres : ∀ β ∈ B, ∀ D ∈ cubeMenu (allPrimes B S), ∀ q,
      (∀ j, q ≠ β j) → (fixedFibre β D q).Finite) :
    {g ∈ candidates | suppliedDirections B g ∧ numeratorSupport S g}.Finite := by
  apply (finite_one_direction G RF SF B.finite_toSet
    (finite_cubeMenu (allPrimes B S))
    (fun _ => cubeMenu_nonzero (prime_allPrimes prime)) cover fibres).subset
  rintro g ⟨hg,dir,sup⟩
  exact ⟨hg,eligible_from_common_numerator injective hg dir sup⟩

def vandermondeNumerator (g : Grid ℤ) : ℤ := ((vandermondeRatio g)^2-1).num

def vandermondeSupport (S : Finset ℕ) (g : Grid ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ vandermondeNumerator g → p ∈ S

theorem eligible_from_vandermonde_support {B : Finset Triple} {S : Finset ℕ}
    (injective : ∀ β ∈ B, Function.Injective β) {g : Grid ℤ} (hg : g ∈ candidates)
    (dir : suppliedDirections B g) (sup : vandermondeSupport S g) :
    ∃ β ∈ B, ∃ D ∈ cubeMenu (allPrimes B S), eligible g β D := by
  obtain ⟨e,β,m,R,hβ,rn,branch⟩ := dir
  refine ⟨β,hβ,eligible_from_prime_digits hg rn branch ?_⟩
  intro p prime outside
  let _ : Fact p.Prime := ⟨prime⟩
  by_contra digit
  have pd : p ∉ directionPrimes β := by
    intro h
    exact outside (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨β,hβ,h⟩))
  have data := physical_digit_data hg rn branch (injective β hβ) pd digit
  exact outside (Finset.mem_union_left _ (sup p prime data.2.2.2))

theorem finite_from_vandermonde_support (G : SpectralFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) (B : Finset Triple) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime) (injective : ∀ β ∈ B, Function.Injective β)
    (cover : ∀ β ∈ B, ∀ D ∈ cubeMenu (allPrimes B S), constantCover β D)
    (fibres : ∀ β ∈ B, ∀ D ∈ cubeMenu (allPrimes B S), ∀ q,
      (∀ j, q ≠ β j) → (fixedFibre β D q).Finite) :
    {g ∈ candidates | suppliedDirections B g ∧ vandermondeSupport S g}.Finite := by
  apply (finite_one_direction G RF SF B.finite_toSet
    (finite_cubeMenu (allPrimes B S))
    (fun _ => cubeMenu_nonzero (prime_allPrimes prime)) cover fibres).subset
  rintro g ⟨hg,dir,sup⟩
  exact ⟨hg,eligible_from_vandermonde_support injective hg dir sup⟩

#print axioms finite_cubeMenu
#print axioms cubeMenu_nonzero
#print axioms cube_representative
#print axioms prime_allPrimes
#print axioms direction_unit
#print axioms deep_of_cubic_digit
#print axioms deep_vandermonde_of_cubic_digit
#print axioms physical_digit
#print axioms physical_digit_data
#print axioms eligible_from_prime_digits
#print axioms eligible_from_common_numerator
#print axioms finite_from_common_numerator
#print axioms eligible_from_vandermonde_support
#print axioms finite_from_vandermonde_support

end OMA.SemiMagicCubes.WholeSquareSpectralOneDirectionSupport
