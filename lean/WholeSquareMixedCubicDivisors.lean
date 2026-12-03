import Mathlib

/-! Arithmetic of the torsion supports used in the two mixed cubic class arguments. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicDivisors

variable {G : Type*} [AddCommGroup G]

def torsion (m : ℕ) : Set G := {P | m • P = 0}

def pullback (m : ℕ) (A : G) (S : Set G) : Set G := {P | m • P + A ∈ S}

/-- The geometric multiplication data for the group of geometric points. -/
structure MultiplicationData (G : Type*) [AddCommGroup G] : Prop where
  surjective : ∀ m : ℕ, 0 < m → Function.Surjective (fun P : G => m • P)
  finite : ∀ m : ℕ, 0 < m → (torsion m : Set G).Finite
  card : ∀ m : ℕ, 0 < m → (torsion m : Set G).ncard = m^2

private theorem gcd_smul_zero {m n : ℕ} {P : G} (hm : m • P = 0) (hn : n • P = 0) :
    m.gcd n • P = 0 := by
  rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_zsmul, mul_comm (m : ℤ), mul_comm (n : ℤ)]
  simp [mul_zsmul,hm,hn]

/-- The common kernel is exactly the kernel of multiplication by the gcd. -/
theorem common_kernel (m n : ℕ) :
    (torsion m ∩ torsion n : Set G) = torsion (m.gcd n) := by
  ext P
  change (m • P = 0 ∧ n • P = 0) ↔ m.gcd n • P = 0
  refine ⟨fun h => gcd_smul_zero h.1 h.2, fun h => ?_⟩
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left m n
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right m n
  constructor
  · rw [ha, mul_nsmul, h, nsmul_zero]
  · rw [hb, mul_nsmul, h, nsmul_zero]

private theorem gcd_decompose (m n : ℕ) :
    (m / m.gcd n) * (m.gcd n) = m ∧ (n / m.gcd n) * (m.gcd n) = n :=
  ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)⟩

/-- Dividing both coefficients by their gcd removes the common part of the
multiplication maps before testing the difference in the rational subgroup. -/
theorem reduced_relation (R : AddSubgroup G)
    (noRat3 : ∀ X ∈ R, (3 : ℕ) • X = 0 → X = 0)
    {m n : ℕ} {P A B U V : G} (ha : A ∈ R) (hb : B ∈ R)
    (u3 : (3 : ℕ) • U = 0) (v3 : (3 : ℕ) • V = 0)
    (hu : m • P + A = U) (hv : n • P + B = V) :
    (n / m.gcd n) • A = (m / m.gcd n) • B ∧
    (n / m.gcd n) • U = (m / m.gcd n) • V := by
  let a := m / m.gcd n
  let b := n / m.gcd n
  have mn : b * m = a * n := by
    conv_lhs => rw [← (gcd_decompose m n).1]
    conv_rhs => rw [← (gcd_decompose m n).2]
    change b * (a * m.gcd n) = a * (b * m.gcd n)
    ac_rfl
  have eq : b • U - a • V = b • A - a • B := by
    rw [← hu, ← hv, nsmul_add, nsmul_add, ← mul_nsmul', ← mul_nsmul', mn]
    abel_nf
  have rat : b • A - a • B ∈ R := R.sub_mem (R.nsmul_mem ha _) (R.nsmul_mem hb _)
  have h3 : (3 : ℕ) • (b • A - a • B) = 0 := by
    rw [← eq, nsmul_sub, ← mul_nsmul', mul_nsmul, u3, ← mul_nsmul', mul_nsmul, v3]
    simp
  have hzero := noRat3 _ rat h3
  exact ⟨sub_eq_zero.mp hzero, sub_eq_zero.mp (eq.trans hzero)⟩

/-- Two simultaneous fibres are empty or a single translate of the common kernel. -/
theorem pair_fibre (geo : MultiplicationData G) {m n : ℕ} (hm : 0 < m)
    {P A B U V : G} (hu : m • P + A = U) (hv : n • P + B = V) :
    ({Q | m • Q + A = U ∧ n • Q + B = V} : Set G).ncard = (m.gcd n)^2 := by
  have hset : ({Q | m • Q + A = U ∧ n • Q + B = V} : Set G) =
      (fun X => P + X) '' torsion (m.gcd n) := by
    ext Q
    constructor
    · rintro ⟨qu,qv⟩
      refine ⟨Q-P, ?_, by abel_nf⟩
      rw [← common_kernel]
      have h₁ := add_right_cancel (qu.trans hu.symm)
      have h₂ := add_right_cancel (qv.trans hv.symm)
      change m • (Q-P) = 0 ∧ n • (Q-P) = 0
      simp [nsmul_sub,h₁,h₂]
    · rintro ⟨X,hX,rfl⟩
      rw [← common_kernel] at hX
      obtain ⟨h₁,h₂⟩ := hX
      change m • (P+X) + A = U ∧ n • (P+X) + B = V
      simpa [nsmul_add,show m • X = 0 from h₁,show n • X = 0 from h₂] using And.intro hu hv
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h => add_left_cancel h),
    geo.card _ (Nat.gcd_pos_of_pos_left _ hm)]

private theorem pullback_finite_card (geo : MultiplicationData G) {m : ℕ} (hm : 0 < m)
    (A : G) {S : Set G} (hs : S.Finite) :
    (pullback m A S).Finite ∧ (pullback m A S).ncard = S.ncard * m^2 := by
  classical
  choose base hb using geo.surjective m hm
  let f : G × G → G := fun (U,X) => base (U-A) + X
  have value (U X : G) (hX : X ∈ torsion m) : m • f (U,X) + A = U := by
    change m • X = 0 at hX
    simp [f,hb,hX]
  have image : f '' (S ×ˢ torsion m) = pullback m A S := by
    ext P
    constructor
    · rintro ⟨⟨U,X⟩,⟨hU,hX⟩,rfl⟩
      change m • f (U,X) + A ∈ S
      rwa [value U X hX]
    · intro hP
      let U := m • P + A
      refine ⟨(U,P-base (U-A)),⟨hP,?_⟩,by dsimp [f]; abel_nf⟩
      change m • (P-base (U-A)) = 0
      simp [nsmul_sub,hb,U]
  have inj : Set.InjOn f (S ×ˢ torsion m) := by
    rintro ⟨U,X⟩ ⟨_,hX⟩ ⟨V,Y⟩ ⟨_,hY⟩ eq
    have uv := (value U X hX).symm.trans ((congrArg (fun P : G => m • P + A) eq).trans (value V Y hY))
    subst V
    exact Prod.ext rfl (add_left_cancel eq)
  rw [← image,inj.ncard_image,Set.ncard_prod,geo.card _ hm]
  exact ⟨(hs.prod (geo.finite _ hm)).image _,rfl⟩

private theorem same_second_image {m n : ℕ} {U V W : G}
    (hc : Nat.Coprime m n) (hu : U ≠ 0)
    (u3 : (3 : ℕ) • U = 0) (v3 : (3 : ℕ) • V = 0) (w3 : (3 : ℕ) • W = 0)
    (hv : n • U = m • V) (hw : n • U = m • W) : V = W := by
  have nd : ¬ 3 ∣ m := by
    rintro ⟨k,hk⟩
    have hz : m • U = 0 := by rw [hk,mul_nsmul,u3,nsmul_zero]
    have vz : m • V = 0 := by rw [hk,mul_nsmul,v3,nsmul_zero]
    have h := gcd_smul_zero hz (hv.trans vz)
    exact hu (by simpa [hc.gcd_eq_one] using h)
  have hcop : Nat.Coprime 3 m := (Nat.prime_three.coprime_iff_not_dvd).mpr nd
  have h := gcd_smul_zero (show (3 : ℕ) • (V-W) = 0 by simp [nsmul_sub,v3,w3])
      (show m • (V-W) = 0 by simp [nsmul_sub,← hv,← hw])
  exact sub_eq_zero.mp (by simpa [hcop.gcd_eq_one] using h)

/-- The overlap over each marked first image has at most `gcd(m,n)^2` points.
The second images may range over the entire geometric 3-torsion group. -/
theorem overlap_bound (geo : MultiplicationData G) (R : AddSubgroup G)
    (noRat3 : ∀ X ∈ R, (3 : ℕ) • X = 0 → X = 0)
    {m n : ℕ} (hm : 0 < m) {A B : G} (ha : A ∈ R) (hb : B ∈ R)
    {S : Set G} (hs : S.Finite) (s3 : S ⊆ torsion 3) (s0 : 0 ∉ S) :
    (pullback m A S ∩ pullback n B (torsion 3)).ncard ≤ S.ncard * (m.gcd n)^2 := by
  classical
  let Q := pullback m A S ∩ pullback n B (torsion 3)
  let f := fun P : G => m • P + A
  let b := Function.invFunOn f Q
  have base {P : G} (hp : P ∈ Q) : b (f P) ∈ Q ∧ f (b (f P)) = f P := by
    exact Function.invFunOn_pos ⟨P,hp,rfl⟩
  have cp := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left n hm)
  have maps (P : G) (hp : P ∈ Q) : (f P,P-b (f P)) ∈ S ×ˢ torsion (m.gcd n) := by
    have hp' := (base hp).1
    have sp : f P ∈ S := hp.1
    have zero : f P ≠ 0 := fun h => s0 (h ▸ sp)
    have rp := (reduced_relation R noRat3 ha hb (s3 sp) hp.2 rfl rfl).2
    have rp' := (reduced_relation R noRat3 ha hb (s3 sp) hp'.2 (base hp).2 rfl).2
    have eq := same_second_image cp zero (s3 sp) hp.2 hp'.2 rp rp'
    refine ⟨sp,?_⟩
    rw [← common_kernel]
    change m • (P-b (f P)) = 0 ∧ n • (P-b (f P)) = 0
    have a : m • b (f P) = m • P := add_right_cancel (base hp).2
    have c := add_right_cancel eq
    exact ⟨by rw [nsmul_sub,a,sub_self],by rw [nsmul_sub,c,sub_self]⟩
  have inj : Set.InjOn (fun P : G => (f P,P-b (f P))) Q := by
    intro P _ P' _ eq
    have h := congrArg Prod.fst eq
    have h' := congrArg Prod.snd eq
    change P - b (f P) = P' - b (f P') at h'
    rw [show f P = f P' from h] at h'
    exact sub_left_inj.mp h'
  simpa only [Q,Set.ncard_prod,geo.card _ (Nat.gcd_pos_of_pos_left _ hm)] using
    Set.ncard_le_ncard_of_injOn _ maps inj (hs.prod (geo.finite _ (Nat.gcd_pos_of_pos_left _ hm)))

#print axioms common_kernel
#print axioms reduced_relation
#print axioms pair_fibre
#print axioms overlap_bound


omit [AddCommGroup G] in
private theorem card_le_sum_of_cover {ι : Type*} (F : Finset ι) {S : Set G}
    {T : ι → Set G} (hS : S.Finite) (cover : S ⊆ ⋃ i ∈ F, T i) :
    S.ncard ≤ ∑ i ∈ F, (S ∩ T i).ncard := by
  have sub : S ⊆ ⋃ i ∈ F, S ∩ T i := by
    intro P hP
    obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (cover hP)
    exact Set.mem_iUnion₂.mpr ⟨i,hi,hP,hit⟩
  have fin : (⋃ i ∈ (↑F : Set ι), S ∩ T i).Finite :=
    F.finite_toSet.biUnion fun i _ => hS.subset Set.inter_subset_left
  exact (Set.ncard_le_ncard sub fin).trans (F.set_ncard_biUnion_le _)

private theorem quarter {m n : ℕ} (hn : 0 < n) (lt : n < m) :
    2 * m.gcd n ≤ m ∧ (2 * m.gcd n = m → 2 * n = m) := by
  let g := m.gcd n
  let a := m / g
  let b := n / g
  obtain ⟨ma,nb⟩ := gcd_decompose m n
  change a * g = m at ma
  change b * g = n at nb
  have bpos : 0 < b := Nat.pos_of_ne_zero (fun h => hn.ne' (by simpa [h] using nb.symm))
  have ba : b < a := by
    apply lt_of_not_ge
    intro le
    exact (not_le_of_gt lt) (ma ▸ nb ▸ Nat.mul_le_mul_right g le)
  have bound : 2 * g ≤ m := ma ▸ Nat.mul_le_mul_right g (show 2 ≤ a by omega)
  refine ⟨bound,fun eq => ?_⟩
  have gb : 1 * g ≤ b * g := Nat.mul_le_mul_right g bpos
  have ble : b ≤ 1 := by
    by_contra! h
    have e := Nat.mul_le_mul_right g h
    omega
  have b1 : b = 1 := by omega
  simp [b1] at nb
  omega

private theorem half_translation (R : AddSubgroup G)
    (noRat3 : ∀ X ∈ R, (3 : ℕ) • X = 0 → X = 0)
    {m n : ℕ} (hn : 0 < n) (edge : 2*n = m) {A B P : G} (ha : A ∈ R) (hb : B ∈ R)
    {S : Set G} (s3 : S ⊆ torsion 3)
    (hp : P ∈ pullback m A S ∩ pullback n B (torsion 3)) : (2 : ℕ) • B = A := by
  have hm : m = n*2 := by omega
  have g : m.gcd n = n := by simp [hm, Nat.gcd_eq_right (show n ∣ n * 2 from dvd_mul_right n 2)]
  have hr := (reduced_relation R noRat3 ha hb (s3 hp.1) hp.2 rfl rfl).1
  simpa [g, hm, Nat.div_self hn, Nat.mul_div_cancel_left _ hn] using hr.symm

private theorem translation_card {ι : Type*} [DecidableEq G] (R : AddSubgroup G)
    {A : G} {F : Finset ι} {B : ι → G}
    (finite2 : ((R : Set G) ∩ torsion 2).Finite) (card2 : ((R : Set G) ∩ torsion 2).ncard ≤ 2)
    (hB : ∀ i ∈ F, B i ∈ R ∧ (2 : ℕ) • B i = A) : (F.image B).card ≤ 2 := by
  by_cases ne : (F.image B).Nonempty
  · obtain ⟨B₀, h₀⟩ := ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h₀
    have map : ∀ X ∈ (↑(F.image B) : Set G), X - B i ∈ (R : Set G) ∩ torsion 2 := by
      intro X hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨R.sub_mem (hB j hj).1 (hB i hi).1,
        by change (2 : ℕ) • (B j - B i) = 0; rw [nsmul_sub,(hB j hj).2,(hB i hi).2,sub_self]⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard_of_injOn _ map (fun _ _ _ _ h => sub_left_inj.mp h) finite2).trans card2
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp

/-- At most four strictly smaller translated multiplication maps cannot
cover a nonempty fibre of nonzero 3-torsion. In the boundary case every
coefficient is half of the maximal one and at most two translations survive. -/
theorem no_four_cover {ι : Type*} (geo : MultiplicationData G) (R : AddSubgroup G)
    (noRat3 : ∀ X ∈ R, (3 : ℕ) • X = 0 → X = 0)
    {m : ℕ} (hm : 0 < m) {A : G} (ha : A ∈ R)
    {S : Set G} (hs : S.Finite) (hS : S.Nonempty) (s3 : S ⊆ torsion 3) (s0 : 0 ∉ S)
    (F : Finset ι) (hF : F.card ≤ 4) (card2 : F.card = 4 → ((R : Set G) ∩ torsion 2).ncard ≤ 2)
    (n : ι → ℕ) (B : ι → G)
    (smaller : ∀ i ∈ F, 0 < n i ∧ n i < m ∧ B i ∈ R)
    (cover : pullback m A S ⊆ ⋃ i ∈ F, pullback (n i) (B i) (torsion 3)) : False := by
  classical
  let T := pullback m A S
  let K := T.ncard
  let C (i : ι) := (T ∩ pullback (n i) (B i) (torsion 3)).ncard
  obtain ⟨fin,kcard⟩ := pullback_finite_card geo hm A hs
  have kp : 0 < K := by
    change 0 < (pullback m A S).ncard
    rw [kcard]
    exact Nat.mul_pos ((Set.ncard_pos hs).mpr hS) (pow_pos hm _)
  have bound {l : ℕ} {D : G} (lp : 0 < l) (lt : l < m) (hD : D ∈ R) :
      4 * (T ∩ pullback l D (torsion 3)).ncard ≤ K := by
    calc
      _ ≤ 4 * (S.ncard * (m.gcd l)^2) := Nat.mul_le_mul_left _ (overlap_bound geo R noRat3 hm ha hD hs s3 s0)
      _ = S.ncard * (2 * m.gcd l)^2 := by ring
      _ ≤ K := by rw [show K = S.ncard * m^2 from kcard]; gcongr; exact (quarter lp lt).1
  have allbound i (hi : i ∈ F) : 4*C i ≤ K :=
    bound (smaller i hi).1 (smaller i hi).2.1 (smaller i hi).2.2
  have low : 4*K ≤ ∑ i ∈ F, 4*C i := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (card_le_sum_of_cover F fin cover)
  have sizeEq : F.card = 4 := by
    have a : 4*K ≤ F.card*K := low.trans (by simpa using Finset.sum_le_sum allbound)
    have b : 4 ≤ F.card := Nat.le_of_mul_le_mul_right a kp
    omega
  have hits i (hi : i ∈ F) : K ≤ 4*C i := by
    by_contra! h
    have strict := Finset.sum_lt_sum allbound ⟨i,hi,h⟩
    have size : (∑ _j ∈ F, K) ≤ 4*K := by simpa using Nat.mul_le_mul_right K hF
    exact (not_lt_of_ge (low.trans' size)) strict
  have half i (hi : i ∈ F) : 2*n i = m ∧ (2 : ℕ) • B i = A := by
    obtain ⟨pos,lt,hB⟩ := smaller i hi
    obtain ⟨q,edge⟩ := quarter pos lt
    have ge : m ≤ 2 * m.gcd (n i) := by
      by_contra! h
      have ss : 0 < S.ncard := (Set.ncard_pos hs).mpr hS
      have strict : 4*C i < K := calc
        _ ≤ 4 * (S.ncard * (m.gcd (n i))^2) := Nat.mul_le_mul_left _ (overlap_bound geo R noRat3 hm ha hB hs s3 s0)
        _ = S.ncard * (2*m.gcd (n i))^2 := by ring
        _ < K := by rw [show K = S.ncard * m^2 from kcard]; gcongr
      exact (not_lt_of_ge (hits i hi)) strict
    have eq := edge (le_antisymm q ge)
    have cp : 0 < C i := by have a := hits i hi; omega
    have fi : (T ∩ pullback (n i) (B i) (torsion 3)).Finite := fin.subset Set.inter_subset_left
    obtain ⟨P,hP⟩ := (Set.ncard_pos fi).mp cp
    exact ⟨eq,half_translation R noRat3 pos eq ha hB s3 hP⟩
  let D := F.image B
  have dcard : D.card ≤ 2 := translation_card R ((geo.finite 2 (by decide)).subset Set.inter_subset_right)
    (card2 sizeEq) (fun i hi => ⟨(smaller i hi).2.2,(half i hi).2⟩)
  have newcover : T ⊆ ⋃ b ∈ D, pullback (m/2) b (torsion 3) := by
    intro P hP
    obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (cover hP)
    have eq : n i = m/2 := by have h := (half i hi).1; omega
    exact Set.mem_iUnion₂.mpr ⟨B i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,eq ▸ hit⟩
  have low' := Nat.mul_le_mul_left 4 (card_le_sum_of_cover D fin newcover)
  rw [Finset.mul_sum] at low'
  have upper : (∑ b ∈ D, 4*(T ∩ pullback (m/2) b (torsion 3)).ncard) ≤ ∑ _b ∈ D, K := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have eq : n i = m/2 := by have h := (half i hi).1; omega
    exact eq ▸ allbound i hi
  have size : (∑ _b ∈ D, K) ≤ 2*K := by simpa using Nat.mul_le_mul_right K dcard
  have contradiction : 4*K ≤ 2*K := low'.trans (upper.trans size)
  omega


/-- After removing exact opposite pairs, a nonempty signed divisor identity
would force the maximal translated map to be covered by smaller maps. -/
theorem uncancelled_divisor_impossible {ι : Type*} (geo : MultiplicationData G) (R : AddSubgroup G)
    (rat3 : ∀ X ∈ R, (3 : ℕ) • X = 0 → X = 0)
    (F : Finset ι) (hne : F.Nonempty) (hF : F.card ≤ 5)
    (rat2 : F.card = 5 → ((R : Set G) ∩ torsion 2).ncard ≤ 2)
    (n : ι → ℕ) (A : ι → G) (e : ι → ℤ) (D : ι → G → ℤ)
    (maps : ∀ i ∈ F, 0 < n i ∧ A i ∈ R ∧ e i ≠ 0)
    (support : ∀ i ∈ F, ∀ U, D i U ≠ 0 → U ∈ torsion 3)
    (detect : ∀ i ∈ F, ∃ U, U ≠ 0 ∧ D i U ≠ 0 ∧ ∀ j ∈ F, D i ≠ D j → D j U = 0)
    (unpaired : ∀ i ∈ F, ∀ j ∈ F, n i = n j → A i = A j → D i = D j → e i = e j)
    (identity : ∀ P : G, ∑ i ∈ F, e i * D i (n i • P + A i) = 0) : False := by
  classical
  obtain ⟨i,hi,maximal⟩ := Finset.exists_max_image F n hne
  obtain ⟨U,hu,hdu,test⟩ := detect i hi
  have u3 := support i hi U hdu
  let smaller := F.filter fun j => n j < n i
  have slt : smaller.card < F.card := by
    apply lt_of_le_of_lt (Finset.card_le_card (t := F.erase i) ?_) (Finset.card_erase_lt_of_mem hi)
    intro j hj
    obtain ⟨h,lt⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun eq => by subst j; exact (lt_irrefl _ lt),h⟩
  refine no_four_cover geo R rat3 (maps i hi).1 (maps i hi).2.1
    (Set.finite_singleton U) (Set.singleton_nonempty U) (Set.singleton_subset_iff.mpr u3)
    (fun h => hu ((Set.mem_singleton_iff.mp h).symm)) smaller (by omega)
    (fun h => rat2 (by omega)) n A ?_ ?_
  · intro j hj
    obtain ⟨h,lt⟩ := Finset.mem_filter.mp hj
    exact ⟨(maps j h).1,lt,(maps j h).2.1⟩
  · intro P hp
    by_contra absent
    have atU : n i • P + A i = U := hp
    have vanish {j : ι} (hj : j ∈ F) (lt : n j < n i) : D j (n j • P + A j) = 0 := by
      by_contra h
      exact absent (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,lt⟩,support j hj _ h⟩)
    let f (j : ι) := e j * D j (n j • P + A j)
    let c := e i * D i U
    have hc : c ≠ 0 := mul_ne_zero (maps i hi).2.2 hdu
    have fi : f i = c := by simp only [f,c,atU]
    have terms (j : ι) (hj : j ∈ F) : f j = 0 ∨ f j = c := by
      by_cases fail : D j (n j • P + A j) = 0
      · exact Or.inl (by simp [f,fail])
      have eq : n j = n i := (maximal j hj).antisymm (Nat.le_of_not_gt (fun lt => fail (vanish hj lt)))
      have v3 := support j hj _ fail
      have ar : A i = A j := by
        have h := (reduced_relation R rat3 (maps i hi).2.1 (maps j hj).2.1 u3 v3 atU rfl).1
        simpa [eq,Nat.div_self (maps i hi).1] using h
      have uv : n j • P + A j = U := by simpa only [eq,← ar] using atU
      have d : D i = D j := by
        by_contra h
        exact fail (by rw [uv]; exact test j hj h)
      exact Or.inr (by simp only [f,c,uv,← d,← unpaired i hi j hj eq.symm ar d])
    have positive : (∑ j ∈ F, (0 : ℤ)) < ∑ j ∈ F, c * f j := by
      apply Finset.sum_lt_sum
      · intro j hj
        rcases terms j hj with h|h
        · rw [h,mul_zero]
        · rw [h]; exact mul_self_nonneg c
      · exact ⟨i,hi,by rw [fi]; exact mul_self_pos.mpr hc⟩
    rw [← Finset.mul_sum,show (∑ j ∈ F, f j) = 0 from identity P,mul_zero] at positive
    simp at positive

/-- Residual divisor data from a rational direction after removing exact pairs. -/
def DivisorIdentity (R : AddSubgroup G) (limit : ℕ) : Prop :=
  ∃ (F : Finset (Fin 5)) (n : Fin 5 → ℕ) (A : Fin 5 → G) (e : Fin 5 → ℤ) (D : Fin 5 → G → ℤ),
    F.Nonempty ∧ F.card ≤ limit ∧
    (∀ i ∈ F, 0 < n i ∧ A i ∈ R ∧ e i ≠ 0) ∧
    (∀ i ∈ F, ∀ U, D i U ≠ 0 → U ∈ torsion 3) ∧
    (∀ i ∈ F, ∃ U, U ≠ 0 ∧ D i U ≠ 0 ∧ ∀ j ∈ F, D i ≠ D j → D j U = 0) ∧
    (∀ i ∈ F, ∀ j ∈ F, n i = n j → A i = A j → D i = D j → e i = e j) ∧
    (∀ P : G, ∑ i ∈ F, e i * D i (n i • P + A i) = 0)

theorem no_divisor_identity (geo : MultiplicationData G) (R : AddSubgroup G)
    (rat3 : ∀ X ∈ R, (3 : ℕ) • X = 0 → X = 0) {limit : ℕ} (h : limit ≤ 5)
    (rat2 : 5 ≤ limit → ((R : Set G) ∩ torsion 2).ncard ≤ 2) : ¬ DivisorIdentity R limit := by
  rintro ⟨F,n,A,e,D,hne,hF,maps,support,detect,unpaired,identity⟩
  exact uncancelled_divisor_impossible geo R rat3 F hne (hF.trans h)
    (fun eq => rat2 (eq ▸ hF)) n A e D maps support detect unpaired identity

#print axioms no_four_cover
#print axioms uncancelled_divisor_impossible
#print axioms no_divisor_identity

end OMA.SemiMagicCubes.WholeSquareMixedCubicDivisors
