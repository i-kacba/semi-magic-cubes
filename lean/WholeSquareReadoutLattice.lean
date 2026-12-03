import WholeSquareOrdinaryResultantBudget
import WholeSquareCofactorCenterMasks
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Exact index and strict-zero volume for integral linear readouts. -/
namespace OMA.SemiMagicCubes.WholeSquareReadoutLattice

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι]

def evaluation (v : ι → ℤ) : (ι → ℤ) →+ ℤ where
  toFun c := ∑ i, c i*v i
  map_zero' := by simp
  map_add' c d := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

noncomputable def content (v : ι → ℤ) : ℕ := (Finset.univ.gcd v).natAbs

def strictKernel (v : ι → ℤ) : AddSubgroup (ι → ℤ) := (evaluation v).ker

def reduction (v : ι → ℤ) (H : ℕ) : (ι → ℤ) →+ ZMod H :=
  (Int.castRingHom (ZMod H)).toAddMonoidHom.comp (evaluation v)

def congruence (v : ι → ℤ) (H : ℕ) : AddSubgroup (ι → ℤ) :=
  (reduction v H).ker

theorem mem_congruence {v : ι → ℤ} {H : ℕ} {c : ι → ℤ} :
    c∈congruence v H ↔ (H:ℤ)∣evaluation v c :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private theorem content_dvd (v : ι → ℤ) (i : ι) : (content v:ℤ)∣v i := by
  rw [content,Int.natCast_natAbs,abs_dvd]
  exact Finset.gcd_dvd (Finset.mem_univ i)

private theorem evaluation_smul (v c : ι → ℤ) (a : ℤ) :
    evaluation v (fun i => a*c i)=a*evaluation v c := by
  change (∑ i, (a*c i)*v i)=a*∑ i, c i*v i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem realizes_content (v : ι → ℤ) : ∃ c, evaluation v c=(content v:ℤ) := by
  obtain ⟨c,hc⟩ := Finset.gcd_eq_sum_mul Finset.univ v
  have eq : evaluation v c=Finset.univ.gcd v := by
    change (∑ i,c i*v i)=_
    simpa only [mul_comm] using hc.symm
  rw [content,Int.natCast_natAbs]
  by_cases h : 0≤Finset.univ.gcd v
  · exact ⟨c,by simpa only [abs_of_nonneg h] using eq⟩
  · refine ⟨fun i => (-1:ℤ)*c i,?_⟩
    rw [evaluation_smul,eq,abs_of_neg (lt_of_not_ge h)]
    ring

theorem normalize_readout (v : ι → ℤ) (hd : content v≠0) :
    ∃ (b u : ι → ℤ), evaluation b u=1 ∧ ∀ c, evaluation v c=(content v:ℤ)*evaluation b c := by
  let d : ℤ := content v
  let b := fun i => v i/d
  obtain ⟨u,hu⟩ := realizes_content v
  have mul (i : ι) : d*b i=v i := by
    exact Int.mul_ediv_cancel' (content_dvd v i)
  have f (c : ι → ℤ) : evaluation v c=d*evaluation b c := by
    change (∑ i,c i*v i)=d*∑ i,c i*b i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul i]
    ring
  have dz : d≠0 := by
    change (content v:ℤ)≠0
    exact_mod_cast hd
  refine ⟨b,u, mul_left_cancel₀ dz ?_, f⟩
  rw [←f,mul_one]
  exact hu

private theorem period {H d : ℕ} (Hpos : 0<H) (x : ℤ) :
    (H:ℤ)∣(d:ℤ)*x ↔ ((H/H.gcd d:ℕ):ℤ)∣x := by
  let G : ℤ := H.gcd d
  let h : ℤ := ((H/H.gcd d:ℕ):ℤ)
  have gd : G∣(d:ℤ) := by
    dsimp [G]
    exact_mod_cast Nat.gcd_dvd_right H d
  have ge : h*G=(H:ℤ) := by
    dsimp [h,G]
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left H d)
  have raw : WholeSquareGapRemainder.remainder (H:ℤ) d=((H/H.gcd d:ℕ):ℤ) := by
    unfold WholeSquareGapRemainder.remainder
    change (H:ℤ)/((H.gcd d:ℕ):ℤ)=((H/H.gcd d:ℕ):ℤ)
    norm_cast
  constructor
  · intro hm
    rw [←raw]
    exact WholeSquareGapRemainder.complementary_dvd (by exact_mod_cast Hpos) hm
  · intro hm
    change h∣x at hm
    rw [←ge,mul_comm h G]
    exact mul_dvd_mul gd hm

/-- The nonzero row splits off one primitive scalar congruence. -/
theorem one_row_index (v : ι → ℤ) {H : ℕ} (hp : 0<H) :
    (congruence v H).index = H/H.gcd (content v) := by
  by_cases dz : content v=0
  · have all (i : ι) : v i=0 := by simpa [dz] using content_dvd v i
    have top : congruence v H=⊤ := by
      ext c
      simp only [mem_congruence,AddSubgroup.mem_top,iff_true]
      change (H:ℤ)∣∑ i,c i*v i
      simp [all]
    rw [top,AddSubgroup.index_top,dz,Nat.gcd_zero_right,Nat.div_self hp]
  · obtain ⟨b,u,bu,sc⟩ := normalize_readout v dz
    let h := H/H.gcd (content v)
    have eq : congruence v H=(reduction b h).ker := by
      ext c
      change c∈congruence v H ↔ c∈congruence b h
      rw [mem_congruence,mem_congruence,sc]
      exact period hp _
    have on : Function.Surjective (reduction b h) := by
      intro a
      obtain ⟨z,hz⟩ := ZMod.intCast_surjective a
      refine ⟨fun i => z*u i,?_⟩
      change ((evaluation b (fun i => z*u i):ℤ):ZMod h)=a
      rw [evaluation_smul,bu,mul_one,hz]
    rw [eq,AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ on).toEquiv]
    let : NeZero h := ⟨Nat.ne_of_gt (Nat.div_pos (Nat.gcd_le_left _ hp) (Nat.gcd_pos_of_pos_left _ hp))⟩
    rw [Nat.card_eq_fintype_card,ZMod.card]

/-- The image of the congruence lattice has exactly this scalar period. -/
theorem evaluation_image (v : ι → ℤ) {H : ℕ} (hp : 0<H) (hd : content v≠0) (z : ℤ) :
    (∃ c ∈ congruence v H, evaluation v c=z) ↔
      (content v:ℤ)*((H/H.gcd (content v):ℕ):ℤ)∣z := by
  obtain ⟨b,u,bu,sc⟩ := normalize_readout v hd
  let h : ℤ := ((H/H.gcd (content v):ℕ):ℤ)
  constructor
  · rintro ⟨c,hc,rfl⟩
    have mem := mem_congruence.mp hc
    rw [sc] at mem ⊢
    exact mul_dvd_mul (dvd_refl _) ((period hp _).mp mem)
  · rintro ⟨t,rfl⟩
    refine ⟨fun i => (h*t)*u i,mem_congruence.mpr ?_,?_⟩
    · rw [sc,evaluation_smul,bu,mul_one]
      exact (period hp _).mpr (dvd_mul_right _ _)
    · rw [sc,evaluation_smul,bu,mul_one]
      ring

theorem small_evaluation_zero {v c : ι → ℤ} {H : ℕ}
    (mem : c∈congruence v H) (small : |evaluation v c|<(H:ℤ)) :
    c∈strictKernel v := by
  change evaluation v c=0
  by_contra hn
  have d : (H:ℤ)∣|evaluation v c| := by
    simpa only [dvd_abs] using mem_congruence.mp mem
  exact small.not_ge (Int.le_of_dvd (abs_pos.mpr hn) d)

/-- The coefficient of the primitive complementary direction is unique. -/
theorem strict_split (b u : ι → ℤ) (bu : evaluation b u=1) (c : ι → ℤ) :
    ∃! k : ℤ, (c-(fun i => k*u i))∈strictKernel b := by
  refine ⟨evaluation b c,?_,?_⟩
  · change evaluation b (c-(fun i => (evaluation b c)*u i))=0
    rw [map_sub,evaluation_smul,bu,mul_one,sub_self]
  · intro y hy
    change evaluation b (c-(fun i => y*u i))=0 at hy
    rw [map_sub,evaluation_smul,bu,mul_one] at hy
    exact (sub_eq_zero.mp hy).symm

/-- The Euclidean covolume squared of the strict kernel in any integral
basis completion equals the square norm of the primitive row. -/
theorem strict_gram {n : ℕ} (U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : Fin (n+1) → ℝ) (unimod : U.det^2=1)
    (bu : b ᵥ* U=Pi.single 0 1) :
    let B := U.submatrix id Fin.succ
    (Bᵀ*B).det=∑ i,b i^2 := by
  let B := U.submatrix id Fin.succ
  have row : (Pi.single 0 (1:ℝ)) ᵥ* U.adjugate=U.det • b := by
    rw [←bu,Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,Matrix.vecMul_one]
  have entry (i : Fin (n+1)) : U.adjugate 0 i=U.det*b i := by
    have e := congrFun row i
    simpa only [Matrix.single_vecMul,one_smul,Matrix.row,Pi.smul_apply,smul_eq_mul,one_mul] using e
  have sub : (Uᵀ*U).submatrix Fin.succ Fin.succ=Bᵀ*B := by
    ext i j
    simp only [B,Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
  change (Bᵀ*B).det=_
  calc
    _ = (Uᵀ*U).adjugate 0 0 := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      simp only [Fin.val_zero,zero_add,pow_zero,one_mul,Fin.succAbove_zero,sub]
    _ = ∑ i,(U.det*b i)^2 := by
      rw [Matrix.adjugate_mul_distrib,←Matrix.adjugate_transpose,Matrix.mul_apply]
      simp only [Matrix.transpose_apply,entry,pow_two]
    _ = _ := by simp only [mul_pow,unimod,one_mul]

/-- The box size must pay the full height of the minimal carrier to
escape the strict kernel. -/
theorem carrier_escape {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    {v c : ι → ℤ} {T B : ℤ} (hn : evaluation v c≠0)
    (hc : c∈congruence v (WholeSquareOrdinaryResultantBudget.leastCarrier g))
    (cb : ∀ i, |c i|≤T) (vb : ∀ i, |v i|≤B) :
    4*(g 2 2)^4 < (Fintype.card ι:ℤ)*T*B := by
  have large := WholeSquareOrdinaryResultantBudget.least_carrier_floor hg
  have d : (WholeSquareOrdinaryResultantBudget.leastCarrier g:ℤ)∣|evaluation v c| := by
    simpa only [dvd_abs] using mem_congruence.mp hc
  have le : |evaluation v c|≤∑ i, (|c i|) * (|v i|) := by
    change |∑ i,c i*v i|≤_
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => c i*v i) Finset.univ
  calc
    _ < (WholeSquareOrdinaryResultantBudget.leastCarrier g:ℤ) := large
    _ ≤ |evaluation v c| := Int.le_of_dvd (abs_pos.mpr hn) d
    _ ≤ ∑ i, (|c i|) * (|v i|) := le
    _ ≤ ∑ _ : ι, T*B := Finset.sum_le_sum fun i _ =>
      mul_le_mul (cb i) (vb i) (abs_nonneg _) ((abs_nonneg _).trans (cb i))
    _ = _ := by simp [mul_assoc]

/-- The nine actual center readings have full index H on every
primitive grid. Their joint content only involves the primes 2 and 3. -/
theorem center_index {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {r : ℤ} (hr : WholeSquareCofactorCenterCRT.total g=3*r) :
    (congruence (WholeSquareCofactorCenterMasks.mark g r)
      (WholeSquareOrdinaryResultantBudget.leastCarrier g)).index=
        WholeSquareOrdinaryResultantBudget.leastCarrier g := by
  let H := WholeSquareOrdinaryResultantBudget.leastCarrier g
  let v := WholeSquareCofactorCenterMasks.mark g r
  let N := WholeSquareQuarticNumerator.numerator g 1
  have Hpos : 0<H := WholeSquareOrdinaryResultantBudget.least_carrier_pos g
  have Npos : 0<N := by
    have h := WholeSquareQuarticNumerator.numerator_floor hg (by decide : (0:ℤ)<1)
    exact (sq_nonneg _).trans_lt (by simpa only [one_mul] using h)
  have dn : (H:ℤ)∣N :=
    (WholeSquareOrdinaryResultantBudget.least_carrier_iff hg Npos.ne').mp
      (by rw [pow_two]; exact dvd_mul_right _ _)
  have d6 : content v∣6 := by
    have h := WholeSquareCofactorCenterMasks.common_dvd_six prim hr (content_dvd v)
    exact_mod_cast h
  have gcd : H.gcd (content v)=1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    have pH : (p:ℤ)∣(H:ℤ) := by exact_mod_cast pd.trans (Nat.gcd_dvd_left H (content v))
    have six : p∣6 := pd.trans ((Nat.gcd_dvd_right H (content v)).trans d6)
    have split := WholeSquareRamifiedNumerator.numerator_split_support hg prim hp (pH.trans dn)
    rcases (hp.dvd_mul.mp (show p∣2*3 from six)) with two|three
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two
      subst p
      norm_num at split
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp three
      subst p
      norm_num at split
  change (congruence v H).index=H
  rw [one_row_index v Hpos,gcd,Nat.div_one]

/-- At the nine linear center readings, a nonzero evaluation needs
coefficients of cubic scale. -/
theorem center_escape {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    {r : ℤ} (hr : WholeSquareCofactorCenterCRT.total g=3*r)
    {c : Fin 3 × Fin 3 → ℤ} {T : ℤ}
    (mem : c∈congruence (WholeSquareCofactorCenterMasks.mark g r)
      (WholeSquareOrdinaryResultantBudget.leastCarrier g))
    (nz : evaluation (WholeSquareCofactorCenterMasks.mark g r) c≠0)
    (cb : ∀ i, |c i|≤T) :
    4*(g 2 2)^3<27*T := by
  obtain ⟨r₀,e,lo,hi⟩ := WholeSquareCofactorCenterCRT.zero_representative hg
  have equal : r₀=r := by omega
  subst r₀
  have vb (i : Fin 3 × Fin 3) : |WholeSquareCofactorCenterMasks.mark g r i|≤3*g 2 2 := by
    have le : g i.1 i.2≤g 2 2 :=
      ((hg.2.2.1 i.1).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
    have lo' := hg.2.1 i.1 i.2
    rw [WholeSquareCofactorCenterMasks.mark,abs_le]
    constructor <;> omega
  have h := carrier_escape hg nz mem cb vb
  norm_num [Fintype.card_prod] at h
  apply lt_of_mul_lt_mul_right (a:=g 2 2) _ (hg.2.1 2 2).le
  linarith only [h]

section Rows

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

private theorem evaluation_entry (M : Matrix (Fin 2) (Fin 2) ℤ)
    (c : Fin 2 → ℤ) (i : Fin 2) :
    evaluation (M i) c=(M *ᵥ c) i := by
  change (∑ j, c j*M i j)=∑ j, M i j*c j
  simp only [mul_comm]

theorem adjugate_credit (M : Matrix n n R) {Q : R} {c : n → R}
    (h : ∀ i, Q∣(M *ᵥ c) i) : ∀ i, Q∣M.det*c i := by
  have a : M.adjugate *ᵥ (M *ᵥ c)=M.det • c := by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  intro i
  have z : Q∣(M.adjugate *ᵥ (M *ᵥ c)) i := by
    change Q∣∑ j, M.adjugate i j*(M *ᵥ c) j
    exact Finset.dvd_sum fun j _ => (h j).mul_left _
  simpa only [a,Pi.smul_apply,smul_eq_mul] using z

/-- The coefficient period is exact whenever the target modulus
is coprime to the determinant. -/
theorem coprime_matrix_kernel (M : Matrix n n R) {Q : R}
    (cop : IsCoprime Q M.det) (c : n → R) :
    (∀ i, Q∣(M *ᵥ c) i) ↔ ∀ i, Q∣c i := by
  constructor
  · intro h i
    obtain ⟨x,y,e⟩ := cop
    have d := dvd_add (((dvd_refl Q).mul_left x).mul_right (c i))
      ((adjugate_credit M h i).mul_left y)
    rw [←mul_assoc,←add_mul,e,one_mul] at d
    exact d
  · intro h i
    change Q∣∑ j, M i j*c j
    exact Finset.dvd_sum fun j _ => (h j).mul_left _

/-- A unit determinant makes the common-modulus conditions as restrictive
as divisibility of every coefficient. -/
theorem unit_matrix_kernel (M : Matrix n n R) {Q : R} (u : IsUnit M.det) (c : n → R) :
    (∀ i, Q∣(M *ᵥ c) i) ↔ ∀ i, Q∣c i := by
  constructor
  · intro h i
    obtain ⟨d,hd⟩ := u
    have q := (adjugate_credit M h i).mul_left (↑d⁻¹:R)
    rwa [←hd,Units.inv_mul_cancel_left] at q
  · intro h i
    change Q∣∑ j, M i j*c j
    exact Finset.dvd_sum fun j _ => (h j).mul_left _

/-- Independent columns do not change the constraint in the unit sector. -/
theorem unit_matrix_columns {k : Type*} [Fintype k] (M : Matrix n n R) {Q : R}
    (u : IsUnit M.det) (C : Matrix n k R) :
    (∀ i j, Q∣(M*C) i j) ↔ ∀ i j, Q∣C i j := by
  constructor
  · intro h i j
    exact (unit_matrix_kernel M u (C.col j)).mp (fun i => h i j) i
  · intro h i j
    exact (unit_matrix_kernel M u (C.col j)).mpr (fun i => h i j) i

/-- Two distinct moduli multiply on the area of an independent pair. -/
theorem row_period_area (M C : Matrix (Fin 2) (Fin 2) ℤ) {A B : ℤ}
    (a : ∀ j, A∣(M*C) 0 j) (b : ∀ j, B∣(M*C) 1 j) :
    A*B∣M.det*C.det := by
  rw [←Matrix.det_mul,Matrix.det_fin_two]
  exact dvd_sub (mul_dvd_mul (a 0) (b 1)) (mul_dvd_mul (a 1) (b 0))

def mixedRows (g : ResearchClaims.Grid ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (WholeSquareMixedMinor.m g)

theorem mixedRows_det (g : ResearchClaims.Grid ℤ) :
    (mixedRows g).det=WholeSquareMixedMinor.minor g := by
  rw [Matrix.det_fin_two]
  rfl

/-- An independent pair bounded in a coefficient box must pay the mixed
modulus after removing the actual small minor. -/
theorem mixed_area_bound (g : ResearchClaims.Grid ℤ)
    (C : Matrix (Fin 2) (Fin 2) ℤ) {A B T : ℤ} (a : 0<A) (b : 0<B)
    (h₁ : ∀ j, A∣(mixedRows g*C) 0 j) (h₂ : ∀ j, B∣(mixedRows g*C) 1 j)
    (ind : C.det≠0) (box : ∀ i j, |C i j|≤T) :
    WholeSquareGapRemainder.remainder (A*B) (WholeSquareMixedMinor.minor g)≤2*T^2 := by
  have div := row_period_area (mixedRows g) C h₁ h₂
  rw [mixedRows_det] at div
  have d := WholeSquareGapRemainder.complementary_dvd (mul_pos a b) div
  have da : WholeSquareGapRemainder.remainder (A*B) (WholeSquareMixedMinor.minor g)∣|C.det| :=
    by simpa only [dvd_abs] using d
  have tp : 0≤T := (abs_nonneg (C 0 0)).trans (box 0 0)
  calc
    _ ≤ |C.det| := Int.le_of_dvd (abs_pos.mpr ind) da
    _ ≤ (|C 0 0|) * (|C 1 1|) + (|C 0 1|) * (|C 1 0|) := by
      rw [Matrix.det_fin_two,←abs_mul,←abs_mul]
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (C 0 0*C 1 1) (-(C 0 1*C 1 0))
    _ ≤ T*T+T*T := add_le_add
      (mul_le_mul (box 0 0) (box 1 1) (abs_nonneg _) tp)
      (mul_le_mul (box 0 1) (box 1 0) (abs_nonneg _) tp)
    _ = _ := by ring

private theorem minor_height {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g) :
    WholeSquareMixedMinor.minor g ≤ (g 2 2)^2 := by
  let Z := g 2 2
  have pos (i j : Fin 2) : 0 < WholeSquareMixedMinor.m g i j := by
    exact mixed_difference_pos _ _ _ _ (hg.2.1 _ _)
      (hg.2.2.1 i.castSucc j.castSucc_lt_succ) (hg.2.2.2.1 j.castSucc i.castSucc_lt_succ)
      (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
  have cell (i j : Fin 3) : g i j ≤ Z :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have cap (i j : Fin 2) : WholeSquareMixedMinor.m g i j≤Z := by
    unfold WholeSquareMixedMinor.m
    linarith only [cell i.castSucc j.succ,hg.2.1 i.castSucc j.castSucc,
      hg.2.2.1 i.succ j.castSucc_lt_succ]
  unfold WholeSquareMixedMinor.minor
  have u := mul_le_mul (cap 0 0) (cap 1 1) (pos 1 1).le (hg.2.1 2 2).le
  exact (sub_le_self _ (mul_nonneg (pos 0 1).le (pos 1 0).le)).trans
    (by simpa only [pow_two] using u)

/-- The box bound retains both moduli and uses only the actual minor
of the grid as the possible common credit. -/
theorem mixed_moduli_bound {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (C : Matrix (Fin 2) (Fin 2) ℤ) {A B T : ℤ} (a : 0<A) (b : 0<B)
    (h₁ : ∀ j, A∣(mixedRows g*C) 0 j) (h₂ : ∀ j, B∣(mixedRows g*C) 1 j)
    (ind : C.det≠0) (box : ∀ i j, |C i j|≤T) :
    A*B≤2*T^2*(g 2 2)^2 := by
  let K := WholeSquareMixedMinor.minor g
  let Z := g 2 2
  let D : ℤ := Int.gcd (A*B) K
  let Q := WholeSquareGapRemainder.remainder (A*B) K
  have qcap : Q≤2*T^2 := mixed_area_bound g C a b h₁ h₂ ind box
  have Dcap : D≤Z^2 :=
    (Int.le_of_dvd (WholeSquareMixedMinor.minor_pos_int hg) (Int.gcd_dvd_right _ _)).trans
      (minor_height hg)
  have DN : 0≤D := by dsimp [D]; positivity
  have eq : Q*D=A*B := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  calc
    _ = Q*D := eq.symm
    _ ≤ (2*T^2)*D := mul_le_mul_of_nonneg_right qcap DN
    _ ≤ (2*T^2)*Z^2 := mul_le_mul_of_nonneg_left Dcap (by positivity)

/-- Splitting coverage between the rows still requires a coefficient
box larger than the linear scale of the grid. -/
theorem split_carrier_box {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (C : Matrix (Fin 2) (Fin 2) ℤ) {A B T : ℤ} (a : 0<A) (b : 0<B)
    (cover : (WholeSquareOrdinaryResultantBudget.leastCarrier g:ℤ)∣A*B)
    (h₁ : ∀ j, A∣(mixedRows g*C) 0 j) (h₂ : ∀ j, B∣(mixedRows g*C) 1 j)
    (ind : C.det≠0) (box : ∀ i j, |C i j|≤T) :
    2*(g 2 2)^2<T^2 := by
  let Z := g 2 2
  have floor := WholeSquareOrdinaryResultantBudget.least_carrier_floor hg
  have ab := Int.le_of_dvd (mul_pos a b) cover
  have big := floor.trans_le (ab.trans (mixed_moduli_bound hg C a b h₁ h₂ ind box))
  apply lt_of_mul_lt_mul_right (a:=2*Z^2) _ (by positivity)
  change 2*Z^2*(2*Z^2)<T^2*(2*Z^2)
  linarith only [big]

/-- At the full minimal carrier, two independent inputs to the mixed
rows require a coefficient box of cubic size. -/
theorem mixed_carrier_box {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (C : Matrix (Fin 2) (Fin 2) ℤ) {T : ℤ}
    (cong : ∀ i j, (WholeSquareOrdinaryResultantBudget.leastCarrier g:ℤ)∣(mixedRows g*C) i j)
    (ind : C.det≠0) (box : ∀ i j, |C i j|≤T) :
    8*(g 2 2)^6<T^2 := by
  let H : ℤ := WholeSquareOrdinaryResultantBudget.leastCarrier g
  let Z := g 2 2
  have hp : 0<H := by dsimp [H]; exact_mod_cast WholeSquareOrdinaryResultantBudget.least_carrier_pos g
  have Hlarge : 4*Z^4<H := WholeSquareOrdinaryResultantBudget.least_carrier_floor hg
  have sq : (4*Z^4)^2<H*H := by
    rw [←pow_two]
    exact pow_lt_pow_left₀ Hlarge (by positivity) (by decide : 2≠0)
  have big := sq.trans_le (mixed_moduli_bound hg C hp hp (cong 0) (cong 1) ind box)
  apply lt_of_mul_lt_mul_right (a:=2*Z^2) _ (by positivity)
  change 8*Z^6*(2*Z^2)<T^2*(2*Z^2)
  linarith only [big]

/-- Exact two-row index in the sector coprime to the mixed minor, even
when the two periods are unequal. -/
theorem mixed_index_coprime (M : Matrix (Fin 2) (Fin 2) ℤ) {A B : ℕ}
    (a : 0<A) (b : 0<B) (cop : IsCoprime ((A:ℤ)*B) M.det) :
    (congruence (M 0) A ⊓ congruence (M 1) B).index=A*B := by
  let f := (reduction (M 0) A).prod (reduction (M 1) B)
  have ker : (congruence (M 0) A ⊓ congruence (M 1) B)=f.ker := by
    ext x
    change (reduction (M 0) A x=0 ∧ reduction (M 1) B x=0) ↔
      (reduction (M 0) A x,reduction (M 1) B x)=0
    constructor
    · rintro ⟨hl,hr⟩
      exact Prod.ext hl hr
    · intro e
      exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have onto : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective u
    obtain ⟨j,hj⟩ := ZMod.intCast_surjective v
    obtain ⟨x,y,h⟩ := cop
    have modA : ((y*M.det:ℤ):ZMod A)=1 := by
      have e := congrArg (Int.castRingHom (ZMod A)) h
      simpa only [map_add,map_mul,map_natCast,map_one,ZMod.natCast_self,zero_mul,mul_zero,
        zero_add,Int.coe_castRingHom,Int.cast_mul] using e
    have modB : ((y*M.det:ℤ):ZMod B)=1 := by
      have e := congrArg (Int.castRingHom (ZMod B)) h
      simpa only [map_add,map_mul,map_natCast,map_one,ZMod.natCast_self,zero_mul,mul_zero,
        zero_add,Int.coe_castRingHom,Int.cast_mul] using e
    let t : Fin 2 → ℤ := ![i,j]
    let c := M.adjugate *ᵥ t
    have eq (l : Fin 2) : evaluation (M l) c=M.det*t l := by
      rw [evaluation_entry]
      have m : M *ᵥ c=M.det • t := by
        dsimp only [c]
        rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
      rw [m]
      rfl
    refine ⟨fun l => y*c l,?_⟩
    apply Prod.ext
    · change ((evaluation (M 0) (fun l => y*c l):ℤ): ZMod A)=u
      rw [evaluation_smul,eq,←mul_assoc,Int.cast_mul,modA,one_mul]
      exact hi
    · change ((evaluation (M 1) (fun l => y*c l):ℤ): ZMod B)=v
      rw [evaluation_smul,eq,←mul_assoc,Int.cast_mul,modB,one_mul]
      exact hj
  rw [ker,AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ onto).toEquiv,Nat.card_prod]
  let : NeZero A := ⟨a.ne'⟩
  let : NeZero B := ⟨b.ne'⟩
  rw [Nat.card_eq_fintype_card (α:=ZMod A),Nat.card_eq_fintype_card (α:=ZMod B),ZMod.card,ZMod.card]

end Rows

section Frame

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "P" => ℤ_[13]

/-- At the required local half-depth 3s, the full phase frame imposes
coordinatewise divisibility on two mixed inputs and on all nine inputs
for the three columns of the root matrix. -/
theorem frame_period {s : ℕ} (hs : 0<s) :
    ∃ g : ResearchClaims.Grid P,
      (∀ i j, g i j^3=(WholeSquareOrdinaryResultantBudget.localValues s i j:P)) ∧
      (∀ c : Fin 2 → P, (∀ i, (13:P)^(3*s)∣
        (Matrix.of (WholeSquareMixedMinor.m g) *ᵥ c) i) ↔
          ∀ i, (13:P)^(3*s)∣c i) ∧
      (∀ C : Matrix (Fin 3) (Fin 3) P,
        (∀ i j, (13:P)^(3*s)∣(Matrix.of g*C) i j) ↔
          ∀ i j, (13:P)^(3*s)∣C i j) := by
  obtain ⟨g,cube,_,K,D,_,_,_,_⟩ :=
    WholeSquareOrdinaryResultantBudget.unit_resultant_models true hs
  have K' : IsUnit (Matrix.of (WholeSquareMixedMinor.m g)).det := by
    rw [Matrix.det_fin_two]
    exact K
  exact ⟨g,cube,fun c => unit_matrix_kernel _ K' c,fun C => unit_matrix_columns _ D C⟩

end Frame

#print axioms normalize_readout
#print axioms strict_split
#print axioms strict_gram
#print axioms one_row_index
#print axioms evaluation_image
#print axioms small_evaluation_zero
#print axioms carrier_escape
#print axioms center_index
#print axioms center_escape
#print axioms adjugate_credit
#print axioms coprime_matrix_kernel
#print axioms unit_matrix_kernel
#print axioms unit_matrix_columns
#print axioms row_period_area
#print axioms mixedRows_det
#print axioms mixed_area_bound
#print axioms mixed_moduli_bound
#print axioms split_carrier_box
#print axioms mixed_carrier_box
#print axioms mixed_index_coprime
#print axioms frame_period

end OMA.SemiMagicCubes.WholeSquareReadoutLattice
