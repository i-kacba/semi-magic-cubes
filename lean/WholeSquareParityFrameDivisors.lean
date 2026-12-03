import WholeSquareParityFrameCosetChecks

/-! Separation of the four-term divisor equations by multiplier and by
translation class. A zero multiplier contributes the zero divisor. -/
namespace OMA.SemiMagicCubes.WholeSquareParityFrameDivisors

open WholeSquareMixedCubicDivisors (torsion MultiplicationData common_kernel)
open WholeSquareParityFrameCosetChecks (no_three_kernel_cover)
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- A nonempty intersection of affine multiplication fibres is a translate
of the common kernel, with the exact cardinality for either sign of each
multiplier. -/
theorem signed_intersection_card (geo : MultiplicationData G) {m n : ℤ} (hm : m≠0)
    {P A B U V : G} (hu : m • P+A=U) (hv : n • P+B=V) :
    ({Q | m • Q+A=U ∧ n • Q+B=V} : Set G).ncard = (m.natAbs.gcd n.natAbs)^2 := by
  have e : ({Q | m • Q+A=U ∧ n • Q+B=V} : Set G) =
      (fun X => P+X) '' torsion (m.natAbs.gcd n.natAbs) := by
    ext Q
    constructor
    · rintro ⟨hq,hq'⟩
      refine ⟨Q-P, ?_, by abel⟩
      rw [← common_kernel]
      change m.natAbs • (Q-P)=0 ∧ n.natAbs • (Q-P)=0
      rw [natAbs_nsmul_eq_zero,natAbs_nsmul_eq_zero,smul_sub,smul_sub,
        add_right_cancel (hq.trans hu.symm),add_right_cancel (hq'.trans hv.symm),sub_self,sub_self]
      exact ⟨rfl,rfl⟩
    · rintro ⟨X,hX,rfl⟩
      rw [← common_kernel] at hX
      obtain ⟨h1,h2⟩ := hX
      change m.natAbs • X=0 at h1
      change n.natAbs • X=0 at h2
      rw [natAbs_nsmul_eq_zero] at h1 h2
      change m • (P+X)+A=U ∧ n • (P+X)+B=V
      simpa [smul_add,h1,h2] using And.intro hu hv
  rw [e,Set.ncard_image_of_injective _ (fun _ _ h => add_left_cancel h),
    geo.card _ (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm))]

structure Term (G : Type*) where
  level : ℕ
  shift : G
  zeroAt : G
  poleAt : G

noncomputable def Term.ord (a : Term G) (Q : G) : ℤ :=
  if a.level=0 then 0 else
    (if a.level • Q+a.shift=a.zeroAt then 1 else 0) -
    (if a.level • Q+a.shift=a.poleAt then 1 else 0)

def Term.reverse (a : Term G) : Term G := ⟨a.level,a.shift,a.poleAt,a.zeroAt⟩

theorem Term.reverse_ord (a : Term G) (Q : G) : a.reverse.ord Q = -a.ord Q := by
  unfold Term.ord Term.reverse
  split_ifs <;> omega

def Term.inOrbit (R : AddSubgroup G) (M : ℕ) (A : G) (a : Term G) : Prop :=
  a.level=M ∧ a.shift-A∈R

noncomputable def Term.orbitOrd (R : AddSubgroup G) (M : ℕ) (A : G) (a : Term G) (Q : G) : ℤ :=
  if a.inOrbit R M A then a.ord Q else 0

theorem Term.reverse_orbitOrd (R : AddSubgroup G) (M : ℕ) (A : G) (a : Term G) (Q : G) :
    a.reverse.orbitOrd R M A Q = -a.orbitOrd R M A Q := by
  have e : a.reverse.inOrbit R M A = a.inOrbit R M A := rfl
  simp only [Term.orbitOrd,e,Term.reverse_ord]
  split_ifs <;> simp

private theorem top_nonpos {ι : Type*} (geo : MultiplicationData G) (F : Finset ι)
    (card : F.card≤4) (D : ι→Term G) {M : ℕ}
    (bound : ∀ i∈F, (D i).level≤M) (total : ∀ Q, ∑ i∈F, (D i).ord Q=0) (Q : G) :
    ∑ i∈F.filter (fun i => (D i).level=M), (D i).ord Q ≤ 0 := by
  by_contra! pos
  obtain ⟨i,hi,ine⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  have itop := (Finset.mem_filter.mp hi).2
  have hM : 0<M := by
    apply Nat.pos_of_ne_zero
    intro e
    exact ine (by simp [Term.ord,itop,e])
  let small := F.filter fun j => 0<(D j).level ∧ (D j).level<M
  have size : Fintype.card ↥small≤3 := by
    rw [Fintype.card_coe]
    have proper : small ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun eq => ?_⟩
      have hit : i∈small := eq.symm ▸ (Finset.mem_filter.mp hi).1
      exact (Nat.not_lt_of_ge itop.ge) (Finset.mem_filter.mp hit).2.2
    have := Finset.card_lt_card proper
    omega
  let m (j : ↥small) : ℤ := (D j).level
  let B (j : ↥small) : G := (D j).poleAt - ((D j).level • Q+(D j).shift)
  have mp (j : ↥small) : 0<(D j).level := (Finset.mem_filter.mp j.property).2.1
  have mn (j : ↥small) : m j≠0 := by
    change ((D j).level:ℤ)≠0
    exact_mod_cast (mp j).ne'
  have ml (j : ↥small) : (m j).natAbs < M := by
    change (D j).level < M
    exact (Finset.mem_filter.mp j.property).2.2
  apply no_three_kernel_cover size geo hM m B mn ml
  intro k hk
  change M • k=0 at hk
  have inv : ∑ j∈F.filter (fun j => (D j).level=M), (D j).ord (Q+k) =
      ∑ j∈F.filter (fun j => (D j).level=M), (D j).ord Q := by
    apply Finset.sum_congr rfl
    intro j hj
    have zj : (D j).level • k=0 := (Finset.mem_filter.mp hj).2.symm ▸ hk
    simp [Term.ord,zj]
  have split := Finset.sum_filter_add_sum_filter_not F (fun j => (D j).level=M)
    (fun j => (D j).ord (Q+k))
  rw [inv,total (Q+k)] at split
  have neg : ∑ j∈F.filter (fun j => ¬ (D j).level=M), (D j).ord (Q+k) <
      ∑ j∈F.filter (fun j => ¬ (D j).level=M), (0:ℤ) := by
    rw [Finset.sum_const_zero]
    linarith
  obtain ⟨j,hj,hjn⟩ := Finset.exists_lt_of_sum_lt neg
  obtain ⟨jf,jne⟩ := Finset.mem_filter.mp hj
  have jn : (D j).level≠0 := by
    intro e
    simp [Term.ord,e] at hjn
  have jp : (D j).level • (Q+k)+(D j).shift=(D j).poleAt := by
    by_contra h
    unfold Term.ord at hjn
    rw [if_neg jn,if_neg h,sub_zero] at hjn
    split_ifs at hjn <;> omega
  let idx : ↥small := ⟨j,Finset.mem_filter.mpr ⟨jf,Nat.pos_of_ne_zero jn,lt_of_le_of_ne (bound j jf) jne⟩⟩
  refine Set.mem_iUnion.mpr ⟨idx,?_⟩
  change ((D j).level:ℤ) • k = (D j).poleAt-((D j).level • Q+(D j).shift)
  rw [natCast_zsmul,← jp,nsmul_add]
  abel

theorem top_balanced {ι : Type*} (geo : MultiplicationData G) (F : Finset ι)
    (card : F.card≤4) (D : ι→Term G) {M : ℕ}
    (bound : ∀ i∈F, (D i).level≤M) (total : ∀ Q, ∑ i∈F, (D i).ord Q=0) (Q : G) :
    ∑ i∈F.filter (fun i => (D i).level=M), (D i).ord Q = 0 := by
  refine le_antisymm (top_nonpos geo F card D bound total Q) ?_
  have neg := top_nonpos geo F card (fun i => (D i).reverse) (M:=M) bound
    (fun Q => by simp only [Term.reverse_ord,Finset.sum_neg_distrib,total Q,neg_zero]) Q
  change ∑ i∈F.filter (fun i => (D i).level=M), (D i).reverse.ord Q ≤ 0 at neg
  simp only [Term.reverse_ord,Finset.sum_neg_distrib] at neg
  linarith

/-- The full zero divisor separates at every level, including zero and
arbitrary gaps in the list of multipliers. -/
theorem level_balanced {ι : Type*} (geo : MultiplicationData G) (D : ι→Term G)
    (M : ℕ) (Q : G) {F : Finset ι} (card : F.card≤4)
    (total : ∀ P, ∑ i∈F, (D i).ord P=0) :
    ∑ i∈F.filter (fun i => (D i).level=M), (D i).ord Q=0 := by
  generalize he : F.sup (fun i => (D i).level) = N
  have bound : ∀ i∈F, (D i).level≤N := fun i hi => he ▸ Finset.le_sup (f:=fun i => (D i).level) hi
  clear he
  induction N generalizing F with
  | zero =>
    apply Finset.sum_eq_zero
    intro i hi
    have hz : (D i).level=0 := Nat.eq_zero_of_le_zero (bound i (Finset.mem_filter.mp hi).1)
    simp [Term.ord,hz]
  | succ N ih =>
    have top := top_balanced geo F card D bound total
    by_cases h : M=N+1
    · simpa only [h] using top Q
    let lower := F.filter (fun i => ¬ (D i).level=N+1)
    have low_bound : ∀ i∈lower, (D i).level≤N := by
      intro i hi
      have h := Finset.mem_filter.mp hi
      have := bound i h.1
      omega
    have low_total : ∀ P, ∑ i∈lower, (D i).ord P=0 := by
      intro P
      have e := Finset.sum_filter_add_sum_filter_not F (fun i => (D i).level=N+1)
        (fun i => (D i).ord P)
      rw [top P,total P,zero_add] at e
      exact e
    have low := ih ((Finset.card_filter_le _ _).trans card) low_total low_bound
    rw [Finset.filter_filter] at low
    have filt : F.filter (fun i => ¬ (D i).level=N+1 ∧ (D i).level=M) =
        F.filter (fun i => (D i).level=M) := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hf,_,hm⟩ => ⟨hf,hm⟩,fun ⟨hf,hm⟩ =>
        ⟨hf,fun e => h (hm.symm.trans e),hm⟩⟩
    rwa [filt] at low

private theorem ord_zero_outside (R : AddSubgroup G) (a : Term G) (Q : G)
    (hz : a.zeroAt∈R) (hp : a.poleAt∈R) (no : a.level • Q+a.shift ∉ R) : a.ord Q=0 := by
  have z : a.level • Q+a.shift≠a.zeroAt := fun e => no (e.symm ▸ hz)
  have p : a.level • Q+a.shift≠a.poleAt := fun e => no (e.symm ▸ hp)
  simp [Term.ord,z,p]

/-- At a fixed level the fibres also separate by translation modulo the
subgroup containing the zero and pole targets. -/
theorem orbit_balanced {ι : Type*} (geo : MultiplicationData G) (D : ι→Term G)
    (R : AddSubgroup G) (M : ℕ) (A Q : G) {F : Finset ι} (card : F.card≤4)
    (targets : ∀ i∈F, (D i).zeroAt∈R ∧ (D i).poleAt∈R)
    (total : ∀ P, ∑ i∈F, (D i).ord P=0) :
    ∑ i∈F, (D i).orbitOrd R M A Q=0 := by
  change ∑ i∈F, (if (D i).inOrbit R M A then (D i).ord Q else 0)=0
  rw [← Finset.sum_filter]
  by_cases base : M • Q+A∈R
  · rw [Finset.sum_subset (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.1⟩)]
    · exact level_balanced geo D M Q card total
    · intro i hi hn
      obtain ⟨hi,hM⟩ := Finset.mem_filter.mp hi
      have diff : (D i).shift-A∉R := fun h => hn (Finset.mem_filter.mpr ⟨hi,hM,h⟩)
      apply ord_zero_outside R _ _ (targets i hi).1 (targets i hi).2
      intro mem
      have e : ((D i).level • Q+(D i).shift)-(M • Q+A)=(D i).shift-A := by rw [hM]; abel
      exact diff (e ▸ R.sub_mem mem base)
  · apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hi,hM,hs⟩ := Finset.mem_filter.mp hi
    apply ord_zero_outside R _ _ (targets i hi).1 (targets i hi).2
    intro mem
    have e : ((D i).level • Q+(D i).shift)-((D i).shift-A)=M • Q+A := by rw [hM]; abel
    exact base (e ▸ R.sub_mem mem hs)

/-- The convenient equality form used for the four cross-ratio relations. -/
theorem orbit_four (geo : MultiplicationData G) (R : AddSubgroup G) (M : ℕ) (A Q : G)
    (a b c d : Term G)
    (ha : a.zeroAt∈R ∧ a.poleAt∈R) (hb : b.zeroAt∈R ∧ b.poleAt∈R)
    (hc : c.zeroAt∈R ∧ c.poleAt∈R) (hd : d.zeroAt∈R ∧ d.poleAt∈R)
    (eq : ∀ P, a.ord P+b.ord P=c.ord P+d.ord P) :
    a.orbitOrd R M A Q+b.orbitOrd R M A Q=c.orbitOrd R M A Q+d.orbitOrd R M A Q := by
  let D : Fin 4 → Term G := ![a,b,c.reverse,d.reverse]
  have ends : ∀ i, (D i).zeroAt∈R ∧ (D i).poleAt∈R := by
    intro i
    fin_cases i <;> simp [D,Term.reverse,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]
  have total : ∀ P, ∑ i : Fin 4, (D i).ord P=0 := by
    intro P
    simp [D,Fin.sum_univ_four,Term.reverse_ord]
    linarith [eq P]
  have h := orbit_balanced geo D R M A Q (F:=Finset.univ) (by simp) (fun i _ => ends i) total
  simp [D,Fin.sum_univ_four,Term.reverse_orbitOrd] at h
  linarith

#print axioms signed_intersection_card
#print axioms top_balanced
#print axioms level_balanced
#print axioms orbit_balanced
#print axioms orbit_four

end OMA.SemiMagicCubes.WholeSquareParityFrameDivisors
