import WholeSquareSexticCorePhase

/-! The two- and three-phase parts, counted over all nine real crossings. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticMatchParts

open ResearchClaims WholeSquareRunge WholeSquareSexticWeightedLocal WholeSquareSexticWeightedGrid
open WholeSquareSexticWeightedProfile WholeSquareSexticActualAverage WholeSquareSexticCorePhase
open WholeSquareSexticPhaseNorm
open scoped Classical

abbrev Cross := I × I

def on : Axis → Cross → Prop
  | .inl r, t => t.1=r
  | .inr c, t => t.2=c

def acrossIndex : Axis → Cross → I
  | .inl _, t => t.2
  | .inr _, t => t.1

def phases {g : Grid ℤ} {p : ℕ} {r : I} {k f : ℕ} (Q : Profile g p r k f)
    (hp : p.Prime) (j : I) : ZMod p := by
  let : Fact p.Prime := ⟨hp⟩
  exact (Q.b j:ZMod p)/(Q.a j:ZMod p)

theorem phase_iff {g : Grid ℤ} {p : ℕ} {r : I} {k f : ℕ} (Q : Profile g p r k f)
    (hp : p.Prime) (j l : I) :
    phases Q hp j=phases Q hp l ↔ agrees p Q.a Q.b j l := by
  let : Fact p.Prime := ⟨hp⟩
  have un (i : I) : (Q.a i:ZMod p)≠0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (Q.aUnit i)
  unfold phases agrees
  rw [div_eq_div_iff (un j) (un l),←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · intro h
    exact sub_eq_zero.mpr h.symm
  · intro h
    exact (sub_eq_zero.mp h).symm

def three {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (p : ℕ) : Prop :=
  ∃ (hp : p.Prime) (pd : p∣sharedProduct hg), p%3=1 ∧
    Function.Injective (phases (active hg prim hp pd).profile hp)

def two {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (p : ℕ) : Prop :=
  ∃ (hp : p.Prime) (pd : p∣sharedProduct hg), p%3=1 ∧
    let v := phases (active hg prim hp pd).profile hp
    ¬ (v 0=v 1 ∧ v 1=v 2) ∧ ¬ Function.Injective v

def mismatch {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (t : Cross) (p : ℕ) : Prop :=
  ∃ (hp : p.Prime) (pd : p∣sharedProduct hg), p%3=1 ∧
    let a := active hg prim hp pd
    let v := phases a.profile hp
    on a.loc t ∧ v (leftCol (acrossIndex a.loc t)) ≠ v (rightCol (acrossIndex a.loc t))

def pairWidth {g : Grid ℤ} (hg : SortedRootGrid g) (t : Cross) :=
  shared hg (.inl t.1)*shared hg (.inr t.2)

noncomputable def U {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (t : Cross) :=
  supportedPart (pairWidth hg t) (mismatch hg prim t)

noncomputable def N {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (t : Cross) :=
  supportedPart (pairWidth hg t) (fun p => ¬mismatch hg prim t p)

noncomputable def J {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :=
  supportedPart (sharedProduct hg) (three hg prim)

noncomputable def L {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :=
  supportedPart (sharedProduct hg) (two hg prim)

def eligibleB {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (p : ℕ) :=
  ¬ ordinary hg prim p ∧ onePower hg prim p

noncomputable def Jb {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :=
  supportedPart (J hg prim) (eligibleB hg prim)

noncomputable def J0 {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :=
  supportedPart (J hg prim) (fun p => ¬eligibleB hg prim p)

theorem supported_partition {n : ℕ} (np : 0<n) (P : ℕ → Prop) :
    supportedPart n P*supportedPart n (fun p => ¬P p)=n := by
  apply Nat.eq_of_factorization_eq (mul_pos (supportedPart_pos _ _) (supportedPart_pos _ _)).ne' np.ne'
  intro p
  rw [Nat.factorization_mul (supportedPart_pos _ _).ne' (supportedPart_pos _ _).ne',Finsupp.add_apply,
    supportedPart_depth,supportedPart_depth]
  by_cases h : P p <;> simp [h]

private theorem pairWidth_pos {g : Grid ℤ} (hg : SortedRootGrid g) (t : Cross) : 0<pairWidth hg t :=
  mul_pos (shared_pos hg _) (shared_pos hg _)

theorem pairWidth_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (t : Cross) :
    pairWidth hg t∣sharedProduct hg := by
  unfold pairWidth sharedProduct
  rw [Fintype.prod_sum_type]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ t.1))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ t.2))

private theorem loc_depth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) (i : Axis) :
    (shared hg i).factorization p =
      if i=(active hg prim hp pd).loc then (sharedProduct hg).factorization p else 0 := by
  let a := active hg prim hp pd
  change (shared hg i).factorization p =
      if i=a.loc then (sharedProduct hg).factorization p else 0
  by_cases h : i=a.loc
  · rw [if_pos h,h]
    exact a.depth
  · rw [if_neg h]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hi
    have d := Nat.dvd_gcd hi a.divides
    rw [(shared_coprime hg prim h).gcd_eq_one] at d
    exact hp.not_dvd_one d

private theorem pair_depth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) (t : Cross) :
    (pairWidth hg t).factorization p =
      if on (active hg prim hp pd).loc t then (sharedProduct hg).factorization p else 0 := by
  unfold pairWidth
  rw [Nat.factorization_mul (shared_pos hg _).ne' (shared_pos hg _).ne',Finsupp.add_apply,
    loc_depth hg prim hp pd,loc_depth hg prim hp pd]
  cases (active hg prim hp pd).loc with
  | inl i => by_cases q : t.1=i <;> simp [on,q]
  | inr j => by_cases q : t.2=j <;> simp [on,q]

private theorem mismatch_iff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) (t : Cross) :
    mismatch hg prim t p ↔
      p%3=1 ∧ on (active hg prim hp pd).loc t ∧
        phases (active hg prim hp pd).profile hp (leftCol (acrossIndex (active hg prim hp pd).loc t)) ≠
        phases (active hg prim hp pd).profile hp (rightCol (acrossIndex (active hg prim hp pd).loc t)) := by
  constructor
  · rintro ⟨hp',pd',h⟩
    exact h
  · intro h
    exact ⟨hp,pd,h⟩

private theorem three_iff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) :
    three hg prim p ↔ p%3=1 ∧ Function.Injective (phases (active hg prim hp pd).profile hp) := by
  constructor
  · rintro ⟨hp',pd',h⟩
    exact h
  · intro h
    exact ⟨hp,pd,h⟩

private theorem two_iff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) :
    two hg prim p ↔ p%3=1 ∧ let v := phases (active hg prim hp pd).profile hp
      ¬ (v 0=v 1 ∧ v 1=v 2) ∧ ¬ Function.Injective v := by
  constructor
  · rintro ⟨hp',pd',h⟩
    exact h
  · intro h
    exact ⟨hp,pd,h⟩

private theorem injective_iff {α : Type*} (f : I → α) :
    Function.Injective f ↔ f 0≠f 1 ∧ f 0≠f 2 ∧ f 1≠f 2 := by
  constructor
  · intro h
    exact ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩
  · rintro ⟨a,b,c⟩ i j
    intro h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact False.elim (a h)
      | exact False.elim (b h)
      | exact False.elim (c h)
      | exact False.elim (a h.symm)
      | exact False.elim (b h.symm)
      | exact False.elim (c h.symm)

private theorem repeated {α : Type*} [DecidableEq α] (a : Axis) (f : I → α) (k : ℕ) :
    (∑ t : Cross, if on a t ∧ f (leftCol (acrossIndex a t))≠f (rightCol (acrossIndex a t))
      then k else 0) = k*(∑ j : I, if f (leftCol j)=f (rightCol j) then 0 else 1) := by
  cases a with
  | inl i =>
    fin_cases i <;> simp [Fintype.sum_prod_type,Fin.sum_univ_three,on,acrossIndex,Nat.mul_add,mul_ite]
  | inr j =>
    fin_cases j <;> simp [Fintype.sum_prod_type,Fin.sum_univ_three,on,acrossIndex,Nat.mul_add,mul_ite]

/-- Each three-phase prime occurs three times among the unmatched crossing
parts. Each two-phase prime occurs twice. -/
theorem counts {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (∏ t : Cross,U hg prim t)=(J hg prim)^3*(L hg prim)^2 := by
  apply Nat.eq_of_factorization_eq (Finset.prod_pos fun _ _ => supportedPart_pos _ _).ne'
    (mul_pos (pow_pos (supportedPart_pos _ _) 3) (pow_pos (supportedPart_pos _ _) 2)).ne'
  intro p
  rw [Nat.factorization_prod (fun _ _ => (supportedPart_pos _ _).ne'),Finsupp.finsetSum_apply,
    Nat.factorization_mul (pow_pos (supportedPart_pos _ _) 3).ne' (pow_pos (supportedPart_pos _ _) 2).ne']
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    supportedPart_depth]
  by_cases hp : p.Prime
  · by_cases pd : p∣sharedProduct hg
    · simp only [mismatch_iff hg prim hp pd,three_iff hg prim hp pd,two_iff hg prim hp pd]
      let a := active hg prim hp pd
      let f := phases a.profile hp
      let k := (sharedProduct hg).factorization p
      by_cases sp : p%3=1
      · simp only [sp,true_and]
        have e :
            (∑ t : Cross, if on a.loc t ∧ f (leftCol (acrossIndex a.loc t))≠
              f (rightCol (acrossIndex a.loc t)) then (pairWidth hg t).factorization p else 0) =
              ∑ t : Cross, if on a.loc t ∧ f (leftCol (acrossIndex a.loc t))≠
                f (rightCol (acrossIndex a.loc t)) then k else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [pair_depth hg prim hp pd]
          by_cases h : on a.loc t <;> simp [a] at h ⊢ <;> simp [h,k]
        change _ = 3*(if Function.Injective f then k else 0)+
          2*(if ¬(f 0=f 1 ∧ f 1=f 2) ∧ ¬Function.Injective f then k else 0)
        rw [e,repeated,WholeSquareSexticMarkingObstruction.marking_count]
        simp only [←injective_iff]
        by_cases flat : f 0=f 1 ∧ f 1=f 2
        · have ni : ¬Function.Injective f := fun h => (by decide : (0:I)≠1) (h flat.1)
          simp [flat,ni]
        · by_cases inj : Function.Injective f <;> simp [flat,inj] <;> ring
      · simp [sp]
    · have hJ : ¬three hg prim p := fun ⟨_,d,_⟩ => pd d
      have hL : ¬two hg prim p := fun ⟨_,d,_⟩ => pd d
      have hU (t : Cross) : ¬mismatch hg prim t p := fun ⟨_,d,_⟩ => pd d
      simp [hJ,hL,hU]
  · have hJ : ¬three hg prim p := fun ⟨d,_,_⟩ => hp d
    have hL : ¬two hg prim p := fun ⟨d,_,_⟩ => hp d
    have hU (t : Cross) : ¬mismatch hg prim t p := fun ⟨d,_,_⟩ => hp d
    simp [hJ,hL,hU]

private theorem phase_match {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (pd : p∣sharedProduct hg) (t : Cross)
    (hon : on (active hg prim hp pd).loc t) (hn : ¬mismatch hg prim t p) :
    let a := active hg prim hp pd
    p%3≠1 ∨ agrees p a.profile.a a.profile.b
      (leftCol (acrossIndex a.loc t)) (rightCol (acrossIndex a.loc t)) := by
  by_cases sp : p%3=1
  · right
    apply (phase_iff _ hp _ _).mp
    by_contra ne
    exact hn ((mismatch_iff hg prim hp pd t).mpr ⟨sp,hon,ne⟩)
  · exact Or.inl sp

theorem matched_divides {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (t : Cross) : fCross hg t.1 t.2*(N hg prim t:ℤ)^3 ∣ 3*difference g t.1 t.2 := by
  have h : (N hg prim t:ℤ)^3 ∣ 3*coreDifference g t.1 t.2 := by
    by_cases z : 3*coreDifference g t.1 t.2=0
    · rw [z]
      exact dvd_zero _
    let n := N hg prim t
    rw [←Int.natCast_pow,Int.ofNat_dvd_left]
    apply (Nat.factorization_prime_le_iff_dvd (pow_pos (supportedPart_pos _ _) 3).ne'
      (Int.natAbs_ne_zero.mpr z)).mp
    intro p hp
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,supportedPart_depth]
    by_cases nm : mismatch hg prim t p
    · simp [nm]
    · simp only [nm,not_false_eq_true,if_true]
      by_cases pd : p∣pairWidth hg t
      · have d := pd.trans (pairWidth_dvd hg t)
        let a := active hg prim hp d
        have hon : on a.loc t := by
          by_contra he
          have e := pair_depth hg prim hp d t
          change (pairWidth hg t).factorization p=
            (if on a.loc t then (sharedProduct hg).factorization p else 0) at e
          rw [if_neg he] at e
          exact (hp.factorization_pos_of_dvd (pairWidth_pos hg t).ne' pd).ne' e
        have h := matched_local (sortedAxis hg a.loc) (primitiveAxis prim a.loc) hp a.profile
          (acrossIndex a.loc t) (phase_match hg prim hp d t hon nm)
        have eq : coreDifference (atAxis g a.loc) (index a.loc) (acrossIndex a.loc t)=
            coreDifference g t.1 t.2 := by
          cases ea : a.loc with
          | inl r =>
            have er : t.1=r := by simpa [ea,on] using hon
            rw [er]
            rfl
          | inr c =>
            have ec : t.2=c := by simpa [ea,on] using hon
            rw [ec]
            exact coreDifference_flip g c t.1
        rw [eq] at h
        rw [pair_depth hg prim hp d t,if_pos hon]
        exact (power_iff hp z).mp h
      · simp [Nat.factorization_eq_zero_of_not_dvd pd]
  rw [difference_factors hg prim]
  rw [show 3*(fCross hg t.1 t.2*coreDifference g t.1 t.2)=
    fCross hg t.1 t.2*(3*coreDifference g t.1 t.2) by ring]
  exact mul_dvd_mul dvd_rfl h

theorem jl_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    J hg prim*L hg prim∣sharedProduct hg := by
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_pos (supportedPart_pos _ _) (supportedPart_pos _ _)).ne' (sharedProduct_pos hg).ne').mp
  intro p hp
  rw [Nat.factorization_mul (supportedPart_pos _ _).ne' (supportedPart_pos _ _).ne',Finsupp.add_apply]
  simp only [supportedPart_depth]
  by_cases h : three hg prim p
  · obtain ⟨ha,hd,sp,i⟩ := h
    have no : ¬two hg prim p := fun w => ((two_iff hg prim ha hd).mp w).2.2 i
    simp [three_iff hg prim ha hd,sp,i,no]
  · simp only [h,if_false,zero_add]
    split <;> simp

theorem jb_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    Jb hg prim∣onePowerPart hg prim := by
  apply (Nat.factorization_prime_le_iff_dvd (supportedPart_pos _ _).ne' (supportedPart_pos _ _).ne').mp
  intro p hp
  have j := (Nat.factorization_prime_le_iff_dvd
    (supportedPart_pos _ _ : 0<J hg prim).ne' (sharedProduct_pos hg).ne').mpr
      (supportedPart_dvd _ _) p hp
  rw [supportedPart_depth,supportedPart_depth]
  by_cases b : ¬ordinary hg prim p ∧ onePower hg prim p
  · have h : eligibleB hg prim p := b
    rw [if_pos h,if_pos b]
    exact j
  · have h : ¬eligibleB hg prim p := b
    rw [if_neg h,if_neg b]

noncomputable def Astar {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) : ℤ :=
  (totalC hg/(J hg prim*L hg prim:ℤ))*(totalG hg/(J hg prim*L hg prim:ℤ))

noncomputable def remaining {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) : ℤ :=
  (ordinaryPart hg prim:ℤ)^4*((onePowerPart hg prim:ℤ)/(Jb hg prim:ℤ))*
    (WholeSquareCanonicalFibres.content g:ℤ)*(ordinaryStrip hg prim:ℤ)

/-- The weighted common minor and the real nine-crossing average,
with every phase part obtained from the primitive grid itself. -/
theorem full_average {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    ∃ P Q : Axis → WholeSquareRunge.Data,
      (∀ a j, WholeSquareRunge.Joint.entry (P a) j=atAxis g a (leftCol (index a)) j) ∧
      (∀ a j, WholeSquareRunge.Joint.entry (Q a) j=atAxis g a (rightCol (index a)) j) ∧
      (∀ a, (P a).d=scale hg a ∧ (Q a).d=scale hg a) ∧
      16*(Astar hg prim*remaining hg prim)^2*g 2 2^32 <
        3^20*(∏ a : Axis,gap hg a)^2*(∏ a : Axis,score hg a (P a) (Q a))*(J0 hg prim:ℤ)^2 := by
  have positive (t : Cross) : 0<(N hg prim t:ℤ) ∧ 0<(U hg prim t:ℤ) := by
    exact ⟨by exact_mod_cast supportedPart_pos _ _,by exact_mod_cast supportedPart_pos _ _⟩
  have partition (t : Cross) :
      (N hg prim t:ℤ)*(U hg prim t:ℤ)=(shared hg (.inl t.1):ℤ)*(shared hg (.inr t.2):ℤ) := by
    have h := supported_partition (pairWidth_pos hg t) (mismatch hg prim t)
    have h' : U hg prim t*N hg prim t=pairWidth hg t := h
    rw [mul_comm] at h'
    exact_mod_cast h'
  have all : (∏ t : Cross,(U hg prim t:ℤ))=(J hg prim:ℤ)^3*(L hg prim:ℤ)^2 := by
    exact_mod_cast counts hg prim
  have JL : (J hg prim:ℤ)*(L hg prim:ℤ)∣totalG hg := by
    unfold totalG
    exact_mod_cast jl_dvd hg prim
  have posJL : 0<(J hg prim:ℤ)*(L hg prim:ℤ) := mul_pos
    (by exact_mod_cast supportedPart_pos _ _) (by exact_mod_cast supportedPart_pos _ _)
  have split : (J hg prim:ℤ)=(Jb hg prim:ℤ)*(J0 hg prim:ℤ) := by
    exact_mod_cast (supported_partition (supportedPart_pos _ _ : 0<J hg prim) (eligibleB hg prim)).symm
  have jb : 0<(Jb hg prim:ℤ) := by exact_mod_cast supportedPart_pos _ _
  have sub : (Jb hg prim:ℤ)∣(onePowerPart hg prim:ℤ) := by exact_mod_cast jb_dvd hg prim
  exact actual_average hg prim _ _ _ _ _ _ positive partition (matched_divides hg prim) all JL posJL split jb sub

theorem j_norm {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (J hg prim:ℤ)^3 ∣ carrier (core g) := by
  by_cases ne : carrier (core g)=0
  · rw [ne]
    exact dvd_zero _
  rw [←Int.natCast_pow,Int.ofNat_dvd_left]
  apply (Nat.factorization_prime_le_iff_dvd (pow_pos (supportedPart_pos _ _) 3).ne'
    (Int.natAbs_ne_zero.mpr ne)).mp
  intro p hp
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,supportedPart_depth]
  by_cases h : three hg prim p
  · rw [if_pos h]
    obtain ⟨hp',pd,_,inj⟩ := h
    let a := active hg prim hp' pd
    have eq (j l : I) (ne : j≠l) : ¬agrees p a.profile.a a.profile.b j l :=
      fun ha => ne (inj ((phase_iff a.profile hp' j l).mpr ha))
    have d := norm_credit (sortedAxis hg a.loc) (primitiveAxis prim a.loc) hp' a.profile eq
    have e : carrier (core (atAxis g a.loc))=carrier (core g) := by
      cases h : a.loc with
      | inl r => rfl
      | inr c =>
        have e' : core (atAxis g (.inr c))=(fun i j => core g j i) := by
          funext i j
          exact core_flip g i j
        rw [e',carrier_transpose]
    rw [e] at d
    exact (power_iff hp ne).mp d
  · simp [h]

theorem norm_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (J0 hg prim:ℤ)^3*(totalC hg)^2 ≤ 27*g 2 2^6 := by
  have d : (J0 hg prim:ℤ) ∣ (J hg prim:ℤ) := by exact_mod_cast supportedPart_dvd _ _
  have div := (pow_dvd_pow_of_dvd d 3).trans (j_norm hg prim)
  have fac : carrier g=(totalC hg)^2*carrier (core g) := by
    rw [carrier_factors g (core g) (fun i => scale hg (.inl i))
      (fun j => scale hg (.inr j)) (core_scale hg prim)]
    rw [totalC,Fintype.prod_sum_type]
  have dvd : (J0 hg prim:ℤ)^3*(totalC hg)^2∣carrier g := by
    rw [fac,mul_comm ((J0 hg prim:ℤ)^3)]
    exact mul_dvd_mul dvd_rfl div
  have cap (i j : I) : g i j≤g 2 2 :=
    ((hg.2.2.2.1 j).monotone (Fin.le_last i)).trans ((hg.2.2.1 2).monotone (Fin.le_last j))
  have h := carrier_height g hg.2.1 cap
  exact (Int.le_of_dvd h.1 dvd).trans h.2

theorem full_norm_average {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    ∃ P Q : Axis → WholeSquareRunge.Data,
      (∀ a j, WholeSquareRunge.Joint.entry (P a) j=atAxis g a (leftCol (index a)) j) ∧
      (∀ a j, WholeSquareRunge.Joint.entry (Q a) j=atAxis g a (rightCol (index a)) j) ∧
      (∀ a, (P a).d=scale hg a ∧ (Q a).d=scale hg a) ∧
      4096*(Astar hg prim*remaining hg prim)^6*(totalC hg)^4*g 2 2^84 <
        3^66*(∏ a : Axis,gap hg a)^6*(∏ a : Axis,score hg a (P a) (Q a))^3 := by
  obtain ⟨P,Q,pe,qe,de,h⟩ := full_average hg prim
  have cp : 0<totalC hg := Finset.prod_pos fun i _ => (lineAt hg i).pos
  have sp : 0≤∏ a : Axis,score hg a (P a) (Q a) := by
    have h' := (show 0≤16*(Astar hg prim*remaining hg prim)^2*g 2 2^32 by
      have z := hg.2.1 2 2
      positivity).trans_lt h
    have hp : 0<(∏ a : Axis,score hg a (P a) (Q a))*
        (3^20*(∏ a : Axis,gap hg a)^2*(J0 hg prim:ℤ)^2) := by
      have er : (∏ a : Axis,score hg a (P a) (Q a))*(3^20*(∏ a : Axis,gap hg a)^2*(J0 hg prim:ℤ)^2)=
          3^20*(∏ a : Axis,gap hg a)^2*(∏ a : Axis,score hg a (P a) (Q a))*(J0 hg prim:ℤ)^2 := by ring
      rwa [er]
    exact (pos_of_mul_pos_left hp (by positivity)).le
  exact ⟨P,Q,pe,qe,de,substitute_carrier (hg.2.1 2 2) (by positivity) cp sp h (norm_budget hg prim)⟩

theorem cutoff_of_score {Z A R C K S H : ℤ} (zp : 0<Z) (ap : 0<(A*R)^6*C^4)
    (bound : 4096*(A*R)^6*C^4*Z^84 < 3^66*K^6*S^3)
    (cap : K^6*S^3 ≤ H*(A*R)^6*C^4*Z^83) :
    4096*Z < 3^66*H := by
  rw [show 3^66*K^6*S^3=3^66*(K^6*S^3) by ring] at bound
  have h := bound.trans_le (mul_le_mul_of_nonneg_left cap (by positivity : 0≤(3:ℤ)^66))
  apply lt_of_mul_lt_mul_right (a:=(A*R)^6*C^4*Z^83) _ (mul_pos ap (pow_pos zp 83)).le
  linear_combination (norm := (ring_nf; omega)) h


#print axioms phase_iff
#print axioms supported_partition
#print axioms counts
#print axioms matched_divides
#print axioms full_average
#print axioms j_norm
#print axioms norm_budget
#print axioms full_norm_average
#print axioms cutoff_of_score

end OMA.SemiMagicCubes.WholeSquareSexticMatchParts
