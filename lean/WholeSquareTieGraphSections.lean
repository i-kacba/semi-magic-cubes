import WholeSquareTieAnomalous

/-! Residue equations and support constraints for dominant elliptic graphs. -/
namespace OMA.SemiMagicCubes.WholeSquareTieGraphSections

open WholeSquareTieAnomalous (anomaly ordValue)

section Residues

variable {K : Type*} [Field K] [CharZero K]

theorem shifted_factor {T v p q : K} :
    p+q+(T-1)/2*(p*q)=2+T*v ↔ (p-2)*(q-2)=T*(p*q-2*v) := by
  constructor <;> intro h
  · linear_combination -2*h
  · linear_combination -h/2

omit [CharZero K] in
/-- In the first column, a finite constant opposite ordinate would have
to send the branch value 2 to another finite branch value. -/
theorem first_finite_branch {q : K} (h : 2-q=0 ∨ 2-q=2) : q=0 ∨ q=2 := by
  rcases h with h | h
  · exact Or.inr (by linear_combination -h)
  · exact Or.inl (by linear_combination -h)

theorem first_pole_residue {u p : K} (hu : u-2 ≠ 0)
    (h : 1+((u/2-1)/2)*p=0) : p=-4/(u-2) := by
  apply (eq_div_iff hu).mpr
  linear_combination 4*h

/-- In the second column a scaling of a three-branch ordinate fixes 2. -/
theorem second_branch {q : K} (hq : q ≠ 0) (h : (2/q)*2=2) : q=2 := by
  have h' : (4:K)/q=2 := by
    rw [← h]
    ring
  have h'' := (div_eq_iff hq).mp h'
  linear_combination -h''/2

theorem third_finite_branch {q : K} (hq : 1-q/2 ≠ 0)
    (h : 2-2/(1-q/2)=0 ∨ 2-2/(1-q/2)=2) : q=0 := by
  rcases h with h | h
  · have ev : (2:K)/(1-q/2)=2 := by linear_combination -h
    have eq := (div_eq_iff hq).mp ev
    linear_combination eq
  · have ev : (2:K)/(1-q/2)=0 := by linear_combination -h
    have eq := (div_eq_iff hq).mp ev
    norm_num at eq

omit [CharZero K] in
theorem third_residue {w p : K}
    (h : p+0+(-1)/2*(p*0)=2-4/w) : p=2-4/w := by
  simpa using h

theorem constant_two {T v p q j : K} (ht : T ≠ 0) (hv : v ≠ 0)
    (h : (p-2)*(q-2)=T*(p*q-2*v)) (hj : p*q=v*j) (hq : q=2) :
    p=v ∧ j=2 := by
  subst q
  have eq : T*(p*2-2*v)=0 := by linear_combination -h
  have hp := (mul_eq_zero.mp eq).resolve_left ht
  have ep : p=v := by linear_combination hp/2
  rw [ep] at hj
  exact ⟨ep, (mul_left_cancel₀ hv hj).symm⟩

theorem constant_zero {T v p q j : K} (hv : v ≠ 0)
    (h : (p-2)*(q-2)=T*(p*q-2*v)) (hj : p*q=v*j) (hq : q=0) :
    p=2+T*v ∧ j=0 := by
  subst q
  have ep : p=2+T*v := by linear_combination -h/2
  have ej : v*j=0 := by linear_combination -hj
  exact ⟨ep,(mul_eq_zero.mp ej).resolve_left hv⟩

theorem two_parameters {T L x z : K} (ht : T ≠ 0) (h1 : T-1 ≠ 0)
    (hxz : x*z=L) (hq : ordValue T z=2) : z=1 ∧ x=L := by
  unfold ordValue at hq
  have h := (div_eq_iff h1).mp hq
  have e : T*z=T*1 := by linear_combination h/2
  have ez := mul_left_cancel₀ ht e
  exact ⟨ez,by simpa [ez] using hxz⟩

theorem zero_parameters {T L x z : K} (ht : T ≠ 0) (h1 : T-1 ≠ 0)
    (hxz : x*z=L) (hq : ordValue T z=0) : z=1/T ∧ x=T*L := by
  unfold ordValue at hq
  have h := (div_eq_iff h1).mp hq
  have tz : z*T=1 := by linear_combination h/2
  have ez := (eq_div_iff ht).mpr tz
  refine ⟨ez,?_⟩
  have e := congrArg (· * T) hxz
  rw [mul_assoc,tz,mul_one,mul_comm L T] at e
  exact e

theorem untied_shared_entry {k m L : K} (hk : k-1 ≠ 0) (hm : m-1 ≠ 0) :
    (k-1)*ordValue k (m*L)=(m-1)*ordValue m (k*L) := by
  unfold ordValue
  field_simp [hk,hm]

theorem untied_shifted_ratio {k m L : K} (hk : k-1 ≠ 0) :
    ordValue k (m*L)+2/(k-1)=m*(ordValue k L+2/(k-1)) := by
  unfold ordValue
  field_simp [hk]
  ring

omit [CharZero K] in
theorem crossed_entry_ordinate {k m L : K} (hk : k-1 ≠ 0) (hm : m ≠ 0)
    (h : (k-1)*(m-1)=1-k*m*L) :
    ordValue k L = -2*k*(m-1)/(m*(k-1)) := by
  have he : 2*(k*L-1)*m = -2*k*(m-1) := by linear_combination 2*h
  unfold ordValue
  apply (div_eq_div_iff hk (mul_ne_zero hm hk)).mpr
  linear_combination (k-1)*he

theorem normalized_two_forces_cube {a c X : K} (hX : X ≠ 0)
    (h3 : a^3=c) (h2 : a^2=X/2) : a=2*c/X := by
  apply (eq_div_iff hX).mpr
  have he : a^2*2=X := (eq_div_iff (by norm_num : (2:K)≠0)).mp h2
  linear_combination -a*he+2*h3

end Residues

theorem affine_branch_impossible {m d : ℚ} (hm : 1 < m)
    (h0 : d=0 ∨ d=2) (h2 : 2*m+d=0 ∨ 2*m+d=2) : False := by
  rcases h0 with e₀ | e₀ <;> rcases h2 with e₂ | e₂ <;> linarith

theorem simple_zeros_agree {a b : ℤ} (ha : a = -3 ∨ a=0 ∨ a=1)
    (hb : b = -3 ∨ b=0 ∨ b=1) (hm : (b-a)%3=0) : a=1 ↔ b=1 := by omega

theorem three_overlaps_saturate {N a b c : ℕ}
    (ha : 3*a≤N) (hb : 3*b≤N) (hc : 3*c≤N)
    (cover : N≤a+b+c) : 3*a=N ∧ 3*b=N ∧ 3*c=N := by omega

theorem four_cycles_are_pairs {a b : ℕ} (h : 2*a+3*b=4) : a=2 ∧ b=0 := by omega

theorem crossed_flex_chambers {k m L : ℚ} (hk : 1 < k) (hm : 1 < m)
    (hL : 0 < k*m*L) (h : (k-1)*(m-1)=1-k*m*L)
    (he : m=k/(k-1) ∨ m=1/k) : False := by
  rcases he with e | e
  · have eq := (eq_div_iff (sub_ne_zero.mpr hk.ne')).mp e
    have h1 : (k-1)*(m-1)=1 := by linear_combination eq
    rw [h1] at h
    linarith
  · have hk0 : 0<k := by linarith
    have eq := (eq_div_iff hk0.ne').mp e
    have lt := mul_lt_mul_of_pos_right hm hk0
    linarith

/-- Equality at the two boundary curves compares the coefficients of a
nonzero flex. In the possible range zero or one it fixes the coefficient. -/
theorem flex_bits {G : Type*} [AddCommGroup G] {S : G} (hS : S ≠ 0)
    {a b : ℕ} (ha : a≤1) (hb : b≤1) (e : a • S=b • S) : a=b := by
  interval_cases a <;> interval_cases b <;> simp_all

/-- Each occupied column forces the two other entries in the opposite row
to agree. Disjoint supports therefore force one whole row to vanish. -/
theorem one_support_empty :
    ∀ a b : Fin 3 → Bool,
      (∀ i, ¬ (a i=true ∧ b i=true)) →
      (∀ i j k, i≠j → i≠k → j≠k → a i=true → b j=b k) →
      (∀ i j k, i≠j → i≠k → j≠k → b i=true → a j=a k) →
      (∀ i, a i=false) ∨ (∀ i, b i=false) := by
  intro a b dis ma mb
  by_cases az : ∀ i, a i=false
  · exact Or.inl az
  by_cases bz : ∀ i, b i=false
  · exact Or.inr bz
  exfalso
  push Not at az bz
  obtain ⟨i,hi⟩ := az
  obtain ⟨j,hj⟩ := bz
  have ai : a i=true := by simpa using hi
  have bj : b j=true := by simpa using hj
  have hij : i≠j := by
    rintro rfl
    exact dis i ⟨ai,bj⟩
  have third : ∀ i j : Fin 3, i≠j → ∃ k : Fin 3, i≠k ∧ j≠k := by decide
  obtain ⟨k,hik,hjk⟩ := third i j hij
  have bk : b k=true := (ma i j k hij hik hjk ai).symm.trans bj
  have ak : a k=true := (mb j i k hij.symm hjk hik bj).symm.trans ai
  exact dis k ⟨ak,bk⟩

theorem graph_counts : (2*3*3:ℕ)=18 ∧ (2*2*3:ℕ)=12 := by decide +kernel

theorem index_four_curves {d h p b k : ℕ}
    (an : anomaly 6 4 d h) (dmax : d ≤ 3) (proj : p ≤ d)
    (pmax : p ≤ 2) (fibre : d ≤ p+1) (sum : h=b+k)
    (curve : p=1 → 2≤b) (surface : p=2 → 3≤b)
    (vertical : p<d → 3≤k) (exclude : d=2 → b≠3) :
    d=1 ∧ h=2 ∧ p=1 ∧ k=0 := by
  obtain ⟨hp,hk,hb⟩ :=
    WholeSquareTieAnomalous.graph_only an dmax proj pmax fibre sum curve surface vertical
  rcases hb with ha | hs
  · omega
  · exact False.elim (exclude hs.1 hs.2)

theorem rank_one_cosets {ambient d h : ℕ} (ha : 0<ambient) (hd : d≤h) :
    anomaly ambient (ambient-1) d h ↔ 0<d ∧ d=h := by
  unfold anomaly
  omega

theorem finite_from_finite_profiles {G P : Type*} (profile : G → P)
    {grids : Set G} {menu : Set P} (hm : menu.Finite)
    (covered : ∀ g∈grids, profile g∈menu)
    (finiteFibre : ∀ p∈menu, {g∈grids | profile g=p}.Finite) : grids.Finite := by
  apply (hm.biUnion fun p hp => finiteFibre p hp).subset
  intro g hg
  exact Set.mem_iUnion₂.mpr ⟨profile g, covered g hg, hg, rfl⟩

#print axioms shifted_factor
#print axioms first_finite_branch
#print axioms first_pole_residue
#print axioms second_branch
#print axioms third_finite_branch
#print axioms third_residue
#print axioms constant_two
#print axioms constant_zero
#print axioms two_parameters
#print axioms zero_parameters
#print axioms untied_shared_entry
#print axioms untied_shifted_ratio
#print axioms crossed_entry_ordinate
#print axioms normalized_two_forces_cube
#print axioms affine_branch_impossible
#print axioms simple_zeros_agree
#print axioms three_overlaps_saturate
#print axioms four_cycles_are_pairs
#print axioms crossed_flex_chambers
#print axioms flex_bits
#print axioms one_support_empty
#print axioms graph_counts
#print axioms index_four_curves
#print axioms rank_one_cosets
#print axioms finite_from_finite_profiles

end OMA.SemiMagicCubes.WholeSquareTieGraphSections
