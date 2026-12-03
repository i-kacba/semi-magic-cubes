import Mathlib

/-! Sector bounds and a critical dyadic box for the smoothed cube weight. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityArchimedean

open Set MeasureTheory
open scoped BigOperators ENNReal

abbrev Coord := Fin 5
abbrev Chart := Coord → ℝ
abbrev Cell := Fin 3 × Fin 3

/-- Coordinate order is the base value, the two row gaps and the two column gaps. -/
def value (x : Chart) (c : Cell) : ℝ :=
  x 0 + (![0,x 1,x 1+x 2] : Fin 3 → ℝ) c.1 + (![0,x 3,x 3+x 4] : Fin 3 → ℝ) c.2

def support (c : Cell) : Finset Coord :=
  Finset.univ.filter fun k =>
    k=0 ∨ (k=1 ∧ 1≤c.1) ∨ (k=2 ∧ 2≤c.1) ∨
      (k=3 ∧ 1≤c.2) ∨ (k=4 ∧ 2≤c.2)

theorem value_support (x : Chart) (c : Cell) :
    value x c = ∑ k ∈ support c, x k := by
  obtain ⟨i,j⟩ := c
  simp only [support,Finset.sum_filter]
  fin_cases i <;> fin_cases j <;> simp +decide [value,Fin.sum_univ_succ,add_assoc]

theorem support_has_base (c : Cell) : (0:Coord) ∈ support c := by simp [support]

def enclosed (S : Finset Coord) : ℕ :=
  (Finset.univ.filter fun c : Cell => support c ⊆ S).card

/-- The critical four-coordinate sets omit precisely the second row or column gap. -/
theorem subset_profiles : ∀ S : Finset Coord,
    (S.card=1 → enclosed S ≤ 1) ∧ (S.card=2 → enclosed S ≤ 2) ∧
      (S.card=3 → enclosed S ≤ 4) ∧
      (S.card=4 → (enclosed S=6 ↔ (2:Coord)∉S ∨ (4:Coord)∉S)) ∧
      (S.card=4 → enclosed S≠6 → enclosed S≤3) := by
  decide +kernel

def initialCoords (σ : Equiv.Perm Coord) (k : Coord) : Finset Coord :=
  (Finset.Iio k).map σ.toEmbedding

theorem prefix_card (σ : Equiv.Perm Coord) (k : Coord) : (initialCoords σ k).card=k := by
  rw [initialCoords,Finset.card_map, Fin.card_Iio]

theorem mem_prefix (σ : Equiv.Perm Coord) (k i : Coord) :
    i ∈ initialCoords σ k ↔ σ.symm i < k := by
  simp [initialCoords]

def lastIndex (σ : Equiv.Perm Coord) (c : Cell) : Coord :=
  ((support c).map σ.symm.toEmbedding).max' ⟨σ.symm 0, Finset.mem_map.mpr
    ⟨0,support_has_base c,rfl⟩⟩

theorem lastIndex_lt (σ : Equiv.Perm Coord) (c : Cell) (k : Coord) :
    lastIndex σ c < k ↔ support c ⊆ initialCoords σ k := by
  constructor
  · intro h i hi
    rw [mem_prefix]
    have a : σ.symm i ∈ (support c).map σ.symm.toEmbedding :=
      Finset.mem_map.mpr ⟨i,hi,rfl⟩
    exact (Finset.le_max' _ _ a).trans_lt h
  · intro h
    have top := Finset.max'_mem ((support c).map σ.symm.toEmbedding)
      ⟨σ.symm 0,Finset.mem_map.mpr ⟨0,support_has_base c,rfl⟩⟩
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp top
    change σ.symm i=lastIndex σ c at e
    rw [←e,←mem_prefix]
    exact h hi

theorem value_ge_lastIndex (σ : Equiv.Perm Coord) (c : Cell) {x : Chart}
    (pos : ∀ k, 0≤x k) : x (σ (lastIndex σ c)) ≤ value x c := by
  rw [value_support]
  apply Finset.single_le_sum (f:=x) (fun i _ => pos i)
  have top := Finset.max'_mem ((support c).map σ.symm.toEmbedding)
    ⟨σ.symm 0,Finset.mem_map.mpr ⟨0,support_has_base c,rfl⟩⟩
  obtain ⟨i,hi,e⟩ := Finset.mem_map.mp top
  change σ.symm i=lastIndex σ c at e
  simpa only [←e,Equiv.apply_symm_apply] using hi

theorem sector_count : Fintype.card (Equiv.Perm Coord)=120 := by
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

theorem critical_base_not_last (σ : Equiv.Perm Coord)
    (h : enclosed (initialCoords σ 4)=6) : (0:Coord) ∈ initialCoords σ 4 := by
  have split := ((subset_profiles (initialCoords σ 4)).2.2.2.1 (prefix_card σ 4)).mp h
  simp only [mem_prefix] at split ⊢
  have last : ∀ i : Coord, ¬ i<4 → i=4 := by decide +kernel
  by_contra hb
  rcases split with hq|hs
  · have eq : (0:Coord)=2 := σ.symm.injective ((last _ hb).trans (last _ hq).symm)
    exact (by decide : (0:Coord)≠2) eq
  · have eq : (0:Coord)=4 := σ.symm.injective ((last _ hb).trans (last _ hs).symm)
    exact (by decide : (0:Coord)≠4) eq

theorem critical_ratio_cut (σ : Equiv.Perm Coord) {x : Chart} {ε : ℝ}
    (h : enclosed (initialCoords σ 4)=6) (sorted : Monotone (x ∘ σ))
    (ep : 0≤ε) (cut : ε≤x 0) (zp : 0<x (σ 4)) (zcap : x (σ 4)≤8) :
    ε/8 ≤ x (σ 3)/x (σ 4) := by
  have a := (mem_prefix σ 4 0).mp (critical_base_not_last σ h)
  have small : ∀ i : Coord, i<4 → i≤3 := by decide +kernel
  have lo : x 0 ≤ x (σ 3) := by
    simpa [Function.comp_def] using sorted (small _ a)
  calc
    ε/8 ≤ ε/x (σ 4) := div_le_div_of_nonneg_left ep zp zcap
    _ ≤ _ := div_le_div_of_nonneg_right (cut.trans lo) zp.le

noncomputable def deficit (k : ℕ) (n : ℕ) : ℝ := k-(2/3:ℝ)*n

theorem sector_deficits (σ : Equiv.Perm Coord) :
    (1/3:ℝ) ≤ deficit 1 (enclosed (initialCoords σ 1)) ∧
    (2/3:ℝ) ≤ deficit 2 (enclosed (initialCoords σ 2)) ∧
    (1/3:ℝ) ≤ deficit 3 (enclosed (initialCoords σ 3)) ∧
    (enclosed (initialCoords σ 4)=6 → deficit 4 (enclosed (initialCoords σ 4))=0) ∧
    (enclosed (initialCoords σ 4)≠6 → 2≤deficit 4 (enclosed (initialCoords σ 4))) := by
  have a : (enclosed (initialCoords σ 1):ℝ) ≤ 1 := by
    exact_mod_cast (subset_profiles (initialCoords σ 1)).1 (prefix_card σ 1)
  have b : (enclosed (initialCoords σ 2):ℝ) ≤ 2 := by
    exact_mod_cast (subset_profiles (initialCoords σ 2)).2.1 (prefix_card σ 2)
  have c : (enclosed (initialCoords σ 3):ℝ) ≤ 4 := by
    exact_mod_cast (subset_profiles (initialCoords σ 3)).2.2.1 (prefix_card σ 3)
  refine ⟨by unfold deficit; linarith,by unfold deficit; linarith,by unfold deficit; linarith,
    fun h => by norm_num [deficit,h],fun h => ?_⟩
  have d : (enclosed (initialCoords σ 4):ℝ) ≤ 3 := by
    exact_mod_cast (subset_profiles (initialCoords σ 4)).2.2.2.2 (prefix_card σ 4) h
  unfold deficit
  linarith

noncomputable def weight (x : Chart) : ℝ :=
  (∏ c : Cell, value x c) ^ (-(2/3):ℝ)

theorem weight_le_sector (σ : Equiv.Perm Coord) {x : Chart} (pos : ∀ k, 0<x k) :
    weight x ≤ (∏ c : Cell, x (σ (lastIndex σ c))) ^ (-(2/3):ℝ) := by
  apply Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun i _ => pos _) _ (by norm_num)
  exact Finset.prod_le_prod (fun c _ => (pos _).le) fun c _ =>
    value_ge_lastIndex σ c (fun k => (pos k).le)

def window (ε : ℝ) : Set Chart :=
  {x | (∀ k, 0<x k) ∧ ε≤x 0 ∧ 1≤value x (2,2) ∧ value x (2,2)<8}

noncomputable def integral (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in window ε, ENNReal.ofReal (weight x)

def lowerEdge (t : ℝ) (i : Coord) : ℝ := if i=2 then 1 else t
def upperEdge (t : ℝ) (i : Coord) : ℝ := if i=2 then 2 else 2*t

def cusp (t : ℝ) : Set Chart := Set.pi Set.univ (fun i => Ico (lowerEdge t i) (upperEdge t i))

theorem cusp_measurable (t : ℝ) : MeasurableSet (cusp t) := by
  exact MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

private theorem cusp_coords {x : Chart} {t : ℝ} (h : x ∈ cusp t) :
    t≤x 0 ∧ x 0<2*t ∧ t≤x 1 ∧ x 1<2*t ∧ 1≤x 2 ∧ x 2<2 ∧
      t≤x 3 ∧ x 3<2*t ∧ t≤x 4 ∧ x 4<2*t := by
  have z (i : Coord) := h i (Set.mem_univ _)
  have a := z 0
  have p := z 1
  have q := z 2
  have r := z 3
  have s := z 4
  norm_num [lowerEdge,upperEdge] at a p q r s
  exact ⟨a.1,a.2,p.1,p.2,q.1,q.2,r.1,r.2,s.1,s.2⟩

theorem cusp_subset {ε t : ℝ} (t0 : 0<t) (ht : t≤1/2) (hε : ε≤t) :
    cusp t ⊆ window ε := by
  intro x hx
  obtain ⟨a, a', p, p', q, q', r, r', s, s'⟩ := cusp_coords hx
  refine ⟨?_,hε.trans a,?_,?_⟩
  · intro k
    fin_cases k
    · exact t0.trans_le a
    · exact t0.trans_le p
    · exact zero_lt_one.trans_le q
    · exact t0.trans_le r
    · exact t0.trans_le s
  · simp [value]
    linarith
  · simp [value]
    linarith

theorem cusp_volume {t : ℝ} (t0 : 0≤t) : volume (cusp t) = ENNReal.ofReal (t^4) := by
  rw [cusp,Real.volume_pi_Ico]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by
    unfold upperEdge lowerEdge
    split <;> linarith]
  congr 1
  simp [Fin.prod_univ_succ,lowerEdge,upperEdge]
  ring

private theorem cusp_value_bounds {t : ℝ} (t0 : 0<t) (ht : t≤1/2) {x : Chart}
    (hx : x ∈ cusp t) (i j : Fin 3) :
    0 < value x (i,j) ∧ value x (i,j) ≤ (if i=2 then 8 else 8*t) := by
  obtain ⟨a, a', p, p', q, q', r, r', s, s'⟩ := cusp_coords hx
  fin_cases i <;> fin_cases j <;> simp +decide [value] <;> constructor <;> linarith

theorem cusp_weight {t : ℝ} (t0 : 0<t) (ht : t≤1/2) {x : Chart} (hx : x ∈ cusp t) :
    (8:ℝ)⁻¹^6 * (t^4)⁻¹ ≤ weight x := by
  have prod0 : 0<∏ c : Cell, value x c := Finset.prod_pos fun c _ =>
    (cusp_value_bounds t0 ht hx c.1 c.2).1
  have cap : (∏ c : Cell, value x c) ≤ (8*t)^6*8^3 := by
    calc
      _ ≤ ∏ c : Cell, (if c.1=2 then (8:ℝ) else 8*t) :=
        Finset.prod_le_prod (fun c _ => (cusp_value_bounds t0 ht hx c.1 c.2).1.le)
          fun c _ => (cusp_value_bounds t0 ht hx c.1 c.2).2
      _ = _ := by rw [Fintype.prod_prod_type]; simp [Fin.prod_univ_three]; ring
  have h := Real.rpow_le_rpow_of_nonpos prod0 cap (by norm_num : -(2/3:ℝ) ≤ 0)
  have e : (((8*t)^6*8^3):ℝ) ^ (-(2/3):ℝ) = (8:ℝ)⁻¹^6 * (t^4)⁻¹ := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity : 0≤8*t),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤8)]
    norm_num
    field_simp [t0.ne']
    ring
  exact e.symm ▸ h

theorem cusp_integral {t : ℝ} (t0 : 0<t) (ht : t≤1/2) :
    ENNReal.ofReal ((8:ℝ)⁻¹^6) ≤ ∫⁻ x in cusp t, ENNReal.ofReal (weight x) := by
  let c := (8:ℝ)⁻¹^6 * (t^4)⁻¹
  calc
    _ = ENNReal.ofReal c * volume (cusp t) := by
      rw [cusp_volume t0.le, ← ENNReal.ofReal_mul (by positivity : 0≤c)]
      congr 1
      dsimp [c]
      field_simp
    _ = ∫⁻ _ in cusp t, ENNReal.ofReal c := (setLIntegral_const _ _).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (cusp_measurable t)] with x hx
      exact ENNReal.ofReal_le_ofReal (cusp_weight t0 ht hx)

private theorem half_pow_antitone {m n : ℕ} (h : m≤n) :
    (1/2:ℝ)^n ≤ (1/2:ℝ)^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem cusp_dyadic_disjoint {m n : ℕ} (h : m<n) :
    Disjoint (cusp ((1/2:ℝ)^(m+1))) (cusp ((1/2:ℝ)^(n+1))) := by
  apply Set.disjoint_left.mpr
  intro x hm hn
  have lt := half_pow_antitone (m:=m+1) (n:=n) h
  have a := (cusp_coords hm).1
  have b := (cusp_coords hn).2.1
  rw [pow_succ] at b
  linarith only [a,b,lt]

/-- Every allowed dyadic layer contributes the same positive amount. -/
theorem dyadic_lower {ε : ℝ} (N : ℕ) (cut : ε≤(1/2:ℝ)^N) :
    (N:ℝ≥0∞)*ENNReal.ofReal ((8:ℝ)⁻¹^6) ≤ integral ε := by
  let box (n : ℕ) := cusp ((1/2:ℝ)^(n+1))
  let f (x : Chart) := ENNReal.ofReal (weight x)
  let c := ENNReal.ofReal ((8:ℝ)⁻¹^6)
  have disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) box := by
    intro m _ n _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact cusp_dyadic_disjoint h
    · exact (cusp_dyadic_disjoint h).symm
  have sub : (⋃ n ∈ Finset.range N,box n) ⊆ window ε := by
    intro x hx
    simp only [mem_iUnion,Finset.mem_range] at hx
    obtain ⟨n,hn,hx⟩ := hx
    exact cusp_subset (by positivity)
      ((half_pow_antitone (m:=1) (n:=n+1) (by omega)).trans_eq (by norm_num))
      (cut.trans (half_pow_antitone (by omega : n+1≤N))) hx
  calc
    _ = ∑ n ∈ Finset.range N, c := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,c]
    _ ≤ ∑ n ∈ Finset.range N, ∫⁻ x in box n, f x := by
      apply Finset.sum_le_sum
      intro n _
      exact cusp_integral (by positivity)
        ((half_pow_antitone (m:=1) (n:=n+1) (by omega)).trans_eq (by norm_num))
    _ = ∫⁻ x in ⋃ n ∈ Finset.range N, box n, f x :=
      (lintegral_biUnion_finset disj (fun n _ => cusp_measurable _) f).symm
    _ ≤ _ := lintegral_mono_set sub

theorem logarithmic_lower {ε : ℝ} (ep : 0<ε) (e1 : ε≤1) :
    ((⌊Real.log (1/ε)/Real.log 2⌋₊:ℕ):ℝ≥0∞) * ENNReal.ofReal ((8:ℝ)⁻¹^6)
      ≤ integral ε := by
  let N := ⌊Real.log (1/ε)/Real.log 2⌋₊
  change (N:ℝ≥0∞) * _ ≤ _
  apply dyadic_lower
  have d : 0<Real.log 2 := Real.log_pos (by norm_num)
  have l : 0≤Real.log (1/ε)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ ep).mpr (by simpa using e1))) d.le
  have h : (N:ℝ)*Real.log 2 ≤ Real.log (1/ε) := (le_div_iff₀ d).mp (Nat.floor_le l)
  apply (Real.log_le_log_iff ep (by positivity)).mp
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
  rw [Real.log_div (by norm_num) ep.ne',Real.log_one,zero_sub] at h
  linarith

open intervalIntegral

theorem positive_ratio_integral {d : ℝ} (dp : 0<d) :
    (∫ t in (0:ℝ)..1, t^(d-1)) = d⁻¹ := by
  rw [integral_rpow (Or.inl (by linarith : -1<d-1)),sub_add_cancel]
  simp [Real.zero_rpow dp.ne',one_div]

theorem critical_ratio_integral {ε : ℝ} (ep : 0<ε) (e8 : ε≤8) :
    (∫ t in ε/8..1, t⁻¹) = Real.log (8/ε) := by
  have h : (0:ℝ) ∉ Set.uIcc (ε/8) 1 := by
    rw [Set.uIcc_of_le (by linarith : ε/8≤1)]
    intro h
    linarith [h.1]
  rw [integral_inv h,one_div_div]

theorem radial_integral : (∫ z in (1/5:ℝ)..8, z^((-2):ℝ))=39/8 := by
  have h : (0:ℝ) ∉ Set.uIcc (1/5:ℝ) 8 := by
    rw [Set.uIcc_of_le (by norm_num : (1/5:ℝ)≤8)]
    norm_num
  rw [integral_rpow (Or.inr ⟨by norm_num,h⟩)]
  norm_num [Real.rpow_neg_one]

noncomputable def innerFactors (σ : Equiv.Perm Coord) : ℝ :=
  (deficit 1 (enclosed (initialCoords σ 1)))⁻¹ *
  (deficit 2 (enclosed (initialCoords σ 2)))⁻¹ *
  (deficit 3 (enclosed (initialCoords σ 3)))⁻¹

theorem inner_factor_budget (σ : Equiv.Perm Coord) : innerFactors σ ≤ 27/2 := by
  obtain ⟨a,b,c,_,_⟩ := sector_deficits σ
  have a' : (deficit 1 (enclosed (initialCoords σ 1)))⁻¹ ≤ 3 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/3) a
    simpa [one_div] using this
  have b' : (deficit 2 (enclosed (initialCoords σ 2)))⁻¹ ≤ 3/2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2/3) b
    simpa [one_div] using this
  have c' : (deficit 3 (enclosed (initialCoords σ 3)))⁻¹ ≤ 3 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/3) c
    simpa [one_div] using this
  have ap : 0 ≤ (deficit 1 (enclosed (initialCoords σ 1)))⁻¹ :=
    inv_nonneg.mpr (le_trans (by norm_num) a)
  have bp : 0 ≤ (deficit 2 (enclosed (initialCoords σ 2)))⁻¹ :=
    inv_nonneg.mpr (le_trans (by norm_num) b)
  have cp : 0 ≤ (deficit 3 (enclosed (initialCoords σ 3)))⁻¹ :=
    inv_nonneg.mpr (le_trans (by norm_num) c)
  calc
    innerFactors σ ≤ (3:ℝ)*(3/2)*3 := by
      unfold innerFactors
      exact mul_le_mul (mul_le_mul a' b' bp (by norm_num)) c' cp (by norm_num)
    _ = _ := by norm_num

theorem regular_sector_budget (σ : Equiv.Perm Coord)
    (h : enclosed (initialCoords σ 4)≠6) :
    5*innerFactors σ*(deficit 4 (enclosed (initialCoords σ 4)))⁻¹ ≤ 135/4 := by
  have d := (sector_deficits σ).2.2.2.2 h
  have d' : (deficit 4 (enclosed (initialCoords σ 4)))⁻¹ ≤ 1/2 := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) d
  have dp : 0≤(deficit 4 (enclosed (initialCoords σ 4)))⁻¹ :=
    inv_nonneg.mpr (le_trans (by norm_num) d)
  calc
    _ ≤ 5*(27/2:ℝ)*(1/2) := mul_le_mul
      (mul_le_mul_of_nonneg_left (inner_factor_budget σ) (by norm_num)) d' dp (by norm_num)
    _ = _ := by norm_num

theorem critical_sector_budget (σ : Equiv.Perm Coord) {ε : ℝ} (ep : 0<ε) (e8 : ε≤8) :
    5*innerFactors σ*Real.log (8/ε) ≤ (135/2)*Real.log (8/ε) := by
  have log0 : 0≤Real.log (8/ε) := Real.log_nonneg ((le_div_iff₀ ep).mpr (by simpa using e8))
  calc
    _ ≤ 5*(27/2:ℝ)*Real.log (8/ε) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inner_factor_budget σ) (by norm_num)) log0
    _ = _ := by ring

def permutations : Finset (Equiv.Perm Coord) := permsOfFinset Finset.univ

theorem mem_permutations (σ : Equiv.Perm Coord) : σ ∈ permutations := by
  rw [permutations,mem_perms_of_finset_iff]
  simp

def criticalSector (σ : Equiv.Perm Coord) : Prop := enclosed (initialCoords σ 4)=6

instance (σ : Equiv.Perm Coord) : Decidable (criticalSector σ) :=
  inferInstanceAs (Decidable (enclosed (initialCoords σ 4)=6))

theorem exact_sector_counts :
    (permutations.filter criticalSector).card=48 ∧
      (permutations.filter fun σ => ¬ criticalSector σ).card=72 := by
  decide +kernel

noncomputable def sectorCost (ε : ℝ) (σ : Equiv.Perm Coord) : ℝ :=
  5*innerFactors σ * (if criticalSector σ then Real.log (8/ε)
    else (deficit 4 (enclosed (initialCoords σ 4)))⁻¹)

theorem total_sector_budget {ε : ℝ} (ep : 0<ε) (e8 : ε≤8) :
    (∑ σ ∈ permutations, sectorCost ε σ) ≤ 3240*Real.log (8/ε)+2430 := by
  calc
    _ ≤ ∑ σ ∈ permutations, if criticalSector σ then (135/2)*Real.log (8/ε)
        else (135/4:ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      unfold sectorCost
      by_cases h : criticalSector σ
      · rw [if_pos h,if_pos h]
        exact critical_sector_budget σ ep e8
      · rw [if_neg h,if_neg h]
        exact regular_sector_budget σ h
    _ = _ := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const,exact_sector_counts.1,exact_sector_counts.2,nsmul_eq_mul]
      ring

/-- The change of variables and the product-domain enlargement supply
the transport inequality. The finite sector sum gives the explicit upper constant. -/
theorem logarithmic_upper_of_transport {ε : ℝ} (ep : 0<ε) (e8 : ε≤8)
    (transport : integral ε ≤ ENNReal.ofReal (∑ σ ∈ permutations, sectorCost ε σ)) :
    integral ε ≤ ENNReal.ofReal (3240*Real.log (8/ε)+2430) :=
  transport.trans (ENNReal.ofReal_le_ofReal (total_sector_budget ep e8))

#print axioms value_support
#print axioms subset_profiles
#print axioms lastIndex_lt
#print axioms sector_count
#print axioms critical_base_not_last
#print axioms critical_ratio_cut
#print axioms sector_deficits
#print axioms weight_le_sector
#print axioms cusp_subset
#print axioms cusp_volume
#print axioms cusp_weight
#print axioms cusp_integral
#print axioms dyadic_lower
#print axioms logarithmic_lower
#print axioms positive_ratio_integral
#print axioms critical_ratio_integral
#print axioms radial_integral
#print axioms inner_factor_budget
#print axioms regular_sector_budget
#print axioms critical_sector_budget
#print axioms exact_sector_counts
#print axioms logarithmic_upper_of_transport

end OMA.SemiMagicCubes.WholeSquareRarityArchimedean
