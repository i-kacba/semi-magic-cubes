import WholeSquareHeronFourPositions
import WholeSquareHeronRankOneCutoff

/-! Scale-free height completion and the fixed-curve large-ordinate cycle. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronFixedHeightCycle

open WholeSquareUnitaryCubes (I first second third rectangle pairProduct)
open WholeSquareHeronFixedTwist (Model Allowed Packet rowPacket row_packet_allowed col_packet_allowed)
open WholeSquareHeronAbelOrbit (corners heightMonomial)
open WholeSquareHeronRankOneCutoff (fixedV fixedW physical_fixed_equations
  primitive_root_height nine_abscissa_heights abscissa_height column_height)
open WholeSquareUnitaryScale (rationalRoots)
open WholeSquareHeronFourPositions
open Height

section Projective

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- Selection of distinct factors is dominated by the full product of the
multiplicative scalar heights. -/
theorem subset_product_height {ι κ : Type*} [Fintype ι] [Finite κ]
    (x : ι → K) (s : κ → Finset ι) :
    logHeight (fun e => ∏ i ∈ s e, x i)≤∑ i,logHeight₁ (x i) := by
  classical
  let t (i : ι) : Fin 2 → K := ![x i,1]
  let pick (e : κ) (i : ι) : Fin 2 := if i∈s e then 0 else 1
  let products (f : ι → Fin 2) := ∏ i, t i (f i)
  have select : products ∘ pick=fun e => ∏ i ∈ s e, x i := by
    funext e
    change (∏ i, t i (pick e i))=∏ i ∈ s e, x i
    have eq : Finset.univ.filter (fun i => i∈s e)=s e := by ext i; simp
    rw [←eq,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i∈s e <;> simp [t,pick,h]
  have nz (i : ι) : t i≠0 := by simp [t]
  rw [←select]
  refine (logHeight_comp_le _ _).trans_eq ?_
  unfold products
  rw [logHeight_fun_prod_eq nz]
  simp only [logHeight₁_eq_logHeight,t]

/-- The selected position and its four complementary corners. -/
def inversePositions (e : I × I) : Finset (I × I) :=
  Finset.univ.filter fun k => k=e ∨ k.1≠e.1 ∧ k.2≠e.2

theorem inverse_positions_card (e : I × I) : (inversePositions e).card=5 := by
  rcases e with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

omit [AdmissibleAbsValues K] in
private theorem selected_product (p : I → I → K) (e : I × I) :
    (∏ k ∈ inversePositions e, p k.1 k.2)=p e.1 e.2*corners p e.1 e.2 := by
  rcases e with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [inversePositions,Finset.prod_filter,Fintype.prod_prod_type,Fin.prod_univ_three,
      corners,first,second,third] <;> ring

/-- The homogeneous fourth-power inverse identifies the height of the
root tuple with that of the nine five-factor monomials. -/
theorem projective_root_monomial_height (g p : I → I → K) {s : K} (sn : s≠0)
    (gn : ∀ i j, g i j≠0) (read : ∀ i j, corners g i j=s*p i j) :
    4*logHeight (fun e : I × I => g e.1 e.2)=
      2*logHeight (fun e => ∏ i ∈ inversePositions e, p i.1 i.2) := by
  let flat (a : I → I → K) (e : I × I) := a e.1 e.2
  let mono (e : I × I) := ∏ i ∈ inversePositions e, p i.1 i.2
  let t := ∏ i,∏ j,corners g i j
  have tn : t≠0 := by
    unfold t
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => by simp [corners,gn]
  have hg : flat (heightMonomial (corners g))=t • (flat g)^4 := by
    funext e
    simp only [flat,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    rw [WholeSquareHeronAbelOrbit.projective_inverse_monomial]
    ring
  have hp : flat (heightMonomial (corners g))=s^10 • mono^2 := by
    have eq : corners g=fun i j => s*p i j := by funext i j; exact read i j
    funext e
    simp only [flat,Pi.smul_apply,smul_eq_mul,eq,
      WholeSquareHeronAbelOrbit.height_monomial_dilate,Pi.pow_apply,mono,selected_product,
      heightMonomial]
  have eq := congrArg logHeight (hg.symm.trans hp)
  rw [logHeight_smul_eq_logHeight _ tn,logHeight_smul_eq_logHeight _ (pow_ne_zero 10 sn),
    logHeight_pow,logHeight_pow] at eq
  simpa only [Nat.cast_ofNat,flat,mono] using eq

/-- The five distinct factors give a bound by the sum of the nine scalar
heights, with a single factor of two. -/
theorem projective_root_sum_transfer (g p : I → I → K) {s : K} (sn : s≠0)
    (gn : ∀ i j, g i j≠0) (read : ∀ i j, corners g i j=s*p i j) :
    4*logHeight (fun e : I × I => g e.1 e.2)≤2*(∑ i,∑ j,logHeight₁ (p i j)) := by
  have h := subset_product_height (fun e : I × I => p e.1 e.2) inversePositions
  rw [Fintype.sum_prod_type] at h
  rw [projective_root_monomial_height g p sn gn read]
  linarith only [h]

/-- On the fixed cubic, the placewise computation can use the factors
`v(v+1)` directly. -/
theorem projective_cubic_identity (g w v : I → I → K) {s : K} (sn : s≠0)
    (gn : ∀ i j, g i j≠0) (read : ∀ i j, corners g i j=s*w i j)
    (curve : ∀ i j, (v i j)^2+v i j=(w i j)^3) :
    6*logHeight (fun e : I × I => g e.1 e.2)=
      logHeight (fun e => ∏ i ∈ inversePositions e, v i.1 i.2*(v i.1 i.2+1)) := by
  have pow_eq : (fun e => ∏ i ∈ inversePositions e, v i.1 i.2*(v i.1 i.2+1)) =
      (fun e => ∏ i ∈ inversePositions e,w i.1 i.2)^3 := by
    funext e
    rw [Pi.pow_apply,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    linear_combination curve i.1 i.2
  rw [pow_eq,logHeight_pow]
  have h := projective_root_monomial_height g w sn gn read
  norm_num
  linarith only [h]

end Projective

private def cornerSum (a : I → I → ℝ) (i j : I) : ℝ :=
  a (first (third i)) (first (third j))+a (first (third i)) (second (third j))+
  a (second (third i)) (first (third j))+a (second (third i)) (second (third j))

/-- The additive monomial ledger at a place gives weight four at the
selected root and weight two at each of the other roots. -/
theorem inverse_corner_sum (a : I → I → ℝ) (e : I × I) :
    (∑ k ∈ inversePositions e, cornerSum a k.1 k.2)=
      2*a e.1 e.2+2*(∑ i,∑ j,a i j) := by
  rcases e with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [inversePositions,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_three,
      cornerSum,first,second,third] <;> ring

/-- The maximal finite-place contribution of a primitive tuple. The
valuation at each cell is nonnegative, with a zero at some cell. -/
theorem finite_inverse_max (a : I → I → ℝ) (b : ℝ)
    (nonneg : ∀ i j, 0≤a i j) (primitive : ∃ e : I × I, a e.1 e.2=0) :
    (⨆ e, ∑ k ∈ inversePositions e, (b-3*cornerSum a k.1 k.2))=
      5*b-6*(∑ i,∑ j,a i j) := by
  have local_value (e : I × I) :
      (∑ k ∈ inversePositions e, (b-3*cornerSum a k.1 k.2))=
        5*b-6*a e.1 e.2-6*(∑ i,∑ j,a i j) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,inverse_positions_card,
      ←Finset.mul_sum,inverse_corner_sum]
    norm_num
    ring
  apply le_antisymm
  · apply ciSup_le
    intro e
    rw [local_value]
    linarith only [nonneg e.1 e.2]
  · obtain ⟨e,he⟩ := primitive
    exact Finite.le_ciSup_of_le e (by simp [local_value,he])

section Physical

open NumberField
open WholeSquareHeronCyclicHeight (minimal_trace)
open WholeSquareHeronTwoPackets (packet_ordinate_completion completeOrdinate)

variable {K : Type*} [Field K] [NumberField K]

/-- Height of an individual root from the nine fixed-curve abscissae. -/
theorem model_root_abscissa_sum {d : ℚ} (m : Model d) {δ : K} (δn : δ≠0) (r c : I) :
    4*((totalWeight K:ℝ)*Real.log (m.roots r c:ℝ))≤
      2*(∑ i,∑ j,logHeight₁ (fixedW m δ i j)) := by
  let g (i j : I) : K := m.roots i j
  let p (i j : I) : K := fixedW m δ (third i) (third j)
  let s : K := (m.scale:K)^2*δ^2
  have u : (m.scale:K)≠0 := Nat.cast_ne_zero.mpr m.scale_pos.ne'
  have sn : s≠0 := mul_ne_zero (pow_ne_zero _ u) (pow_ne_zero _ δn)
  have gn (i j : I) : g i j≠0 := Int.cast_ne_zero.mpr (m.positive i j).ne'
  have read (i j : I) : corners g i j=s*p i j := by
    let R := rectangle (rationalRoots m.roots) (third i) (third j)
    have rect : algebraMap ℚ K R=corners g i j := by
      unfold R rectangle pairProduct
      simp only [rationalRoots,map_mul,map_intCast,corners,g]
      ring
    change corners g i j=(m.scale:K)^2*δ^2*(algebraMap ℚ K (4*R/(m.scale:ℚ)^2)/(4*δ^2))
    rw [map_div₀,map_mul,map_ofNat,rect,map_pow,map_natCast]
    field_simp
  have h := projective_root_sum_transfer g p sn gn read
  have sum : (∑ i,∑ j,logHeight₁ (p i j))=∑ i,∑ j,logHeight₁ (fixedW m δ i j) := by
    have t₀ : third (0:I)=2 := rfl
    have t₁ : third (1:I)=1 := rfl
    have t₂ : third (2:I)=0 := rfl
    simp only [Fin.sum_univ_three,p,t₀,t₁,t₂]
    ring
  rw [sum] at h
  linarith only [h,primitive_root_height (K:=K) m.roots m.primitive m.positive r c]

/-- The previous two-packet bound with the distinct-factor primitive inverse. -/
theorem two_row_log_root_cutoff {d : ℚ} (m : Model d) {δ : K} (δn : δ≠0)
    (δeq : δ^6=algebraMap ℚ K d)
    (first : (∑ j,logHeight₁ (fixedV m δ 0 j))≤(totalWeight K:ℝ)*1221748)
    (second : (∑ j,logHeight₁ (fixedV m δ 1 j))≤(totalWeight K:ℝ)*1221748)
    (r c : I) : Real.log (m.roots r c:ℝ)<1629000 := by
  obtain ⟨curve,trace,nonzero⟩ := physical_fixed_equations m δn δeq
  have h := nine_abscissa_heights _ _ curve trace nonzero first second
  have q := model_root_abscissa_sum m δn r c
  have W : (0:ℝ)<totalWeight K := Nat.cast_pos.mpr (totalWeight_pos K)
  have two := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le W.le
  have bound : (Real.log (m.roots r c:ℝ)-1629000)*(totalWeight K:ℝ)<0 := by
    linarith only [q,h,two,W]
  exact sub_neg.mp (neg_of_mul_neg_left bound W.le)

private noncomputable def packetV (p : Packet) (δ : K) (i : I) : K :=
  (algebraMap ℚ K (p i).2/δ^3-4)/8

/-- Any two slots of either a physical row or a physical column give the
fixed-cubic bilinear height bound for its third slot. -/
private theorem packet_height_completion {d : ℚ} {p : Packet} (hp : Allowed d p)
    {δ : K} (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d)
    {i j k : I} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    logHeight₁ (packetV p δ k)≤logHeight₁ (packetV p δ i)+
      logHeight₁ (packetV p δ j)+(totalWeight K:ℝ)*Real.log 4 := by
  obtain ⟨nonzero,eq⟩ := packet_ordinate_completion hp hij hik hjk
  have raw : (p i).2*(p j).2+(p i).2*(p k).2+(p j).2*(p k).2= -16*d := by
    unfold completeOrdinate at eq
    linear_combination (eq_div_iff nonzero).mp eq
  have coord (a : I) : 8*packetV p δ a+4=algebraMap ℚ K (p a).2/δ^3 := by
    unfold packetV
    ring
  apply column_height
  · apply (minimal_trace _ _ _).mp
    rw [coord,coord,coord]
    have h := congrArg (algebraMap ℚ K) raw
    simp only [map_add,map_mul,map_neg,map_ofNat] at h
    rw [←δeq] at h
    field_simp
    linear_combination h
  · intro e
    have n : algebraMap ℚ K ((p i).2+(p j).2)≠0 :=
      (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr nonzero
    apply n
    rw [map_add]
    have a := coord i
    have b := coord j
    field_simp at a b
    linear_combination -a-b+(8*δ^3)*e

private theorem step_bound (w : Weights) (a : I → I → ℝ) (B : ℝ)
    (row : ∀ i j, a i j≤a i (j+1)+a i (j+2))
    (col : ∀ i j, a i j≤a (i+1) j+a (i+2) j)
    (known : ∀ i j, w i j<32 → a i j≤(w i j:ℝ)*B) :
    ∀ i j, step w i j<32 → a i j≤(step w i j:ℝ)*B := by
  intro i j
  simp only [step,table_eq]
  rcases le_total (w i j) (min (w i (j+1)+w i (j+2)) (w (i+1) j+w (i+2) j)) with h|h
  · rw [min_eq_left h]
    exact known i j
  rw [min_eq_right h]
  rcases le_total (w i (j+1)+w i (j+2)) (w (i+1) j+w (i+2) j) with l|l
  · rw [min_eq_left l]
    intro lt
    have h₁ := known i (j+1) (by omega)
    have h₂ := known i (j+2) (by omega)
    push_cast
    linarith only [row i j,h₁,h₂]
  · rw [min_eq_right l]
    intro lt
    have h₁ := known (i+1) j (by omega)
    have h₂ := known (i+2) j (by omega)
    push_cast
    linarith only [col i j,h₁,h₂]

private theorem fixed_costs_bound {d : ℚ} (m : Model d) {δ : K}
    (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d) (s : Mask) (M : ℝ)
    (known : ∀ i j, bit s i j=true → logHeight₁ (fixedV m δ i j)≤(totalWeight K:ℝ)*M) :
    ∀ i j, costs s i j<32 →
      logHeight₁ (fixedV m δ i j)+(totalWeight K:ℝ)*Real.log 4
        ≤(costs s i j:ℝ)*((totalWeight K:ℝ)*(M+Real.log 4)) := by
  let a (i j : I) := logHeight₁ (fixedV m δ i j)+(totalWeight K:ℝ)*Real.log 4
  have ne (i : I) : i+1≠i+2 ∧ i+1≠i ∧ i+2≠i := by decide +revert
  have row i j : a i j≤a i (j+1)+a i (j+2) := by
    have h := packet_height_completion (row_packet_allowed m i) δn δeq (ne j).1 (ne j).2.1 (ne j).2.2
    change logHeight₁ (fixedV m δ i j)≤logHeight₁ (fixedV m δ i (j+1))+
      logHeight₁ (fixedV m δ i (j+2))+(totalWeight K:ℝ)*Real.log 4 at h
    dsimp [a]
    linarith only [h]
  have col i j : a i j≤a (i+1) j+a (i+2) j := by
    have h := packet_height_completion (col_packet_allowed m j) δn δeq (ne i).1 (ne i).2.1 (ne i).2.2
    change logHeight₁ (fixedV m δ i j)≤logHeight₁ (fixedV m δ (i+1) j)+
      logHeight₁ (fixedV m δ (i+2) j)+(totalWeight K:ℝ)*Real.log 4 at h
    dsimp [a]
    linarith only [h]
  apply step_bound _ a _ row col
  apply step_bound _ a _ row col
  apply step_bound _ a _ row col
  intro i j
  by_cases b : bit s i j=true
  · simp only [start,b,if_true,Nat.cast_one,one_mul]
    intro _
    dsimp [a]
    linarith only [known i j b]
  · simp [start,b]

/-- The field degree cancels in the common height budget, independently of
the sign of the class and the rank of the points. -/
theorem fixed_mask_log_root {d : ℚ} (m : Model d) {δ : K}
    (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d) (s : Mask) (M : ℝ)
    (small : total (costs s)<32)
    (known : ∀ i j, bit s i j=true → logHeight₁ (fixedV m δ i j)≤(totalWeight K:ℝ)*M)
    (r c : I) :
    6*Real.log (m.roots r c:ℝ)≤2*(total (costs s):ℝ)*(M+2*Real.log 2)-27*Real.log 2 := by
  have budget (i j : I) : costs s i j<32 :=
    lt_of_le_of_lt ((Finset.single_le_sum (f:=costs s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun a => ∑ b, costs s a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) small
  have v := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      fixed_costs_bound m δn δeq s M known i j (budget i j)
  have w := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      abscissa_height ((physical_fixed_equations m δn δeq).1 i j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,←Finset.sum_mul] at v
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum] at w
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at v
  norm_num at v
  have h := model_root_abscissa_sum m δn r c
  have W : (0:ℝ)<totalWeight K := Nat.cast_pos.mpr (totalWeight_pos K)
  apply (mul_le_mul_iff_right₀ W).mp
  simp only [total,Nat.cast_sum]
  linarith only [v,w,h]

theorem fixed_forest_log_root {d : ℚ} (m : Model d) {δ : K}
    (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d) (s : Mask) {M : ℝ} (M0 : 0≤M)
    (forest : hasCycle (fun i j => !(bit s i j))=false)
    (known : ∀ i j, bit s i j=true → logHeight₁ (fixedV m δ i j)≤(totalWeight K:ℝ)*M)
    (r c : I) : Real.log (m.roots r c:ℝ)≤6*M+(15/2)*Real.log 2 := by
  have T := cycle_free_cost s forest
  have h := fixed_mask_log_root m δn δeq s M (T.trans_lt (by decide)) known r c
  have two := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have b := mul_le_mul_of_nonneg_right (by exact_mod_cast T : (total (costs s):ℝ)≤18)
    (by linarith only [M0,two] : 0≤M+2*Real.log 2)
  linarith only [h,b]

private theorem fixed_cycle {d : ℚ} (m : Model d) {δ : K}
    (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d) {M : ℝ} (M0 : 0≤M)
    (high : I → I → Bool)
    (cover : ∀ i j, high i j=false → logHeight₁ (fixedV m δ i j)≤(totalWeight K:ℝ)*M)
    (r c : I) (large : 6*M+(15/2)*Real.log 2<Real.log (m.roots r c:ℝ)) :
    hasCycle high=true := by
  obtain ⟨s,hs⟩ := exists_mask (fun i j => !(high i j))
  have comp : (fun i j => !(bit s i j))=high := by
    funext i j
    rw [hs]
    simp
  cases h : hasCycle high
  · have forest : hasCycle (fun i j => !(bit s i j))=false := by rw [comp,h]
    have known (i j : I) (b : bit s i j=true) :
        logHeight₁ (fixedV m δ i j)≤(totalWeight K:ℝ)*M := by
      apply cover
      have e := congrFun (congrFun comp i) j
      simpa only [b,Bool.not_true] using e.symm
    exact False.elim ((not_lt_of_ge (fixed_forest_log_root m δn δeq s M0 forest known r c)) large)
  · rfl

/-- Above the absolute cutoff, one incidence cycle has every normalized
ordinate of height greater than the threshold. -/
theorem fixed_large_ordinate_cycle {d : ℚ} (m : Model d) {δ : K}
    (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d) {M : ℝ} (M0 : 0≤M)
    (r c : I) (large : 6*M+(15/2)*Real.log 2<Real.log (m.roots r c:ℝ)) :
    hasCycle (fun i j => decide ((totalWeight K:ℝ)*M<logHeight₁ (fixedV m δ i j)))=true := by
  apply fixed_cycle m δn δeq M0 _ _ r c large
  intro i j h
  exact le_of_not_gt (of_decide_eq_false h)

/-- The same incidence obstruction for a point height whose upper
comparison with the fixed ordinate has slope three. -/
theorem large_canonical_height_cycle {d : ℚ} (m : Model d) {δ : K}
    (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d) (can : I → I → ℝ)
    {C B : ℝ} (C0 : 0≤C) (B0 : 0≤B)
    (compare : ∀ i j, logHeight₁ (fixedV m δ i j)≤(totalWeight K:ℝ)*(3*can i j+C))
    (r c : I) (large : 18*B+6*C+(15/2)*Real.log 2<Real.log (m.roots r c:ℝ)) :
    hasCycle (fun i j => decide (B<can i j))=true := by
  have W : (0:ℝ)≤totalWeight K := by positivity
  have cover (i j : I) (b : decide (B<can i j)=false) :
      logHeight₁ (fixedV m δ i j)≤(totalWeight K:ℝ)*(3*B+C) := by
    have h : can i j≤B := le_of_not_gt (of_decide_eq_false b)
    exact (compare i j).trans (mul_le_mul_of_nonneg_left (by linarith only [h]) W)
  exact fixed_cycle m δn δeq (by linarith only [C0,B0]) _ cover r c (by linarith only [large])

end Physical

#print axioms subset_product_height
#print axioms inverse_positions_card
#print axioms projective_root_monomial_height
#print axioms projective_root_sum_transfer
#print axioms projective_cubic_identity
#print axioms inverse_corner_sum
#print axioms finite_inverse_max
#print axioms model_root_abscissa_sum
#print axioms two_row_log_root_cutoff
#print axioms fixed_mask_log_root
#print axioms fixed_forest_log_root
#print axioms fixed_large_ordinate_cycle
#print axioms large_canonical_height_cycle

end OMA.SemiMagicCubes.WholeSquareHeronFixedHeightCycle
