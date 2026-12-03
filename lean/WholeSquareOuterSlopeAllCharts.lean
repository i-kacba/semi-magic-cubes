import WholeSquareOuterSlopeSignedBound

/-! The exact scale cancellation and compatible slope differences in all nine charts. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeAllCharts

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeCharts
open WholeSquareOuterSlopeGrid WholeSquareOuterSlopeSignedGrid WholeSquareOuterSlopeSignedBound

abbrev I := Fin 3

def peak (g : Grid ℤ) (i j : I) := g (lastIndex i) (lastIndex j)

def budget (g : Grid ℤ) (i j : I) :=
  directionalCost g (chartAxis i) (chartAxis j) *
    directionalCost (transpose g) (chartAxis j) (chartAxis i)

theorem peak_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    (peak g i j)^2 ≤ (content g i j : ℤ)^2 * budget g i j := by
  simpa only [peak,budget,mass,chartAxis_omit,chartAxis_last] using
    corner_joint (e:=chartAxis i) (f:=chartAxis j) hg (chartAxis_valid i) (chartAxis_valid j)

def hasMax (i j : I) : Prop := i≠2 ∧ j≠2
instance (i j : I) : Decidable (hasMax i j) := by unfold hasMax; infer_instance

def coverFactor (i j k l : I) : ℤ := if hasMax i j ∨ hasMax k l then 1 else 2

private theorem peak_max {g : Grid ℤ} {i j : I} (h : hasMax i j) :
    peak g i j=g 2 2 := by simp [peak,lastIndex,h.1,h.2]

private theorem mixed_cover {g : Grid ℤ} (hg : SortedRootGrid g) {i j k l : I}
    (hi : i=2) (hl : l=2) (ik : i≠k) (jl : j≠l) :
    g 2 2≤2*max (peak g i j) (peak g k l) := by
  subst i
  subst l
  have E : peak g 2 j=g 1 2 := by simp [peak,lastIndex,jl]
  have F : peak g k 2=g 2 1 := by simp [peak,lastIndex,Ne.symm ik]
  rw [E,F]
  let M := max (g 1 2) (g 2 1)
  have mp : 0 < M := (hg.2.1 1 2).trans_le (le_max_left _ _)
  have cc := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  apply cc.le_iff_le.mp
  have A := cc.monotone (le_max_left (g 1 2) (g 2 1))
  have B := cc.monotone (le_max_right (g 1 2) (g 2 1))
  have P := AxialSearch.rectangle hg 2 1 2 1
  change g 2 2^3≤(2*M)^3
  nlinarith only [A,B,P,pow_nonneg (hg.2.1 1 1).le 3,pow_nonneg mp.le 3]

theorem cover {g : Grid ℤ} (hg : SortedRootGrid g) {i j k l : I} (ik : i≠k) (jl : j≠l) :
    g 2 2≤coverFactor i j k l*max (peak g i j) (peak g k l) := by
  unfold coverFactor
  split
  · rw [one_mul]
    rename_i h
    rcases h with h|h
    · exact (peak_max h).symm.le.trans (le_max_left _ _)
    · exact (peak_max h).symm.le.trans (le_max_right _ _)
  · rename_i h
    have a (x y : I) (hn : ¬hasMax x y) : x=2 ∨ y=2 := by
      unfold hasMax at hn
      by_cases X : x=2
      · exact Or.inl X
      · by_cases Y : y=2
        · exact Or.inr Y
        · exact (hn ⟨X,Y⟩).elim
    rcases a i j (fun x => h (Or.inl x)) with hi|hj
    · rcases a k l (fun x => h (Or.inr x)) with hk|hl
      · exact (ik (hi.trans hk.symm)).elim
      · exact mixed_cover hg hi hl ik jl
    · rcases a k l (fun x => h (Or.inr x)) with hk|hl
      · rw [max_comm]
        exact mixed_cover hg hk hj ik.symm jl.symm
      · exact (jl (hj.trans hl.symm)).elim

private theorem shared_le_peak {g : Grid ℤ} (hg : SortedRootGrid g) {i j u v : I}
    (hi : u≠i) (hj : v≠j) : g u v≤peak g i j :=
  ((hg.2.2.1 u).monotone (le_lastIndex hj)).trans
    ((hg.2.2.2.1 (lastIndex j)).monotone (le_lastIndex hi))

private theorem merge {Z A B w F m n K L : ℤ}
    (zp : 0≤Z) (wp : 0≤w) (mnp : 0 < m*n)
    (wA : w≤A) (wB : w≤B) (zn : Z≤F*max A B)
    (a : A^2 ≤ m^2*K) (b : B^2≤n^2*L) {q : ℤ} (e : w=(m*n)*q) :
    Z^2*q^2≤F^2*(K*L) := by
  have floors := pow_le_pow_left₀ wp (le_min wA wB) 2
  have top := pow_le_pow_left₀ zp zn 2
  have mult := mul_le_mul top floors (sq_nonneg _) (sq_nonneg _)
  have maxmin : max A B * min A B=A*B := by
    rcases le_total A B with h|h
    · rw [max_eq_right h,min_eq_left h,mul_comm]
    · rw [max_eq_left h,min_eq_right h]
  have prod := mul_le_mul a b (sq_nonneg _) ((sq_nonneg _).trans a)
  apply le_of_mul_le_mul_left _ (pow_pos mnp 2)
  calc
    (m*n)^2*(Z^2*q^2) = Z^2*w^2 := by rw [e]; ring
    _ ≤ (F*max A B)^2*(min A B)^2 := mult
    _ = F^2*(A^2*B^2) := by rw [←mul_pow,mul_assoc,maxmin,mul_pow,mul_pow]
    _ ≤ F^2*((m^2*K)*(n^2*L)) := mul_le_mul_of_nonneg_left prod (sq_nonneg _)
    _ = _ := by ring

/-- All crossing pairs of charts, with the exact quotient at their shared corner. -/
theorem crossing_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    {i j k l u v : I} (ik : i≠k) (jl : j≠l) (ui : u≠i) (uk : u≠k)
    (vj : v≠j) (vl : v≠l) :
    ∃ q : ℤ, 0<q ∧ g u v=(content g i j:ℤ)*(content g k l:ℤ)*q ∧
      (g 2 2)^2*q^2≤(coverFactor i j k l)^2*(budget g i j*budget g k l) := by
  let m : ℤ := content g i j
  let n : ℤ := content g k l
  have dv : m*n∣g u v := by
    have d := Int.natCast_dvd.mpr (chart_pair_product hg hp ik jl ui uk vj vl)
    simpa only [Nat.cast_mul] using d
  obtain ⟨q,e⟩ := dv
  have p : 0 < m*n*q := e ▸ hg.2.1 u v
  have mn : 0 ≤ m*n := by dsimp [m,n]; positivity
  have qp := pos_of_mul_pos_right p mn
  refine ⟨q,qp,e,?_⟩
  exact merge (hg.2.1 2 2).le (hg.2.1 u v).le (pos_of_mul_pos_left p qp.le)
    (shared_le_peak hg ui vj) (shared_le_peak hg uk vl) (cover hg ik jl)
    (peak_bound hg i j) (peak_bound hg k l) e

/-- Lower bound preserving the canonical denominator and actual numerator difference. -/
theorem directional_floor (g : Grid ℤ) (e f : Axis) {M K : ℤ}
    (M0 : 0≤M) (K0 : 0≤K) (h : M≤hCost g e f) (v : M≤vCost g e f)
    (t : M≤K*vDelta g e f) :
    M^23≤K^4*directionalCost g e f := by
  let S := hCost g e f
  let T := vCost g e f
  let d := hDelta g e f
  let t' := vDelta g e f
  let H : ℤ := hDen g e f
  let V : ℤ := vDen g e f
  have S0 : 0≤S := M0.trans h
  have T0 : 0≤T := M0.trans v
  have d0 : 0≤d := abs_nonneg _
  have t0 : 0≤t' := abs_nonneg _
  have hp : 0≤H := Int.natCast_nonneg _
  have vp : 0≤V := Int.natCast_nonneg _
  have x : 0≤S^3 := pow_nonneg S0 _
  have y : 0≤t'^4+V*t'^3 := by positivity
  have bump : t'^4≤t'^4+V*t'^3 := le_add_of_nonneg_right (by positivity)
  have bracket : S^3*t'^4≤2*S^3*(t'^4+V*t'^3)+H^2*d*(T*t'^3+t'^4) := calc
    _ ≤ S^3*(t'^4+V*t'^3) := mul_le_mul_of_nonneg_left bump x
    _ ≤ 2*S^3*(t'^4+V*t'^3) := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℤ)≤2 by decide) x
      exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using h) y
    _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have floor : S^7*T^12*t'^4≤directionalCost g e f := by
    change S^7*T^12*t'^4 ≤ 6561*S^4*T^12*
      (2*S^3*(t'^4+V*t'^3)+H^2*d*(T*t'^3+t'^4))
    calc
      _ = S^4*T^12*(S^3*t'^4) := by ring
      _ ≤ S^4*T^12*(2*S^3*(t'^4+V*t'^3)+H^2*d*(T*t'^3+t'^4)) :=
        mul_le_mul_of_nonneg_left bracket (by positivity)
      _ ≤ (6561*(S^4*T^12))*(2*S^3*(t'^4+V*t'^3)+H^2*d*(T*t'^3+t'^4)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℤ)≤6561 by decide)
          (show 0≤S^4*T^12 by positivity)
      _ = _ := by ring
  have mS : M≤S := h
  have mT : M≤T := v
  have tK : M≤K*t' := t
  calc
    _ = M^7*M^12*M^4 := by ring
    _ ≤ S^7*T^12*(K*t')^4 := by gcongr
    _ = K^4*(S^7*T^12*t'^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left floor (by positivity)

/-- Product floor for two charts in both orientations. -/
theorem pair_floor (g : Grid ℤ) (i j k l : I) {M K : ℤ} (M0 : 0≤M) (K0 : 0<K)
    (bounds : ∀ a b : I,
      M≤hCost g (chartAxis a) (chartAxis b) ∧ M≤vCost g (chartAxis a) (chartAxis b) ∧
      M≤K*hDelta g (chartAxis a) (chartAxis b) ∧ M≤K*vDelta g (chartAxis a) (chartAxis b)) :
    M^92≤K^16*(budget g i j*budget g k l) := by
  have onChart (a b : I) : M^46≤K^8*budget g a b := by
    obtain ⟨h,v,ds,dt⟩ := bounds a b
    have A := directional_floor g (chartAxis a) (chartAxis b) M0 K0.le h v dt
    have B := directional_floor (transpose g) (chartAxis b) (chartAxis a) M0 K0.le v h ds
    have r := mul_le_mul A B (pow_nonneg M0 23) ((pow_nonneg M0 23).trans A)
    unfold budget
    linear_combination r
  have m := pow_nonneg M0 46
  have r := mul_le_mul (onChart i j) (onChart k l) m (m.trans (onChart i j))
  linear_combination r

#print axioms peak_bound
#print axioms cover
#print axioms crossing_bound
#print axioms pair_floor

end OMA.SemiMagicCubes.WholeSquareOuterSlopeAllCharts
