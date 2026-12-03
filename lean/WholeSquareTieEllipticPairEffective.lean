import WholeSquareTieEllipticPair

/-! The indexed equations, the arithmetic of the explicit height cutoff, and the
common boundary of finite reduction tests. The geometric and arithmetic
Bézout inputs to the cutoff are stated separately in the accompanying note. -/
namespace OMA.SemiMagicCubes.WholeSquareTieEllipticPairEffective

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSixShiftShared
open WholeSquareMixedCubicBand (ratio)
open WholeSquareSixShiftBands (readValue)
open WholeSquareTieEllipticPair

def SumEquation {R : Type*} [CommRing R] (e U V W : R) : Prop :=
  (1-W)*(2-U-V-e*(1-U)*(1-V))=(1-U)*(1-V)

def ProductEquation {R : Type*} [CommRing R] (U V W : R) : Prop :=
  (1-W)*(1-U*V)=(1-V)^2

theorem sum_equation_iff {F : Type*} [Field F] {e U V W : F}
    (hu : 1-U≠0) (hv : 1-V≠0) (hw : 1-W≠0) :
    SumEquation e U V W ↔ 1/(1-W)=1/(1-U)+1/(1-V)-e := by
  unfold SumEquation
  field_simp [hu,hv,hw]
  constructor <;> intro h <;> linear_combination -h

theorem product_equation_iff {F : Type*} [Field F] {U V W : F}
    (hu : 1-U≠0) (hv : 1-V≠0) (hw : 1-W≠0) :
    ProductEquation U V W ↔
      (1/(1-U))*(1/(1-W)-1/(1-V))=(1/(1-V))*(1/(1-V)-1) := by
  unfold ProductEquation
  field_simp [hu,hv,hw]
  constructor <;> intro h <;> linear_combination -h

theorem sum_third {e U V W : ℚ} (hu : 0<U ∧ U<1) (hv : 0<V ∧ V<1)
    (he : e≤1) (h : SumEquation e U V W) :
    W=1-(1-U)*(1-V)/(2-U-V-e*(1-U)*(1-V)) := by
  have d : 0<2-U-V-e*(1-U)*(1-V) := by
    have ab : 0<(1-U)*(1-V) := mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)
    have s := mul_le_mul_of_nonneg_right he ab.le
    have t := mul_lt_mul_of_pos_left (show 1-V<1 by linarith [hv.1]) (sub_pos.mpr hu.2)
    rw [one_mul] at s
    nlinarith only [s,t,hv.2]
  unfold SumEquation at h
  have r := (eq_div_iff d.ne').mpr h
  linarith only [r]

theorem product_third {U V W : ℚ} (hu : 0<U ∧ U<1) (hv : 0<V ∧ V<1)
    (h : ProductEquation U V W) : W=1-(1-V)^2/(1-U*V) := by
  have d : 0<1-U*V := by
    have e := mul_lt_mul_of_pos_right hu.2 hv.1
    linarith [hv.2]
  unfold ProductEquation at h
  have r := (eq_div_iff d.ne').mpr h
  linarith only [r]

abbrev Indices := ℤ × ℤ × ℤ

def indexBox (N : ℤ) : Set Indices :=
  Set.Icc (-N) N ×ˢ (Set.Icc (-N) N ×ˢ Set.Icc (-N) N)

def marks (a : Indices) : ℚ × ℚ × ℚ :=
  (readValue a.1, readValue a.2.1, readValue a.2.2)

def classThreeIndices (a : Indices) : Prop :=
  a.1%3=1 ∧ a.2.1%3=1 ∧ a.2.2%3=1

def strictMarks (a : Indices) : Prop :=
  marks a ∈ (Set.Ioo 0 1 : Set ℚ) ×ˢ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)

def surfaceIndices (a : Indices) : Prop :=
  classThreeIndices a ∧ strictMarks a ∧
    (SumEquation 0 (marks a).1 (marks a).2.1 (marks a).2.2 ∨
      SumEquation 1 (marks a).1 (marks a).2.1 (marks a).2.2 ∨
      ProductEquation (marks a).1 (marks a).2.1 (marks a).2.2)

def cubes (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (p.1^3,p.2.1^3,p.2.2^3)

private theorem indexed_readings {p : ℚ × ℚ × ℚ}
    (h₁ : strictShift p.1) (h₂ : strictShift p.2.1) (h₃ : strictShift p.2.2) :
    ∃ a : Indices, classThreeIndices a ∧ strictMarks a ∧ marks a=cubes p := by
  obtain ⟨n,hn,rn⟩ := WholeSquareSixShiftClassification.orbit.parametrize _ h₁.2.2
  obtain ⟨m,hm,rm⟩ := WholeSquareSixShiftClassification.orbit.parametrize _ h₂.2.2
  obtain ⟨l,hl,rl⟩ := WholeSquareSixShiftClassification.orbit.parametrize _ h₃.2.2
  refine ⟨(n,m,l),⟨hn,hm,hl⟩,?_,?_⟩
  · change (0 < readValue n ∧ readValue n < 1) ∧
      (0 < readValue m ∧ readValue m < 1) ∧ (0 < readValue l ∧ readValue l < 1)
    rw [rn,rm,rl]
    exact ⟨⟨pow_pos h₁.1 _,pow_lt_one₀ h₁.1.le h₁.2.1 (by decide)⟩,
      ⟨pow_pos h₂.1 _,pow_lt_one₀ h₂.1.le h₂.2.1 (by decide)⟩,
      ⟨pow_pos h₃.1 _,pow_lt_one₀ h₃.1.le h₃.2.1 (by decide)⟩⟩
  · change (readValue n,readValue m,readValue l)=_
    rw [rn,rm,rl]
    rfl

theorem index_surface {p : ℚ × ℚ × ℚ}
    (h : p∈sumSurface 0 ∨ p∈sumSurface 1 ∨ p∈productSurface) :
    ∃ a, surfaceIndices a ∧ marks a=cubes p := by
  have strict : strictShift p.1 ∧ strictShift p.2.1 ∧ strictShift p.2.2 := by
    rcases h with h|h|h <;> exact ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨a,ac,ar,ae⟩ := indexed_readings strict.1 strict.2.1 strict.2.2
  have nz {x : ℚ} (hx : strictShift x) : 1-x^3≠0 :=
    (sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2.1 (by decide))).ne'
  refine ⟨a,⟨ac,ar,?_⟩,ae⟩
  rw [ae]
  rcases h with h|h|h
  · exact Or.inl ((sum_equation_iff (nz strict.1) (nz strict.2.1) (nz strict.2.2)).mpr h.2.2.2)
  · exact Or.inr (Or.inl
      ((sum_equation_iff (nz strict.1) (nz strict.2.1) (nz strict.2.2)).mpr h.2.2.2))
  · exact Or.inr (Or.inr
      ((product_equation_iff (nz strict.1) (nz strict.2.1) (nz strict.2.2)).mpr h.2.2.2))

theorem finite_mark_menu {N : ℤ} (cap : ∀ a, surfaceIndices a → a∈indexBox N) :
    (sumSurface 0 ∪ sumSurface 1 ∪ productSurface).Finite := by
  let S := sumSurface 0 ∪ sumSurface 1 ∪ productSurface
  have box : (indexBox N).Finite :=
    (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
  have inj : Function.Injective cubes := by
    intro p q eq
    have pow3 := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    apply Prod.ext (pow3 (congrArg Prod.fst eq))
    exact Prod.ext (pow3 (congrArg (fun t => t.2.1) eq)) (pow3 (congrArg (fun t => t.2.2) eq))
  apply Set.Finite.of_finite_image _ inj.injOn
  apply (box.image marks).subset
  rintro _ ⟨p,hp,rfl⟩
  have h : p∈sumSurface 0 ∨ p∈sumSurface 1 ∨ p∈productSurface := by
    rcases hp with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨a,ha,ae⟩ := index_surface h
  exact ⟨a,cap a ha,ae⟩

theorem plane_finite_from_cutoff {N : ℤ} (cap : ∀ a, surfaceIndices a → a∈indexBox N)
    (sextics : WholeSquareShiftFinitenessBridge.SmoothSexticFiniteness) :
    {g ∈ candidates | ∃ hg : g∈candidates, WholeSquareSixShiftGlobal.Plane (cells hg)}.Finite := by
  have m := finite_mark_menu cap
  exact finite_plane_of_sextics
    (m.subset (fun _ h => Or.inl (Or.inl h)))
    (m.subset (fun _ h => Or.inl (Or.inr h)))
    (m.subset (fun _ h => Or.inr h)) sextics

theorem surface_boundary {R : Type*} [CommRing R] (e U : R) :
    SumEquation e U 1 1 ∧ ProductEquation U 1 1 := by
  simp [SumEquation,ProductEquation]

/-- Every finite list of annihilating periods admits arbitrarily large signed
indices reducing to the same point as index 1 and in the class 1 modulo 3. -/
theorem boundary_periods {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, AddCommGroup (G i)] (b : ∀ i, G i) (period : I → ℤ)
    (pos : ∀ i, 0<period i) (kills : ∀ i, period i • b i = 0) (K : ℤ) :
    ∃ m l : ℤ, K < m ∧ m < l ∧ m % 3 = 1 ∧ l % 3 = 1 ∧
      ∀ i, m • b i = b i ∧ l • b i = b i := by
  let M := (3:ℤ)*∏ i, period i
  have Mpos : 0<M := mul_pos (by decide) (Finset.prod_pos (fun i _ => pos i))
  let j := max K 0 + 1
  have jpos : 0<j := by dsimp [j]; omega
  have jle : j≤M*j := by
    simpa using (mul_le_mul_of_nonneg_right (show (1:ℤ)≤M by omega) jpos.le)
  have jK : K<j := by dsimp [j]; omega
  have mod3 (k : ℤ) : (1 + M*k) % 3 = 1 := by
    dsimp [M]
    rw [mul_assoc]
    omega
  refine ⟨1+M*j,1+M*(j+1),by omega,?_,mod3 j,mod3 (j+1),?_⟩
  · have step : M*(j+1)=M*j+M := by rw [mul_add,mul_one]
    rw [step]
    omega
  intro i
  have hd : period i∣M := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem period (Finset.mem_univ i)) _
  obtain ⟨d,hd⟩ := hd
  have z (k : ℤ) : (1+M*k) • b i=b i := by
    rw [hd,add_zsmul,one_zsmul,
      show period i*d*k=(d*k)*period i by ring,mul_zsmul,kills i,zsmul_zero,add_zero]
  exact ⟨z j,z (j+1)⟩

theorem height_cutoff {H hP hW d : ℝ} (Hpos : 0≤H)
    (hWmax : hW≤160000) (dmax : d≤216)
    (point : 3*H≤hP+15)
    (bezout : hP≤d*(108*H/128^2)+9*128^4*(hW+74*d)) :
    H≤((42000000:ℝ)^2)/4 := by
  have a : d*(108*H/128^2)≤2*H := by
    calc
      _ ≤ 216*(108*H/128^2) := mul_le_mul_of_nonneg_right dmax (by positivity)
      _ ≤ _ := by linarith
  have b : hW+74*d≤175984 := by linarith
  have c := mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤9*128^4)
  linarith

theorem indices_of_height {a : Indices} {H hB : ℝ} (base : (1:ℝ)/4≤hB)
    (height : H=((a.1:ℝ)^2+(a.2.1:ℝ)^2+(a.2.2:ℝ)^2)*hB)
    (bound : H≤((42000000:ℝ)^2)/4) :
    a∈indexBox 42000000 := by
  have each (k : ℤ) (hle : (k:ℝ)^2 ≤ (a.1:ℝ)^2+(a.2.1:ℝ)^2+(a.2.2:ℝ)^2) :
      k∈Set.Icc (-42000000:ℤ) 42000000 := by
    have u := mul_le_mul hle (le_refl hB) (by linarith) (by positivity)
    have v := mul_le_mul_of_nonneg_left base (sq_nonneg (k:ℝ))
    have s : (k:ℝ)^2≤(42000000:ℝ)^2 := by rw [←height] at u; linarith
    have b := (sq_le_sq.mp s)
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤42000000)] at b
    obtain ⟨lo,hi⟩ := abs_le.mp b
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  exact ⟨each a.1 (by linarith [sq_nonneg (a.2.1:ℝ),sq_nonneg (a.2.2:ℝ)]),
    each a.2.1 (by linarith [sq_nonneg (a.1:ℝ),sq_nonneg (a.2.2:ℝ)]),
    each a.2.2 (by linarith [sq_nonneg (a.1:ℝ),sq_nonneg (a.2.1:ℝ)])⟩

end OMA.SemiMagicCubes.WholeSquareTieEllipticPairEffective

open OMA.SemiMagicCubes.WholeSquareTieEllipticPairEffective
#print axioms sum_equation_iff
#print axioms product_equation_iff
#print axioms sum_third
#print axioms product_third
#print axioms index_surface
#print axioms finite_mark_menu
#print axioms plane_finite_from_cutoff
#print axioms surface_boundary
#print axioms boundary_periods
#print axioms height_cutoff
#print axioms indices_of_height
