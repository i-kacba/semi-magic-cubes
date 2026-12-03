import WholeSquareThirdStarts
import WholeSquareSharpAxialGap

/-! Exact root-height layers and their divisor-count function. -/
namespace OMA.SemiMagicCubes.WholeSquareHeightLayers

open ResearchClaims PrimitiveRoots WholeSquareThirdStarts
open scoped BigOperators

section DivisorLayers

variable {α : Type*}

def Dividing (height : α → ℕ) (n : ℕ) := {a : α // height a ∣ n}

noncomputable def divisorCount (height : α → ℕ) (n : ℕ) := Nat.card (Dividing height n)

private theorem common_multiple {height : α → ℕ} (pos : ∀ a, 0 < height a)
    {ι : Type*} [Fintype ι] (f : ι → α) : ∃ n : ℕ, 0 < n ∧ ∀ i, height (f i) ∣ n := by
  classical
  refine ⟨∏ i, height (f i), Finset.prod_pos (fun i _ => pos (f i)), ?_⟩
  intro i
  exact Finset.dvd_prod_of_mem (fun j => height (f j)) (Finset.mem_univ i)

private def inclusion (height : α → ℕ) {n m : ℕ} (h : n ∣ m) :
    Dividing height n ↪ Dividing height m where
  toFun a := ⟨a.val, a.property.trans h⟩
  inj' _ _ e := Subtype.ext (congrArg (fun a : Dividing height m => a.val) e)

/-- A uniform layer bound is exactly a bound on the total number of objects. -/
theorem bounded_iff_finite_card {height : α → ℕ} (pos : ∀ a, 0 < height a)
    (finiteLayer : ∀ n, 0 < n → Finite (Dividing height n)) (C : ℕ) :
    (∀ n > 0, divisorCount height n ≤ C) ↔ Finite α ∧ Nat.card α ≤ C := by
  classical
  constructor
  · intro cap
    have fin : Finite α := by
      by_contra hn
      let _ : Infinite α := not_finite_iff_infinite.mp hn
      let f (i : Fin (C + 1)) := Infinite.natEmbedding α i.val
      obtain ⟨n,np,hn⟩ := common_multiple pos f
      let _ := finiteLayer n np
      let g (i : Fin (C + 1)) : Dividing height n := ⟨f i, hn i⟩
      have inj : Function.Injective g := fun i j e => Fin.ext
        ((Infinite.natEmbedding α).injective (congrArg Subtype.val e))
      have le := (Nat.card_le_card_of_injective g inj).trans (cap n np)
      simp only [Nat.card_fin] at le
      omega
    let _ := @Fintype.ofFinite α fin
    obtain ⟨n,np,all⟩ := common_multiple pos (id : α → α)
    let _ := finiteLayer n np
    let f (a : α) : Dividing height n := ⟨a,all a⟩
    exact ⟨fin, (Nat.card_le_card_of_injective f (fun a b e =>
      congrArg Subtype.val e)).trans (cap n np)⟩
  · rintro ⟨fin,cap⟩ n _
    let _ := fin
    exact (Nat.card_le_card_of_injective (Subtype.val : Dividing height n → α)
      Subtype.val_injective).trans cap

/-- For finitely many objects, the uniform bound is attained at a common multiple. -/
theorem finite_attains {height : α → ℕ} (pos : ∀ a, 0 < height a) [Finite α] :
    ∃ n > 0, divisorCount height n = Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨n,np,all⟩ := common_multiple pos (id : α → α)
  let f : Dividing height n ≃ α :=
    ⟨Subtype.val, fun a => ⟨a,all a⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨n,np,Nat.card_congr f⟩

/-- An eventual positive period is a common multiple of every height. -/
theorem eventual_period_dvd {height : α → ℕ} (pos : ∀ a, 0 < height a)
    (finiteLayer : ∀ n, 0 < n → Finite (Dividing height n))
    {T B : ℕ} (tp : 0 < T)
    (period : ∀ n ≥ B, 0 < n → T ∣ n → divisorCount height (n + T) = divisorCount height n) :
    ∀ a, height a ∣ T := by
  let b := B + 1
  have bp : 0 < b := Nat.succ_pos B
  have big : B ≤ b*T := (Nat.le_succ B).trans (Nat.le_mul_of_pos_right b tp)
  have rep (k : ℕ) : divisorCount height ((b+k)*T) = divisorCount height (b*T) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have le : b*T ≤ (b+k)*T := Nat.mul_le_mul_right T (Nat.le_add_right b k)
      have p := period ((b+k)*T) (big.trans le) (lt_of_lt_of_le (Nat.mul_pos bp tp) le)
        (Nat.dvd_mul_left T (b+k))
      simpa only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul] using p.trans ih
  have all (a : α) : height a ∣ b*T := by
    let m := b * height a
    have bm : b ≤ m := Nat.le_mul_of_pos_right b (pos a)
    have eq : b + (m-b) = m := Nat.add_sub_of_le bm
    let _ := finiteLayer (m*T) (Nat.mul_pos (lt_of_lt_of_le bp bm) tp)
    have div : b*T ∣ m*T := ⟨height a, by dsimp [m]; ring⟩
    have cardeq : divisorCount height (m*T) = divisorCount height (b*T) := by
      simpa only [eq] using rep (m-b)
    have surj := ((inclusion height div).injective.bijective_of_nat_card_le cardeq.le).2
    have da : height a ∣ m*T := (Nat.dvd_mul_left (height a) b).trans (Nat.dvd_mul_right m T)
    obtain ⟨c,e⟩ := surj ⟨a,da⟩
    have same : c.val = a := congrArg Subtype.val e
    exact same ▸ c.property
  let _ := finiteLayer (b*T) (Nat.mul_pos bp tp)
  let f (a : Dividing height (b*T + T)) : Dividing height (b*T) := ⟨a.val,all a.val⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext
    (congrArg (fun a : Dividing height (b*T) => a.val) e)
  have eq := period (b*T) big (Nat.mul_pos bp tp) (Nat.dvd_mul_left T b)
  have surj := (inj.bijective_of_nat_card_le eq.ge).2
  intro a
  obtain ⟨c,e⟩ := surj ⟨a,all a⟩
  have same : c.val = a := congrArg Subtype.val e
  exact (Nat.dvd_add_iff_right (all a)).mpr (same ▸ c.property)

theorem period_of_common_multiple {height : α → ℕ} {T : ℕ} (all : ∀ a, height a ∣ T)
    (n : ℕ) : divisorCount height (n + T) = divisorCount height n := by
  apply Nat.card_congr
  exact ⟨fun a => ⟨a.val,(Nat.dvd_add_iff_left (all a.val)).mpr a.property⟩,
    fun a => ⟨a.val,dvd_add a.property (all a.val)⟩,fun _ => rfl,fun _ => rfl⟩

/-- The eventual periods are exactly the common multiples, and apply from the first layer. -/
theorem eventual_period_iff {height : α → ℕ} (pos : ∀ a, 0 < height a)
    (finiteLayer : ∀ n, 0 < n → Finite (Dividing height n)) {T : ℕ} (tp : 0 < T) :
    (∃ B, ∀ n ≥ B, 0 < n → T ∣ n → divisorCount height (n + T) = divisorCount height n) ↔
      ∀ a, height a ∣ T := by
  constructor
  · rintro ⟨B,h⟩
    exact eventual_period_dvd pos finiteLayer tp h
  · intro h
    exact ⟨0,fun n _ _ _ => period_of_common_multiple h n⟩

end DivisorLayers

def ExactGrid (N : ℕ) := {g : Grid ℤ // SortedRootGrid g ∧ g 2 2 = (N : ℤ)}

def Primitives := {g : Grid ℤ // SortedRootGrid g ∧ Primitive g}

def height (g : Primitives) : ℕ := (g.val 2 2).toNat

theorem height_cast (g : Primitives) : (height g : ℤ) = g.val 2 2 :=
  Int.toNat_of_nonneg (g.property.1.2.1 2 2).le

theorem height_pos (g : Primitives) : 0 < height g := by
  have p := g.property.1.2.1 2 2
  have e := height_cast g
  omega

private theorem finite_bounded (N : ℤ) : Finite (BoundedGrids N) := by
  let _ := primitiveFintype N
  exact Finite.of_equiv _ ((primitiveRayEquiv N).trans (primitiveScaleEquiv N))

theorem exact_finite (N : ℕ) : Finite (ExactGrid N) := by
  let _ := finite_bounded (N : ℤ)
  let f (g : ExactGrid N) : BoundedGrids (N : ℤ) := ⟨g.val,g.property.1,g.property.2.le⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext
    (congrArg (fun a : BoundedGrids (N : ℤ) => a.val) e))

private def layerScale {N : ℕ} (np : 0 < N) (g : Dividing height N) : ExactGrid N := by
  let d := N / height g.val
  have mul : d * height g.val = N := Nat.div_mul_cancel g.property
  have dp : 0 < d := by
    by_contra! h
    have dz : d = 0 := Nat.eq_zero_of_le_zero h
    simp [dz] at mul
    omega
  have eq : (d : ℤ)*g.val.val 2 2 = (N : ℤ) := by
    rw [← height_cast g.val]
    exact_mod_cast mul
  exact ⟨fun i j => (d : ℤ)*g.val.val i j,
    (sorted_scale_iff (by exact_mod_cast dp : (0 : ℤ) < d)).mpr g.val.property.1, eq⟩

/-- At a positive exact height N there is one grid for each primitive height dividing N. -/
noncomputable def exactEquivDividing {N : ℕ} (np : 0 < N) :
    Dividing height N ≃ ExactGrid N := by
  refine Equiv.ofBijective (layerScale np) ⟨?_,?_⟩
  · intro G H eq
    have eg (i j : I) := congrArg (fun x : ExactGrid N => x.val i j) eq
    have dp (U : Dividing height N) : 0 < (N / height U.val : ℕ) := by
      have en := Nat.div_mul_cancel U.property
      by_contra! h
      have z := Nat.eq_zero_of_le_zero h
      simp [z] at en
      omega
    have e := primitive_scale_unique G.val.property.1 H.val.property.1
      G.val.property.2 H.val.property.2 (by exact_mod_cast dp G) (by exact_mod_cast dp H) eg
    exact Subtype.ext (Subtype.ext e.2)
  · intro G
    obtain ⟨d,u,dp,hu,pu,eq⟩ := primitive_factor G.property.1
    let U : Primitives := ⟨u,hu,pu⟩
    have cast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg dp.le
    have mul : d.toNat * height U = N := by
      have ei : (d.toNat : ℤ)*(height U : ℤ) = (N : ℤ) := by
        rw [cast,height_cast]
        exact (eq 2 2).symm.trans G.property.2
      exact_mod_cast ei
    have dv : height U ∣ N := ⟨d.toNat,by simpa only [mul_comm] using mul.symm⟩
    have divide : N / height U = d.toNat := by
      rw [← mul, Nat.mul_div_cancel _ (height_pos U)]
    refine ⟨⟨U,dv⟩, Subtype.ext (funext fun i => funext fun j => ?_)⟩
    change (↑(N / height U) : ℤ) * u i j = G.val i j
    rw [divide,cast,eq]

theorem finite_dividing (N : ℕ) (np : 0 < N) : Finite (Dividing height N) := by
  let _ := exact_finite N
  exact Finite.of_equiv _ (exactEquivDividing np).symm

private noncomputable def split_bounded (N : ℕ) :
    ExactGrid N ⊕ BoundedGrids ((N : ℤ)-1) ≃ BoundedGrids (N : ℤ) := by
  classical
  let p (G : BoundedGrids (N : ℤ)) := G.val 2 2 = (N : ℤ)
  let a : ExactGrid N ≃ {G : BoundedGrids (N : ℤ) // p G} :=
    ⟨fun G => ⟨⟨G.val,G.property.1,G.property.2.le⟩,G.property.2⟩,
      fun G => ⟨G.val.val,G.val.property.1,G.property⟩,fun _ => rfl,fun _ => rfl⟩
  let b : BoundedGrids ((N : ℤ)-1) ≃ {G : BoundedGrids (N : ℤ) // ¬p G} :=
    ⟨fun G => ⟨⟨G.val,G.property.1,by have h := G.property.2; omega⟩,
      by have h := G.property.2; dsimp [p]; omega⟩,
      fun G => ⟨G.val.val,G.val.property.1,by
        have h := G.val.property.2
        have ne := G.property
        dsimp [p] at ne
        omega⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Equiv.sumCongr a b).trans (Equiv.sumCompl p)

noncomputable def layerCount (N : ℕ) := Nat.card (ExactGrid N)

theorem layer_eq_difference (N : ℕ) :
    layerCount N = Nat.card (BoundedGrids (N : ℤ)) -
      Nat.card (BoundedGrids ((N : ℤ)-1)) := by
  let _ := exact_finite N
  let _ := finite_bounded ((N : ℤ)-1)
  have e := Nat.card_congr (split_bounded N)
  rw [Nat.card_sum] at e
  unfold layerCount
  omega

theorem layer_eq_divisor_count {N : ℕ} (np : 0 < N) :
    layerCount N = divisorCount height N :=
  (Nat.card_congr (exactEquivDividing np)).symm

theorem layer_bound_iff (C : ℕ) :
    (∀ n > 0, layerCount n ≤ C) ↔ Finite Primitives ∧ Nat.card Primitives ≤ C := by
  rw [← bounded_iff_finite_card height_pos finite_dividing C]
  constructor <;> intro h n np
  · rw [← layer_eq_divisor_count np]
    exact h n np
  · rw [layer_eq_divisor_count np]
    exact h n np

theorem layer_attains_total [Finite Primitives] :
    ∃ n > 0, layerCount n = Nat.card Primitives := by
  obtain ⟨n,np,h⟩ := finite_attains height_pos
  exact ⟨n,np,(layer_eq_divisor_count np).trans h⟩

theorem layer_period_of_dvd {T n : ℕ} (all : ∀ G, height G ∣ T) (np : 0 < n) :
    layerCount (n+T) = layerCount n := by
  rw [layer_eq_divisor_count (show 0 < n+T by omega),layer_eq_divisor_count np]
  exact period_of_common_multiple all n

theorem layer_eventual_multiple_period_iff {T : ℕ} (tp : 0 < T) :
    (∃ B, ∀ n ≥ B, 0 < n → T ∣ n → layerCount (n+T) = layerCount n) ↔ ∀ G, height G ∣ T := by
  constructor
  · rintro ⟨B,h⟩
    apply (eventual_period_iff height_pos finite_dividing tp).mp
    refine ⟨B,fun n nb np dv => ?_⟩
    rw [← layer_eq_divisor_count (show 0 < n+T by omega),← layer_eq_divisor_count np]
    exact h n nb np dv
  · intro h
    exact ⟨0,fun _ _ np _ => layer_period_of_dvd h np⟩

theorem layer_eventual_period_iff {T : ℕ} (tp : 0 < T) :
    (∃ B, ∀ n ≥ B, 0 < n → layerCount (n+T) = layerCount n) ↔ ∀ G, height G ∣ T := by
  constructor
  · rintro ⟨B,h⟩
    exact (layer_eventual_multiple_period_iff tp).mp ⟨B,fun n nb np _ => h n nb np⟩
  · intro h
    exact ⟨0,fun _ _ np => layer_period_of_dvd h np⟩

theorem eventual_period_iff_finite :
    (∃ T > 0, ∃ B, ∀ n ≥ B, 0 < n → layerCount (n+T) = layerCount n) ↔ Finite Primitives := by
  classical
  constructor
  · rintro ⟨T,tp,h⟩
    have all := (layer_eventual_period_iff tp).mp h
    let _ := finite_dividing T tp
    let f (g : Primitives) : Dividing height T := ⟨g,all g⟩
    exact Finite.of_injective f (fun _ _ e => congrArg Subtype.val e)
  · intro fin
    let _ := Fintype.ofFinite Primitives
    obtain ⟨T,tp,h⟩ := common_multiple height_pos (id : Primitives → Primitives)
    exact ⟨T,tp,(layer_eventual_period_iff tp).mpr h⟩

theorem layer_dvd_mono {n m : ℕ} (np : 0 < n) (mp : 0 < m) (dv : n ∣ m) :
    layerCount n ≤ layerCount m := by
  let _ := finite_dividing m mp
  rw [layer_eq_divisor_count np,layer_eq_divisor_count mp]
  exact Nat.card_le_card_of_injective (inclusion height dv) (inclusion height dv).injective

/-- A bound past any threshold already holds at every positive layer. -/
theorem layer_eventual_bound_iff (C : ℕ) :
    (∃ B, ∀ n ≥ B, 0 < n → layerCount n ≤ C) ↔ Finite Primitives ∧ Nat.card Primitives ≤ C := by
  rw [← layer_bound_iff]
  constructor
  · rintro ⟨B,h⟩ n np
    have mp := Nat.mul_pos np (Nat.succ_pos B)
    have big : B ≤ n*(B+1) := (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ np)
    exact (layer_dvd_mono np mp (Nat.dvd_mul_right n (B+1))).trans (h _ big mp)
  · intro h
    exact ⟨0,fun n _ np => h n np⟩

theorem layer_period_attains_total {T : ℕ} (tp : 0 < T) (all : ∀ G, height G ∣ T) :
    layerCount T = Nat.card Primitives := by
  rw [layer_eq_divisor_count tp]
  apply Nat.card_congr
  exact ⟨Subtype.val,fun G => ⟨G,all G⟩,fun _ => rfl,fun _ => rfl⟩

theorem period_lcm_pos [Fintype Primitives] : 0 < Finset.univ.lcm height := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun G _ => (height_pos G).ne')

theorem layer_period_lcm_iff [Fintype Primitives] {T : ℕ} (tp : 0 < T) :
    (∃ B, ∀ n ≥ B, 0 < n → layerCount (n+T) = layerCount n) ↔ Finset.univ.lcm height ∣ T := by
  rw [layer_eventual_period_iff tp,Finset.lcm_dvd_iff]
  simp

/-- Scaling the height-one normalization to N is integral exactly when its primitive height divides N. -/
theorem normalization_integral_iff (G : Primitives) (N : ℕ) :
    (∀ i j, (height G : ℤ) ∣ (N : ℤ)*G.val i j) ↔ height G ∣ N := by
  constructor
  · intro h
    have hp : (0 : ℤ) < height G := by exact_mod_cast height_pos G
    have e := WholeSquareCanonicalPrimitive.primitive_cancel G.property.2 G.property.1.2.1 hp h
    exact_mod_cast e
  · intro h i j
    have e : (height G : ℤ) ∣ (N : ℤ) := by exact_mod_cast h
    exact e.mul_right _

theorem primitive_height_ge_nine (G : Primitives) : 9 ≤ height G := by
  have e := height_cast G
  have h := WholeSquareSharpAxialGap.nine_le_largest G.property.1
  omega

/-- Consecutive positive height layers cannot contain dilations of the same primitive grid. -/
theorem adjacent_disjoint (G : Primitives) (N : ℕ) :
    ¬ (height G ∣ N ∧ height G ∣ N+1) := by
  rintro ⟨h,k⟩
  have e := Nat.dvd_one.mp ((Nat.dvd_add_iff_right h).mpr k)
  have big := primitive_height_ge_nine G
  omega

#print axioms exactEquivDividing
#print axioms layer_eq_difference
#print axioms layer_eq_divisor_count
#print axioms bounded_iff_finite_card
#print axioms layer_bound_iff
#print axioms layer_attains_total
#print axioms eventual_period_iff
#print axioms layer_eventual_period_iff
#print axioms layer_eventual_multiple_period_iff
#print axioms eventual_period_iff_finite
#print axioms layer_dvd_mono
#print axioms layer_eventual_bound_iff
#print axioms layer_period_of_dvd
#print axioms layer_period_attains_total
#print axioms period_lcm_pos
#print axioms layer_period_lcm_iff
#print axioms normalization_integral_iff
#print axioms adjacent_disjoint
#print axioms WholeSquareCanonicalPrimitive.primitive_cancel
#print axioms WholeSquareSharpAxialGap.nine_le_largest
#print axioms WholeSquareThirdStarts.primitive_scale_unique
#print axioms WholeSquareThirdStarts.primitiveRayEquiv
#print axioms WholeSquareThirdStarts.all_count_eq_primitive_sum
#print axioms PrimitiveRoots.primitive_factor

end OMA.SemiMagicCubes.WholeSquareHeightLayers
