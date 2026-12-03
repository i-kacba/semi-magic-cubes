import WitnessCommonScaleJoin

/-! Independent scales on the two arms of a positive rational cross. -/

namespace OMA.WitnessIndependentAxes

open OMA.WitnessCommonScaleJoin (Line lineRoot)
open OMA.WitnessTwistedCubic (int_cube_of_rat_cube)

abbrev Key := ℚ × ℚ

def pivotOrder (p : Fin 3) : Fin 3 → Fin 3 :=
  ![![0,1,2],![1,0,2],![2,0,1]] p

theorem off_pivot (p : Fin 3) : pivotOrder p 1≠p := by
  fin_cases p <;> decide

def keyAt (a : Line) (p : Fin 3) : Key :=
  (lineRoot a (pivotOrder p 1)/lineRoot a p,
    lineRoot a (pivotOrder p 2)/lineRoot a p)

def pool (L : List Line) : List Key :=
  L.flatMap fun a => (List.finRange 3).map (keyAt a)

theorem pivots_exact {L : List Line} {a : Key} :
    a ∈ pool L ↔ ∃ l ∈ L, ∃ p : Fin 3, keyAt l p=a := by
  simp [pool,List.mem_flatMap]

theorem relative_scale {a b scale : ℚ} (hb : b≠0) (h : scale*b=a) : scale=a/b :=
  (eq_div_iff hb).mpr h

theorem cross_reduction {g : Fin 3 → Fin 3 → ℚ} {r c : Fin 3} (h : g r c≠0)
    (additive : ∀ i j, g i j^3+g r c^3=g r j^3+g i c^3) (i j : Fin 3) :
    (g i j/g r c)^3=(g r j/g r c)^3+(g i c/g r c)^3-1 := by
  simp only [div_pow]
  field_simp
  linear_combination additive i j

def roots (a : Key) : Fin 3 → ℚ := ![1,a.1,a.2]
def force (a b : ℚ) : ℚ := a^3+b^3-1
def grid (a b : Key) (i j : Fin 3) : ℚ := force (roots a j) (roots b i)
def transpose (g : Fin 3 → Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ := fun i j => g j i

theorem swap_axes (a b : Key) : grid b a=transpose (grid a b) := by
  funext i j
  simp only [grid,transpose,force]
  ring

def arranged (a b : Key) : Fin 3 → Fin 3 → ℚ :=
  let g := grid a b
  ![![g 1 2,g 0 1,g 2 0],![g 0 0,g 2 2,g 1 1],![g 2 1,g 1 0,g 0 2]]

theorem six_sums (a b : Key) :
    let s := a.1^3+a.2^3+b.1^3+b.2^3-1
    (∀ i, ∑ j, arranged a b i j=s) ∧ (∀ j, ∑ i, arranged a b i j=s) := by
  dsimp only
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [arranged,grid,roots,force,Fin.sum_univ_three,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> ring

def Cubical (v : ℚ) : Prop := ∃ x : ℚ, x^3=v
def FourCubes (a b : Key) : Prop :=
  Cubical (force a.1 b.1) ∧ Cubical (force a.1 b.2) ∧
    Cubical (force a.2 b.1) ∧ Cubical (force a.2 b.2)

theorem swap_cubes {a b : Key} (h : FourCubes a b) : FourCubes b a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ⟨by simpa only [force,add_comm] using h₁,
    by simpa only [force,add_comm] using h₃,
    by simpa only [force,add_comm] using h₂,
    by simpa only [force,add_comm] using h₄⟩

theorem arm_key {f : Fin 3 → ℚ} {a : Line} {scale : ℚ} (hs : scale≠0)
    (h : ∀ i, f i=scale*lineRoot a i) (p : Fin 3) :
    (f (pivotOrder p 1)/f p,f (pivotOrder p 2)/f p)=keyAt a p := by
  simp only [keyAt,h,mul_div_mul_left _ _ hs]

theorem every_cross_maps {L : List Line} {g : Fin 3 → Fin 3 → ℚ} {r c : Fin 3}
    (h : g r c≠0) (distinct : Function.Injective (fun p : Fin 3 × Fin 3 => g p.1 p.2))
    (additive : ∀ i j, g i j^3+g r c^3=g r j^3+g i c^3)
    {a b : Line} (ha : a ∈ L) (hb : b ∈ L) {s t : ℚ} (hs : s≠0) (ht : t≠0)
    (row : ∀ j, g r j=s*lineRoot a j) (col : ∀ i, g i c=t*lineRoot b i) :
    ∃ x ∈ pool L, ∃ y ∈ pool L, x≠y ∧ FourCubes x y := by
  let x := keyAt a c
  let y := keyAt b r
  have hr := arm_key hs row c
  have hc := arm_key ht col r
  have hn : x≠y := by
    intro he
    have eq : g r (pivotOrder c 1)/g r c=g (pivotOrder r 1) c/g r c :=
      congrArg Prod.fst (hr.trans (he.trans hc.symm))
    have er := congrArg (fun u : ℚ => u*g r c) eq
    rw [div_mul_cancel₀ _ h,div_mul_cancel₀ _ h] at er
    have ep : (r,pivotOrder c 1)=(pivotOrder r 1,c) := distinct er
    exact off_pivot r (congrArg Prod.fst ep).symm
  have hpos (i j : Fin 3) := cross_reduction h additive (pivotOrder r i) (pivotOrder c j)
  refine ⟨x,pivots_exact.mpr ⟨a,ha,c,rfl⟩,y,pivots_exact.mpr ⟨b,hb,r,rfl⟩,hn,?_⟩
  have hr₁ : g r (pivotOrder c 1)/g r c=x.1 := congrArg Prod.fst hr
  have hr₂ : g r (pivotOrder c 2)/g r c=x.2 := congrArg Prod.snd hr
  have hc₁ : g (pivotOrder r 1) c/g r c=y.1 := congrArg Prod.fst hc
  have hc₂ : g (pivotOrder r 2) c/g r c=y.2 := congrArg Prod.snd hc
  exact ⟨⟨_,by simpa only [force,hr₁,hc₁] using hpos 1 1⟩,
    ⟨_,by simpa only [force,hr₁,hc₂] using hpos 2 1⟩,
    ⟨_,by simpa only [force,hr₂,hc₁] using hpos 1 2⟩,
    ⟨_,by simpa only [force,hr₂,hc₂] using hpos 2 2⟩⟩

def crossNum (a b : ℚ) : ℤ :=
  a.num^3*(b.den:ℤ)^3+(a.den:ℤ)^3*b.num^3-(a.den:ℤ)^3*(b.den:ℤ)^3

theorem num_identity (a b : ℚ) :
    (crossNum a b:ℚ)=((a.den:ℚ)*b.den)^3*force a b := by
  have num (x : ℚ) : (x.num:ℚ)=(x.den:ℚ)*x := by
    have hn : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
    have he := (div_eq_iff hn).mp (Rat.num_div_den x)
    linarith only [he]
  unfold crossNum force
  push_cast
  rw [num a,num b]
  ring

theorem integer_cube_of_force {a b : ℚ} (h : Cubical (force a b)) :
    ∃ z : ℤ, crossNum a b=z^3 := by
  obtain ⟨t,ht⟩ := h
  apply int_cube_of_rat_cube (r := ((a.den:ℚ)*b.den)*t)
  rw [num_identity,←ht]
  exact (mul_pow _ _ _).symm

abbrev Mask := ℕ × ℕ
abbrev RootCode := ℤ × ℤ
abbrev PairCode := RootCode × RootCode
abbrev Code := List PairCode

def MaskOK (m : Mask) : Prop :=
  0 < m.1 ∧ (List.range m.1).all (fun n => m.2.testBit ((((n:ℤ)^3)%(m.1:ℤ)).toNat))=true
instance (m : Mask) : Decidable (MaskOK m) := by unfold MaskOK; infer_instance

def encodeRoot (p : ℕ) (u : ℚ) : RootCode :=
  (u.num^3%(p:ℤ),(u.den:ℤ)^3%(p:ℤ))

def encode (M : List Mask) (a : Key) : Code :=
  M.map fun m => (encodeRoot m.1 a.1,encodeRoot m.1 a.2)

def onePass (m : Mask) (u v : RootCode) : Bool :=
  m.2.testBit (((u.1*v.2+u.2*v.1-u.2*v.2)%(m.1:ℤ)).toNat)

theorem cube_pass {m : Mask} (hm : MaskOK m) {a b : ℚ} (hc : Cubical (force a b)) :
    onePass m (encodeRoot m.1 a) (encodeRoot m.1 b)=true := by
  obtain ⟨z,hz⟩ := integer_cube_of_force hc
  let p : ℤ := m.1
  have a₀ := Int.mod_modEq (a.num^3) p
  have a₁ := Int.mod_modEq ((a.den:ℤ)^3) p
  have b₀ := Int.mod_modEq (b.num^3) p
  have b₁ := Int.mod_modEq ((b.den:ℤ)^3) p
  have eq := ((a₀.mul b₁).add (a₁.mul b₀)).sub (a₁.mul b₁)
  change (((a.num^3%p)*((b.den:ℤ)^3%p)+((a.den:ℤ)^3%p)*(b.num^3%p)
    -((a.den:ℤ)^3%p)*((b.den:ℤ)^3%p))%p)=crossNum a b%p at eq
  have hp : 0 < p := by dsimp [p]; exact_mod_cast hm.1
  have hpos : 0 ≤ z%p := Int.emod_nonneg _ hp.ne'
  have hlt : z%p<p := Int.emod_lt_of_pos _ hp
  have hn : (z%p).toNat < m.1 := by dsimp [p] at *; omega
  have ht := List.all_eq_true.mp hm.2 _ (List.mem_range.mpr hn)
  rw [Int.toNat_of_nonneg hpos] at ht
  have hf : (z%p)^3%p=z^3%p := (Int.mod_modEq z p).pow 3
  change m.2.testBit (((z%p)^3%p).toNat)=true at ht
  rw [hf] at ht
  unfold onePass encodeRoot
  rw [eq,hz]
  exact ht

def compatible : List Mask → Code → Code → Bool
  | m::ms,a::as,b::bs =>
    onePass m a.1 b.1 && onePass m a.1 b.2 && onePass m a.2 b.1 && onePass m a.2 b.2 &&
      compatible ms as bs
  | [],[],[] => true
  | _,_,_ => false

theorem all_cubes_pass {M : List Mask} (good : ∀ m ∈ M, MaskOK m) {a b : Key} (h : FourCubes a b) :
    compatible M (encode M a) (encode M b)=true := by
  induction M with
  | nil => rfl
  | cons m ms ih =>
    have hm := good m (by simp)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    change (onePass m _ _ && onePass m _ _ && onePass m _ _ && onePass m _ _ &&
      compatible ms (encode ms a) (encode ms b))=true
    rw [cube_pass hm h₁,cube_pass hm h₂,cube_pass hm h₃,cube_pass hm h₄,
      ih (fun m hm => good m (by simp [hm]))]
    rfl

def rowsRejected (M : List Mask) : List Code → List Bool
  | [] => []
  | a::as => (as.all fun b => !compatible M a b)::rowsRejected M as

theorem rows_length (M : List Mask) (C : List Code) : (rowsRejected M C).length=C.length := by
  induction C with
  | nil => rfl
  | cons a as ih => simp [rowsRejected,ih]

theorem every_pair_rejected {M : List Mask} (good : ∀ m ∈ M, MaskOK m)
    {K : List Key} (test : (rowsRejected M (K.map (encode M))).all id=true)
    {a b : Key} (ha : a ∈ K) (hb : b ∈ K) (hne : a≠b) : ¬ FourCubes a b := by
  induction K with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons,rowsRejected,List.all_cons,Bool.and_eq_true,id_eq] at test
    intro h
    rcases List.mem_cons.mp ha with hax | hat
    · subst a
      rcases List.mem_cons.mp hb with hbx | hbt
      · subst b
        exact hne rfl
      · have hp := List.all_eq_true.mp test.1 _ (List.mem_map.mpr ⟨b,hbt,rfl⟩)
        rw [all_cubes_pass good h] at hp
        contradiction
    · rcases List.mem_cons.mp hb with hbx | hbt
      · subst b
        have hp := List.all_eq_true.mp test.1 _ (List.mem_map.mpr ⟨a,hat,rfl⟩)
        rw [all_cubes_pass good (swap_cubes h)] at hp
        contradiction
      · exact ih test.2 hat hbt h

theorem combine {L : List Bool} {i j : ℕ}
    (h₁ : ((L.drop i).take j).all id=true) (h₂ : (L.drop (i+j)).all id=true) :
    (L.drop i).all id=true := by
  have h₃ : ((L.drop i).drop j).all id=true := by simpa [List.drop_drop,Nat.add_comm] using h₂
  rw [← List.take_append_drop j (L.drop i),List.all_append,h₁,h₃]
  rfl

end OMA.WitnessIndependentAxes

#print axioms OMA.WitnessIndependentAxes.pivots_exact
#print axioms OMA.WitnessIndependentAxes.relative_scale
#print axioms OMA.WitnessIndependentAxes.cross_reduction
#print axioms OMA.WitnessIndependentAxes.swap_axes
#print axioms OMA.WitnessIndependentAxes.six_sums
#print axioms OMA.WitnessIndependentAxes.every_cross_maps
#print axioms OMA.WitnessIndependentAxes.integer_cube_of_force
#print axioms OMA.WitnessIndependentAxes.cube_pass
#print axioms OMA.WitnessIndependentAxes.every_pair_rejected
