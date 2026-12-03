import WholeSquareCornerRatioLine

/-! A fixed rectangle ratio and any genuine exterior root ratio give
a finite primitive grid family, with the two curve inputs explicit. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerRatioGrid

open ResearchClaims WholeSquareCornerRatioLine WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalFibres (fibre FibreFinite ordered_rectangle)
open WholeSquareProjectiveUniform (normalize normalize_inj)

abbrev Perm := Equiv.Perm I

def chartOrder (i : I) : Perm :=
  if i=0 then (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  else if i=1 then Equiv.swap 1 2 else Equiv.refl I

theorem chartOrder_indices (i : I) :
    chartOrder i 0=WholeSquareNineCornerCharts.left i ∧
    chartOrder i 1=WholeSquareNineCornerCharts.right i ∧ chartOrder i 2=i := by
  fin_cases i <;> decide

theorem chartOrder_first_lt (i : I) : chartOrder i 0 < chartOrder i 1 := by
  fin_cases i <;> decide

def norm (g : Grid ℤ) (e f : Perm) (i j : I) : ℚ :=
  (g (e i) (f j) : ℚ)/(g (e 0) (f 0):ℚ)

def known (g : Grid ℤ) (e f : Perm) : ℚ × ℚ := (norm g e f 0 1,norm g e f 1 0)
def unknown (g : Grid ℤ) (e f : Perm) : ℚ × ℚ := ((norm g e f 2 0)^3,(norm g e f 0 2)^3)
def H (s : ℚ × ℚ) : ℚ := s.1^3-1
def V (s : ℚ × ℚ) : ℚ := s.2^3-1

def rectangleRatio (g : Grid ℤ) (e f : Perm) : ℚ :=
  norm g e f 1 1/(norm g e f 0 1*norm g e f 1 0)

def physicalRatio (g : Grid ℤ) (e f : Perm) (P Q : Cell) : ℚ :=
  (g (e P.1) (f P.2):ℚ)/(g (e Q.1) (f Q.2):ℚ)

def Exterior (P : Cell) : Prop := P.1=2 ∨ P.2=2

def coefficient (i : I) : ℚ := if i=2 then 1 else 0
def constantPart (H V : ℚ) (P : Cell) : ℚ :=
  1+(![0,V,-1] : I → ℚ) P.1+(![0,H,-1] : I → ℚ) P.2
def cellValue (H V X U : ℚ) (P : Cell) : ℚ :=
  coefficient P.1*X+coefficient P.2*U+constantPart H V P

def lineX (P Q : Cell) (v : ℚ) := coefficient P.1-v*coefficient Q.1
def lineU (P Q : Cell) (v : ℚ) := coefficient P.2-v*coefficient Q.2
def lineC (H V : ℚ) (P Q : Cell) (v : ℚ) := v*constantPart H V Q-constantPart H V P

theorem ratio_line_nontrivial {P Q : Cell} {v : ℚ} (nv : v≠0) (one : v≠1)
    (outside : Exterior P ∨ Exterior Q) : lineX P Q v≠0 ∨ lineU P Q v≠0 := by
  have n (a b : I) (h : a=2 ∨ b=2) : coefficient a-v*coefficient b≠0 := by
    rcases h with ha|hb
    · subst a
      by_cases tb : b=2
      · simp [coefficient,tb,sub_ne_zero,Ne.symm one]
      · simp [coefficient,tb]
    · subst b
      by_cases ta : a=2
      · simp [coefficient,ta,sub_ne_zero,Ne.symm one]
      · simp [coefficient,ta,nv]
  rcases outside with (h|h)|(h|h)
  · exact Or.inl (n _ _ (Or.inl h))
  · exact Or.inr (n _ _ (Or.inl h))
  · exact Or.inl (n _ _ (Or.inr h))
  · exact Or.inr (n _ _ (Or.inr h))

private theorem cube_mono : StrictMono (fun x : ℚ => x^3) := Odd.strictMono_pow (by decide : Odd 3)

private theorem norm_pos {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i j : I) :
    0 < norm g e f i j :=
  div_pos (by exact_mod_cast hg.2.1 (e i) (f j)) (by exact_mod_cast hg.2.1 (e 0) (f 0))

private theorem norm_pivot {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) :
    norm g e f 0 0=1 := by
  unfold norm
  exact div_self (by exact_mod_cast (hg.2.1 (e 0) (f 0)).ne')

private theorem norm_add {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i j : I) :
    (norm g e f i j)^3+1=(norm g e f i 0)^3+(norm g e f 0 j)^3 := by
  have h := AxialSearch.rectangle hg (e i) (e 0) (f j) (f 0)
  rw [←one_pow 3,←norm_pivot hg e f]
  simp only [norm,div_pow,←add_div]
  exact congrArg (fun z : ℚ => z/(g (e 0) (f 0):ℚ)^3)
    (by exact_mod_cast (h.trans (add_comm _ _)))

theorem chart_cube_value {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (P : Cell) :
    (norm g e f P.1 P.2)^3=cellValue (H (known g e f)) (V (known g e f))
      (unknown g e f).1 (unknown g e f).2 P := by
  have a (i : I) : (norm g e f i 0)^3 =
      1+coefficient i*(unknown g e f).1+(![0,V (known g e f),-1] : I → ℚ) i := by
    fin_cases i <;> simp [norm_pivot hg e f,coefficient,unknown,V,known,Matrix.cons_val_two]
  have b (j : I) : (norm g e f 0 j)^3 =
      1+coefficient j*(unknown g e f).2+(![0,H (known g e f),-1] : I → ℚ) j := by
    fin_cases j <;> simp [norm_pivot hg e f,coefficient,unknown,H,known,Matrix.cons_val_two]
  have add := norm_add hg e f P.1 P.2
  rw [a,b] at add
  dsimp only [cellValue,constantPart]
  linear_combination add

private theorem different_cubes {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm)
    {P Q : Cell} (ne : P≠Q) : (norm g e f P.1 P.2)^3≠(norm g e f Q.1 Q.2)^3 := by
  intro eq
  have e0 : (g (e 0) (f 0):ℚ)≠0 := by exact_mod_cast (hg.2.1 (e 0) (f 0)).ne'
  have r := cube_mono.injective eq
  have v : g (e P.1) (f P.2)=g (e Q.1) (f Q.2) := by
    exact_mod_cast (div_left_inj' e0).mp r
  obtain ⟨a,b⟩ := hg.1 v
  exact ne (Prod.ext (e.injective a) (f.injective b))

private theorem charts_eligible {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) :
    unknown g e f ∈ completions 1 (H (known g e f)) (V (known g e f)) := by
  have no (P Q : Cell) (d : P≠Q) := different_cubes hg e f d
  constructor
  · refine ⟨pow_pos (norm_pos hg e f 2 0) 3,pow_pos (norm_pos hg e f 0 2) 3,?_,?_,?_,?_⟩
    · simpa only [unknown,norm_pivot hg e f,one_pow] using no (2,0) (0,0) (by decide)
    · have h := no (2,0) (1,0) (by decide)
      dsimp [unknown,V,known]
      intro he
      exact h (by linarith)
    · simpa only [unknown,norm_pivot hg e f,one_pow] using no (0,2) (0,0) (by decide)
    · have h := no (0,2) (0,1) (by decide)
      dsimp [unknown,H,known]
      intro he
      exact h (by linarith)
  · intro j
    let P : Cell := (![(2,0),(2,1),(0,2),(1,2),(2,2)] : Fin 5 → Cell) j
    refine ⟨norm g e f P.1 P.2,?_⟩
    rw [chart_cube_value hg e f P]
    fin_cases j <;> simp [P,cellValue,constantPart,coefficient,values,Matrix.cons_val_two]
    all_goals ring

private theorem chart_rectangle {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm)
    (er : e 0<e 1) (fc : f 0<f 1) :
    known g e f ∈ fibre (rectangleRatio g e f) ∧ 1<(known g e f).1 ∧ 1<(known g e f).2 := by
  have ap := norm_pos hg e f 0 0
  have bp := norm_pos hg e f 0 1
  have cp := norm_pos hg e f 1 0
  have dp := norm_pos hg e f 1 1
  have b : 1<norm g e f 0 1 := by
    rw [←norm_pivot hg e f]
    exact div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.1 (e 0) fc)
      (by exact_mod_cast hg.2.1 (e 0) (f 0))
  have c : 1<norm g e f 1 0 := by
    rw [←norm_pivot hg e f]
    exact div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.2.1 (f 0) er)
      (by exact_mod_cast hg.2.1 (e 0) (f 0))
  have ab : norm g e f 0 0<norm g e f 0 1 := by rw [norm_pivot hg e f]; exact b
  have ac : norm g e f 0 0<norm g e f 1 0 := by rw [norm_pivot hg e f]; exact c
  have rel : (norm g e f 1 1)^3+(norm g e f 0 0)^3 =
      (norm g e f 1 0)^3+(norm g e f 0 1)^3 := by
    simpa only [norm_pivot hg e f,one_pow] using norm_add hg e f 1 1
  have h := ordered_rectangle ap bp cp dp ab ac rel
  exact ⟨by simpa only [norm_pivot hg e f,one_mul,div_one,rectangleRatio,known] using h.2.2,b,c⟩

private theorem norm_ratio {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (P Q : Cell) :
    norm g e f P.1 P.2/norm g e f Q.1 Q.2=physicalRatio g e f P Q := by
  have e0 : (g (e 0) (f 0):ℚ)≠0 := by exact_mod_cast (hg.2.1 (e 0) (f 0)).ne'
  simp only [norm,physicalRatio,div_div_div_cancel_right₀ e0]

theorem physical_ratio_slice {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm)
    (P Q : Cell) {r : ℚ} (h : physicalRatio g e f P Q=r) :
    unknown g e f ∈ slice 1 (H (known g e f)) (V (known g e f))
      (lineX P Q (r^3)) (lineU P Q (r^3)) (lineC (H (known g e f)) (V (known g e f)) P Q (r^3)) := by
  refine ⟨charts_eligible hg e f,?_⟩
  have rr := (norm_ratio hg e f P Q).trans h
  have e1 := (div_eq_iff (norm_pos hg e f Q.1 Q.2).ne').1 rr
  have e2 := congrArg (fun z : ℚ => z^3) e1
  rw [mul_pow,chart_cube_value hg e f P,chart_cube_value hg e f Q] at e2
  unfold cellValue at e2
  dsimp only [lineX,lineU,lineC]
  linear_combination e2

def key (g : Grid ℤ) (e f : Perm) := (known g e f,unknown g e f)

private theorem norm_to_origin {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) (i j : I) :
    normalize g i j = norm g e f (e.symm i) (f.symm j)/norm g e f (e.symm 0) (f.symm 0) := by
  have e0 : (g (e 0) (f 0):ℚ)≠0 := by exact_mod_cast (hg.2.1 (e 0) (f 0)).ne'
  change (g i j:ℚ)/(g 0 0:ℚ) = _
  simp only [norm,Equiv.apply_symm_apply,div_div_div_cancel_right₀ e0]

theorem key_injective (e f : Perm) : Set.InjOn (fun g => key g e f) candidates := by
  intro g hg g' hg' eq
  have d := congrArg Prod.fst eq
  have u := congrArg Prod.snd eq
  change known g e f=known g' e f at d
  change unknown g e f=unknown g' e f at u
  have a (P : Cell) : norm g e f P.1 P.2=norm g' e f P.1 P.2 := by
    apply cube_mono.injective
    change (norm g e f P.1 P.2)^3=(norm g' e f P.1 P.2)^3
    rw [chart_cube_value hg.1 e f P,chart_cube_value hg'.1 e f P,d,u]
  apply normalize_inj hg hg'
  funext i j
  rw [norm_to_origin hg.1 e f,norm_to_origin hg'.1 e f,a (e.symm i,f.symm j),a (e.symm 0,f.symm 0)]

/-- Transfer finite completion sets on each rectangle shape to the
primitive physical grids with the prescribed rectangle ratio. -/
theorem finite_corner_completion (fr : FibreFinite) (e f : Perm) (er : e 0<e 1) (fc : f 0<f 1)
    {r : ℚ} (rp : 0<r) (rs : r<1) (F : ℚ×ℚ → Set (ℚ×ℚ))
    (finiteF : ∀ s : ℚ×ℚ, 1<s.1 → 1<s.2 → (F s).Finite) :
    {g ∈ candidates | rectangleRatio g e f=r ∧ unknown g e f ∈ F (known g e f)}.Finite := by
  let S := fibre r ∩ {s : ℚ×ℚ | 1<s.1 ∧ 1<s.2}
  let T := ⋃ s ∈ S, (fun t => (s,t)) '' F s
  have fs : S.Finite := (fr r rp rs).subset Set.inter_subset_left
  have ft : T.Finite := fs.biUnion fun s hs => (finiteF s hs.2.1 hs.2.2).image _
  apply Set.Finite.of_injOn (f:=fun g => key g e f) (ht:=ft)
  · rintro g ⟨hg,hr,hq⟩
    obtain ⟨hf,h1,h2⟩ := chart_rectangle hg.1 e f er fc
    rw [hr] at hf
    exact Set.mem_iUnion₂.mpr ⟨known g e f,⟨hf,h1,h2⟩,⟨unknown g e f,hq,rfl⟩⟩
  · exact (key_injective e f).mono (fun _ hg => hg.1)

/-- The selected rectangle may omit any row and column, and either ratio
endpoint may be the ninth cell. -/
theorem finite_two_fixed_ratios (fr : FibreFinite) (fg : GenusTwoFinite)
    (e f : Perm) (er : e 0<e 1) (fc : f 0<f 1)
    {P Q : Cell} (out : Exterior P ∨ Exterior Q)
    {r q : ℚ} (rp : 0<r) (rs : r<1) (qp : 0<q) (qn : q≠1) :
    {g ∈ candidates | rectangleRatio g e f=r ∧ physicalRatio g e f P Q=q}.Finite := by
  let F (s : ℚ × ℚ) := slice 1 (H s) (V s) (lineX P Q (q^3)) (lineU P Q (q^3))
    (lineC (H s) (V s) P Q (q^3))
  have n := ratio_line_nontrivial (pow_ne_zero 3 qp.ne')
    (fun e => qn (cube_mono.injective (e.trans (one_pow 3).symm))) out
  have fin (s : ℚ×ℚ) (h1 : 1<s.1) (h2 : 1<s.2) : (F s).Finite :=
    line_finite fg (by decide) (sub_pos.mpr (cube_mono h1)) (sub_pos.mpr (cube_mono h2)) n
  apply (finite_corner_completion fr e f er fc rp rs F fin).subset
  rintro g ⟨hg,hr,hq⟩
  exact ⟨hg,hr,physical_ratio_slice hg.1 e f P Q hq⟩

theorem rectangleRatio_physical {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Perm) :
    rectangleRatio g e f =
      ((g (e 0) (f 0):ℚ)*g (e 1) (f 1))/((g (e 0) (f 1):ℚ)*g (e 1) (f 0)) := by
  have nz (i j : I) : (g (e i) (f j):ℚ)≠0 := by exact_mod_cast (hg.2.1 (e i) (f j)).ne'
  unfold rectangleRatio norm
  field_simp [nz]

theorem finite_two_ratio_menus (fr : FibreFinite) (fg : GenusTwoFinite)
    (e f : Perm) (er : e 0<e 1) (fc : f 0<f 1)
    {P Q : Cell} (out : Exterior P ∨ Exterior Q) {R T : Set ℚ}
    (fR : R.Finite) (fT : T.Finite)
    (rGood : ∀ r ∈ R, 0<r ∧ r<1) (tGood : ∀ q ∈ T, 0<q ∧ q≠1) :
    {g ∈ candidates | rectangleRatio g e f ∈ R ∧ physicalRatio g e f P Q ∈ T}.Finite := by
  apply (fR.biUnion (t:=fun r => ⋃ q ∈ T,
    {g ∈ candidates | rectangleRatio g e f=r ∧ physicalRatio g e f P Q=q}) (fun r hr =>
      fT.biUnion (fun q hq => finite_two_fixed_ratios fr fg e f er fc out
        (rGood r hr).1 (rGood r hr).2 (tGood q hq).1 (tGood q hq).2))).subset
  rintro g ⟨hg,hr,hq⟩
  exact Set.mem_iUnion₂.mpr ⟨_,hr,Set.mem_iUnion₂.mpr ⟨_,hq,hg,rfl,rfl⟩⟩

#print axioms chartOrder_first_lt
#print axioms chartOrder_indices
#print axioms ratio_line_nontrivial
#print axioms chart_cube_value
#print axioms physical_ratio_slice
#print axioms key_injective
#print axioms finite_corner_completion
#print axioms finite_two_fixed_ratios
#print axioms rectangleRatio_physical
#print axioms finite_two_ratio_menus

end OMA.SemiMagicCubes.WholeSquareCornerRatioGrid
