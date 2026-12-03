import WitnessThreePointParabolas

/-! Couple positive branches before imposing a cube class on the whole grid. -/

namespace OMA.WitnessCommonScaleJoin

open OMA.WitnessCoupledStepRatios (Key squareScales shapeBase atOffset grid arranged six_sums cube_spec)
open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow)

structure Line where
  ratio : ℚ
  start : ℚ
  scale : ℚ
  deriving DecidableEq

def profiles (H K : ℕ) (keys : List Key) : List Line :=
  (squareScales H K keys).map fun (s,τ) =>
    ⟨(s.1:ℚ)/s.2, shapeBase H K s/s.2, (s.2:ℚ)^3*τ⟩

def Good (H K : ℚ) (a : Line) : Prop :=
  0 < a.ratio ∧ 0 < a.start ∧ 0 < a.scale ∧
    a.scale*((a.start+1)^3-a.start^3)=H ∧
    a.scale*((a.start+1+a.ratio)^3-a.start^3)=K
instance (H K : ℚ) (a : Line) : Decidable (Good H K a) := by
  unfold Good; infer_instance

theorem profile_unique {H K : ℚ} {a b : Line} (ha : Good H K a)
    (hb : Good H K b) (same : a.ratio=b.ratio) : a.start=b.start ∧ a.scale=b.scale := by
  obtain ⟨hr,hu,hs,h₁,h₂⟩ := ha
  obtain ⟨_,hv,ht,h₁',h₂'⟩ := hb
  rw [←same] at h₂'
  let w := 1+a.ratio
  let A := K-H*w
  let B := K-H*w^2
  let C := H*w^3-K
  have hw : 0 < w := by dsimp [w]; positivity
  have hp : 0 < w-1 := by dsimp [w]; linarith
  have ha' : A=a.scale*w*(w-1)*(3*a.start+(w+1)) := by
    dsimp [A,w]
    linear_combination (1+a.ratio)*h₁-h₂
  have hc : C=3*a.scale*a.start*w*(w-1)*(a.start*(w+1)+w) := by
    dsimp [C,w]
    linear_combination h₂-(1+a.ratio)^3*h₁
  have hA : 0 < A := ha' ▸ by positivity
  have hC : 0 < C := hc ▸ by positivity
  have poly {x τ : ℚ} (hτ : 0 < τ)
      (f : τ*((x+1)^3-x^3)=H) (l : τ*((x+1+a.ratio)^3-x^3)=K) :
      3*A*x^2+3*B*x=C := by
    apply mul_left_cancel₀ hτ.ne'
    dsimp [A,B,C,w]
    linear_combination K*f-H*l
  have p := poly hs h₁ h₂
  have q := poly ht h₁' h₂'
  have hf : (a.start-b.start)*(3*A*a.start*b.start+C)=0 := by
    linear_combination b.start*p-a.start*q
  have e := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))
  rw [←e] at h₁'
  have hn : (a.start+1)^3-a.start^3≠0 := by
    have hpos : 0 < (a.start+1)^3-a.start^3 := by
      nlinarith only [hu,sq_nonneg a.start]
    exact hpos.ne'
  exact ⟨e,mul_right_cancel₀ hn (h₁.trans h₁'.symm)⟩

theorem start_of_scaled_line {H K scale x y z : ℚ} (hH : 0 < H) (hscale : 0 < scale)
    {a : Line} (ha : Good H K a) (hx : 0 < x)
    (first : y^3=x^3+scale*H) (last : z^3=x^3+scale*K)
    (ratio : (z-y)/(y-x)=a.ratio) : x^3=scale*(a.scale*a.start^3) := by
  have hxy : x < y := by
    apply (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).lt_iff_lt.mp
    rw [first]
    linarith only [mul_pos hscale hH]
  let t := y-x
  have ht : 0 < t := sub_pos.mpr hxy
  let u := x/t
  have hu : 0 < u := div_pos hx ht
  have ut : u*t=x := div_mul_cancel₀ x ht.ne'
  have e := (div_eq_iff ht.ne').mp ratio
  have ey : (u+1)*t=y := by dsimp only [t] at *; linear_combination ut
  have ez : (u+1+a.ratio)*t=z := by dsimp only [t] at *; linear_combination ut-e
  have hb : Good H K ⟨a.ratio,u,t^3/scale⟩ := by
    refine ⟨ha.1,hu,by positivity,?_,?_⟩
    · have h : t^3*((u+1)^3-u^3)=scale*H := by rw [← ut,← ey] at first; linear_combination first
      apply mul_left_cancel₀ hscale.ne'
      field_simp
      linear_combination h
    · have h : t^3*((u+1+a.ratio)^3-u^3)=scale*K := by
        rw [← ut,← ez] at last
        linear_combination last
      apply mul_left_cancel₀ hscale.ne'
      field_simp
      linear_combination h
  obtain ⟨es,et⟩ := profile_unique ha hb rfl
  change a.start=u at es
  change a.scale=t^3/scale at et
  rw [es,et,←ut,mul_pow]
  field_simp

def lineRoot (a : Line) : Fin 3 → ℚ := ![a.start,a.start+1,a.start+1+a.ratio]

theorem line_values {H K : ℕ} {a : Line} (ha : Good H K a) (i : Fin 3) :
    a.scale*(lineRoot a i)^3=a.scale*a.start^3+atOffset H K i := by
  fin_cases i <;> simp [lineRoot,atOffset]
  · linear_combination ha.2.2.2.1
  · linear_combination ha.2.2.2.2

theorem common_class {a b x y : ℚ} (hb : b≠0) (hx : x≠0)
    (h : a*x^3=b*y^3) : a/b=(y/x)^3 := by
  rw [div_pow]
  field_simp
  linear_combination h

theorem arm_normalizes {a u v : ℚ} (ha : a≠0) :
    a*u^3/(a*v^3)=(u/v)^3 := by
  rw [div_pow]
  exact mul_div_mul_left _ _ ha

structure Label where
  base : ℚ
  pos : Fin 3
  line : Line
  deriving DecidableEq

def labels (V W : ℕ) (P : List Line) : List Label :=
  P.flatMap fun a => (List.finRange 3).filterMap fun i =>
    let T := a.scale*a.start^3-atOffset V W i
    if 0 < T then some ⟨T,i,a⟩ else none

def join (R S : List Label) : List (Label × Label) :=
  R.flatMap fun a => S.filterMap fun b => if a.base=b.base then some (a,b) else none

theorem join_exact {R S : List Label} {a b : Label} :
    (a,b) ∈ join R S ↔ a ∈ R ∧ b ∈ S ∧ a.base=b.base := by
  simp only [join,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨a',ha,b',hb,he⟩
    split at he
    · next h => cases Option.some.inj he; exact ⟨ha,hb,h⟩
    · contradiction
  · rintro ⟨ha,hb,h⟩
    exact ⟨a,ha,b,hb,by simp [h]⟩

def admitted (P : List Line) (x y z : ℚ) : Prop :=
  ∃ a ∈ P, (z-y)/(y-x)=a.ratio

theorem axis_label {H K V W : ℕ} (hH : 0 < H) {scale T x y z : ℚ} (hscale : 0 < scale)
    (hT : 0 < T) (hx : 0 < x) {i : Fin 3} {P : List Line} (valid : ∀ a ∈ P, Good H K a)
    (base : x^3=scale*(T+atOffset V W i)) (first : y^3=x^3+scale*(H:ℚ)) (last : z^3=x^3+scale*(K:ℚ))
    (slope : admitted P x y z) : ∃ a : Line, (⟨T,i,a⟩ : Label) ∈ labels V W P := by
  obtain ⟨a,ha,h⟩ := slope
  have he := start_of_scaled_line (by exact_mod_cast hH) hscale (valid a ha) hx first last h
  have ht := mul_left_cancel₀ hscale.ne' (he.symm.trans base)
  refine ⟨a,List.mem_flatMap.mpr ⟨a,ha,List.mem_filterMap.mpr ⟨i,by simp,?_⟩⟩⟩
  simpa [ht] using hT

theorem every_scaled_grid_maps {H K V W : ℕ} (hH : 0 < H) (hV : 0 < V)
    {R S : List Line} (vr : ∀ a ∈ R, Good H K a) (vc : ∀ a ∈ S, Good V W a)
    {scale T : ℚ} (hscale : 0 < scale) (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=scale*grid H K V W T i j)
    (row : ∃ i, admitted R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, admitted S (g 0 j) (g 1 j) (g 2 j)) :
    ∃ a b : Label, (a,b) ∈ join (labels V W R) (labels H K S) ∧ a.base=T := by
  obtain ⟨i,hi⟩ := row
  obtain ⟨j,hj⟩ := col
  obtain ⟨a,ha⟩ := axis_label (V := V) (W := W) hH (i := i) hscale hT (pos i 0) vr
    (by simp [cells,grid,atOffset])
    (by simp [cells,grid,atOffset]; ring)
    (by simp [cells,grid,atOffset]; ring) hi
  obtain ⟨b,hb⟩ := axis_label (V := H) (W := K) hV (i := j) hscale hT (pos 0 j) vc
    (by simp [cells,grid,atOffset])
    (by simp [cells,grid,atOffset]; ring)
    (by simp [cells,grid,atOffset]; ring) hj
  exact ⟨⟨T,i,a⟩,⟨T,j,b⟩,join_exact.mpr ⟨ha,hb,rfl⟩,rfl⟩

def shared (H K V W : ℕ) (a b : Label) : ℚ := grid H K V W a.base a.pos b.pos

def normalized (H K V W : ℕ) (a b : Label) (i j : Fin 3) : ℚ :=
  grid H K V W a.base i j/shared H K V W a b

def forced (H K V W : ℕ) (a b : Label) : List ℚ :=
  ((List.finRange 3).filter (· != a.pos)).flatMap fun i =>
    ((List.finRange 3).filter (· != b.pos)).map fun j => normalized H K V W a b i j

def allCells (H K V W : ℕ) (a b : Label) : List ℚ :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map (normalized H K V W a b i)

theorem normalized_sums (H K V W : ℕ) (a b : Label) :
    let c := shared H K V W a b
    let S := (3*a.base+(H:ℚ)+K+V+W)/c
    (∀ i, ∑ j, arranged H K V W a.base i j/c=S) ∧
      (∀ j, ∑ i, arranged H K V W a.base i j/c=S) := by
  dsimp only
  obtain ⟨hr,hc⟩ := six_sums H K V W a.base
  constructor
  · intro i
    rw [← Finset.sum_div,hr i]
  · intro j
    rw [← Finset.sum_div,hc j]

theorem previous_scale {scale s x : ℚ} (hs : 0 < s) (h : x^3=scale*s)
    (old : cubeRat s=true) : ∃ t : ℚ, t^3=scale := by
  obtain ⟨u,hu⟩ := (cube_spec hs.le).mp old
  refine ⟨x/u,?_⟩
  rw [div_pow,h,hu]
  exact mul_div_cancel_right₀ _ hs.ne'

theorem normalized_of_grid {H K V W : ℕ} {scale : ℚ} (hscale : 0 < scale) {a b : Label}
    {g : Fin 3 → Fin 3 → ℚ} (cells : ∀ i j, g i j^3=scale*grid H K V W a.base i j) (i j : Fin 3) :
    normalized H K V W a b i j=(g i j/g a.pos b.pos)^3 := by
  unfold normalized shared
  rw [div_pow,cells,cells]
  exact (mul_div_mul_left _ _ hscale.ne').symm

theorem no_scaled_grid {H K V W : ℕ} (hH : 0 < H) (hV : 0 < V)
    {R S : List Line} (vr : ∀ a ∈ R, Good H K a) (vc : ∀ a ∈ S, Good V W a)
    (test : (join (labels V W R) (labels H K S)).all
      (fun (a,b) => !(forced H K V W a b).all cubeRat)=true)
    {scale T : ℚ} (hscale : 0 < scale) (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=scale*grid H K V W T i j)
    (row : ∃ i, admitted R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, admitted S (g 0 j) (g 1 j) (g 2 j)) : False := by
  obtain ⟨a,b,hm,he⟩ := every_scaled_grid_maps hH hV vr vc hscale hT pos cells row col
  have hh := List.all_eq_true.mp test (a,b) hm
  have nc : ∀ i j, cubeRat (normalized H K V W a b i j)=true := by
    intro i j
    rw [normalized_of_grid hscale (by simpa only [he] using cells),cubeRat_pow]
  unfold forced at hh
  simp [List.all_flatMap,List.all_map,nc] at hh

end OMA.WitnessCommonScaleJoin

#print axioms OMA.WitnessCommonScaleJoin.profile_unique
#print axioms OMA.WitnessCommonScaleJoin.start_of_scaled_line
#print axioms OMA.WitnessCommonScaleJoin.line_values
#print axioms OMA.WitnessCommonScaleJoin.common_class
#print axioms OMA.WitnessCommonScaleJoin.arm_normalizes
#print axioms OMA.WitnessCommonScaleJoin.join_exact
#print axioms OMA.WitnessCommonScaleJoin.every_scaled_grid_maps
#print axioms OMA.WitnessCommonScaleJoin.normalized_sums
#print axioms OMA.WitnessCommonScaleJoin.previous_scale
#print axioms OMA.WitnessCommonScaleJoin.normalized_of_grid
#print axioms OMA.WitnessCommonScaleJoin.no_scaled_grid
