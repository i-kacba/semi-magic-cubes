import RowSlopePositive
import WitnessCornerSurfaceCertificate
import WitnessRankTwoGap

/-! Bounded ordinary step ratios on two axes, with unrestricted root denominators. -/

namespace OMA.WitnessCoupledStepRatios

open OMA.SemiMagicCubes.RowSlopeSquare (branch disc slope_window)
open OMA.WitnessCornerSurface (squareTest square_test_of_rat)
open OMA.WitnessRankTwoGap (cubeNat cubeRat cubeRat_pow)

abbrev Key := ℕ × ℕ

def inside (s : Key) : Prop :=
  1 ≤ s.1 ∧ s.1 ≤ 32 ∧ 1 ≤ s.2 ∧ s.2 ≤ 32 ∧ s.1.Coprime s.2
instance (s : Key) : Decidable (inside s) := by unfold inside; infer_instance

def box : List Key :=
  ((List.range' 1 32).flatMap fun p => (List.range' 1 32).map fun q => (p,q)).filter
    (fun s => decide (inside s))

def keys (marks : List Key) : List Key :=
  box ++ marks.filter (fun s => decide (¬ inside s))

theorem keys_exact {marks : List Key} {s : Key} :
    s ∈ keys marks ↔ inside s ∨ s ∈ marks := by
  have hb : s ∈ box ↔ inside s := by
    obtain ⟨p,q⟩ := s
    simp only [box,List.mem_filter,List.mem_flatMap,List.mem_range'_1,List.mem_map,
      Prod.mk.injEq,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro h
      obtain ⟨hp,hp',hq,hq',hc⟩ := h
      exact ⟨⟨p,⟨hp,by omega⟩,q,⟨hq,by omega⟩,rfl,rfl⟩,hp,hp',hq,hq',hc⟩
  simp only [keys,List.mem_append,hb,List.mem_filter,decide_eq_true_eq]
  tauto

def window (H K : ℕ) (s : Key) : Bool :=
  decide (H*(s.2+s.1) < K*s.2 ∧ K*s.2^3 < H*(s.2+s.1)^3)

def delta (H K : ℕ) (s : Key) : ℤ :=
  let v : ℕ := s.2+s.1
  disc H K s.2 (v:ℤ)

def shapeBase (H K : ℕ) (s : Key) : ℚ :=
  let v : ℕ := s.2+s.1
  branch H K s.2 (v:ℚ) (delta H K s).toNat.sqrt

def shapeScale (H K : ℕ) (s : Key) : ℚ :=
  let u := shapeBase H K s
  (H:ℚ)/((u+s.2)^3-u^3)

def squareScale (H K : ℕ) (s : Key) : Option ℚ :=
  if window H K s && squareTest (delta H K s) && decide (0 < shapeBase H K s)
  then some (shapeScale H K s) else none

def lift (H K : ℕ) (s : Key) : Option ℚ :=
  (squareScale H K s).bind fun τ =>
    if cubeRat τ then some ((shapeBase H K s)^3*τ) else none

def roster (H K : ℕ) (S : List Key) : List ℚ := S.filterMap (lift H K)

theorem lift_of_line {H K p q : ℕ} (hH : 0 < H) (hp : 0 < p) (hq : 0 < q)
    {x y z : ℚ} (hx : 0 < x) (hxy : x < y)
    (step : (q:ℚ)*(z-y)=(p:ℚ)*(y-x))
    (first : y^3=x^3+(H:ℚ)) (last : z^3=x^3+(K:ℚ)) :
    lift H K (p,q) = some (x^3) := by
  let v : ℕ := q+p
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have hv : (q:ℚ) < (v:ℚ) := by dsimp [v]; exact_mod_cast (show q < q+p by omega)
  let t : ℚ := (y-x)/q
  have ht : 0 < t := div_pos (sub_pos.mpr hxy) hq'
  have qeq : x+(q:ℚ)*t=y := by dsimp [t]; field_simp; ring
  have veq : x+(v:ℚ)*t=z := by
    dsimp [v,t]
    push_cast
    field_simp
    linear_combination -step
  have hfirst : (x+(q:ℚ)*t)^3=x^3+(H:ℚ) := by rw [qeq]; exact first
  have hlast : (x+(v:ℚ)*t)^3=x^3+(K:ℚ) := by rw [veq]; exact last
  obtain ⟨ha,hc⟩ := slope_window hq' hv hx ht hfirst hlast
  have hw : window H K (p,q)=true := by
    unfold window
    exact decide_eq_true_eq.mpr ⟨by exact_mod_cast ha,by exact_mod_cast hc⟩
  let u : ℚ := x/t
  have hu : 0 < u := div_pos hx ht
  have ut : u*t=x := div_mul_cancel₀ x ht.ne'
  have e₁ : t^3*((u+q)^3-u^3)=(H:ℚ) := by
    rw [← ut] at hfirst
    linear_combination hfirst
  have e₂ : t^3*((u+v)^3-u^3)=(K:ℚ) := by
    rw [← ut] at hlast
    linear_combination hlast
  have poly : (K:ℚ)*((u+q)^3-u^3)-(H:ℚ)*((u+v)^3-u^3)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht.ne')
    linear_combination (K:ℚ)*e₁-(H:ℚ)*e₂
  let A : ℚ := (K:ℚ)*q-H*v
  let B : ℚ := 3*((K:ℚ)*q^2-H*v^2)
  let C : ℚ := (H:ℚ)*v^3-K*q^3
  have hA : 0 < A := sub_pos.mpr ha
  have hC : 0 < C := sub_pos.mpr hc
  have he : u*(3*A*u+B) = C := by dsimp [A,B,C]; linear_combination poly
  have hB : 0 < 3*A*u+B := (mul_pos_iff_of_pos_left hu).mp (he.symm ▸ hC)
  let N : ℚ := 6*A*u+B
  have hN : 0 < N := by dsimp [N]; linarith only [hB,mul_pos hA hu]
  have hD : N^2-(delta H K (p,q):ℚ) = 12*A *
      ((K:ℚ)*((u+q)^3-u^3)-(H:ℚ)*((u+v)^3-u^3)) := by
    unfold delta disc
    dsimp [N,A,B,v]
    push_cast
    ring
  rw [poly,mul_zero,sub_eq_zero] at hD
  obtain ⟨hsq,hs⟩ := square_test_of_rat hD.symm
  let M : ℚ := (delta H K (p,q)).toNat.sqrt
  have hMN : M = N := by
    have hp₂ : (M-N)*(M+N)=0 := by
      have h := hs.trans hD.symm
      change M^2=N^2 at h
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp₂).resolve_right (by dsimp [M]; positivity))
  have ub : shapeBase H K (p,q)=u := by
    change branch H K q v M=u
    rw [hMN]
    unfold branch
    change (N-B)/(6*A)=u
    field_simp [hA.ne']
    dsimp [N]
    ring
  have nz : (u+q)^3-u^3 ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at e₁
    exact (by exact_mod_cast (Nat.ne_of_gt hH) : (H:ℚ) ≠ 0) e₁.symm
  have sc : shapeScale H K (p,q)=t^3 := by
    unfold shapeScale
    rw [ub]
    exact (div_eq_iff nz).mpr e₁.symm
  have ss : squareScale H K (p,q)=some (t^3) := by
    simp [squareScale,hw,hsq,ub,hu,sc]
  simp only [lift,ss,Option.bind,cubeRat_pow,if_true,ub,← mul_pow,ut]

theorem cube_spec {v : ℚ} (hv : 0 ≤ v) : cubeRat v = true ↔ ∃ z : ℚ, z^3 = v := by
  constructor
  · intro h
    rcases Bool.and_eq_true_iff.mp h with ⟨hn,hd⟩
    let a := Nat.nthRoot 3 v.num.natAbs
    let b := Nat.nthRoot 3 v.den
    have ha : a^3=v.num.natAbs := beq_iff_eq.mp hn
    have hb : b^3=v.den := beq_iff_eq.mp hd
    refine ⟨(a:ℚ)/(b:ℚ),?_⟩
    rw [div_pow,← Nat.cast_pow,← Nat.cast_pow,ha,hb,← Int.cast_natCast,
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hv),Rat.num_div_den]
  · rintro ⟨z,rfl⟩
    exact cubeRat_pow z

def squareScales (H K : ℕ) (S : List Key) : List (Key × ℚ) :=
  S.filterMap fun k => (squareScale H K k).map fun t => (k,t)

theorem roster_from_scales (H K : ℕ) (S : List Key) :
    roster H K S = (squareScales H K S).filterMap (fun (k,t) =>
      if cubeRat t then some ((shapeBase H K k)^3*t) else none) := by
  unfold roster squareScales
  induction S with
  | nil => rfl
  | cons s S ih =>
    rw [List.filterMap_cons,List.filterMap_cons,lift]
    cases squareScale H K s with
    | none => simp [Option.bind,ih]
    | some t =>
      by_cases hc : cubeRat t = true <;> simp [Option.bind,hc,ih]

def offsets (a b : ℕ) : List ℚ := [0,a,b]
def atOffset (a b : ℕ) : Fin 3 → ℚ := ![0,a,b]

theorem offset_mem (a b : ℕ) (i : Fin 3) : atOffset a b i ∈ offsets a b := by
  fin_cases i <;> simp [atOffset,offsets]

def grid (H K V W : ℕ) (T : ℚ) (i j : Fin 3) : ℚ :=
  T + atOffset V W i + atOffset H K j

def baseKeys (H K V W : ℕ) (S : List Key) : List ℚ :=
  ((roster H K S).flatMap fun x => (offsets V W).filterMap fun r =>
    if r < x then some (x-r) else none).eraseDups

def common (H K V W : ℕ) (R S : List Key) : List ℚ :=
  (baseKeys H K V W R).filter fun t => (baseKeys V W H K S).contains t

def allowed (S : List Key) (x y z : ℚ) : Prop :=
  ∃ p q : ℕ, (p,q) ∈ S ∧ 0 < p ∧ 0 < q ∧ (q:ℚ)*(z-y)=(p:ℚ)*(y-x)

theorem axis_maps {H K V W : ℕ} (hH : 0 < H)
    {S : List Key} {T x y z : ℚ} (hT : 0 < T) (hx : 0 < x)
    {i : Fin 3} (ax : x^3=T+atOffset V W i)
    (first : y^3=x^3+(H:ℚ)) (last : z^3=x^3+(K:ℚ)) (s : allowed S x y z) :
    T ∈ baseKeys H K V W S := by
  obtain ⟨p,q,hs,hp,hq,hstep⟩ := s
  have hxy : x < y := by
    apply (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).lt_iff_lt.mp
    rw [first]
    have : 0 < (H:ℚ) := by exact_mod_cast hH
    linarith
  have hm : x^3 ∈ roster H K S :=
    List.mem_filterMap.mpr ⟨(p,q),hs,lift_of_line hH hp hq hx hxy hstep first last⟩
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨x^3,hm,List.mem_filterMap.mpr
    ⟨atOffset V W i,offset_mem V W i,by simpa [ax] using hT⟩⟩

theorem maps_to_common {H K V W : ℕ} (hH : 0 < H) (hV : 0 < V)
    {R S : List Key} {T : ℚ} (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=grid H K V W T i j)
    (row : ∃ i, allowed R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, allowed S (g 0 j) (g 1 j) (g 2 j)) :
    T ∈ common H K V W R S := by
  obtain ⟨i,hi⟩ := row
  obtain ⟨j,hj⟩ := col
  apply List.mem_filter.mpr
  constructor
  · refine axis_maps hH hT (pos i 0) (i := i) ?_ ?_ ?_ hi
    · simp [cells,grid,atOffset]
    · simp [cells,grid,atOffset]
    · simp [cells,grid,atOffset]
  · apply List.contains_iff_mem.mpr
    refine axis_maps hV hT (pos 0 j) (i := j) ?_ ?_ ?_ hj
    · simp [cells,grid,atOffset]
    · simp [cells,grid,atOffset]; ring
    · simp [cells,grid,atOffset]; ring

def values (H K V W : ℕ) (T : ℚ) : List ℚ :=
  (offsets V W).flatMap fun r => (offsets H K).map fun c => T+r+c

def arranged (H K V W : ℕ) (T : ℚ) : Fin 3 → Fin 3 → ℚ :=
  let g := grid H K V W T
  ![![g 1 2,g 0 1,g 2 0],![g 0 0,g 2 2,g 1 1],![g 2 1,g 1 0,g 0 2]]

theorem six_sums (H K V W : ℕ) (T : ℚ) :
    let S := 3*T+(H:ℚ)+K+V+W
    (∀ i, ∑ j, arranged H K V W T i j=S) ∧ (∀ j, ∑ i, arranged H K V W T i j=S) := by
  dsimp only
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [arranged,grid,atOffset,Fin.sum_univ_three,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem values_of_cube_grid {H K V W : ℕ} {T : ℚ} {g : Fin 3 → Fin 3 → ℚ}
    (cells : ∀ i j, g i j^3=grid H K V W T i j) :
    (values H K V W T).all cubeRat = true := by
  have witness (x : ℚ) (h : x ∈ values H K V W T) : ∃ i j, x = grid H K V W T i j := by
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    have found (a b : ℕ) {u : ℚ} (hu : u ∈ offsets a b) : ∃ k, atOffset a b k=u := by
      simp only [offsets,List.mem_cons,List.mem_nil_iff,or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    obtain ⟨i,rfl⟩ := found _ _ hr
    obtain ⟨j,rfl⟩ := found _ _ hc
    exact ⟨i,j,rfl⟩
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,j,rfl⟩ := witness x hx
  rw [← cells i j,cubeRat_pow]

theorem no_completion {H K V W : ℕ} (hH : 0 < H) (hV : 0 < V)
    {R S : List Key}
    (test : (common H K V W R S).all (fun t => !(values H K V W t).all cubeRat)=true)
    {T : ℚ} (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=grid H K V W T i j)
    (row : ∃ i, allowed R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, allowed S (g 0 j) (g 1 j) (g 2 j)) : False := by
  have hp := List.all_eq_true.mp test T (maps_to_common hH hV hT pos cells row col)
  rw [values_of_cube_grid cells] at hp
  contradiction

end OMA.WitnessCoupledStepRatios

#print axioms OMA.WitnessCoupledStepRatios.keys_exact
#print axioms OMA.WitnessCoupledStepRatios.lift_of_line
#print axioms OMA.WitnessCoupledStepRatios.cube_spec
#print axioms OMA.WitnessCoupledStepRatios.roster_from_scales
#print axioms OMA.WitnessCoupledStepRatios.maps_to_common
#print axioms OMA.WitnessCoupledStepRatios.six_sums
#print axioms OMA.WitnessCoupledStepRatios.values_of_cube_grid
#print axioms OMA.WitnessCoupledStepRatios.no_completion
