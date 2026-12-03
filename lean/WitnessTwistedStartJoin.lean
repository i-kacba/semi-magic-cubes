import WitnessProjectiveShift
import WitnessShiftGenusTwoContacts

/-! Exact two-gap matching after changing the cube class of the value scale. -/

namespace OMA.WitnessTwistedStartJoin

open OMA.WitnessProjectiveShift
  (Triple Pair H K O value mix cross normalized secant positiveDirection gaps)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessDoubleArm (numeratorPass numeratorPass_of_cube)

/-- Cubic value scales for two rational root triples have just two matching conditions. -/
theorem scale_criterion (d e f g : ℚ) (hd : 0 < d) (hf : 0 < f) :
    (∃ s r : ℚ, 0 < s ∧ 0 < r ∧ s^3*d=r^3*f ∧ s^3*e=r^3*g) ↔
      e/d=g/f ∧ ∃ q : ℚ, 0 < q ∧ q^3=d/f := by
  constructor
  · rintro ⟨s,r,hs,hr,h₀,h₁⟩
    refine ⟨(div_eq_div_iff hd.ne' hf.ne').mpr ?_,r/s,div_pos hr hs,?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 hs.ne')
      linear_combination f*h₁-g*h₀
    · rw [div_pow]
      exact (div_eq_div_iff (pow_ne_zero 3 hs.ne') hf.ne').mpr (by linear_combination -h₀)
  · rintro ⟨h, q, hq, hc⟩
    have e₀ := (eq_div_iff hf.ne').mp hc
    have e₁ := (div_eq_div_iff hd.ne' hf.ne').mp h
    refine ⟨1,q,by norm_num,hq,?_,?_⟩
    · simpa using e₀.symm
    · simp only [one_pow,one_mul]
      apply mul_left_cancel₀ hf.ne'
      linear_combination -g*e₀+e₁

/-- After aligning source gaps, compare starts in units of their own first gap. -/
theorem normalized_start_key {h k t u : ℚ} (hn : h ≠ 0) (kn : k ≠ 0)
    (tn : t ≠ 0) (un : u ≠ 0) : (h/t)/(k/u)=(u/k)/(t/h) := by
  field_simp

/-- The value multiplier can be arbitrary after the rational gap alignment. -/
theorem common_value_scale {h k t u : ℚ} (hh : 0 < h) (hk : 0 < k)
    (ht : 0 < t) (hu : 0 < u) :
    (∃ c x y : ℚ, 0 < c ∧ 0 < x ∧ 0 < y ∧
      x^3=c*t ∧ y^3=c*(h/k)*u) ↔
      ∃ q : ℚ, 0 < q ∧ q^3=(u/k)/(t/h) := by
  have e : (h/k*u)/t=(u/k)/(t/h) := by
    field_simp
  rw [← e]
  constructor
  · rintro ⟨c,x,y,hc,hx,hy,e₀,e₁⟩
    refine ⟨y/x,div_pos hy hx,?_⟩
    rw [div_pow,e₀,e₁,mul_assoc]
    exact mul_div_mul_left _ _ hc.ne'
  · rintro ⟨q,hq,e₀⟩
    refine ⟨1/t,1,q,one_div_pos.mpr ht,by norm_num,hq,?_,?_⟩
    · simp [ht.ne']
    · rw [e₀,div_eq_mul_inv,one_div]
      ring

/-- The same value multiplier works for every aligned row. -/
theorem common_value_scale_all {ι : Type*} (h t : ι → ℚ) (a : ι)
    (hh : ∀ i, 0 < h i) (ht : ∀ i, 0 < t i) :
    (∃ c : ℚ, 0 < c ∧ ∀ i, ∃ x : ℚ, 0 < x ∧ x^3=c*(h a/h i)*t i) ↔
      ∀ i, ∃ q : ℚ, 0 < q ∧ q^3=(t i/h i)/(t a/h a) := by
  constructor
  · rintro ⟨c,hc,f⟩ i
    obtain ⟨x,hx,e⟩ := f a
    obtain ⟨y,hy,E⟩ := f i
    have e' : x^3=c*t a := by simpa [(hh a).ne'] using e
    exact (common_value_scale (hh a) (hh i) (ht a) (ht i)).mp ⟨c,x,y,hc,hx,hy,e',E⟩
  · intro f
    refine ⟨1/t a,one_div_pos.mpr (ht a),?_⟩
    intro i
    obtain ⟨q,hq,e⟩ := f i
    refine ⟨q,hq,?_⟩
    rw [e]
    field_simp

def tangentDirection (b : Pair) (p : Triple) : Triple :=
  (0,H b*p.2.2^2,K b*p.2.1^2)

def tangent (b : Pair) (p : Triple) : Option Triple :=
  let d := tangentDirection b p
  normalized (mix (value (H b) (K b) d) (-3*cross (H b) (K b) d p) p d)

theorem tangent_on (b : Pair) {p q : Triple} (h : value (H b) (K b) p=0)
    (hq : tangent b p=some q) : value (H b) (K b) q=0 := by
  let d := tangentDirection b p
  have hd : cross (H b) (K b) p d=0 := by unfold d tangentDirection cross; ring
  apply OMA.WitnessProjectiveShift.normalized_on _ hq
  rw [OMA.WitnessProjectiveShift.line_value,h,hd]
  ring

def chord (b : Pair) (p q : Option Triple) : Option Triple := do
  let p' ← p
  let q' ← q
  secant (H b) (K b) p' q'

def row (r : Fin 3 → ℚ) : Triple := (r 0,r 1,r 2)

def band (k : Fin 4) : Pair :=
  let b := OMA.WitnessShiftGenusTwoContacts.bands[k.val]!
  ⟨row b.1,row b.2⟩

def direction (b : Pair) (i : Fin 11) : Option Triple :=
  let p := normalized b.first
  let q := normalized b.second
  let o := some O
  let T := fun s : Option Triple => s.bind (tangent b)
  let C := chord b
  let u := C (T p) q
  let v := C (T q) p
  ![u,v,C (T p) o,C (T o) p,C (T q) o,C (T o) q,
    C (T u) o,C (T o) u,C (T v) o,C (T o) v,C o (C p q)] i

def options (b : Pair) : List (Option Triple) := (List.finRange 11).map (direction b)

def fresh (b : Pair) (p : Triple) : Prop :=
  positiveDirection p ∧ normalized b.first ≠ some p ∧ normalized b.second ≠ some p

instance (b : Pair) (p : Triple) : Decidable (fresh b p) := by
  unfold fresh
  infer_instance

def rays (b : Pair) : List Triple :=
  (((options b).filterMap id).filter fun p => decide (fresh b p)).eraseDups

theorem rays_exact {b : Pair} {p : Triple} :
    p ∈ rays b ↔ fresh b p ∧ ∃ i : Fin 11, direction b i=some p := by
  simp [rays,options,List.mem_filterMap,and_comm]

def gap (p : Triple) : ℚ := (gaps p).1

def separated (p q : Triple) : Bool :=
  if p=q then true else
    !(numeratorPass (gap p/gap q)) || !(numeratorPass (gap q/gap p)) || !cubeRat (gap p/gap q)

theorem separated_sound {p q : Triple} (h : separated p q=true)
    (hp : gap p ≠ 0) (hq : gap q ≠ 0) {w : ℚ} (hw : w^3=gap p/gap q) : p=q := by
  by_contra hn
  have wn : w ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 3 ≠ 0)] at hw
    exact (div_ne_zero hp hq) hw.symm
  have hr : (w⁻¹)^3=gap q/gap p := by
    rw [inv_pow,hw,inv_div]
  have np := numeratorPass_of_cube w
  have nq := numeratorPass_of_cube w⁻¹
  have c := cubeRat_of_cube w
  rw [hw] at np c
  rw [hr] at nq
  simp [separated,hn,np,nq,c] at h

def scan (b : Pair) (count : ℕ) : Prop :=
  ((options b).filterMap id).length=11 ∧ (rays b).length=count ∧
  (rays b).all (fun p => decide (value (H b) (K b) p=0))=true ∧
  (rays b).all (fun p => (rays b).all (separated p))=true

instance (b : Pair) (count : ℕ) : Decidable (scan b count) := by
  unfold scan
  infer_instance

def shape (b : Pair) : ℚ := K b/H b

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem scan_0 : scan (band 0) 5 := by decide +kernel
theorem scan_1 : scan (band 1) 3 := by decide +kernel
theorem scan_2 : scan (band 2) 2 := by decide +kernel
theorem scan_3 : scan (band 3) 3 := by decide +kernel

theorem scanned (i : Fin 4) : scan (band i) (![5,3,2,3] i) := by
  fin_cases i
  · exact scan_0
  · exact scan_1
  · exact scan_2
  · exact scan_3

theorem shapes_distinct : ∀ i j : Fin 4, shape (band i)=shape (band j) → i=j := by
  decide +kernel

theorem source_positive : ∀ i : Fin 4, 0 < H (band i) := by decide +kernel

theorem ray_gap_positive {i : Fin 4} {p : Triple} (hp : p∈rays (band i)) : 0 < gap p := by
  obtain ⟨h₁,h₂,_⟩ := (rays_exact.mp hp).1.1
  unfold gap gaps
  dsimp only
  rw [h₁]
  have e := (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)) h₂
  simpa using e

theorem ray_shape {i : Fin 4} {p : Triple} (hp : p∈rays (band i)) :
    (gaps p).2 / gap p = shape (band i) := by
  have h := of_decide_eq_true (List.all_eq_true.mp (scanned i).2.2.1 p hp)
  unfold shape
  apply (div_eq_div_iff (ray_gap_positive hp).ne' (source_positive i).ne').mpr
  unfold gap gaps
  unfold value at h
  dsimp only
  linear_combination h

theorem no_distinct_rows (i j : Fin 4) {p q : Triple}
    (hp : p∈rays (band i)) (hq : q∈rays (band j))
    {s r : ℚ} (hs : 0 < s) (hr : 0 < r)
    (hd : s^3*gap p=r^3*gap q) (he : s^3*(gaps p).2=r^3*(gaps q).2) :
    i=j ∧ p=q ∧ s=r := by
  obtain ⟨hshape,w,_,hw⟩ :=
    (scale_criterion _ _ _ _ (ray_gap_positive hp) (ray_gap_positive hq)).mp ⟨s,r,hs,hr,hd,he⟩
  have hi := shapes_distinct i j ((ray_shape hp).symm.trans (hshape.trans (ray_shape hq)))
  subst j
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (scanned i).2.2.2 p hp) q hq
  have eq := separated_sound hh (ray_gap_positive hp).ne' (ray_gap_positive hq).ne' hw
  subst q
  refine ⟨rfl,rfl,(Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective ?_⟩
  exact mul_right_cancel₀ (ray_gap_positive hp).ne' hd

def controlRatio (i j : Fin 11) : ℚ :=
  let b := band 0
  gap ((direction b i).getD O)/gap ((direction b j).getD O)

theorem r77_pair_control :
    (controlRatio 0 1).num % 13=2 ∧ (controlRatio 0 1).den % 13=4 ∧
      (4*7 : ℕ)%13=2 ∧ ∀ z : Fin 13, z.val^3%13 ≠ 7 := by
  decide +kernel

theorem new_pair_control :
    (controlRatio 0 4).num % 7=3 ∧ (controlRatio 0 4).den % 7=2 ∧
      (2*5 : ℕ)%7=3 ∧ ∀ z : Fin 7, z.val^3%7 ≠ 5 := by
  decide +kernel

def calibrationGap : ℚ := 135^3-32^3

theorem calibration :
    gaps (32,135,183) = gaps (129,166,202) ∧
    ((5*129^3)/(5*calibrationGap))/((2*32^3)/(2*calibrationGap))=(129/32)^3 ∧
    cubeRat ((2*calibrationGap)/(5*calibrationGap))=false := by
  decide +kernel

end OMA.WitnessTwistedStartJoin

#print axioms OMA.WitnessTwistedStartJoin.scale_criterion
#print axioms OMA.WitnessTwistedStartJoin.normalized_start_key
#print axioms OMA.WitnessTwistedStartJoin.common_value_scale
#print axioms OMA.WitnessTwistedStartJoin.common_value_scale_all
#print axioms OMA.WitnessTwistedStartJoin.tangent_on
#print axioms OMA.WitnessTwistedStartJoin.rays_exact
#print axioms OMA.WitnessTwistedStartJoin.scanned
#print axioms OMA.WitnessTwistedStartJoin.no_distinct_rows
#print axioms OMA.WitnessTwistedStartJoin.r77_pair_control
#print axioms OMA.WitnessTwistedStartJoin.new_pair_control
#print axioms OMA.WitnessTwistedStartJoin.calibration
