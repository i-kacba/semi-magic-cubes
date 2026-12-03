import WitnessCubeClassJoin

/-! The finite search for a fourth weighted representation and three matching differences. -/

namespace OMA.WitnessFourthWeightedMark

open OMA.WitnessRankTwoGap (third value third_preserves)
open OMA.WitnessCubeClassJoin (Point SameClass signature class_signature)

structure Fiber where
  weight : ℚ
  total : ℚ
  marks : List Point

def taxicab : Fiber :=
  ⟨1,87539319,[(167,436),(228,423),(255,414),(436,167),(423,228),(414,255)]⟩

def ofStrip (x y z a b c : ℚ) : Fiber :=
  let w := (y^3-x^3)/(z^3-y^3)
  ⟨w,1+w,[(1,1),(x/y,z/y),(a/b,c/b)]⟩

def fibers : List Fiber := [
  taxicab,
  ofStrip 51 72 115 162 165 178,
  ofStrip 72 165 618 115 178 619,
  ofStrip 72 115 675 165 178 678,
  ofStrip 11 (765/16) (35169/592) (699/16) (461/8) (19631/296)]

def coeff (f : Fiber) : Point := (1,-f.weight)

def step (f : Fiber) (ps : List Point) : List Point :=
  (ps++f.marks.flatMap (fun p => ps.filterMap (third (coeff f) p))).eraseDups

def first (f : Fiber) : List Point := step f f.marks
def roster (f : Fiber) : List Point := step f (first f)

theorem step_exact (f : Fiber) (ps : List Point) (p : Point) :
    p∈step f ps ↔ p∈ps ∨
      ∃ a∈f.marks, ∃ b∈ps, third (coeff f) a b=some p := by
  simp [step,List.mem_eraseDups,List.mem_flatMap,List.mem_filterMap]

def goodInput (f : Fiber) : Bool :=
  decide (0<f.weight ∧ 0<f.total ∧ f.marks.Nodup) &&
  f.marks.all fun p => decide (value (coeff f) p=f.total ∧ 0<p.1 ∧ 0<p.2)

theorem on_roster (f : Fiber) (h : goodInput f=true) {p : Point} (hp : p∈roster f) :
    p.1^3+f.weight*p.2^3=f.total := by
  simp only [goodInput,Bool.and_eq_true] at h
  have H := h.2
  have m (a : Point) (ha : a∈f.marks) : value (coeff f) a=f.total :=
    (of_decide_eq_true (List.all_eq_true.mp H a ha)).1
  have lift (ps : List Point) (e : ∀ a∈ps, value (coeff f) a=f.total) :
      ∀ a∈step f ps, value (coeff f) a=f.total := by
    intro a ha
    rcases (step_exact f ps a).mp ha with hm | ⟨b,hb,c,hc,he⟩
    · exact e a hm
    · exact third_preserves (m b hb) (e c hc) he
  simpa [value,coeff] using lift (first f) (lift f.marks m) p hp

def positive (f : Fiber) : List Point :=
  (roster f).filter fun p => decide (0<p.1 ∧ 0<p.2)

def gap (u p : Point) : ℚ := u.1^3-p.1^3

def numerator (x : ℚ) : ℕ := x.num.natAbs*x.den^2

theorem numerator_eq {x : ℚ} (hx : 0<x) :
    (numerator x:ℚ)=x*(x.den:ℚ)^3 := by
  have hd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
  calc
    (numerator x:ℚ)=(x.num:ℚ)*(x.den:ℚ)^2 := by
      rw [numerator,Nat.cast_mul,Nat.cast_pow,← Int.cast_natCast,
        Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le]
    _=((x.num:ℚ)/(x.den:ℚ))*(x.den:ℚ)^3 := by field_simp [hd]
    _=_ := by rw [Rat.num_div_den]

theorem same_key {x y r : ℚ} (hx : 0<x) (hy : 0<y) (hr : 0<r)
    (e : x*r^3=y) : signature (numerator x)=signature (numerator y) := by
  have xdp : 0<(x.den:ℚ) := by exact_mod_cast x.den_pos
  have ydp : 0<(y.den:ℚ) := by exact_mod_cast y.den_pos
  have xp : (0:ℚ)<(numerator x:ℚ) := by rw [numerator_eq hx]; positivity
  have yp : (0:ℚ)<(numerator y:ℚ) := by rw [numerator_eq hy]; positivity
  apply class_signature (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')
  refine ⟨r*(y.den:ℚ)/(x.den:ℚ),div_pos (mul_pos hr ydp) xdp,?_⟩
  rw [numerator_eq hx,numerator_eq hy]
  calc
    _=(x*r^3)*(y.den:ℚ)^3 := by field_simp [xdp.ne']
    _=_ := by rw [e]

def lower (f : Fiber) (u : Point) : List Point :=
  (positive f).filter fun p => decide (p.1<u.1)

def key (u p : Point) : List ℕ := signature (numerator (gap u p))

def tagged (f : Fiber) (u : Point) : List (Point × List ℕ) :=
  (lower f u).map fun p => (p,key u p)

def bucket (f : Fiber) (u : Point) (k : List ℕ) : Finset Point :=
  (((tagged f u).filter fun p => decide (p.2=k)).map Prod.fst).toFinset

theorem tag_mem {f : Fiber} {u p : Point} (h : p∈positive f) (lt : p.1<u.1) :
    (p,key u p)∈tagged f u := by
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨h,decide_eq_true lt⟩,rfl⟩

theorem bucket_mem {f : Fiber} {u p : Point} {k : List ℕ} (h : (p,key u p)∈tagged f u)
    (e : key u p=k) : p∈bucket f u k := by
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p,key u p),?_,rfl⟩)
  exact List.mem_filter.mpr ⟨h,decide_eq_true e⟩

def check (f : Fiber) : Bool :=
  (positive f).all fun u => (tagged f u).all fun p => decide ((bucket f u p.2).card≤2)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem inputs : fibers.all goodInput=true := by decide +kernel

theorem counts : (fibers.map fun f => ((first f).length,(roster f).length,(positive f).length))=
    [(24,62,26),(9,18,12),(9,18,7),(9,18,8),(9,18,9)] := by decide +kernel

theorem checked : fibers.all check=true := by decide +kernel

theorem no_fourth (f : Fiber) (hf : f∈fibers) (u p q r : Point)
    (hu : u∈positive f) (hp : p∈positive f) (hq : q∈positive f) (hr : r∈positive f)
    (pu : p.1<u.1) (qu : q.1<u.1) (ru : r.1<u.1) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (s t : ℚ) (sp : 0<s) (tp : 0<t)
    (e₁ : gap u p*s^3=gap u q) (e₂ : gap u p*t^3=gap u r) : False := by
  have lt := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have kp := same_key (sub_pos.mpr (lt pu)) (sub_pos.mpr (lt qu)) sp e₁
  have kr := same_key (sub_pos.mpr (lt pu)) (sub_pos.mpr (lt ru)) tp e₂
  have main := List.all_eq_true.mp checked f hf
  have row := List.all_eq_true.mp main u hu
  have pt := tag_mem hp pu
  have limit := of_decide_eq_true (List.all_eq_true.mp row (p,key u p) pt)
  have x := bucket_mem pt rfl
  have y := bucket_mem (tag_mem hq qu) kp.symm
  have z := bucket_mem (tag_mem hr ru) kr.symm
  have sub : ({p,q,r}:Finset Point)⊆bucket f u (key u p) := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have lb := Finset.card_le_card sub
  have eq : ({p,q,r}:Finset Point).card=3 := by simp [pq,pr,qr]
  change (bucket f u (key u p)).card≤2 at limit
  omega

end OMA.WitnessFourthWeightedMark

#print axioms OMA.WitnessFourthWeightedMark.step_exact
#print axioms OMA.WitnessFourthWeightedMark.on_roster
#print axioms OMA.WitnessFourthWeightedMark.numerator_eq
#print axioms OMA.WitnessFourthWeightedMark.same_key
#print axioms OMA.WitnessFourthWeightedMark.inputs
#print axioms OMA.WitnessFourthWeightedMark.counts
#print axioms OMA.WitnessFourthWeightedMark.checked
#print axioms OMA.WitnessFourthWeightedMark.no_fourth
