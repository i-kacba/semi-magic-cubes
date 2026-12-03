import WholeSquareParityFrameDivisors

/-! The four divisor identities force all six multipliers to vanish on the
physical sign pattern. The only group data are the multiplication fibres,
the order-three flex and its usual fractional-linear ordinate action. -/
namespace OMA.SemiMagicCubes.WholeSquareParityFrameDirection

open WholeSquareMixedCubicDivisors (MultiplicationData)
open WholeSquareParityFrameDivisors (Term orbit_four)
open WholeSquareParityFrameCosetChecks (OnSide SameSideCode zerodiv onediv
  s3_exterior no_physical_orbit)
open scoped Classical

variable {G : Type*} [AddCommGroup G]

def reflect (b : Bool) (x : ℚ) : ℚ := if b then 1-x else x

def rotate (k : ZMod 3) (x : ℚ) : ℚ :=
  if k=0 then x else if k=1 then (x-1)/x else 1/(1-x)

/-- The value function is only used at an ordinary rational base point
and its three rational flex translates. It may be extended by zero
outside the domain of ordinary rational ordinates. -/
structure FlexChart (G : Type*) [AddCommGroup G] where
  flex : ZMod 3 →+ G
  injective : Function.Injective flex
  value : G → ℚ
  step : ∀ A, value A≠0 → value A≠1 → value (A+flex 1)=(value A-1)/value A

/-- The abstract flex embedding exists as soon as the chosen point has order three. -/
theorem flex_embedding {T : G} (hT : addOrderOf T=3) :
    ∃ f : ZMod 3 →+ G, Function.Injective f ∧ f 1=T := by
  have h3 : (3:ℤ) • T=0 := by
    change ((3:ℕ):ℤ) • T=0
    rw [natCast_zsmul,← hT,addOrderOf_nsmul_eq_zero]
  let multiples : ℤ →+ G := {
    toFun := fun m => m • T
    map_zero' := zero_zsmul T
    map_add' := fun m n => add_zsmul T m n }
  let d : {f : ℤ →+ G // f 3=0} := ⟨multiples,h3⟩
  refine ⟨ZMod.lift 3 d, (ZMod.lift_injective (n:=3)).mpr ?_,?_⟩
  · intro m hm
    change m • T=0 at hm
    have dv := (addOrderOf_dvd_iff_zsmul_eq_zero).mpr hm
    rw [hT] at dv
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mpr dv
  · change ZMod.lift 3 d ((1:ℤ):ZMod 3)=T
    rw [ZMod.lift_coe]
    change (1:ℤ) • T=T
    simp

private theorem all_flex_labels : ∀ k : ZMod 3, k=0 ∨ k=1 ∨ k=2 := by decide

theorem FlexChart.translate (C : FlexChart G) (A : G) (k : ZMod 3)
    (h0 : C.value A≠0) (h1 : C.value A≠1) : C.value (A+C.flex k)=rotate k (C.value A) := by
  rcases all_flex_labels k with rfl|rfl|rfl
  · simp [rotate]
  · simpa [rotate] using C.step A h0 h1
  · have step := C.step A h0 h1
    have n0 : C.value (A+C.flex 1)≠0 := by rw [step]; exact div_ne_zero (sub_ne_zero.mpr h1) h0
    have n1 : C.value (A+C.flex 1)≠1 := by
      rw [step]
      intro e
      have e := (div_eq_iff h0).mp e
      linarith
    rw [show (2:ZMod 3)=1+1 by decide, map_add, ←add_assoc, C.step _ n0 n1, step]
    change ((C.value A-1)/C.value A-1)/((C.value A-1)/C.value A) = rotate 2 (C.value A)
    simp only [rotate,show (2:ZMod 3)≠0 by decide,show (2:ZMod 3)≠1 by decide,if_false]
    field_simp [h0,sub_ne_zero.mpr h1,sub_ne_zero.mpr h1.symm]; ring

/-- After absorbing the sign of a multiplier, it is represented by a
nonnegative level and an optional reflection of the ordinate. -/
structure Projection (G : Type*) where
  level : ℕ
  shift : G
  flipped : Bool

def Projection.ofSigned (m : ℤ) (c : G) : Projection G :=
  if m<0 then ⟨m.natAbs,-c,true⟩ else ⟨m.natAbs,c,false⟩

def Projection.point (p : Projection G) (Q : G) : G :=
  if p.flipped then -(p.level • Q+p.shift) else p.level • Q+p.shift

theorem Projection.ofSigned_level (m : ℤ) (c : G) : (ofSigned m c).level=m.natAbs := by
  unfold ofSigned
  split_ifs <;> rfl

theorem Projection.ofSigned_point (m : ℤ) (c Q : G) : (ofSigned m c).point Q=m • Q+c := by
  by_cases h : m<0
  · simp only [ofSigned,point,if_pos h,if_true]
    rw [← natCast_zsmul,Int.ofNat_natAbs_of_nonpos h.le,neg_smul]
    abel
  · simp only [ofSigned,point,if_neg h,Bool.false_eq_true,if_false]
    rw [← natCast_zsmul,Int.natAbs_of_nonneg (le_of_not_gt h)]

def branch (b w : Bool) : ZMod 3 := if b=w then 2 else 1

def Projection.term (C : FlexChart G) (p : Projection G) (k : Bool) : Term G :=
  ⟨p.level,p.shift,C.flex (branch p.flipped k),0⟩

def Projection.read (C : FlexChart G) (p : Projection G) : ℚ := reflect p.flipped (C.value p.shift)

def cross {V : Type*} [Add V] (f : Fin 6 → Bool → V) : Prop :=
    f 3 false+f 2 false=f 0 false+f 5 false ∧
    f 4 false+f 2 true=f 0 true+f 5 false ∧
    f 3 true+f 2 false=f 1 false+f 5 true ∧
    f 4 true+f 2 true=f 1 true+f 5 true

/-- These are the four multiplicative identities after taking orders and
dividing out the common multiplicity three of the marked fibres. -/
def DivisorEquations (C : FlexChart G) (p : Fin 6→Projection G) : Prop :=
  ∀ Q, cross (fun i k => ((p i).term C k).ord Q)

def physicalSide (s t : Bool) (i : Fin 6) : Bool := ![s,s,!s,t,t,!t] i

private theorem orbit_equations (geo : MultiplicationData G) (C : FlexChart G) {p : Fin 6→Projection G}
    (h : DivisorEquations C p) (M : ℕ) (A Q : G) :
    cross (fun i k => ((p i).term C k).orbitOrd C.flex.range M A Q) := by
  have ends (i : Fin 6) (k : Bool) : ((p i).term C k).zeroAt∈C.flex.range ∧
      ((p i).term C k).poleAt∈C.flex.range := ⟨⟨_,rfl⟩,C.flex.range.zero_mem⟩
  have split (i j k l : Fin 6) (a b c d : Bool)
      (e : ∀ P, ((p i).term C a).ord P+((p j).term C b).ord P=
        ((p k).term C c).ord P+((p l).term C d).ord P) :
      ((p i).term C a).orbitOrd C.flex.range M A Q+((p j).term C b).orbitOrd C.flex.range M A Q=
        ((p k).term C c).orbitOrd C.flex.range M A Q+((p l).term C d).orbitOrd C.flex.range M A Q :=
    orbit_four geo C.flex.range M A Q _ _ _ _ (ends _ _) (ends _ _) (ends _ _) (ends _ _) e
  exact ⟨split _ _ _ _ _ _ _ _ (fun P => (h P).1),
    split _ _ _ _ _ _ _ _ (fun P => (h P).2.1),
    split _ _ _ _ _ _ _ _ (fun P => (h P).2.2.1),
    split _ _ _ _ _ _ _ _ (fun P => (h P).2.2.2)⟩

def embedCode (j : Fin 5) : Fin 7 := ⟨j.val,j.isLt.trans (by decide)⟩

def roleValue (j : Fin 7) (t : ℚ) : ℚ := ![0,t,t/(t-1),1-t,1/(1-t),1/t,(t-1)/t] j

def roleCode (b f : Bool) (k : ZMod 3) : Fin 7 :=
  if b then
    if f then (if k=0 then 1 else if k=1 then 4 else 6)
    else (if k=0 then 3 else if k=1 then 2 else 5)
  else
    if f then (if k=0 then 3 else if k=1 then 5 else 2)
    else (if k=0 then 1 else if k=1 then 6 else 4)

private theorem role_nonzero : ∀ (b f : Bool) (k : ZMod 3), roleCode b f k≠0 := by decide

private theorem role_read (b f : Bool) (k : ZMod 3) {r : ℚ} (h0 : r≠0) (h1 : r≠1) :
    reflect f (rotate k r)=roleValue (roleCode b f k) (reflect b r) := by
  have hs : r-1≠0 := sub_ne_zero.mpr h1
  have hs' : 1-r≠0 := sub_ne_zero.mpr h1.symm
  have two0 : (2:ZMod 3)≠0 := by decide
  have two1 : (2:ZMod 3)≠1 := by decide
  rcases all_flex_labels k with rfl|rfl|rfl <;> cases b <;> cases f <;>
    simp [roleCode,roleValue,rotate,reflect,two0,two1] <;> field_simp [h0,hs,hs'] <;> ring

def codeDiv (w : Bool) (j : Fin 7) : ℤ × ℤ :=
  if w then ![(0,0),(0,1),(0,-1),(1,0),(1,-1),(-1,1),(-1,0)] j
  else ![(0,0),(1,0),(1,-1),(0,1),(0,-1),(-1,0),(-1,1)] j

private theorem codeDiv_embed : ∀ (w : Bool) (j : Fin 5),
    codeDiv w (embedCode j)=(if w then onediv j else zerodiv j) := by decide

private def branchCoeff (b f : Bool) (k : ZMod 3) (w v : Bool) : ℤ :=
  (if branch b v+k=branch f w then 1 else 0)-(if branch b v+k=0 then 1 else 0)

private theorem codeDiv_table : ∀ (b f w : Bool) (k : ZMod 3),
    codeDiv w (roleCode b f k)=(branchCoeff b f k w false,branchCoeff b f k w true) := by decide

private theorem code_from_side (j : Fin 7) (hn : j≠0) {t : ℚ} (ht : 1<t) (s : Bool)
    (h : OnSide s (roleValue j t)) : ∃ i : Fin 3, i≠0 ∧ j=embedCode (SameSideCode s i) := by
  obtain ⟨⟨p1,p2⟩,⟨q1,q2⟩,h1,h2,h3,h4⟩ := s3_exterior ht
  change 1<t at h1
  change 1<t/(t-1) at h2
  change 1-t<0 at h3
  change 1/(1-t)<0 at h4
  fin_cases j <;> cases s
  all_goals first
    | exact (hn rfl).elim
    | exact ⟨1,by decide,by decide⟩
    | exact ⟨2,by decide,by decide⟩
    | change t<0 at h; linarith only [h,h1]
    | change t/(t-1)<0 at h; linarith only [h,h2]
    | change 1<1-t at h; linarith only [h,h3]
    | change 1<1/(1-t) at h; linarith only [h,h4]
    | change 1/t<0 at h; linarith only [h,p1]
    | change 1<1/t at h; linarith only [h,p2]
    | change (t-1)/t<0 at h; linarith only [h,q1]
    | change 1<(t-1)/t at h; linarith only [h,q2]

private theorem base_reflection {r : ℚ} (h : ∃ s : Bool, OnSide s r) :
    ∃ b : Bool, 1<reflect b r ∧ r≠0 ∧ r≠1 := by
  obtain ⟨s,h⟩ := h
  cases s
  · change r<0 at h
    exact ⟨true,by change 1<1-r; linarith,by linarith,by linarith⟩
  · change 1<r at h
    exact ⟨false,h,by linarith,by linarith⟩

private theorem observed_outside (C : FlexChart G) (p : Projection G) {s : Bool}
    (h : OnSide s (p.read C)) : ∃ t : Bool, OnSide t (C.value p.shift) := by
  cases hf : p.flipped <;> cases s
  · exact ⟨false,by simpa [Projection.read,reflect,hf] using h⟩
  · exact ⟨true,by simpa [Projection.read,reflect,hf] using h⟩
  · have hn : 1-C.value p.shift<0 := by simpa [Projection.read,reflect,hf,OnSide] using h
    exact ⟨true,by change 1<C.value p.shift; linarith⟩
  · have hp : 1<1-C.value p.shift := by simpa [Projection.read,reflect,hf,OnSide] using h
    exact ⟨false,by change C.value p.shift<0; linarith⟩

private theorem eval_branch (C : FlexChart G) (p : Projection G) {M : ℕ} (hm : 0<M) {A : G}
    {b w v : Bool} {k : ZMod 3} {Q : G} (hl : p.level=M) (hd : C.flex k=p.shift-A)
    (hQ : M • Q+A=C.flex (branch b v)) :
    (p.term C w).orbitOrd C.flex.range M A Q=branchCoeff b p.flipped k w v := by
  have trans : p.shift=A+C.flex k := by rw [hd]; abel
  have image : p.level • Q+p.shift=C.flex (branch b v+k) := by
    rw [hl,trans,←add_assoc,hQ,map_add]
  have active : (p.term C w).inOrbit C.flex.range M A := ⟨hl,⟨k,hd⟩⟩
  have zero : C.flex (branch b v+k)=0 ↔ branch b v+k=0 := by
    rw [← C.flex.map_zero]
    exact C.injective.eq_iff
  rw [Term.orbitOrd,if_pos active]
  change (if p.level=0 then 0 else
    (if p.level • Q+p.shift=C.flex (branch p.flipped w) then 1 else 0)-
    (if p.level • Q+p.shift=0 then 1 else 0)) = branchCoeff b p.flipped k w v
  simp only [show p.level≠0 by rw [hl]; exact hm.ne',if_false,image,C.injective.eq_iff,zero,branchCoeff]

/-- For every rational elliptic direction satisfying the four divisor
identities and the two physical sign patterns, all multipliers vanish. -/
theorem no_physical_direction (geo : MultiplicationData G) (C : FlexChart G) (p : Fin 6→Projection G)
    (s t : Bool) (side : ∀ i, OnSide (physicalSide s t i) ((p i).read C))
    (uv : (p 0).read C≠(p 1).read C) (UV : (p 3).read C≠(p 4).read C)
    (eq : DivisorEquations C p) : ∀ i, (p i).level=0 := by
  intro i
  by_contra ni
  let M := (p i).level
  let A := (p i).shift
  have hM : 0<M := Nat.pos_of_ne_zero ni
  obtain ⟨b,bt,h0,h1⟩ := base_reflection (observed_outside C (p i) (side i))
  let r := reflect b (C.value A)
  have hr : 1<r := bt
  have existsQ (v : Bool) : ∃ Q, M • Q+A=C.flex (branch b v) := by
    obtain ⟨Q,e⟩ := geo.surjective M hM (C.flex (branch b v)-A)
    change M • Q=C.flex (branch b v)-A at e
    exact ⟨Q,by rw [e,sub_add_cancel]⟩
  choose Q hQ using existsQ
  let active (j : Fin 6) : Prop := (p j).level=M ∧ (p j).shift-A∈C.flex.range
  let localDiv (j : Fin 6) (w : Bool) : ℤ×ℤ :=
    (((p j).term C w).orbitOrd C.flex.range M A (Q false),
     ((p j).term C w).orbitOrd C.flex.range M A (Q true))
  have encode (j : Fin 6) : ∃ e : Fin 3,
      (active j ↔ e≠0) ∧
      (e≠0 → (p j).read C=roleValue (embedCode (SameSideCode (physicalSide s t j) e)) r) ∧
      ∀ w, localDiv j w=codeDiv w (embedCode (SameSideCode (physicalSide s t j) e)) := by
    by_cases act : active j
    · obtain ⟨k,hk⟩ := act.2
      have shift : (p j).shift=A+C.flex k := by rw [hk]; abel
      have read : (p j).read C=roleValue (roleCode b (p j).flipped k) r := by
        unfold Projection.read
        rw [shift,C.translate A k h0 h1]
        exact role_read b (p j).flipped k h0 h1
      obtain ⟨e,he,ec⟩ := code_from_side _ (role_nonzero _ _ _) hr (physicalSide s t j)
        (read ▸ side j)
      refine ⟨e,iff_of_true act he,fun _ => read.trans (congrArg (fun c => roleValue c r) ec),?_⟩
      intro w
      rw [← ec,codeDiv_table]
      exact Prod.ext (eval_branch C (p j) hM act.1 hk (hQ false))
        (eval_branch C (p j) hM act.1 hk (hQ true))
    · refine ⟨0,by simp [act],by simp,?_⟩
      intro w
      have h (z : Bool) : ¬ ((p j).term C z).inOrbit C.flex.range M A := act
      cases w <;> simp [localDiv,Term.orbitOrd,h,codeDiv,embedCode,SameSideCode]
  choose e eactive eread ediv using encode
  have comb : cross localDiv := by
    obtain ⟨a,b,c,d⟩ := orbit_equations geo C eq M A (Q false)
    obtain ⟨a',b',c',d'⟩ := orbit_equations geo C eq M A (Q true)
    exact ⟨Prod.ext a a',Prod.ext b b',Prod.ext c c',Prod.ext d d'⟩
  have replace : localDiv = fun j w =>
      codeDiv w (embedCode (SameSideCode (physicalSide s t j) (e j))) := by
    funext j w
    exact ediv j w
  rw [replace] at comb
  have bal : WholeSquareParityFrameCosetChecks.Balanced (SameSideCode s (e 0)) (SameSideCode s (e 1)) (SameSideCode (!s) (e 2))
      (SameSideCode t (e 3)) (SameSideCode t (e 4)) (SameSideCode (!t) (e 5)) := by
    simp only [cross,codeDiv_embed,if_true,Bool.false_eq_true,if_false] at comb
    exact comb
  have different (j k : Fin 6) (same : physicalSide s t j=physicalSide s t k)
      (hne : (p j).read C≠(p k).read C) : e j=0 ∨ e k=0 ∨ e j≠e k := by
    by_cases h : e j=0
    · exact Or.inl h
    by_cases h' : e k=0
    · exact Or.inr (Or.inl h')
    right; right
    intro equal
    apply hne
    rw [eread j h,eread k h',same,equal]
  have sep := different 0 1 rfl uv
  have sep' := different 3 4 rfl UV
  have empty := no_physical_orbit s t (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) sep sep' bal
  have ez : e i=0 := by fin_cases i <;> tauto
  exact (eactive i).mp ⟨rfl,by change A-A∈C.flex.range; simp⟩ ez

/-- The nonzero function factors in the four incidence identities. The
`true` entry denotes the factor `1-f` and the `false` entry denotes `f`. -/
def FunctionEquations {H : Type*} [Mul H] (f : Fin 6 → Bool → H) : Prop :=
  cross (fun i w => Additive.ofMul (f i w))

/-- Taking principal divisors and cancelling the common multiplicity three
gives precisely the equations needed by the direction theorem. -/
theorem divisor_equations_of_functions {H : Type*} [CommGroup H]
    (C : FlexChart G) (p : Fin 6→Projection G) (f : Fin 6→Bool→H)
    (divisor : Additive H →+ (G→ℤ)) (eq : FunctionEquations f)
    (formula : ∀ i w Q, divisor (Additive.ofMul (f i w)) Q=3*((p i).term C w).ord Q) :
    DivisorEquations C p := by
  intro Q
  have divide (i j k l : Fin 6) (a b c d : Bool)
      (e : Additive.ofMul (f i a)+Additive.ofMul (f j b)=
        Additive.ofMul (f k c)+Additive.ofMul (f l d)) :
      ((p i).term C a).ord Q+((p j).term C b).ord Q=
        ((p k).term C c).ord Q+((p l).term C d).ord Q := by
    have h := congrArg (fun z => divisor z Q) e
    simp only [map_add,Pi.add_apply,formula] at h
    linarith
  exact ⟨divide _ _ _ _ _ _ _ _ eq.1,divide _ _ _ _ _ _ _ _ eq.2.1,
    divide _ _ _ _ _ _ _ _ eq.2.2.1,divide _ _ _ _ _ _ _ _ eq.2.2.2⟩

theorem no_physical_direction_of_functions {H : Type*} [CommGroup H]
    (geo : MultiplicationData G) (C : FlexChart G) (p : Fin 6→Projection G)
    (s t : Bool) (side : ∀ i, OnSide (physicalSide s t i) ((p i).read C))
    (uv : (p 0).read C≠(p 1).read C) (UV : (p 3).read C≠(p 4).read C)
    (f : Fin 6→Bool→H) (divisor : Additive H →+ (G→ℤ)) (eq : FunctionEquations f)
    (formula : ∀ i w Q, divisor (Additive.ofMul (f i w)) Q=3*((p i).term C w).ord Q) :
    ∀ i, (p i).level=0 :=
  no_physical_direction geo C p s t side uv UV (divisor_equations_of_functions C p f divisor eq formula)

open ResearchClaims
open WholeSquareCyclicGrowth (a b c x y z)
open WholeSquareParityFrameCosetChecks (frameAt frameAt_shifted frame_injective physical_frame_signs)

private def scoreFrameReads (a b c x y z : ℚ) : Fin 6 → ℚ :=
  ![frameAt a b c x,frameAt a b c y,frameAt a b c z,
    frameAt z x y b,frameAt z x y c,frameAt z x y a]

private theorem score_frame_sides {a b c x y z : ℚ} (ax : a<x) (ay : a<y)
    (xb : x<b) (yb : y<b) (xc : x<c) (yc : y<c) (bz : b<z) (cz : c<z)
    (bc : b≠c) (xy : x≠y) :
    let f := scoreFrameReads a b c x y z
    ∃ s t : Bool, (∀ i, OnSide (physicalSide s t i) (f i)) ∧ f 0≠f 1 ∧ f 3≠f 4 := by
  have d : b-a-(c-a)≠0 := by intro h; apply bc; linarith
  have d' : x-z-(y-z)≠0 := by intro h; apply xy; linarith
  obtain ⟨s,h1,h2,h3⟩ := physical_frame_signs d (u:=x-a) (v:=y-a) (w:=z-a)
    ⟨div_pos (by linarith) (by linarith),div_pos (by linarith) (by linarith),
      div_pos (by linarith) (by linarith)⟩
    ⟨div_pos (by linarith) (by linarith),div_pos (by linarith) (by linarith),
      div_pos (by linarith) (by linarith)⟩
    (Or.inl ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩)
  obtain ⟨t,h4,h5,h6⟩ := physical_frame_signs d' (u:=b-z) (v:=c-z) (w:=a-z)
    ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),div_pos_of_neg_of_neg (by linarith) (by linarith),
      div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),div_pos_of_neg_of_neg (by linarith) (by linarith),
      div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    (Or.inr ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩)
  refine ⟨s,t,fun i => ?_,?_,?_⟩
  · rw [← frameAt_shifted a b c x] at h1
    rw [← frameAt_shifted a b c y] at h2
    rw [← frameAt_shifted a b c z] at h3
    rw [← frameAt_shifted z x y b] at h4
    rw [← frameAt_shifted z x y c] at h5
    rw [← frameAt_shifted z x y a] at h6
    fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  · change frameAt a b c x≠frameAt a b c y
    rw [frameAt_shifted,frameAt_shifted]
    intro h
    apply xy
    have hh := frame_injective (by linarith : b-a≠0) (by linarith : c-a≠0) d
      (show x-a≠0 by linarith) (show y-a≠0 by linarith) h
    linarith
  · change frameAt z x y b≠frameAt z x y c
    rw [frameAt_shifted,frameAt_shifted]
    intro h
    apply bc
    have hh := frame_injective (by linarith : x-z≠0) (by linarith : y-z≠0) d'
      (show b-z≠0 by linarith) (show c-z≠0 by linarith) h
    linarith

/-- The two frames read each of the six physical cubed scores. -/
def gridFrameReads (g : Grid ℤ) : Fin 6→ℚ :=
  scoreFrameReads ((a g : ℚ)^3) ((b g : ℚ)^3) ((c g : ℚ)^3)
    ((x g : ℚ)^3) ((y g : ℚ)^3) ((z g : ℚ)^3)

theorem grid_frame_sides {g : Grid ℤ} (hg : SortedRootGrid g) (bc : b g≠c g) (xy : x g≠y g) :
    ∃ s t : Bool, (∀ i, OnSide (physicalSide s t i) (gridFrameReads g i)) ∧
      gridFrameReads g 0≠gridFrameReads g 1 ∧ gridFrameReads g 3≠gridFrameReads g 4 := by
  obtain ⟨_,ax,ay,xb,yb,xc,yc,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have lt {u v : ℤ} (h : u<v) : (u:ℚ)^3<(v:ℚ)^3 := mono (by exact_mod_cast h)
  have ne {u v : ℤ} (h : u≠v) : (u:ℚ)^3≠(v:ℚ)^3 := by
    intro e
    exact h (by exact_mod_cast mono.injective e)
  exact score_frame_sides (lt ax) (lt ay) (lt xb) (lt yb) (lt xc) (lt yc) (lt bz) (lt cz) (ne bc) (ne xy)

/-- The direction theorem for every sorted grid with both parity triples distinct. -/
theorem no_physical_grid_direction {H : Type*} [CommGroup H] {g : Grid ℤ}
    (hg : SortedRootGrid g) (bc : b g≠c g) (xy : x g≠y g)
    (geo : MultiplicationData G) (C : FlexChart G) (p : Fin 6→Projection G)
    (reads : ∀ i, (p i).read C=gridFrameReads g i)
    (f : Fin 6→Bool→H) (divisor : Additive H →+ (G→ℤ)) (eq : FunctionEquations f)
    (formula : ∀ i w Q, divisor (Additive.ofMul (f i w)) Q=3*((p i).term C w).ord Q) :
    ∀ i, (p i).level=0 := by
  obtain ⟨s,t,side,uv,UV⟩ := grid_frame_sides hg bc xy
  exact no_physical_direction_of_functions geo C p s t (fun i => (reads i).symm ▸ side i)
    (by simpa only [reads] using uv) (by simpa only [reads] using UV) f divisor eq formula

#print axioms flex_embedding
#print axioms Projection.ofSigned_point
#print axioms FlexChart.translate
#print axioms orbit_equations
#print axioms codeDiv_table
#print axioms no_physical_direction
#print axioms divisor_equations_of_functions
#print axioms no_physical_direction_of_functions
#print axioms grid_frame_sides
#print axioms no_physical_grid_direction

end OMA.SemiMagicCubes.WholeSquareParityFrameDirection
