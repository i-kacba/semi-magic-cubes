import LocalCubeBases

/-! Exact local cubes and weight arithmetic for clustered cyclic covers. -/
namespace OMA.SemiMagicCubes.WholeSquareShafarevichClusters

/-- Least significant digit first. The first different digit controls
the local separation. -/
def mark {R : Type*} [Ring R] (s : R) : List Bool → R
  | [] => 0
  | e :: l => (if e then 1 else 0)+s*mark s l

def sharedDepth : List Bool → List Bool → ℕ
  | a :: x, b :: y => if a=b then 1+sharedDepth x y else 0
  | _, _ => 0

def SignedContact {R : Type*} [Ring R] (s : R) (n : ℕ) (D : R) : Prop :=
  ∃ v, D=s^n*(1+s*v) ∨ D=-(s^n*(1+s*v))

theorem mark_contact {R : Type*} [CommRing R] (s : R) {x y : List Bool}
    (len : x.length=y.length) (ne : x≠y) :
    SignedContact s (sharedDepth x y) (mark s x-mark s y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact False.elim (ne rfl)
    | cons b y => simp at len
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have len' : x.length=y.length := by simpa using len
      by_cases eq : a=b
      · subst b
        have ne' : x≠y := fun e => ne (by rw [e])
        have hd : sharedDepth (a::x) (a::y)=1+sharedDepth x y := by simp [sharedDepth]
        have e : mark s (a :: x)-mark s (a :: y)=s*(mark s x-mark s y) := by
          simp only [mark]
          ring
        obtain ⟨v,hv|hv⟩ := ih len' ne'
        · refine ⟨v,Or.inl ?_⟩
          rw [e,hv,hd,pow_add,pow_one]
          ring
        · refine ⟨v,Or.inr ?_⟩
          rw [e,hv,hd,pow_add,pow_one]
          ring
      · cases a <;> cases b
        · exact False.elim (eq rfl)
        · refine ⟨mark s y-mark s x,Or.inr ?_⟩
          simp [mark,sharedDepth]
          ring
        · refine ⟨mark s x-mark s y,Or.inl ?_⟩
          simp [mark,sharedDepth]
          ring
        · exact False.elim (eq rfl)

/-- Precision at the next digit preserves the contact. -/
theorem perturb_contact {R : Type*} [CommRing R] {s D : R} {n : ℕ}
    (h : SignedContact s n D) (v : R) : SignedContact s n (D+s^(n+1)*v) := by
  obtain ⟨u,hu|hu⟩ := h
  · exact ⟨u+v,Or.inl (by rw [hu,pow_succ]; ring)⟩
  · exact ⟨u-v,Or.inr (by rw [hu,pow_succ]; ring)⟩

/-- The nonarchimedean root lift includes the wild prime 3. -/
theorem unit_cube {p : ℕ} [Fact p.Prime] {b : ℤ_[p]} (bn : b≠0)
    (bl : ‖b‖<1) (u : ℤ_[p]) :
    ∃ r : ℚ_[p], r^3=1+(b:ℚ_[p])^3*(u:ℚ_[p]) := by
  have n : (b:ℚ_[p])≠0 := PadicInt.coe_ne_zero.mpr bn
  have bp : 0<‖(b:ℚ_[p])‖ := norm_pos_iff.mpr n
  have bi : 1<‖(b:ℚ_[p])⁻¹‖ := by
    rw [norm_inv, ← PadicInt.norm_def]
    exact (one_lt_inv₀ (by simpa only [PadicInt.norm_def] using bp)).mpr bl
  obtain ⟨z,hz⟩ := LocalCubeBases.translate_nonintegral_cube bi u
  refine ⟨(b:ℚ_[p])*z,?_⟩
  rw [mul_pow,hz]
  field_simp [n]

/-- Every coded difference is an exact local cube with the stated norm. -/
theorem cube_contact {p : ℕ} [Fact p.Prime] {b D : ℤ_[p]} (bn : b≠0) (bl : ‖b‖<1)
    {n : ℕ} (h : SignedContact (b^3) n D) :
    (∃ r : ℚ_[p], r^3=(D:ℚ_[p])) ∧ ‖D‖=‖b‖^(3*n) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨r,hr⟩ := unit_cube bn bl u
  have vlt : ‖b^3*u‖<1 := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖b‖^3*1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ < 1 := by simpa using pow_lt_one₀ (norm_nonneg b) bl (by decide : (3:ℕ)≠0)
  have vn : ‖1+b^3*u‖=1 := by
    rw [PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact vlt.ne.symm),
      norm_one,max_eq_left vlt.le]
  have np : ‖(b^3)^n*(1+b^3*u)‖=‖b‖^(3*n) := by
    rw [norm_mul,vn,mul_one,norm_pow,norm_pow,pow_mul]
  have e : ((b:ℚ_[p])^n*r)^3=(((b^3)^n*(1+b^3*u):ℤ_[p]):ℚ_[p]) := by
    rw [mul_pow,hr]
    push_cast
    rw [←pow_mul,←pow_mul,mul_comm n 3]
  rcases hu with hu|hu
  · exact ⟨⟨_,e.trans (congrArg (fun z : ℤ_[p] => (z:ℚ_[p])) hu.symm)⟩,hu ▸ np⟩
  · refine ⟨⟨-((b:ℚ_[p])^n*r),?_⟩,?_⟩
    · rw [show (-( (b:ℚ_[p])^n*r))^3=-(((b:ℚ_[p])^n*r)^3) by ring,e,hu,PadicInt.coe_neg]
    · rw [hu,norm_neg]
      exact np

noncomputable def base {p : ℕ} [Fact p.Prime] (k : ℕ) : ℤ_[p] := (p:ℤ_[p])^(k+1)

theorem base_nonzero {p : ℕ} [hp : Fact p.Prime] (k : ℕ) : (base k : ℤ_[p])≠0 := by
  have hx : 0<‖(p:ℤ_[p])‖ := by
    have pp : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp.out.pos
    rw [PadicInt.norm_p]
    simpa only [one_div] using inv_pos.mpr pp
  exact pow_ne_zero _ (norm_pos_iff.mp hx)

theorem base_norm_lt {p : ℕ} [hp : Fact p.Prime] (k : ℕ) : ‖(base k : ℤ_[p])‖<1 := by
  have h : (1:ℝ)<(p:ℝ) := by exact_mod_cast hp.out.one_lt
  rw [base,norm_pow,PadicInt.norm_p]
  exact pow_lt_one₀ (by positivity) (by simpa only [one_div] using inv_lt_one_of_one_lt₀ h)
    (by omega)

theorem local_word_pair {p : ℕ} [Fact p.Prime] (k : ℕ) {x y : List Bool}
    (len : x.length=y.length) (ne : x≠y) :
    let b : ℤ_[p] := base k
    let D := mark (b^3) x-mark (b^3) y
    (∃ r : ℚ_[p], r^3=(D:ℚ_[p])) ∧ ‖D‖=‖b‖^(3*sharedDepth x y) :=
  cube_contact (base_nonzero k) (base_norm_lt k) (mark_contact _ len ne)

theorem local_perturbed_pair {p : ℕ} [Fact p.Prime] (k : ℕ) {x y : List Bool}
    (len : x.length=y.length) (ne : x≠y) (u : ℤ_[p]) :
    let b : ℤ_[p] := base k
    let D := mark (b^3) x-mark (b^3) y+(b^3)^(sharedDepth x y+1)*u
    (∃ r : ℚ_[p], r^3=(D:ℚ_[p])) ∧ ‖D‖=‖b‖^(3*sharedDepth x y) :=
  cube_contact (base_nonzero k) (base_norm_lt k) (perturb_contact (mark_contact _ len ne) u)

/-- The constraint from one mixed difference is on its own valuation. -/
theorem mixed_depth_multiple {p : ℕ} [Fact p.Prime] {a b r : ℚ} (h : a-b=r^3) :
    (3:ℤ)∣padicValRat p (a-b) := by
  rw [h,padicValRat.pow]
  exact ⟨padicValRat p r,by ring⟩

/-- Two monochrome clusters can have independently chosen internal
depths, since all mixed differences are units in the same cube ball. -/
theorem monochrome_local_grid {p : ℕ} [Fact p.Prime] (f g : Fin 3 → ℤ_[p]) :
    let b : ℤ_[p] := base 0
    ∀ i j, ∃ r : ℚ_[p],
      r^3=(1+(b:ℚ_[p])^3*(f i:ℚ_[p]))-(b:ℚ_[p])^3*(g j:ℚ_[p]) := by
  dsimp only
  intro i j
  obtain ⟨r,hr⟩ := unit_cube (base_nonzero 0) (base_norm_lt 0) (f i-g j)
  refine ⟨r,?_⟩
  rw [hr,PadicInt.coe_sub]
  ring

/-- One change of coordinates can send an extra marked point to infinity
without losing any cube difference. -/
theorem inverse_marks {K : Type*} [Field K] {a b c u v w : K}
    (vn : v≠0) (wn : w≠0)
    (h : a-b=u^3) (ha : a-c=v^3) (hb : b-c=w^3) :
    (-(u/(v*w)))^3=1/(a-c)-1/(b-c) := by
  rw [show 1/(a-c)-1/(b-c)=-(a-b)/((a-c)*(b-c)) by
    field_simp [show a-c≠0 by rw [ha]; exact pow_ne_zero _ vn,
      show b-c≠0 by rw [hb]; exact pow_ne_zero _ wn]
    ring]
  rw [h,ha,hb,neg_pow,div_pow,mul_pow]
  ring

/-- Common model for the mixed two cherries and the central three-by-three
separation. The fourth digit removes a repeated cell value. -/
def twoCoverWords : Fin 6 → List Bool :=
  ![[false,false,false,false],[true,false,false,false],[false,true,false,false],
    [false,false,true,false],[true,false,true,true],[true,true,false,false]]

def rowWord (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def colWord (j : Fin 3) : Fin 6 := ⟨j.val+3,by omega⟩

theorem two_cover_depths :
    (∀ i : Fin 6, (twoCoverWords i).length=4) ∧
    Function.Injective twoCoverWords ∧
    sharedDepth (twoCoverWords 0) (twoCoverWords 3)=2 ∧
    sharedDepth (twoCoverWords 1) (twoCoverWords 4)=2 ∧
    sharedDepth (twoCoverWords 0) (twoCoverWords 2)=1 ∧
    sharedDepth (twoCoverWords 1) (twoCoverWords 5)=1 ∧
    (∀ i ∈ ({0,2,3} : Finset (Fin 6)), ∀ j ∈ ({1,4,5} : Finset (Fin 6)),
      sharedDepth (twoCoverWords i) (twoCoverWords j)=0) := by decide +kernel

private def cellOrder : Fin 9 → Fin 3 × Fin 3 :=
  ![(0,1),(1,1),(2,1),(0,0),(1,0),(2,0),(0,2),(1,2),(2,2)]

private def integerCells (s : ℤ) (c : Fin 3 × Fin 3) : ℤ :=
  mark s (twoCoverWords (rowWord c.1))-mark s (twoCoverWords (colWord c.2))

private def orderedCells (s : ℤ) : Fin 9 → ℤ :=
  ![-1-s^2-s^3,-s^2-s^3,s-1-s^2-s^3,-s^2,1-s^2,s-s^2,-1-s,-s,-1]

private theorem ordered_cells_eq (s : ℤ) (i : Fin 9) :
    integerCells s (cellOrder i)=orderedCells s i := by
  fin_cases i <;> simp [integerCells,cellOrder,orderedCells,twoCoverWords,rowWord,colWord,mark] <;> ring

/-- The concrete local table has nine different cubed values. -/
theorem two_cover_distinct_integer {s : ℤ} (sp : 3 ≤ s) : Function.Injective (integerCells s) := by
  have P : 0 ≤ s^2*(s-1) := mul_nonneg (sq_nonneg _) (by omega)
  have Q : 0 ≤ s*(s-3) := mul_nonneg (by omega) (by omega)
  have mono : StrictMono (orderedCells s) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [orderedCells] <;> nlinarith only [sp,P,Q]
  have onto : Function.Surjective cellOrder := by decide +kernel
  intro a b eq
  obtain ⟨i,rfl⟩ := onto a
  obtain ⟨j,rfl⟩ := onto b
  rw [ordered_cells_eq,ordered_cells_eq] at eq
  exact congrArg cellOrder (mono.injective eq)

theorem two_cover_exact_grid {p : ℕ} [Fact p.Prime] (k : ℕ) :
    let b : ℤ_[p] := base k
    let a (i : Fin 6) := mark (b^3) (twoCoverWords i)
    ∃ g : Fin 3 → Fin 3 → ℚ_[p], (∀ i j,
      g i j^3=((a (rowWord i)-a (colWord j):ℤ_[p]):ℚ_[p])) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧ ‖g 0 1‖=1 := by
  dsimp only
  let b : ℤ_[p] := base k
  let a (i : Fin 6) := mark (b^3) (twoCoverWords i)
  have neq (i j : Fin 3) : rowWord i≠colWord j := by
    intro w
    have e := congrArg Fin.val w
    change i.val=j.val+3 at e
    omega
  have pair (i j : Fin 3) :=
    local_word_pair (p:=p) k (x:=twoCoverWords (rowWord i)) (y:=twoCoverWords (colWord j))
      ((two_cover_depths.1 _).trans (two_cover_depths.1 _).symm)
      (fun h => neq i j (two_cover_depths.2.1 h))
  have cells (i j : Fin 3) : ∃ r : ℚ_[p], r^3=((a (rowWord i)-a (colWord j):ℤ_[p]):ℚ_[p]) :=
    (pair i j).1
  choose g hg using cells
  refine ⟨g,hg,?_,?_⟩
  · intro i j
    rw [hg,hg,hg,hg]
    push_cast
    ring
  · have h := (pair 0 1).2
    have d : sharedDepth (twoCoverWords (rowWord 0)) (twoCoverWords (colWord 1))=0 := by decide +kernel
    rw [d,mul_zero,pow_zero] at h
    have hg' := congrArg norm (hg 0 1)
    rw [norm_pow,←PadicInt.norm_def] at hg'
    rw [h] at hg'
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ)≠0)).mp (hg'.trans (one_pow _).symm)

private theorem map_mark {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (s : R)
    (x : List Bool) : f (mark s x)=mark (f s) x := by
  induction x with
  | nil => simp [mark]
  | cons a x ih => cases a <;> simp [mark,ih]

theorem two_cover_distinct_grid {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    let b : ℤ_[p] := base k
    let a (i : Fin 6) := mark (b^3) (twoCoverWords i)
    ∃ g : Fin 3 → Fin 3 → ℚ_[p], (∀ i j,
      g i j^3=((a (rowWord i)-a (colWord j):ℤ_[p]):ℚ_[p])) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧ ‖g 0 1‖=1 ∧
      Function.Injective (fun c : Fin 3 × Fin 3 => g c.1 c.2) := by
  obtain ⟨g,hg,add,un⟩ := two_cover_exact_grid (p:=p) k
  refine ⟨g,hg,add,un,?_⟩
  let s : ℤ := ((p:ℤ)^(k+1))^3
  have p2 : (2:ℤ)≤(p:ℤ) := by exact_mod_cast hp.out.two_le
  have sp : 3 ≤ s := by
    have H : (p:ℤ)^1≤(p:ℤ)^(k+1) :=
      pow_le_pow_right₀ (by omega) (by omega)
    rw [pow_one] at H
    exact (by norm_num : (3:ℤ)≤2^3).trans
      (pow_le_pow_left₀ (by norm_num) (p2.trans H) 3)
  have hc : (s:ℤ_[p])=(base k:ℤ_[p])^3 := by simp [s,base]
  have val (c : Fin 3 × Fin 3) : (integerCells s c:ℤ_[p]) =
      mark ((base k:ℤ_[p])^3) (twoCoverWords (rowWord c.1))-
        mark ((base k:ℤ_[p])^3) (twoCoverWords (colWord c.2)) := by
    change (Int.castRingHom ℤ_[p]) (integerCells s c)=_
    unfold integerCells
    rw [map_sub,map_mark,map_mark]
    change mark (s:ℤ_[p]) _-mark (s:ℤ_[p]) _=_
    rw [hc]
  intro i j eq
  apply two_cover_distinct_integer sp
  apply Int.cast_injective (α:=ℤ_[p])
  rw [val,val]
  apply PadicInt.ext
  exact (hg i.1 i.2).symm.trans ((congrArg (fun x : ℚ_[p] => x^3) eq).trans (hg j.1 j.2))

/-- All active finite or infinite weights partition into neutral pairs and
same-sign triples. Every triple has the same sign. -/
theorem neutral_tail_partition {n₁ n₂ : ℕ} (h : (n₁+2*n₂)%3=0) :
    ∃ pairs plus minus : ℕ, n₁=pairs+3*plus ∧ n₂=pairs+3*minus ∧
      (plus=0 ∨ minus=0) := by
  by_cases le : n₁≤n₂
  · exact ⟨n₁,0,(n₂-n₁)/3,by omega,by omega,Or.inl rfl⟩
  · exact ⟨n₂,(n₁-n₂)/3,0,by omega,by omega,Or.inr rfl⟩

theorem neutral_tail_rank {pairs plus minus : ℕ} (m : 4≤2*pairs+3*plus+3*minus) :
    plus+minus<2*pairs+3*plus+3*minus-2 := by omega

abbrev Weights := Fin 6 → ZMod 3
abbrev BranchTriple := ZMod 3 × ZMod 3 × ZMod 3

def pairLeft (w : Weights) := w 0+w 3
def pairRight (w : Weights) := w 1+w 4
def sumLeft (w : Weights) := pairLeft w+w 2
def sumRight (w : Weights) := pairRight w+w 5

def edgeCharges (w : Weights) : Fin 3 → ZMod 3 :=
  ![pairLeft w, pairRight w, sumLeft w]

def vertexCharges (w : Weights) : Fin 4 → BranchTriple :=
  ![(w 0,w 3,-pairLeft w),(w 1,w 4,-pairRight w),
    (pairLeft w,w 2,-sumLeft w),(pairRight w,w 5,-sumRight w)]

def isElliptic (v : BranchTriple) : Bool := decide (v.1≠0 ∧ v.2.1≠0 ∧ v.2.2≠0)
def mixedWeights : Weights := ![1,1,1,2,2,2]
def allOne : Weights := fun _ => 1

/-- Both reductions on the same cluster tree, with the toric edges and
the signs of the elliptic vertices distinguished. -/
theorem common_tree_charges :
    edgeCharges mixedWeights = ![0,0,1] ∧ edgeCharges allOne = ![2,2,0] ∧
    (∀ i, isElliptic (vertexCharges mixedWeights i)=false) ∧
    (∀ i, isElliptic (vertexCharges allOne i)=true → vertexCharges allOne i=(1,1,1)) ∧
    (∀ i, isElliptic (vertexCharges allOne i)=decide (i<2)) := by decide +kernel

/-- Every trivalent six-mark tree has a balanced weight choice without
a neutral edge. The two shapes are a star of cherries and a path. -/
theorem single_tree_escape :
    (allOne 0+allOne 1≠0 ∧ allOne 2+allOne 3≠0 ∧ allOne 4+allOne 5≠0) ∧
    (∃ w : Weights, ∑ i,w i=0 ∧ (∀ i,w i≠0) ∧ ∀ j, edgeCharges w j≠0) := by
  refine ⟨by decide +kernel,![1,2,2,1,2,1],?_⟩
  decide +kernel

/-- The three cyclic perfect matchings together with the common path
cover every projective weighting with at least four active marks. -/
def starCharges (k : Fin 3) (w : Weights) : Fin 4 → BranchTriple :=
  let v (i : Fin 3) := w (rowWord i)+w (colWord (i+k))
  let t (i : Fin 3) := (w (rowWord i),w (colWord (i+k)),-v i)
  ![t 0,t 1,t 2,(v 0,v 1,v 2)]

def active (w : Weights) : ℕ := ∑ i, if w i=0 then 0 else 1

def pureAndToric (w : Weights) (v : Fin 4 → BranchTriple) : Prop :=
  ((∀ i, v i≠(1,1,1)) ∨ (∀ i, v i≠(2,2,2))) ∧
  (∑ i, if isElliptic (v i) then (1:ℕ) else 0)+2 < active w
deriving Decidable

private theorem four_certificate :
    ∀ a b c d e f : ZMod 3, let w : Weights := ![a,b,c,d,e,f]
    (∑ i, w i)=0 → 4≤active w →
      pureAndToric w (vertexCharges w) ∨ ∃ k, pureAndToric w (starCharges k w) := by
  decide +kernel

theorem four_tree_coverage (w : Weights) (bal : (∑ i,w i)=0) (large : 4≤active w) :
    pureAndToric w (vertexCharges w) ∨ ∃ k, pureAndToric w (starCharges k w) := by
  have e : ![w 0,w 1,w 2,w 3,w 4,w 5]=w := by
    funext i
    fin_cases i <;> rfl
  simpa only [e] using four_certificate (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (e.symm ▸ bal) (e.symm ▸ large)

/-- Suitable split places avoid any prescribed finite product. -/
theorem fresh_split_prime (N : ℕ) (np : 0<N) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ ¬p∣N := by
  let m := 3*N
  have large : m^2+m+1≠1 := by
    have mp : 0 < m := by dsimp [m]; positivity
    omega
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd large
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := m
  have H : x^2+x+1=0 := by
    have e := (ZMod.natCast_eq_zero_iff (m^2+m+1) p).mpr pd
    push_cast at e
    exact e
  have xn : x≠0 := by
    intro e
    rw [e] at H
    simp at H
  have pn : ¬p∣N := by
    intro h
    exact xn ((ZMod.natCast_eq_zero_iff m p).mpr (dvd_mul_of_dvd_right h 3))
  have p3 : p≠3 := by
    intro e
    exact xn ((ZMod.natCast_eq_zero_iff m p).mpr
      (by rw [e]; exact dvd_mul_right 3 N))
  have x1 : x≠1 := by
    intro e
    rw [e] at H
    have h3 : (3:ZMod p)=0 := by linear_combination H
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp h3))
  have hx : x^3=1 := by linear_combination (x-1)*H
  have ord : orderOf x=3 := ((Nat.dvd_prime Nat.prime_three).mp
    (orderOf_dvd_of_pow_eq_one hx)).resolve_left (by
      intro e
      have q := pow_orderOf_eq_one x
      rw [e,pow_one] at q
      exact x1 q)
  have divides : 3∣p-1 := by
    rw [←ord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xn)
  exact ⟨p,hp,by have := hp.two_le; omega, pn⟩

#print axioms mark_contact
#print axioms perturb_contact
#print axioms unit_cube
#print axioms cube_contact
#print axioms base_nonzero
#print axioms base_norm_lt
#print axioms local_word_pair
#print axioms local_perturbed_pair
#print axioms mixed_depth_multiple
#print axioms monochrome_local_grid
#print axioms inverse_marks
#print axioms two_cover_depths
#print axioms two_cover_distinct_integer
#print axioms two_cover_exact_grid
#print axioms two_cover_distinct_grid
#print axioms neutral_tail_partition
#print axioms neutral_tail_rank
#print axioms common_tree_charges
#print axioms single_tree_escape
#print axioms four_tree_coverage
#print axioms fresh_split_prime

end OMA.SemiMagicCubes.WholeSquareShafarevichClusters
