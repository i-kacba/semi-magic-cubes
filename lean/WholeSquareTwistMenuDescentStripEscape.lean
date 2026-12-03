import WholeSquareTwistCouplingBounds

/-! Fixed crossed strip classes allow escape from every finite same-axis
menu when the ninth cube equation is removed. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip

open ResearchClaims WholeSquareTwistCouplingBounds
open WholeSquareProjectiveUniform (tr ShiftFiniteness)

private theorem avoid_menu (F : WholeSquareTwistCouplingEscape.FaltingsInput)
    {h a b : ℚ} (hp : 0 < h) (ap : 0 < a) (bp : 0 < b)
    {W E T : Set ℚ} (infinite : W.Infinite)
    (valid : ∀ x ∈ W, WholeSquareTwistCouplingEscape.Strip h x)
    (ef : E.Finite) (ft : T.Finite) (nz : ∀ c ∈ T, c ≠ 0) :
    ∃ x ∈ W, x ∉ E ∧
      ∀ c ∈ T, ¬ raw c (x^3-a^3) ∧ ¬ raw c (x^3-b^3) := by
  let bad (a : ℚ) := ⋃ c ∈ T,
    {x : ℚ | WholeSquareTwistCouplingEscape.Strip h x ∧ ∃ q : ℚ, x^3-a^3=c*q^3}
  have fin (a : ℚ) (p : 0<a) : (bad a).Finite :=
    ft.biUnion (fun c hc => WholeSquareTwistCouplingEscape.fixed_raw_finite F hp p (nz c hc))
  have bf := ((fin a ap).union (fin b bp)).union ef
  obtain ⟨x,hx,off⟩ : ∃ x ∈ W, x ∉ (bad a ∪ bad b) ∪ E := by
    by_contra! subset
    exact infinite (bf.subset subset)
  refine ⟨x,hx,fun h => off (Or.inr h),?_⟩
  intro c hc
  constructor
  · rintro ⟨q,_,eq⟩
    exact off (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨c,hc,valid x hx,q,eq⟩)))
  · rintro ⟨q,_,eq⟩
    exact off (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨c,hc,valid x hx,q,eq⟩)))

private theorem reverse_raw {g : Grid ℚ} {u : ℚ} {j l : Fin 3}
    (h : raw u (gap j l g)) : raw u (gap l j g) := by
  obtain ⟨v,vn,e⟩ := h
  refine ⟨-v,neg_ne_zero.mpr vn,?_⟩
  unfold gap at e ⊢
  linear_combination -e

private theorem escape_two_gaps {g : Grid ℚ} {T : Set ℚ} (nz : ∀ c ∈ T, c ≠ 0)
    (avoid : ∀ c ∈ T, ¬ raw c (gap 0 2 g) ∧ ¬ raw c (gap 1 2 g)) :
    ¬ paired T g := by
  rintro ⟨c,hc,d,hd,neq,j,l,m,cl,dm⟩
  have jn (u : ℚ) (un : u≠0) (k : Fin 3) (mem : raw u (gap j k g)) : j≠k := by
    rintro rfl
    obtain ⟨v,vn,e⟩ := mem
    have ne := mul_ne_zero un (pow_ne_zero 3 vn)
    exact ne (by simpa only [gap,sub_self] using e.symm)
  have different : l≠m := by
    rintro rfl
    obtain ⟨q,qn,e⟩ := cl
    obtain ⟨r,_,f⟩ := dm
    refine neq ⟨r/q,?_⟩
    field_simp [qn]
    linear_combination e.symm.trans f
  have outgap : ∀ j l : Fin 3, j≠l → j=2 ∨ l=2 →
      (j,l)=(0,2) ∨ (j,l)=(1,2) ∨ (j,l)=(2,0) ∨ (j,l)=(2,1) := by
    decide +kernel
  have out (u : ℚ) (hu : u ∈ T) (j l : Fin 3) (distinct : j≠l) (endpt : j=2 ∨ l=2)
      (mem : raw u (gap j l g)) : False := by
    rcases outgap j l distinct endpt with h | h | h | h
    · rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2] at mem
      exact (avoid u hu).1 mem
    · rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2] at mem
      exact (avoid u hu).2 mem
    · rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2] at mem
      exact (avoid u hu).1 (reverse_raw mem)
    · rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2] at mem
      exact (avoid u hu).2 (reverse_raw mem)
  have comb : ∀ j l m : Fin 3, j≠l → j≠m → l≠m → (j=2 ∨ l=2) ∨ (j=2 ∨ m=2) := by
    intro i p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;> decide +kernel
  have jl := jn c (nz c hc) l cl
  have jm := jn d (nz d hd) m dm
  rcases comb j l m jl jm different with left | right
  · exact out c hc j l jl left cl
  · exact out d hd j m jm right dm

/-- The zero is a placeholder for the only unmarked root. -/
def eightRoots (X Y Z W : ℚ) : Grid ℚ :=
  ![![1,10,Z],![9,12,W],![X,Y,0]]

theorem crossed_seed_inequivalent : Inequivalent (999:ℚ) 728 := by
  rintro ⟨u,h⟩
  have eq : (999:ℚ)/728=u^3 := (div_eq_iff (by norm_num : (728:ℚ)≠0)).mpr
    (by simpa only [mul_comm] using h)
  have n := congrArg Rat.num eq
  rw [Rat.num_pow,show ((999:ℚ)/728).num=999 by decide +kernel] at n
  have cube : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have lo : 9<u.num := cube.lt_iff_lt.mp (by rw [← n]; norm_num)
  have hi : u.num<10 := cube.lt_iff_lt.mp (by rw [← n]; norm_num)
  omega

/-- Once the two crossed elliptic strips have infinitely many points in
the indicated intervals, every finite menu misses a same-axis pair on
some eight-cube array. The omitted value is positive, distinct and a
noncube, while the two fixed crossed gaps are 999 and 728. -/
theorem crossed_eight_escapes_menu (F : WholeSquareTwistCouplingEscape.FaltingsInput)
    (S : ShiftFiniteness) {U V T : Set ℚ}
    (ui : U.Infinite) (vi : V.Infinite)
    (ua : ∀ X ∈ U, 12 < X ∧ X < 20 ∧ WholeSquareTwistCouplingEscape.Strip 999 X)
    (va : ∀ Z ∈ V, 22 < Z ∧ Z < 30 ∧ WholeSquareTwistCouplingEscape.Strip 728 Z)
    (ft : T.Finite) (nz : ∀ c ∈ T, c≠0) :
    ∃ X Y Z W : ℚ,
      12 < X ∧ X < Y ∧ Y < Z ∧ Z < W ∧ W < 31 ∧ W^3 < X^3+Z^3-1 ∧
      Y^3=X^3+999 ∧ W^3=Z^3+728 ∧
      (¬ ∃ z : ℚ, z^3=X^3+Z^3-1) ∧
      ¬ paired T (eightRoots X Y Z W) ∧ ¬ paired T (tr (eightRoots X Y Z W)) := by
  obtain ⟨X,hX,_,vx⟩ := avoid_menu F (by norm_num : (0:ℚ)<999) (by norm_num : (0:ℚ)<1)
    (by norm_num : (0:ℚ)<9) (E:=∅) ui (fun x hx => (ua x hx).2.2) Set.finite_empty ft nz
  have Xp := (ua X hX).1
  have Xh := (ua X hX).2.1
  obtain ⟨Y,hy⟩ := (ua X hX).2.2
  have ff := WholeSquareTwistCouplingEscape.full_completions_finite S (show 9 < X by linarith only [Xp])
  obtain ⟨Z,hZ,nocomp,vz⟩ := avoid_menu F (by norm_num : (0:ℚ)<728) (by norm_num : (0:ℚ)<1)
    (by norm_num : (0:ℚ)<10) vi (fun x hx => (va x hx).2.2) ff ft nz
  obtain ⟨W,hw⟩ := (va Z hZ).2.2
  have no : ¬ ∃ z : ℚ, z^3=X^3+Z^3-1 :=
    fun h => nocomp ⟨(va Z hZ).2.2,h⟩
  have cube : StrictMono (fun u : ℚ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have XY : X < Y := cube.lt_iff_lt.mp (by linarith only [hy])
  have ZW : Z < W := cube.lt_iff_lt.mp (by linarith only [hw])
  have YZ : Y < Z := cube.lt_iff_lt.mp (by
    have hi := cube Xh
    have lo := cube (va Z hZ).1
    norm_num at hi lo
    linarith only [hi,lo,hy])
  have ninth : W^3 < X^3+Z^3-1 := by
    have big := cube Xp
    norm_num at big
    linarith only [hw,big]
  have whi : W < 31 := cube.lt_iff_lt.mp (by
    have hi := cube (va Z hZ).2.1
    norm_num at hi ⊢
    linarith only [hi,hw])
  refine ⟨X,Y,Z,W,Xp,XY,YZ,ZW,whi,ninth,hy,hw,no,
    escape_two_gaps nz (g:=eightRoots X Y Z W) ?_,
    escape_two_gaps nz (g:=tr (eightRoots X Y Z W)) ?_⟩
  · intro c hc
    exact vz c hc
  · intro c hc
    exact vx c hc

#print axioms crossed_eight_escapes_menu
#print axioms crossed_seed_inequivalent

end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip
