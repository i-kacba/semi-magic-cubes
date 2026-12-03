import WholeSquareAffineMinorExact
import WholeSquareSplitBranchCredit

/-! Joint credit for the individual compatible residue blocks of both axes. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorBlocks

open ResearchClaims CompatibleGap WholeSquareMixedMinor Polynomial
open scoped BigOperators

noncomputable section

private abbrev Bi := Polynomial (Polynomial ℤ)
private abbrev con (z : ℤ) : Bi := C (C z)
private abbrev ev (x y : ℤ) : Bi →+* ℤ :=
  (evalRingHom y).comp (evalRingHom (C x))

private def label {T : Type} (z : Fin 3 → T) (i : Fin 3) : Fin 3 := by
  classical
  exact if z i=z 0 then 0 else if z i=z 1 then 1 else 2

private theorem label_value {T : Type} (z : Fin 3 → T) (i : Fin 3) :
    z (label z i)=z i := by
  classical
  unfold label
  split_ifs with h0 h1
  · exact h0.symm
  · exact h1.symm
  · fin_cases i <;> simp_all

private theorem label_eq {T : Type} (z : Fin 3 → T) (i k : Fin 3) :
    label z i=label z k ↔ z i=z k := by
  constructor
  · intro e
    rw [← label_value z i, ← label_value z k, e]
  · intro e
    classical
    simp only [label,e]

private def node (A : Fin 3 → ℤ) (r : Fin 3 → Fin 3) (i : Fin 3) : ℤ :=
  A i-A (r i)+(r i : ℕ)

private def masked (p n : ℕ) (X₀ : Bi) (r : Fin 3) : Bi :=
  (1-(X₀-con (r:ℕ))^(p-1))^(p^n)

private theorem mask_cast {p : ℕ} [hp : Fact p.Prime] (p₀ : 3 ≤ p) (n : ℕ)
    {x : ℤ} {s : Fin 3} (hx : (x:ZMod p)=((s:ℕ):ZMod p)) (r : Fin 3) :
    (((1-(x-(r:ℕ))^(p-1):ℤ)^(p^n):ℤ):ZMod (p^(n+1))) =
      if s=r then 1 else 0 := by
  let d : ℤ := 1-(x-(r:ℕ))^(p-1)
  let b : ℤ := if s=r then 1 else 0
  have inj : Function.Injective (fun i : Fin 3 => ((i:ℕ):ZMod p)) := by
    intro i j e
    apply Fin.ext
    exact (by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (i.isLt.trans_le p₀),
        Nat.mod_eq_of_lt (j.isLt.trans_le p₀)] at e
      exact e)
  have h : (d:ZMod p)=(b:ZMod p) := by
    simp only [d,b,Int.cast_sub,Int.cast_one,Int.cast_natCast,Int.cast_pow,hx]
    split_ifs with e
    · rw [e,sub_self,zero_pow (by omega : p-1≠0),sub_zero,Int.cast_one]
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (fun f => e (inj f))),
        sub_self,Int.cast_zero]
  have div : (p:ℤ) ∣ d-b :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.symm
  have power : (p:ℤ)^(n+1) ∣ d^(p^n)-b^(p^n) := by
    exact_mod_cast dvd_sub_pow_of_dvd_sub (p := p) (a := d) (b := b) (by exact_mod_cast div) n
  have eq := ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p^(n+1))).mpr (by
    rw [Nat.cast_pow]
    exact power)).symm
  change ((d^(p^n):ℤ):ZMod (p^(n+1))) = _
  rw [eq]
  dsimp only [b]
  split_ifs
  · simp
  · rw [zero_pow (pow_ne_zero n hp.out.ne_zero),Int.cast_zero]

private theorem interpolate_blocks {p : ℕ} [Fact p.Prime] (p₀ : 3 < p)
    {A B : Fin 3 → ℤ} {g : Grid ℤ} (cube : ∀ i j, g i j^3=A i+B j)
    (units : ∀ i j, ¬ (p:ℤ) ∣ g i j)
    (n : ℕ) :
    let rows := fun i j => (g i j:ZMod p)
    let cols := fun j i => (g i j:ZMod p)
    let a := node A (label rows)
    let b := node B (label cols)
    ∃ P : Bi, ∀ i j, ((p^(n+1):ℕ):ℤ) ∣ g i j-ev (a i) (b j) P := by
  let rows := fun i j => (g i j:ZMod p)
  let cols := fun j i => (g i j:ZMod p)
  let r := label rows
  let s := label cols
  let a := node A r
  let b := node B s
  let pick (r : Fin 3 → Fin 3) (k i : Fin 3) := if r i=k then i else k
  have pick_value {T : Type} (z : Fin 3 → T) (k i : Fin 3) :
      z (pick (label z) k i)=z k := by
    by_cases h : label z i=k
    · have e := label_value z i
      rw [h] at e
      simpa only [pick,h,if_true] using e.symm
    · simp [pick,h]
  have coord (i j : Fin 3) : (g i j:ZMod p)^3=(A i:ZMod p)+(B j:ZMod p) := by
    simpa only [Int.cast_pow,Int.cast_add] using
      congrArg (Int.cast : ℤ → ZMod p) (cube i j)
  have ac (i : Fin 3) : (a i:ZMod p)=((r i:ℕ):ZMod p) := by
    have eq : (g (r i) 0:ZMod p)=(g i 0:ZMod p) := congrFun (label_value rows i) 0
    have dif : (A (r i):ZMod p)=(A i:ZMod p) :=
      add_right_cancel ((coord (r i) 0).symm.trans ((congrArg (·^3) eq).trans (coord i 0)))
    simp only [a,node,Int.cast_add,Int.cast_sub,Int.cast_natCast,dif,sub_self,zero_add]
  have bc (j : Fin 3) : (b j:ZMod p)=((s j:ℕ):ZMod p) := by
    have eq : (g 0 (s j):ZMod p)=(g 0 j:ZMod p) := congrFun (label_value cols j) 0
    have dif : (B (s j):ZMod p)=(B j:ZMod p) :=
      add_left_cancel ((coord 0 (s j)).symm.trans ((congrArg (·^3) eq).trans (coord 0 j)))
    simp only [b,node,Int.cast_add,Int.cast_sub,Int.cast_natCast,dif,sub_self,zero_add]
  have blocks (k l : Fin 3) : ∃ Q : Bi, ∀ i j, r i=k → s j=l →
      ((p^(n+1):ℕ):ℤ) ∣ g i j-ev (a i) (b j) Q := by
    let u := pick r k
    let v := pick s l
    let offset : ℤ := A k+B l-(k:ℕ)-(l:ℕ)
    let aa (i : Fin 3) := A (u i)-A k+(k:ℕ)+offset
    let bb (j : Fin 3) := B (v j)-B l+(l:ℕ)
    let G : Grid ℤ := fun i j => g (u i) (v j)
    have cu (i j : Fin 3) : G i j^3=aa i+bb j := by
      dsimp [G,aa,bb,offset]
      linear_combination cube (u i) (v j)
    have eq (i j : Fin 3) : (G i j:ZMod p)=(g k l:ZMod p) :=
      (congrFun (pick_value rows k i) (v j)).trans (congrFun (pick_value cols l j) k)
    obtain ⟨P,hP⟩ := WholeSquareSplitBranchCredit.interpolation p₀.ne' aa bb G
      cu (fun i j => units (u i) (v j)) (fun i j i' j' _ _ => (eq i j).trans (eq i' j').symm) n
    refine ⟨P.comp (X+con offset),fun i j ri sj => ?_⟩
    have ui : u i=i := by simp [u,pick,ri]
    have vj : v j=j := by simp [v,pick,sj]
    have ai : aa i=a i+offset := by simp [aa,ui,a,node,ri]
    have bj : bb j=b j := by simp [bb,vj,b,node,sj]
    have value : ev (a i) (b j) (P.comp (X+con offset)) = ev (a i+offset) (b j) P := by
      simp [ev,eval_comp]
    rw [Nat.cast_pow,value,←ai,←bj]
    have h := hP i j
    change (p:ℤ)^(n+1) ∣ g (u i) (v j)-ev (aa i) (bb j) P at h
    simpa only [ui,vj] using h
  choose Q hQ using blocks
  let P : Bi := ∑ k : Fin 3, ∑ l : Fin 3, masked p n X k*masked p n (C X) l*Q k l
  refine ⟨P,fun i j => ?_⟩
  let N := p^(n+1)
  let red : Bi →+* ZMod N := (Int.castRingHom (ZMod N)).comp (ev (a i) (b j))
  have ma (k : Fin 3) : red (masked p n X k) = if r i=k then 1 else 0 := by
    change (↑(ev (a i) (b j) (masked p n X k)):ZMod N) = _
    have e : ev (a i) (b j) (masked p n X k) = (1-(a i-(k:ℕ))^(p-1))^(p^n) := by
      simp [ev,masked]
    rw [e]
    exact mask_cast (by omega) n (ac i) k
  have mb (l : Fin 3) : red (masked p n (C X) l) = if s j=l then 1 else 0 := by
    change (↑(ev (a i) (b j) (masked p n (C X) l)):ZMod N) = _
    have e : ev (a i) (b j) (masked p n (C X) l) = (1-(b j-(l:ℕ))^(p-1))^(p^n) := by
      simp [ev,masked]
    rw [e]
    exact mask_cast (by omega) n (bc j) l
  have eval : red P=red (Q (r i) (s j)) := by
    simp [P,map_sum,map_mul,ma,mb,ite_mul,mul_ite]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp
  change red P=(g i j:ZMod N)
  rw [eval]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mpr (hQ _ _ i j rfl rfl)

/-- Sum of exact valuations of a cube axis, counted only within ordinary
root residue classes of parallel lines. -/
def axisCredit {T : Type} (p : ℕ) (A : Fin 3 → ℤ) (z : Fin 3 → T) : ℕ := by
  classical
  exact (if z 1=z 0 then padicValInt p (A 1-A 0) else 0) +
    (if z 2=z 0 then padicValInt p (A 2-A 0) else 0) +
    (if z 2=z 1 then padicValInt p (A 2-A 1) else 0)

private theorem axis_div {T : Type} (p : ℕ) (A : Fin 3 → ℤ) (z : Fin 3 → T) :
    (p:ℤ)^axisCredit p A z ∣ vdm (node A (label z)) := by
  classical
  have one (i k : Fin 3) :
      (p:ℤ)^(if z i=z k then padicValInt p (A i-A k) else 0) ∣
        node A (label z) i-node A (label z) k := by
    by_cases e : z i=z k
    · have h := (label_eq z i k).mpr e
      have diff : node A (label z) i-node A (label z) k=A i-A k := by
        unfold node
        rw [h]
        ring
      rw [if_pos e,diff]
      exact padicValInt_dvd _
    · simp [e]
  unfold axisCredit vdm
  rw [pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (one 1 0) (one 2 0)) (one 2 1)

def gridCredit (p : ℕ) (g : Grid ℤ) : ℕ :=
  axisCredit p (fun i => g i 0^3) (fun i j => (g i j:ZMod p)) +
    axisCredit p (fun j => g 0 j^3) (fun j i => (g i j:ZMod p))

theorem credit_dvd_gap_product (p : ℕ) (g : Grid ℤ) :
    (p:ℤ)^gridCredit p g ∣ SixGaps.gapProduct g := by
  classical
  have d {T : Type} (A : Fin 3 → ℤ) (z : Fin 3 → T) :
      (p:ℤ)^axisCredit p A z ∣ vdm A := by
    have step (i k : Fin 3) :
        (p:ℤ)^(if z i=z k then padicValInt p (A i-A k) else 0) ∣ A i-A k := by
      split_ifs
      · exact padicValInt_dvd _
      · exact one_dvd _
    unfold axisCredit vdm
    rw [pow_add,pow_add]
    exact mul_dvd_mul (mul_dvd_mul (step 1 0) (step 2 0)) (step 2 1)
  rw [gridCredit,pow_add,←WholeSquareAffineMinorExact.cube_spacings]
  exact mul_dvd_mul (d _ _) (d _ _)

/-- Partial row and column credits can be used together. Compatibility can
fail on other pairs at the same prime. -/
theorem block_credit {p : ℕ} (hp : p.Prime) (p₀ : 3 < p)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (units : ∀ i j, ¬ (p:ℤ) ∣ g i j) :
    (p:ℤ)^gridCredit p g ∣ minor g := by
  let _ : Fact p.Prime := ⟨hp⟩
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3-g 0 0^3
  let rows := fun i j => (g i j:ZMod p)
  let cols := fun j i => (g i j:ZMod p)
  let n := axisCredit p A rows + axisCredit p B cols
  have n_eq : gridCredit p g=n := by
    classical
    simp only [gridCredit,n,A,B,rows,cols,axisCredit,sub_sub_sub_cancel_right]
  rw [n_eq]
  have cube (i j : Fin 3) : g i j^3=A i+B j := by dsimp [A,B]; linarith only [hg i j]
  obtain ⟨P,hP⟩ := interpolate_blocks p₀ cube units n
  let a := node A (label rows)
  let b := node B (label cols)
  let F : Grid ℤ := fun i j => ev (a i) (b j) P
  have mod : (p:ℤ)^n ∣ minor g-minor F := by
    have hh := WholeSquareThreeMixed.minor_congr (N := p^n) (g := g) (f := F) (fun i j => by
      rw [Nat.cast_pow]
      have h := hP i j
      rw [Nat.cast_pow] at h
      exact (pow_dvd_pow _ (Nat.le_succ n)).trans h)
    exact_mod_cast hh
  have d : (p:ℤ)^n ∣ vdm a * vdm b := by
    rw [show n = axisCredit p A rows + axisCredit p B cols from rfl,pow_add]
    exact mul_dvd_mul (axis_div p A rows) (axis_div p B cols)
  have pol : (p:ℤ)^n ∣ minor F := d.trans (WholeSquareThreeMixed.polynomial_minor P a b)
  simpa only [sub_add_cancel] using dvd_add mod pol

theorem aligned_edge_valuation {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {x y : ℤ}
    (unit : ¬ (p:ℤ) ∣ x) (eq : (p:ℤ) ∣ x-y) :
    padicValInt p (x^3-y^3)=padicValInt p (x-y) := by
  by_cases same : x=y
  · simp [same]
  have hu := q_not_dvd_of_congr hp3 unit (dvd_sub_comm.mp eq)
  have ne : q x y ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero _)
  rw [←sub_mul_q, padicValInt.mul (sub_ne_zero.mpr same) ne,
    padicValInt.eq_zero_of_not_dvd hu,add_zero]

#print axioms block_credit
#print axioms credit_dvd_gap_product
#print axioms aligned_edge_valuation

private def control : Grid ℤ := ![![1,1,2],![1,1,2],![2,2,4]]

/-- At the residue level, a parallel pair on each axis may agree even
when each axis also has a branch conflict. -/
theorem two_conflicting_axes :
    (∀ i j : Fin 3, (control i j:ZMod 7)^3=1) ∧
    (∀ j : Fin 3, (control 0 j:ZMod 7)=(control 1 j:ZMod 7)) ∧
    (∀ i : Fin 3, (control i 0:ZMod 7)=(control i 1:ZMod 7)) ∧
    (control 0 0:ZMod 7)≠(control 2 0:ZMod 7) ∧
    (control 0 0:ZMod 7)≠(control 0 2:ZMod 7) := by decide +kernel

#print axioms two_conflicting_axes

end
end OMA.SemiMagicCubes.WholeSquareAffineMinorBlocks
