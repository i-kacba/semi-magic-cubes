import WholeSquareTwistCouplingProducts
import CubeProgressions

/-! The equal axial-product case. The geometric input is stated at the level
of six elliptic readings; the exceptional positive rectangle is eliminated here. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedAxisOrbits

open ResearchClaims (Grid)
open WholeSquareProjectiveUniform (normalized tr tr_normalized ShiftFiniteness normalize normalize_mem normalize_inj)
open WholeSquareTwistCouplingProducts (axis prodGap axis_data mixed mixed_finite CrossFiniteness DiagonalCover)
open WholeSquareTwistCouplingBounds (raw gap Inequivalent)
open WholeSquareTwistCouplingEscape (supported)
open WholeSquarePrimitiveFiniteness (candidates)

def line (g : Grid ℚ) (i : Fin 3) := axis g*(g i 2/g i 1)^3
def corner (g : Grid ℚ) (i j : Fin 3) := g 1 1*g i j/(g i 1*g 1 j)

theorem line_data {g : Grid ℚ} (hg : g∈normalized) (i : Fin 3) :
    0<line g i ∧ line g i<1 ∧
    1-line g i=(1-axis g)*(g i 0/g i 1)^3 := by
  obtain ⟨ta,tb,_,h⟩ := axis_data hg
  have nz := (hg.1.2.1 i 1).ne'
  have eq : 1-line g i=(1-axis g)*(g i 0/g i 1)^3 := by
    unfold line; field_simp [nz]; linear_combination -(h i)
  have p := hg.1.2.1 i
  have pos := mul_pos (sub_pos.mpr tb) (pow_pos (div_pos (p 0) (p 1)) 3)
  exact ⟨mul_pos ta (pow_pos (div_pos (p 2) (p 1)) 3),by linarith,eq⟩

def anchoredRoot (g : Grid ℚ) (i j : Fin 3) := g 0 0*g i j/(g i 0*g 0 j)

theorem anchored_complement {g : Grid ℚ} (hg : g∈normalized) (i j : Fin 3) :
    1-anchoredRoot g i j^3=((g i 0)^3-(g 0 0)^3)*((g 0 j)^3-(g 0 0)^3)/
      ((g i 0)^3*(g 0 j)^3) := by
  dsimp [anchoredRoot]
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  field_simp [nz]
  linear_combination -(g 0 0)^3*hg.1.2.2.2.2 i j

theorem matched_direction {g : Grid ℚ} (hg : g∈normalized) :
    (1-anchoredRoot g 1 2^3)*line g 0=1-anchoredRoot g 1 1^3 ∧
    line g 0^2*anchoredRoot g 1 2^3*anchoredRoot g 2 2^3=
      line g 1*line g 2*anchoredRoot g 1 1^3*anchoredRoot g 2 1^3 := by
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  have gn := (sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
    (hg.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))).ne'
  constructor
  · rw [anchored_complement hg,anchored_complement hg]
    dsimp [line,axis,gap]
    field_simp [nz,gn]
  · dsimp [line,anchoredRoot]
    field_simp [nz]

#print axioms anchored_complement
#print axioms matched_direction

theorem elliptic_read {g : Grid ℚ} (hg : g∈normalized) (i : Fin 3) {d : ℚ}
    (hd : raw d (prodGap g)) : ∃ w : ℚ, line g i*(1-line g i)=d*w^3 := by
  obtain ⟨u,_,hu⟩ := hd
  have gp : 0<gap 0 2 g := sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
    (hg.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have eq := (axis_data hg).2.2.1
  rw [hu] at eq
  refine ⟨u/gap 0 2 g*(g i 0/g i 1)*(g i 2/g i 1),?_⟩
  rw [(line_data hg i).2.2]
  unfold line
  calc
    _ = axis g*(1-axis g)*((g i 0/g i 1)*(g i 2/g i 1))^3 := by ring
    _ = _ := by rw [eq]; ring

theorem cross_reads {g : Grid ℚ} (hg : g∈normalized) (i : Fin 3) :
    corner g i 2^3*line g 1=line g i ∧
    corner g i 0^3*(1-line g 1)=1-line g i := by
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  constructor
  · dsimp [corner,line]; field_simp [nz]
  · rw [(line_data hg 1).2.2,(line_data hg i).2.2]
    dsimp [corner]; field_simp [nz]

theorem corner_transpose (g : Grid ℚ) (i j : Fin 3) : corner (tr g) j i=corner g i j := by
  dsimp [corner,tr]; rw [mul_comm (g 1 j)]

theorem line_injective {g : Grid ℚ} (hg : g∈normalized) : Function.Injective (line g) := by
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  intro i k eq
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  have e := mono.injective (mul_left_cancel₀ (axis_data hg).1.ne' eq)
  have f := (div_eq_div_iff (nz i 1) (nz k 1)).1 e
  have f3 := congrArg (fun x : ℚ => x^3) f
  simp only [mul_pow] at f3
  have shift (i : Fin 3) : g i 2^3-g i 1^3=g 0 2^3-g 0 1^3 := by
    linear_combination hg.1.2.2.2.2 i 2 - hg.1.2.2.2.2 i 1
  have h := show (g 0 2^3-g 0 1^3)*(g k 1^3-g i 1^3)=0 by
    linear_combination f3 - (g k 1)^3*shift i + (g i 1)^3*shift k
  have pos := mono (hg.1.2.2.1 0 (show (1:Fin 3)<2 by decide))
  exact (hg.1.2.2.2.1 1).injective (mono.injective (sub_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left (sub_pos.mpr pos).ne'))).symm

theorem line_shift {g : Grid ℚ} (hg : g∈normalized) (i : Fin 3) :
    line g i=axis g+axis g*(g 0 2^3-g 0 1^3)/g i 1^3 := by
  have shift : g i 2^3-g i 1^3=g 0 2^3-g 0 1^3 := by
    linear_combination hg.1.2.2.2.2 i 2 - hg.1.2.2.2.2 i 1
  unfold line
  field_simp [(hg.1.2.1 i 1).ne']
  linear_combination axis g*shift

theorem line_decreases {g : Grid ℚ} (hg : g∈normalized) : StrictAnti (line g) := by
  intro i j ij
  rw [line_shift hg i,line_shift hg j]
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have num := mul_pos (axis_data hg).1 (sub_pos.mpr (mono (hg.1.2.2.1 0 (show (1:Fin 3)<2 by decide))))
  have frac := div_lt_div_of_pos_left num (pow_pos (hg.1.2.1 i 1) 3) (mono (hg.1.2.2.2.1 1 ij))
  linarith only [frac]

def form (t : ℚ) : Fin 3 → ℚ := ![1-t,1,t]

theorem form_read {g : Grid ℚ} (hg : g∈normalized) (i j : Fin 3) :
    form (line g i) j = form (axis g) j*(g i j/g i 1)^3 := by
  fin_cases j
  · exact (line_data hg i).2.2
  · simp [form,(hg.1.2.1 i 1).ne']
  · rfl

theorem rectangle_identity {g : Grid ℚ} (hg : g∈normalized) (i k j l : Fin 3) :
    (form (line g i) j*form (line g k) l)/(form (line g i) l*form (line g k) j)=
    (g i j*g k l/(g i l*g k j))^3 := by
  simp only [form_read hg]
  have w (j : Fin 3) : form (axis g) j≠0 := by
    fin_cases j
    · exact (sub_pos.mpr (axis_data hg).2.1).ne'
    · exact one_ne_zero
    · exact (axis_data hg).1.ne'
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  field_simp [w,nz]

#print axioms line_shift
#print axioms line_decreases
#print axioms form_read
#print axioms rectangle_identity

/-- The subgrid count for one balanced divisor class. An omitted index
specifies the two physical lines in a rectangle. -/
private def hit (p : Fin 3 → Bool) (i : Fin 3) := if p i then 1 else 0
private def size (p : Fin 3 → Bool) := hit p 0+hit p 1+hit p 2
def balanced (r c : Fin 3 → Bool) := ∀ i j,
  (size r-hit r i)+(size c-hit c j)≠1

theorem group_size : ∀ r c : Fin 3 → Bool, size r≤2 → size c≤2 →
    0<size r+size c → balanced r c → size r=2 ∧ size c=2 := by
  intro r c
  have tab : ∀ a b c d e f : Bool, let r : Fin 3 → Bool := ![a,b,c]; let s : Fin 3 → Bool := ![d,e,f];
      size r≤2 → size s≤2 → 0<size r+size s → balanced r s → size r=2 ∧ size s=2 := by
    unfold balanced
    decide +kernel
  have arr (r : Fin 3 → Bool) : ![r 0,r 1,r 2] = r := by funext i; fin_cases i <;> rfl
  simpa only [arr] using tab (r 0) (r 1) (r 2) (c 0) (c 1) (c 2)

theorem oriented_edge {i j k l : Fin 3} (ij : i≠j) (kl : k≠l)
    (e : ∀ x : Fin 3, (if x=i then (1:ℤ) else 0)-(if x=j then 1 else 0)=
        (if x=k then 1 else 0)-(if x=l then 1 else 0)) : i=k ∧ j=l := by
  revert i j k l
  decide +kernel

theorem fixed_middle (i : Fin 3) (e : i.val=2-i.val) : i=1 := by omega

def exceptional (r c : Fin 3 → ℚ) := r 0=c 0 ∧ r 2=c 2 ∧ r 0+r 2=1

theorem cube_corner_obstruction {r0 r1 r2 c1 c2 x y : ℚ}
    (distinct : r0≠r2) (xn : x≠0) (yn : y≠0)
    (xr : x^3*r1=r0) (xc : x^3*(1-c1)=1-c2)
    (yr : y^3*r1=r2) (yc : y^3*c1=c2)
    (agree : r2=c2) (sum : r0+r2=1) : False := by
  have e : r1=1-c1 := mul_left_cancel₀ (pow_ne_zero 3 xn) (by rw [xr,xc,←agree]; linarith)
  have f : r1=c1 := mul_left_cancel₀ (pow_ne_zero 3 yn) (by rw [yr,yc,agree])
  have half : r1=1/2 := by linarith
  rw [half] at xr yr
  have ap : x^3+y^3=2*(1:ℚ)^3 := by linarith
  rcases CubeProgressions.rational_cube_progression.mp ap with ⟨h,k⟩|⟨bad,_⟩
  · rw [h] at xr; rw [←k] at yr; exact distinct (by linarith)
  · norm_num at bad

theorem euler_excludes {g : Grid ℚ} (hg : g∈normalized) :
    ¬exceptional (line g) (line (tr g)) := by
  rintro ⟨a,b,sum⟩
  obtain ⟨r,_⟩ := cross_reads hg 0
  obtain ⟨s,_⟩ := cross_reads hg 2
  obtain ⟨v,u⟩ := cross_reads (tr_normalized hg) 2
  rw [corner_transpose] at v u
  have n (i j : Fin 3) : corner g i j≠0 := by
    have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
    exact div_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))
  exact cube_corner_obstruction ((line_injective hg).ne (by decide : (0:Fin 3)≠2))
    (n 0 2) (n 2 2) r u s v b sum

def label (high : Bool) (i : Fin 3) : Fin 3 := if high then i else 2-i

private theorem flip_mid : ∀ i : Fin 3, label true i=label false i → i=1 := by
  decide +kernel

/-- Sorted, distinct values in a positive six-element anharmonic orbit
give at most one high member and one low member on each axis. -/
def sortedBits (r h : Fin 3 → Bool) := ∀ i j, i<j → r i=true → r j=true →
  h i=true ∧ h j=false

private theorem axis_bits (r h : Fin 3 → Bool) (ord : sortedBits r h) :
    size r≤2 ∧ (size r=2 → (∃ i, r i=true ∧ h i=true) ∧ (∃ i, r i=true ∧ h i=false)) := by
  have tab : ∀ a b c d e f : Bool, let r : Fin 3 → Bool := ![a,b,c]; let h : Fin 3 → Bool := ![d,e,f];
      sortedBits r h → size r≤2 ∧ (size r=2 →
      (∃ i, r i=true ∧ h i=true) ∧ (∃ i, r i=true ∧ h i=false)) := by
    unfold sortedBits
    decide +kernel
  have arr (r : Fin 3 → Bool) : ![r 0,r 1,r 2]=r := by funext i; fin_cases i <;> rfl
  have result := tab (r 0) (r 1) (r 2) (h 0) (h 1) (h 2)
  simp only [arr] at result
  exact result ord

private theorem outside (r : Fin 3 → Bool) (sz : size r=2) : ∃ k, r k=false := by
  by_contra! h
  have allOn (i : Fin 3) : r i=true := by simpa using h i
  simp [size,hit,allOn] at sz

/-- Divisors of the terms belonging to one maximal multiplier and
translate modulo the three flexes, on an elliptic line in Mordell–Lang. -/
def moving (R C : Fin 3 → ℚ) := ∃ (T : ℚ) (r c hr hc : Fin 3 → Bool),
  0<size r+size c ∧ balanced r c ∧ sortedBits r hr ∧ sortedBits c hc ∧
  (∀ i, r i=true → R i=if hr i then T else 1-T) ∧
  (∀ j, c j=true → C j=if hc j then T else 1-T) ∧
  ∀ i k j l, r i=true → r k=false → c j=true → c l=false → label (hr i) l=label (hc j) k

theorem moving_forces_exception {R C : Fin 3 → ℚ} (p : moving R C) : exceptional R C := by
  obtain ⟨T,r,c,hr,hc,nonempty,bal,ordR,ordC,readR,readC,edge⟩ := p
  obtain ⟨rr,rs⟩ := axis_bits r hr ordR
  obtain ⟨cc,cs⟩ := axis_bits c hc ordC
  obtain ⟨sr,sc⟩ := group_size r c rr cc nonempty bal
  obtain ⟨⟨ri,riOn,rhi⟩,⟨rj,rjOn,rlo⟩⟩ := rs sr
  obtain ⟨⟨ci,ciOn,chi⟩,⟨cj,cjOn,clo⟩⟩ := cs sc
  obtain ⟨k,koff⟩ := outside r sr
  obtain ⟨l,loff⟩ := outside c sc
  have kmid (k' : Fin 3) (off : r k'=false) : k'=1 := by
    apply flip_mid
    simpa only [chi,clo] using (edge ri k' ci l riOn off ciOn loff).symm.trans
      (edge ri k' cj l riOn off cjOn loff)
  have lmid (l' : Fin 3) (off : c l'=false) : l'=1 := by
    apply flip_mid
    simpa only [rhi,rlo] using (edge ri k ci l' riOn koff ciOn off).trans
      (edge rj k ci l' rjOn koff ciOn off).symm
  have onEnd (r : Fin 3 → Bool) (m : ∀ k, r k=false → k=1) (k : Fin 3) (ne : k≠1) : r k=true := by
    cases e : r k with
    | false => exact (ne (m k e)).elim
    | true => rfl
  have r0 := onEnd r kmid 0 (by decide)
  have r2 := onEnd r kmid 2 (by decide)
  have c0 := onEnd c lmid 0 (by decide)
  have c2 := onEnd c lmid 2 (by decide)
  obtain ⟨hr0,hr2⟩ := ordR 0 2 (by decide) r0 r2
  obtain ⟨hc0,hc2⟩ := ordC 0 2 (by decide) c0 c2
  unfold exceptional
  simp only [readR 0 r0,readR 2 r2,readC 0 c0,readC 2 c2,hr0,hr2,hc0,hc2,if_true,
    Bool.false_eq_true,if_false,true_and]
  ring

/-- The only geometric input on the common elliptic twist. The packet
alternative comes from Mordell–Lang and splitting each four-term divisor. -/
def CommonReadCover := ∀ d : ℚ, d≠0 → ∃ M : Set (Fin 3 → ℚ), M.Finite ∧
  ∀ g∈normalized, raw d (prodGap g) → raw d (prodGap (tr g)) →
    line g∈M ∨ moving (line g) (line (tr g))

theorem fixed_read {g h : Grid ℚ} (hg : g∈normalized) (hh : h∈normalized)
    (eq : line g=line h) : mixed g=mixed h := by
  have cube (g : Grid ℚ) (hg : g∈normalized) (i : Fin 3) :
      mixed g i^3*(1-line g i)=1-line g 0 := by
    rw [(line_data hg _).2.2,(line_data hg _).2.2]
    dsimp [mixed]; field_simp [fun i j => (hg.1.2.1 i j).ne']
  funext i
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  apply mul_right_cancel₀ (sub_pos.mpr (line_data hh i).2.1).ne'
  rw [←eq,cube g hg i,eq,←cube h hh i]

theorem common_layer (C : CommonReadCover) (F : CrossFiniteness) (sh : ShiftFiniteness)
    {d : ℚ} (dn : d≠0) :
    {g ∈ normalized | raw d (prodGap g) ∧ raw d (prodGap (tr g))}.Finite := by
  obtain ⟨M,fin,cover⟩ := C d dn
  have one (r : Fin 3 → ℚ) : {g∈normalized | line g=r}.Finite := by
    by_cases h : ∃ g∈normalized, line g=r
    · obtain ⟨g,hg,e⟩ := h
      apply (mixed_finite F sh (mixed g)).subset
      rintro y ⟨hy,f⟩
      exact ⟨hy,fixed_read hy hg (f.trans e.symm)⟩
    · apply Set.finite_empty.subset
      rintro g ⟨hg,e⟩
      exact h ⟨g,hg,e⟩
  apply (fin.biUnion fun r _ => one r).subset
  rintro g ⟨hg,hr,hc⟩
  exact Set.mem_iUnion₂.mpr ⟨line g,(cover g hg hr hc).resolve_right (fun p => euler_excludes hg (moving_forces_exception p)),hg,rfl⟩

theorem supported_axes (C : CommonReadCover) (D : DiagonalCover) (F : CrossFiniteness)
    (sh : ShiftFiniteness) (S : Finset ℕ) :
    {g ∈ normalized | supported S (prodGap g) ∧ supported S (prodGap (tr g))}.Finite := by
  obtain ⟨T,ft,menu⟩ := WholeSquareTwistCouplingProducts.finite_classes S
  let T' := {d ∈ T | d≠0}
  have ft' : T'.Finite := ft.subset (fun _ h => h.1)
  apply ((WholeSquareTwistCouplingProducts.finite_distinct_products D F sh S).union
    (ft'.biUnion fun d h => common_layer C F sh h.2)).subset
  rintro g ⟨hg,hr,hc⟩
  by_cases ne : Inequivalent (prodGap g) (prodGap (tr g))
  · exact Or.inl ⟨hg,hr,hc,ne⟩
  · obtain ⟨t,eq⟩ := Classical.not_not.mp ne
    have nz (g : Grid ℚ) (h : g∈normalized) : prodGap g≠0 := by
      obtain ⟨a,b,eq,_⟩ := axis_data h
      intro z; rw [z,zero_div] at eq
      exact (mul_pos a (sub_pos.mpr b)).ne' eq
    obtain ⟨d,hd,u,un,eu⟩ := menu _ (nz _ (tr_normalized hg)) hc
    have dn : d≠0 := by intro w; simp [w] at eu; exact nz _ (tr_normalized hg) eu
    have tn : t≠0 := by intro w; rw [w] at eq; simp at eq; exact nz _ hg eq
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨d,⟨hd,dn⟩,by
      exact ⟨hg,⟨u*t,mul_ne_zero un tn,by rw [eq,eu]; ring⟩,u,un,eu⟩⟩)

theorem support_overlap {H V : ℚ} (hn : H≠0) (vn : V≠0) (S : Finset ℕ)
    (rel : supported S (V/H))
    (overlap : ∀ p : ℕ, p.Prime → p∉S → padicValRat p H%3=0 ∨ padicValRat p V%3=0) :
    supported S H ∧ supported S V := by
  have pair (p : ℕ) (pr : p.Prime) (out : p∉S) :
      padicValRat p H%3=0 ∧ padicValRat p V%3=0 := by
    have : Fact p.Prime := ⟨pr⟩
    have re := rel p pr out
    rw [padicValRat.div vn hn] at re
    rcases overlap p pr out with h|h <;> omega
  exact ⟨fun p pr out => (pair p pr out).1,fun p pr out => (pair p pr out).2⟩

theorem primitive_cap (C : CommonReadCover) (D : DiagonalCover) (F : CrossFiniteness)
    (sh : ShiftFiniteness) (S : Finset ℕ) : ∃ B : ℤ, ∀ g∈candidates,
    supported S (prodGap (normalize g)) → supported S (prodGap (tr (normalize g))) →
    g 2 2 ≤ B := by
  let G := {g∈candidates | supported S (prodGap (normalize g)) ∧
    supported S (prodGap (tr (normalize g)))}
  have ff : G.Finite := by
    apply Set.Finite.of_injOn (f:=normalize) (ht:=supported_axes C D F sh S)
    · rintro g ⟨hg,h,v⟩; exact ⟨normalize_mem hg,h,v⟩
    · exact normalize_inj.mono (fun _ h => h.1)
  obtain ⟨B,hB⟩ := (ff.image (fun g => g 2 2)).bddAbove
  exact ⟨B,fun g hg h v => hB ⟨g,⟨hg,h,v⟩,rfl⟩⟩

#print axioms support_overlap
#print axioms primitive_cap

#print axioms line_data
#print axioms elliptic_read
#print axioms cross_reads
#print axioms corner_transpose
#print axioms line_injective
#print axioms moving_forces_exception
#print axioms group_size
#print axioms oriented_edge
#print axioms fixed_middle
#print axioms cube_corner_obstruction
#print axioms euler_excludes
#print axioms fixed_read
#print axioms common_layer
#print axioms supported_axes
end OMA.SemiMagicCubes.WholeSquareMatchedAxisOrbits
