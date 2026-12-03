import WholeSquareProductShape
import SortedRootGrid
import WitnessSearch

/-! Reconstruction and extraction for the complete scale-free product chart. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape
open ResearchClaims CubeProgressions

def rowAxis (r : Grid ℚ) (i : Fin 3) : ℚ := axis (r 0 0^3) (r i 0^3)
def colAxis (r : Grid ℚ) (j : Fin 3) : ℚ := axis (r 0 0^3) (r 0 j^3)

/-- Coordinates extracted from the roots, after ordering both axes increasingly. -/
def Coordinates (r : Grid ℚ) (k v w h : ℚ) : Prop :=
  k=rowAxis r 1/rowAxis r 2 ∧ v=rowAxis r 2*colAxis r 1 ∧
  w=rowAxis r 2*colAxis r 2 ∧ h=1/rowAxis r 2

def Conditions (k v w h : ℚ) : Prop :=
  Ordered k v w ∧ Interior k v w ∧ InRange v w h ∧ Boundary k v w h

theorem grid_conditions {r : Grid ℚ} (hg : SortedRootGrid r) {k v w h : ℚ}
    (coords : Coordinates r k v w h) : Conditions k v w h := by
  obtain ⟨_,pos,rows,cols,add⟩ := hg
  obtain ⟨rfl,rfl,rfl,rfl⟩ := coords
  let mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have ap := axis_bounds (pow_pos (pos 0 0) 3) (mono (cols 0 (by decide : (0:Fin 3)<1)))
  have up := axis_bounds (pow_pos (pos 0 0) 3) (mono (cols 0 (by decide : (0:Fin 3)<2)))
  have bp := axis_bounds (pow_pos (pos 0 0) 3) (mono (rows 0 (by decide : (0:Fin 3)<1)))
  have cp := axis_bounds (pow_pos (pos 0 0) 3) (mono (rows 0 (by decide : (0:Fin 3)<2)))
  have au := axis_lt (pow_pos (pos 0 0) 3) (pow_pos (pos 1 0) 3) (mono (cols 0 (by decide : (1:Fin 3)<2)))
  have bc := axis_lt (pow_pos (pos 0 0) 3) (pow_pos (pos 0 1) 3) (mono (rows 0 (by decide : (1:Fin 3)<2)))
  have cube (i j : Fin 3) : CubeValue (r i j^3) := ⟨_,rfl⟩
  have cross (i j : Fin 3) : CubeValue (1-rowAxis r i*colAxis r j) :=
    axis_cross (pow_ne_zero _ (pos i 0).ne') (pow_ne_zero _ (pos 0 j).ne')
      (add i j) (cube 0 0) (cube i 0) (cube 0 j) (cube i j)
  exact normalize ap.1 au up.2 bp.1 bc cp.2
    (axis_boundary (cube 0 0) (cube 1 0)) (axis_boundary (cube 0 0) (cube 2 0))
    (axis_boundary (cube 0 0) (cube 0 1)) (axis_boundary (cube 0 0) (cube 0 2))
    (cross 1 1) (cross 1 2) (cross 2 1) (cross 2 2)

private def value (a : ℚ) : ℚ := 1/(1-a)

private theorem value_lt {a b : ℚ} (h : a<b) (hb : b<1) : value a<value b := by
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

private theorem cell_cube {a b : ℚ} (ha : a<1) (hb : b<1)
    (ca : CubeValue (1-a)) (cb : CubeValue (1-b)) (cc : CubeValue (1-a*b)) :
    CubeValue (value a+(value b-1)) := by
  obtain ⟨x,hx⟩ := ca
  obtain ⟨y,hy⟩ := cb
  obtain ⟨z,hz⟩ := cc
  refine ⟨z/(x*y),?_⟩
  rw [div_pow,mul_pow,hx,hy,hz]
  unfold value
  field_simp [(sub_pos.mpr ha).ne',(sub_pos.mpr hb).ne'] <;> ring

/-- Positive ordered axes with cube boundaries and cross ratios reconstruct all nine roots.
Distinctness follows from the rational three-cubes-in-progression obstruction. -/
private theorem axes_grid (U V : Fin 3 → ℚ) (u0 : U 0=0) (v0 : V 0=0)
    (um : StrictMono U) (vm : StrictMono V) (u2 : U 2<1) (v2 : V 2<1)
    (cu : ∀ i, CubeValue (1-U i)) (cv : ∀ j, CubeValue (1-V j))
    (cc : ∀ i j, CubeValue (1-U i*V j)) :
    ∃ r : Grid ℚ, SortedRootGrid r ∧ (∀ i, rowAxis r i=U i) ∧ (∀ j, colAxis r j=V j) := by
  have ui (i : Fin 3) : U i<1 := (um.monotone (show i≤2 by omega)).trans_lt u2
  have vj (j : Fin 3) : V j<1 := (vm.monotone (show j≤2 by omega)).trans_lt v2
  let X (i : Fin 3) := value (U i)
  let Y (j : Fin 3) := value (V j)-1
  have xm : StrictMono X := fun i j h => value_lt (um h) (ui j)
  have ym : StrictMono Y := fun i j h => sub_lt_sub_right (value_lt (vm h) (vj j)) _
  have x0 : X 0=1 := by simp [X,value,u0]
  have y0 : Y 0=0 := by simp [Y,value,v0]
  have pos (i j : Fin 3) : 0<X i+Y j := by
    have xi := xm.monotone (Fin.zero_le i)
    have yj := ym.monotone (Fin.zero_le j)
    rw [x0] at xi
    rw [y0] at yj
    linarith
  have cubes (i j : Fin 3) : CubeValue (X i+Y j) := cell_cube (ui i) (vj j) (cu i) (cv j) (cc i j)
  have inj := translated_cells_injective X Y xm.injective ym.injective cubes (fun i j => (pos i j).ne')
  choose r er using cubes
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  refine ⟨r,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i k j l e
    exact Prod.mk_inj.mp (@inj (i,j) (k,l) ((er i j).symm.trans ((congrArg (fun z : ℚ => z^3) e).trans (er k l))))
  · intro i j
    apply mono.lt_iff_lt.mp
    simpa [er] using pos i j
  · intro i j l h
    apply mono.lt_iff_lt.mp
    rw [er,er]
    exact add_lt_add_right (ym h) _
  · intro j i k h
    apply mono.lt_iff_lt.mp
    rw [er,er]
    exact add_lt_add_left (xm h) _
  · intro i j
    simp only [er]; ring
  · intro i
    simp [rowAxis,axis,er,y0,X,value,u0]
  · intro j
    simp [colAxis,axis,er,x0,Y,value,v0]

theorem reconstruct {k v w h : ℚ} (cond : Conditions k v w h) :
    ∃ r : Grid ℚ, SortedRootGrid r ∧ Coordinates r k v w h := by
  obtain ⟨⟨kp,ku,vp,vw,wu⟩,⟨iv,iw,ikv,ikw⟩,⟨hh,ub⟩,⟨b₁,b₂,b₃,b₄⟩⟩ := cond
  have hp : 0<h := by linarith
  let U : Fin 3 → ℚ := ![0,k/h,1/h]
  let V : Fin 3 → ℚ := ![0,h*v,h*w]
  have um : StrictMono U := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i
    · exact div_pos kp hp
    · exact (div_lt_div_iff_of_pos_right hp).mpr ku
  have vm : StrictMono V := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i
    · exact mul_pos hp vp
    · exact mul_lt_mul_of_pos_left vw hp
  have u2 : U 2<1 := (div_lt_one hp).mpr hh
  have v2 : V 2<1 := (lt_div_iff₀ (vp.trans vw)).mp ((lt_min_iff.mp ub).2)
  have one : CubeValue 1 := ⟨1,by norm_num⟩
  have cu : ∀ i, CubeValue (1-U i) := by
    intro i; fin_cases i
    · simpa [U] using one
    · exact b₂
    · exact b₁
  have cv : ∀ j, CubeValue (1-V j) := by
    intro j; fin_cases j
    · simpa [V] using one
    · exact b₃
    · exact b₄
  have kv : (k/h)*(h*v)=k*v := by field_simp
  have kw : (k/h)*(h*w)=k*w := by field_simp
  have hv : (1/h)*(h*v)=v := by field_simp
  have hw : (1/h)*(h*w)=w := by field_simp
  have cc : ∀ i j, CubeValue (1-U i*V j) := by
    intro i j
    have left (a : ℚ) : CubeValue (1-0*a) := by simpa using one
    have right (a : ℚ) : CubeValue (1-a*0) := by simpa using one
    fin_cases i <;> fin_cases j
    · exact left 0
    · exact left (h*v)
    · exact left (h*w)
    · exact right (k/h)
    · change CubeValue (1-(k/h)*(h*v)); rwa [kv]
    · change CubeValue (1-(k/h)*(h*w)); rwa [kw]
    · exact right (1/h)
    · change CubeValue (1-(1/h)*(h*v)); rwa [hv]
    · change CubeValue (1-(1/h)*(h*w)); rwa [hw]
  obtain ⟨r,sorted,ru,rv⟩ := axes_grid U V rfl rfl um vm u2 v2 cu cv cc
  refine ⟨r,sorted,?_⟩
  unfold Coordinates
  simp only [ru,rv]
  change k=(k/h)/(1/h) ∧ v=(1/h)*(h*v) ∧ w=(1/h)*(h*w) ∧ h=1/(1/h)
  exact ⟨by field_simp,hv.symm,hw.symm,by simp⟩

theorem grid_iff (k v w h : ℚ) :
    (∃ r : Grid ℚ, SortedRootGrid r ∧ Coordinates r k v w h) ↔ Conditions k v w h :=
  ⟨fun ⟨_,hg,hc⟩ => grid_conditions hg hc,reconstruct⟩

theorem official_iff :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ k v w h : ℚ, Conditions k v w h := by
  constructor
  · intro official
    obtain ⟨g,hi,hp,hr,hc,ha⟩ := semiMagic_iff_sortedRootGrid.mp official
    let r : Grid ℚ := fun i j => (g i j:ℚ)
    have hg : SortedRootGrid r := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro i k j l e; dsimp [r] at e; exact hi (by exact_mod_cast e : g i j=g k l)
      · intro i j; dsimp [r]; exact_mod_cast hp i j
      · intro i j l e; dsimp [r]; exact_mod_cast hr i e
      · intro j i k e; dsimp [r]; exact_mod_cast hc j e
      · intro i j; dsimp [r]; exact_mod_cast ha i j
    exact ⟨_,_,_,_,grid_conditions hg ⟨rfl,rfl,rfl,rfl⟩⟩
  · rintro ⟨k,v,w,h,cond⟩
    obtain ⟨r,⟨inj,pos,_,_,add⟩,_⟩ := reconstruct cond
    refine OMA.WitnessSearch.official_of_rat_grid r pos ?_ add
    intro i k j l e
    exact inj ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective e)

theorem no_official_iff_uniform :
    (¬ (type_of% @MagicSquares.exists_semi_magic_square_cubes)) ↔
      ∀ k v w : ℚ, Ordered k v w → Interior k v w → ∀ h : ℚ, InRange v w h → ¬ Boundary k v w h := by
  rw [official_iff]
  constructor
  · intro no k v w ord inter h range bd
    exact no ⟨k,v,w,h,ord,inter,range,bd⟩
  · rintro all ⟨k,v,w,h,ord,inter,range,bd⟩
    exact all k v w ord inter h range bd

#print axioms grid_conditions
#print axioms value_lt
#print axioms cell_cube
#print axioms axes_grid
#print axioms reconstruct
#print axioms grid_iff
#print axioms official_iff
#print axioms no_official_iff_uniform
end OMA.SemiMagicCubes.WholeSquareProductShape
