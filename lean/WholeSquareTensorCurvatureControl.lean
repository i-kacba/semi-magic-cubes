import WholeSquareTensorCurvatureCutoff
import WholeSquareDetRatioConfluent

/-! A shallow real model with exact equalities, fixed primitive gap ratios,
integer cube values and three coprime integral anchors. -/
namespace OMA.SemiMagicCubes.WholeSquareTensorCurvature

open ResearchClaims RootDeterminantUpper WholeSquareDetRatio WholeSquareMixedMinor

def anchor (t : ℤ) := 30*t+1
def firstH (t : ℤ) := (anchor t+t)^3-(anchor t)^3
def firstV (t : ℤ) := (anchor t+4*t)^3-(anchor t)^3
def nodes : Fin 3 → ℤ := ![0,1,3]

def cubeValue (t : ℤ) (i j : Fin 3) : ℤ :=
  (anchor t)^3+nodes i*firstV t+nodes j*firstH t

noncomputable def control (t : ℤ) : Grid ℝ := fun i j => Φ 0 (cubeValue t i j : ℝ)

private theorem nodes_mono : StrictMono nodes := by
  unfold StrictMono
  decide

private theorem nodes_range (i : Fin 3) : 0 ≤ nodes i ∧ nodes i ≤ 3 := by
  fin_cases i <;> norm_num [nodes, Matrix.cons_val_two]

private theorem gap_order {t : ℤ} (ht : 1 ≤ t) :
    0 < anchor t ∧ t^3 ≤ firstH t ∧ 0 < firstH t ∧ 3*firstH t < firstV t := by
  have tp : 0 < t := by omega
  have ap : 0 < anchor t := by unfold anchor; omega
  have a : t^3 ≤ firstH t := by
    unfold firstH
    nlinarith only [mul_nonneg (sq_nonneg (anchor t)) tp.le, mul_nonneg ap.le (sq_nonneg t)]
  have b : 3*firstH t < firstV t := by
    unfold firstH firstV
    nlinarith only [mul_nonneg (sq_nonneg (anchor t)) tp.le,
      mul_nonneg ap.le (sq_nonneg t),pow_pos tp 3]
  exact ⟨ap,a,(pow_pos tp 3).trans_le a,b⟩

/-- All four rectangles close exactly on the real roots. -/
theorem control_grid {t : ℤ} (ht : 1 ≤ t) :
    SortedRootGrid (control t) ∧ ∀ i j, (control t i j)^3=(cubeValue t i j : ℝ) := by
  obtain ⟨ap,_,hp,vh⟩ := gap_order ht
  have vp : 0 < firstV t := by linarith
  have positive (i j : Fin 3) : 0 < cubeValue t i j := by
    unfold cubeValue
    have hi := (nodes_range i).1
    have hj := (nodes_range j).1
    positivity
  have root (i j : Fin 3) : (control t i j)^3=(cubeValue t i j : ℝ) :=
    root_cube (by exact_mod_cast positive i j)
  have row (i : Fin 3) : StrictMono (cubeValue t i) := by
    intro j l jl
    unfold cubeValue
    linarith only [mul_lt_mul_of_pos_right (nodes_mono jl) hp]
  have block {i k : Fin 3} (ik : i < k) (j l : Fin 3) :
      cubeValue t i j < cubeValue t k l := by
    have one : 1 ≤ nodes k-nodes i := sub_pos.mpr (nodes_mono ik)
    have h := mul_le_mul_of_nonneg_right one vp.le
    have j3 := mul_le_mul_of_nonneg_right (nodes_range j).2 hp.le
    have l0 := mul_nonneg (nodes_range l).1 hp.le
    unfold cubeValue
    nlinarith only [h,j3,l0,vh]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,root⟩
  · intro i k j l he
    have cubes : cubeValue t i j = cubeValue t k l := by
      exact_mod_cast (show (cubeValue t i j : ℝ) = cubeValue t k l from
        (root i j).symm.trans ((congrArg (fun r : ℝ => r^3) he).trans (root k l)))
    have eq : i = k := by
      rcases lt_trichotomy i k with lt | eq | gt
      · exact ((block lt j l).ne cubes).elim
      · exact eq
      · exact ((block gt l j).ne cubes.symm).elim
    subst k
    exact ⟨rfl,(row i).injective cubes⟩
  · intro i j; exact root_pos (by exact_mod_cast positive i j)
  · intro i j l jl
    exact root_strict (by exact_mod_cast positive i j) (by exact_mod_cast row i jl)
  · intro j i k ik
    exact root_strict (by exact_mod_cast positive i j) (by exact_mod_cast block ik j j)
  · intro i j
    rw [root i j,root 0 0,root i 0,root 0 j]
    push_cast [cubeValue]
    ring

/-- The two integral anchors have a Bezout relation at every parameter. -/
theorem control_anchors {t : ℤ} (ht : 1 ≤ t) :
    control t 0 0=(anchor t : ℝ) ∧ control t 0 1=(anchor t+t : ℤ) ∧
    control t 1 0=(anchor t+4*t : ℤ) ∧ 31*anchor t-30*(anchor t+t)=1 := by
  have cube := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have roots := (control_grid ht).2
  have e0 : cubeValue t 0 0=(anchor t)^3 := by simp [cubeValue,nodes]
  have e1 : cubeValue t 0 1=(anchor t+t)^3 := by simp [cubeValue,nodes,firstH]
  have e2 : cubeValue t 1 0=(anchor t+4*t)^3 := by simp [cubeValue,nodes,firstV]
  refine ⟨cube.injective ?_,cube.injective ?_,cube.injective ?_,by unfold anchor; ring⟩
  · rw [roots,e0]; push_cast; rfl
  · rw [roots,e1]; push_cast; rfl
  · rw [roots,e2]; push_cast; rfl

/-- The integer cube values can be made congruent to 1 modulo any fixed
modulus by taking t to be a multiple of that modulus. -/
theorem control_congruence (t : ℤ) (i j : Fin 3) : t ∣ cubeValue t i j-1 := by
  let a := anchor t
  let b := a+t
  let c := a+4*t
  refine ⟨30*(a^2+a+1)+4*nodes i*(c^2+c*a+a^2)+nodes j*(b^2+b*a+a^2),?_⟩
  unfold cubeValue firstV firstH
  dsimp only [a,b,c,anchor]
  ring

theorem control_shape {t : ℤ} (ht : 1 ≤ t) :
    let g := control t
    g 0 1^3-g 0 0^3=(firstH t : ℝ) ∧ g 0 2^3-g 0 1^3=2*(firstH t : ℝ) ∧
    g 1 0^3-g 0 0^3=(firstV t : ℝ) ∧ g 2 0^3-g 1 0^3=2*(firstV t : ℝ) ∧
    g 2 2 ≤ 46*(t:ℝ) ∧ 2*g 2 2 < 3*g 0 0 := by
  let g := control t
  have roots := (control_grid ht).2
  have cp := (control_anchors ht).1
  have tp : 0 < t := by omega
  have ap := (gap_order ht).1
  have e : cubeValue t 2 2 ≤ (anchor t+15*t)^3 := by
    simp only [cubeValue,nodes,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,firstH,firstV]
    nlinarith only [mul_nonneg ap.le (sq_nonneg t),pow_nonneg tp.le 3]
  have kz : g 2 2 ≤ ((anchor t+15*t : ℤ):ℝ) := by
    apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).le_iff_le.mp
    change (g 2 2)^3 ≤ ((anchor t+15*t : ℤ):ℝ)^3
    rw [roots 2 2]
    exact_mod_cast e
  have zcap : g 2 2 ≤ 46*(t:ℝ) := kz.trans (by
    exact_mod_cast (show anchor t+15*t ≤ 46*t by unfold anchor; omega))
  have small : 2*g 2 2 < 3*g 0 0 := by
    change 2*g 2 2 < 3*(control t 0 0)
    rw [cp]
    push_cast at kz ⊢
    have a : (anchor t : ℝ)=30*(t:ℝ)+1 := by unfold anchor; push_cast; ring
    linarith only [a,kz]
  refine ⟨?_,?_,?_,?_,zcap,small⟩ <;>
    simp only [roots,cubeValue,nodes,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> push_cast <;> ring

/-- The same real model escapes the critical scale and the order-(2,2)
cutoff, and its fourth difference is unbounded even with fixed weights. -/
theorem control_escapes {t : ℤ} (ht : 1 ≤ t) :
    let g := control t
    let Z := g 2 2
    let w := (t : ℝ)
    (∀ j k : Fin 3, j < k →
      w^9 ≤ (g 0 k^3-g 0 j^3)^3 ∧ w^9 ≤ (g k 0^3-g j 0^3)^3) ∧
    w^30 ≤ (horizontalSpan g*verticalSpan g)^5 ∧
    720*w ≤ 81*46^11*weighted g 1 2 1 2 := by
  let g := control t
  let Z := g 2 2
  let w := (t : ℝ)
  let H := (firstH t : ℝ)
  let V := (firstV t : ℝ)
  let J := weighted g 1 2 1 2
  obtain ⟨ea,eb,ec,ed,zcap,_⟩ := control_shape ht
  obtain ⟨hg,roots⟩ := control_grid ht
  obtain ⟨_,hlo,hp,vh⟩ := gap_order ht
  have wp : 0 < w := by dsimp only [w]; exact_mod_cast (show 0 < t by omega)
  have zpos : 0 < Z := hg.2.1 2 2
  have hpos : 0 < H := by dsimp only [H]; exact_mod_cast hp
  have vpos : 0 < V := by dsimp only [V]; exact_mod_cast (show 0 < firstV t by linarith only [vh,hp])
  have wh : w^3 ≤ H := by dsimp only [w,H]; exact_mod_cast hlo
  have wv : w^3 ≤ V := by dsimp only [w,V]; exact_mod_cast (show t^3 ≤ firstV t by linarith only [hlo,vh,hp])
  have hv : w^6 ≤ H*V := by
    calc
      _ = w^3*w^3 := by ring
      _ ≤ _ := mul_le_mul wh wv (by positivity) hpos.le
  have ea' : g 0 1^3-g 0 0^3=H*1 := by simpa only [mul_one] using ea
  have eb' : g 0 2^3-g 0 1^3=H*2 := by simpa only [mul_comm] using eb
  have ec' : g 1 0^3-g 0 0^3=V*1 := by simpa only [mul_one] using ec
  have ed' : g 2 0^3-g 1 0^3=V*2 := by simpa only [mul_comm] using ed
  have ha : horizontalSpan g=3*H := by unfold horizontalSpan; linarith only [ea,eb]
  have va : verticalSpan g=3*V := by unfold verticalSpan; linarith only [ec,ed]
  have d : sixGaps g=36*(H*V)^3 := by
    unfold sixGaps delta
    simp only
    rw [ea,eb,ec,ed,
      show g 2 0^3-g 0 0^3=3*V from va,
      show g 0 2^3-g 0 0^3=3*H from ha]
    ring
  obtain ⟨jp,low,_⟩ := real_bounds hg hpos vpos ea' eb' ec' ed'
  change 0 < J at jp
  change 20*sixGaps g ≤ 81*H*V*Z^11*J at low
  rw [d] at low
  have jbound : 720*(H*V)^2 ≤ 81*Z^11*J := by
    apply le_of_mul_le_mul_right _ (mul_pos hpos vpos)
    nlinarith only [low]
  refine ⟨?_,?_,?_⟩
  · intro j k jk
    have h : w^3 ≤ g 0 k^3-g 0 j^3 ∧ w^3 ≤ g k 0^3-g j 0^3 := by
      change g 0 1^3-g 0 0^3=H at ea
      change g 0 2^3-g 0 1^3=2*H at eb
      change g 1 0^3-g 0 0^3=V at ec
      change g 2 0^3-g 1 0^3=2*V at ed
      have pair : (j=0 ∧ k=1) ∨ (j=0 ∧ k=2) ∨ (j=1 ∧ k=2) := by omega
      rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        constructor <;> linarith only [wh,wv,hpos,vpos,ea,eb,ec,ed]
    have cube := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
    exact ⟨by simpa only [← pow_mul] using cube.monotone h.1,
      by simpa only [← pow_mul] using cube.monotone h.2⟩
  · have h : w^6 ≤ horizontalSpan g*verticalSpan g := by
      rw [ha,va]
      nlinarith only [hv,mul_pos hpos vpos]
    simpa only [← pow_mul] using pow_le_pow_left₀ (pow_nonneg wp.le 6) h 5
  · have zcap' : Z^11 ≤ (46*w)^11 := pow_le_pow_left₀ zpos.le zcap 11
    have h := pow_le_pow_left₀ (pow_nonneg wp.le 6) hv 2
    change 720*w ≤ 81*46^11*J
    apply le_of_mul_le_mul_right _ (pow_pos wp 11)
    calc
      _ = 720*(w^6)^2 := by ring
      _ ≤ 720*(H*V)^2 := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ 81*Z^11*J := jbound
      _ ≤ 81*(46*w)^11*J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zcap' (by norm_num)) jp.le
      _ = _ := by ring

#print axioms control_grid
#print axioms control_anchors
#print axioms control_congruence
#print axioms control_shape
#print axioms control_escapes

end OMA.SemiMagicCubes.WholeSquareTensorCurvature
