import WholeSquareCanonicalCyclic
import WholeSquareTransversalSumHeight
import WholeSquareFaceNormCofactor

/-! Integral comparisons of the six normalized transversal products. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclicGrowth

open ResearchClaims WholeSquareCanonicalPrimitive WholeSquareCanonicalFibres
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareCubicSlopeDet (next prev next_zero next_one next_two prev_zero prev_one prev_two)

def a (g : Grid ℤ) := g 0 0 * g 1 1 * g 2 2
def b (g : Grid ℤ) := cycle g
def c (g : Grid ℤ) := cycle (trGrid g)
def x (g : Grid ℤ) := g 0 1 * g 1 0 * g 2 2
def y (g : Grid ℤ) := g 0 0 * g 1 2 * g 2 1
def z (g : Grid ℤ) := g 0 2 * g 1 1 * g 2 0

def Comparisons (a b c x y z : ℤ) : Prop :=
  0 < a ∧ a < x ∧ a < y ∧ x < b ∧ y < b ∧ x < c ∧ y < c ∧ b < z ∧ c < z

private theorem anti_gt_diag {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    g i j * g k l < g i l * g k j := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  apply mono.lt_iff_lt.mp
  rw [mul_pow,mul_pow]
  have h := AxialSearch.rectangle hg i k j l
  have v := sub_pos.mpr (mono (hg.2.2.2.1 j ik))
  have w := sub_pos.mpr (mono (hg.2.2.1 i jl))
  nlinarith only [mul_pos v w, congrArg (fun t : ℤ => t * g i j^3) h]

theorem comparisons {g : Grid ℤ} (hg : SortedRootGrid g) :
    Comparisons (a g) (b g) (c g) (x g) (y g) (z g) := by
  have swap {i k j l s t : Fin 3} (ik : i < k) (jl : j < l) :=
    mul_lt_mul_of_pos_right (anti_gt_diag hg ik jl) (hg.2.1 s t)
  unfold Comparisons
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold a; exact mul_pos (mul_pos (hg.2.1 _ _) (hg.2.1 _ _)) (hg.2.1 _ _)
  · exact swap (i:=0) (k:=1) (j:=0) (l:=1) (s:=2) (t:=2) (by decide) (by decide)
  · simpa only [a,y,mul_assoc,mul_left_comm,mul_comm] using
      swap (i:=1) (k:=2) (j:=1) (l:=2) (s:=0) (t:=0) (by decide) (by decide)
  · simpa only [x,b,cycle,mul_assoc,mul_left_comm,mul_comm] using
      swap (i:=0) (k:=2) (j:=1) (l:=2) (s:=1) (t:=0) (by decide) (by decide)
  · simpa only [y,b,cycle,mul_assoc,mul_left_comm,mul_comm] using
      swap (i:=0) (k:=1) (j:=0) (l:=2) (s:=2) (t:=1) (by decide) (by decide)
  · simpa only [x,c,cycle,trGrid,mul_assoc,mul_left_comm,mul_comm] using
      swap (i:=1) (k:=2) (j:=0) (l:=2) (s:=0) (t:=1) (by decide) (by decide)
  · simpa only [y,c,cycle,trGrid,mul_assoc,mul_left_comm,mul_comm] using
      swap (i:=0) (k:=2) (j:=0) (l:=1) (s:=1) (t:=2) (by decide) (by decide)
  · simpa only [b,cycle,z,mul_assoc,mul_left_comm,mul_comm] using
      swap (i:=1) (k:=2) (j:=0) (l:=1) (s:=0) (t:=2) (by decide) (by decide)
  · simpa only [c,cycle,trGrid,z,mul_assoc,mul_left_comm,mul_comm] using
      swap (i:=0) (k:=1) (j:=1) (l:=2) (s:=2) (t:=0) (by decide) (by decide)

theorem cube_balance {g : Grid ℤ} (hg : SortedRootGrid g) :
    (a g)^3 + (b g)^3 + (c g)^3 = (x g)^3 + (y g)^3 + (z g)^3 := by
  let U (i : Fin 3) := g i 0^3 - g 0 0^3
  let V (j : Fin 3) := g 0 j^3
  have e (i j : Fin 3) : g i j^3 = U i + V j := by
    dsimp [U,V]
    linarith only [hg.2.2.2.2 i j]
  simp only [a,b,c,x,y,z,cycle,trGrid,mul_pow,e]
  ring

private theorem comparisons_swap {a b c x y z : ℤ} (order : Comparisons a b c x y z) :
    Comparisons a c b x y z := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := order
  exact ⟨ap,ax,ay,xc,yc,xb,yb,cz,bz⟩

private theorem cubeTop {a b c x y z : ℤ} (ord : Comparisons a b c x y z)
    (balance : a^3+b^3+c^3=x^3+y^3+z^3) : z^3-c^3 < b^3 := by
  obtain ⟨ap,ax,ay,_,_,_,_,_,_⟩ := ord
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  linarith only [balance, mono ax, mono (ap.trans ay)]

theorem cycle_comparison {a b c x y z : ℤ} (ord : Comparisons a b c x y z)
    (balance : a^3+b^3+c^3=x^3+y^3+z^3) :
    3*(max b c)^2 < (min b c)^3 := by
  have oriented {v w : ℤ} (ord' : Comparisons a v w x y z)
      (bal' : a^3+v^3+w^3=x^3+y^3+z^3) : 3*w^2 < v^3 := by
    have q := cubeTop ord' bal'
    obtain ⟨ap,ax,_,_,_,xw,_,_,wz⟩ := ord'
    have wp := ap.trans (ax.trans xw)
    have h := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone (show w+1≤z by omega)
    nlinarith only [h,q,wp]
  rcases le_total b c with bc | cb
  · simpa only [max_eq_right bc,min_eq_left bc] using oriented ord balance
  · simpa only [max_eq_left cb,min_eq_right cb] using
      oriented (comparisons_swap ord) (by linarith only [balance])

def differences (a b c x y z : ℤ) : ℤ :=
  ((x^3-a^3)*(y^3-a^3)*(z^3-a^3)) *
  ((b^3-x^3)*(b^3-y^3)*(z^3-b^3)) *
  ((c^3-x^3)*(c^3-y^3)*(z^3-c^3))

theorem differences_bound {a b c x y z : ℤ} (ord : Comparisons a b c x y z)
    (balance : a^3+b^3+c^3=x^3+y^3+z^3) :
    differences a b c x y z ≤ 16*(min b c)^15*(max b c)^12 := by
  have oriented {v w : ℤ} (o : Comparisons a v w x y z) (le : v ≤ w)
      (bal : a^3+v^3+w^3=x^3+y^3+z^3) :
      differences a v w x y z ≤ 16*v^15*w^12 := by
    have top := cubeTop o bal
    obtain ⟨ap,ax,ay,xv,yv,xw,yw,vz,wz⟩ := o
    let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    have xp := ap.trans ax
    have yp := ap.trans ay
    have vp := xp.trans xv
    have wp := xp.trans xw
    have zp := wp.trans wz
    have v3 := mono.monotone le
    have z3 : z^3 ≤ 2*w^3 := by linarith only [top,v3]
    change ((x^3-a^3)*(y^3-a^3)*(z^3-a^3)) *
      ((v^3-x^3)*(v^3-y^3)*(z^3-v^3)) *
      ((w^3-x^3)*(w^3-y^3)*(z^3-w^3)) ≤ _
    calc
      _ ≤ (v^3*v^3*(2*w^3))*(v^3*v^3*(2*w^3))*((2*w^3)*(2*w^3)*v^3) := by
        have h1 : x^3-a^3 ≤ v^3 := by linarith only [mono xv,pow_pos ap 3]
        have h2 : y^3-a^3 ≤ v^3 := by linarith only [mono yv,pow_pos ap 3]
        have h3 : z^3-a^3 ≤ 2*w^3 := by linarith only [z3,pow_pos ap 3]
        have h4 : v^3-x^3 ≤ v^3 := by linarith only [pow_pos xp 3]
        have h5 : v^3-y^3 ≤ v^3 := by linarith only [pow_pos yp 3]
        have h6 : z^3-v^3 ≤ 2*w^3 := by linarith only [z3,pow_pos vp 3]
        have h7 : w^3-x^3 ≤ 2*w^3 := by linarith only [pow_pos wp 3,pow_pos xp 3]
        have h8 : w^3-y^3 ≤ 2*w^3 := by linarith only [pow_pos wp 3,pow_pos yp 3]
        have n1 := sub_nonneg.mpr (mono.monotone ax.le)
        have n2 := sub_nonneg.mpr (mono.monotone ay.le)
        have n3 := sub_nonneg.mpr (mono.monotone (ax.le.trans (xw.le.trans wz.le)))
        have n4 := sub_nonneg.mpr (mono.monotone xv.le)
        have n5 := sub_nonneg.mpr (mono.monotone yv.le)
        have n6 := sub_nonneg.mpr (mono.monotone vz.le)
        have n7 := sub_nonneg.mpr (mono.monotone xw.le)
        have n8 := sub_nonneg.mpr (mono.monotone yw.le)
        have n9 := sub_nonneg.mpr (mono.monotone wz.le)
        gcongr
      _ = _ := by ring
  rcases le_total b c with bc | cb
  · simpa only [min_eq_left bc,max_eq_right bc] using oriented ord bc balance
  · rw [min_eq_right cb,max_eq_left cb,show differences a b c x y z = differences a c b x y z by
      unfold differences; ring]
    exact oriented (comparisons_swap ord) cb (by linarith only [balance])

#print axioms comparisons
#print axioms cube_balance
#print axioms cycle_comparison
#print axioms differences_bound

end OMA.SemiMagicCubes.WholeSquareCyclicGrowth
