import WitnessReverseHoleControl
import WholeSquareRectangleTorus

/-! Fixed matching scores and their exact four boundary tests. -/

namespace OMA.WitnessScoreFibres

open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)

structure Shape where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

def Shape.L (s : Shape) : ℚ := 1-s.a^3
def Shape.M (s : Shape) : ℚ := 1-s.b^3
def Shape.N (s : Shape) : ℚ := 1-s.c^3
def Shape.P (s : Shape) : ℚ := 1-s.d^3
def Shape.k (s : Shape) : ℚ := s.N/s.L

def fixedShape (m n x y : ℚ) : Shape := ⟨1/x,1/n,y/(m*x),1/(m*n)⟩

def scores (m n x y : ℚ) : Prop := (m^3-1)*x^3+(n^3-1)*y^3=(m*n)^3-1

theorem score_identities {m n x y : ℚ} (h : scores m n x y) :
    (1:ℚ)*(m*x)*(n*y)=x*y*(m*n) ∧
    1+(m*x)^3+(n*y)^3=x^3+y^3+(m*n)^3 := by
  unfold scores at h
  exact ⟨by ring,by linear_combination h⟩

theorem assigned_products {m n x y : ℚ} (hm : m≠0) (hn : n≠0) (hx : x≠0) :
    let s := fixedShape m n x y
    let v := 1/(m*n*x)
    s.a*s.d=v ∧ s.b=v*(m*x) ∧ s.c=v*(n*y) ∧
      s.a=v*(m*n) ∧ s.d=v*x ∧ s.b*s.c=v*y := by
  dsimp [fixedShape]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp [hm,hn,hx]

theorem shape_determinant {m n x y : ℚ} (hm : m≠0) (hn : n≠0) (hx : x≠0)
    (h : scores m n x y) :
    let s := fixedShape m n x y
    s.L*s.P=s.M*s.N := by
  unfold scores at h
  dsimp [fixedShape,Shape.L,Shape.M,Shape.N,Shape.P]
  simp only [div_pow,one_pow,mul_pow]
  field_simp [hm,hn,hx]
  linear_combination h

theorem base_complements {x y : ℚ} (hx : x≠0) (h1 : x^3≠1) (h : x^3+y^3=9) :
    let s := fixedShape 2 2 x y
    s.M=7/8 ∧ s.k=9/8 := by
  have e : scores 2 2 x y := by unfold scores; linear_combination 7*h
  have ht := shape_determinant (m:=2) (n:=2) (by decide) (by decide) hx e
  let s := fixedShape 2 2 x y
  have hM : s.M=7/8 := by norm_num [s,fixedShape,Shape.M]
  have hP : s.P=63/64 := by norm_num [s,fixedShape,Shape.P]
  have hL : s.L≠0 := by
    change 1-(1/x)^3 ≠ 0
    rw [div_pow,one_pow]
    intro e'
    have h' := (eq_div_iff (pow_ne_zero 3 hx)).mp (sub_eq_zero.mp e')
    apply h1
    simpa using h'
  change s.M=7/8 ∧ s.N/s.L=9/8
  refine ⟨hM,(div_eq_iff hL).mpr ?_⟩
  change s.L*s.P=s.M*s.N at ht
  rw [hM,hP] at ht
  linarith only [ht]

def fibre (s : Shape) (t : ℚ) : List ℚ := [1-t,1-s.k*t,1-s.L/t,1-s.M/t]

def fails (s : Shape) (t : ℚ) : Bool := (fibre s t).any fun q => decide (q≤0) || !(cubeRat q)

theorem failure_sound {s : Shape} {t : ℚ} (h : fails s t=true) :
    ¬ ∀ q ∈ fibre s t, ∃ r : ℚ, 0<r ∧ r^3=q := by
  intro all
  obtain ⟨q,hq,hbad⟩ := List.any_eq_true.mp h
  obtain ⟨r,hr,he⟩ := all q hq
  rw [← he,cubeRat_of_cube] at hbad
  simp [not_le.mpr (pow_pos hr 3)] at hbad

theorem all_lifts_use_fibre {s : Shape} {t u v w : ℚ} (ht : t≠0) (hL : s.L≠0)
    (eL : s.L=t*v) (eM : s.M=t*w) (eN : s.N=u*v) (eP : s.P=u*w) :
    fibre s t=[1-t,1-u,1-v,1-w] := by
  obtain ⟨eu,ev,ew,_⟩ : u=s.k*t ∧ v=s.L/t ∧ w=s.M/t ∧ s.L*s.P=s.M*s.N :=
    OMA.SemiMagicCubes.WholeSquareRectangleTorus.fibre_factors ht hL eL eM eN eP
  rw [fibre,←eu,←ev,←ew]

end OMA.WitnessScoreFibres

#print axioms OMA.WitnessScoreFibres.score_identities
#print axioms OMA.WitnessScoreFibres.assigned_products
#print axioms OMA.WitnessScoreFibres.shape_determinant
#print axioms OMA.WitnessScoreFibres.base_complements
#print axioms OMA.WitnessScoreFibres.failure_sound
#print axioms OMA.WitnessScoreFibres.all_lifts_use_fibre
