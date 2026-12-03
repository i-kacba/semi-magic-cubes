import WitnessRelaxedStepsCertified
import WitnessTwistedCubic

/-! Integral coordinates for the moving R56 weight and its two signed secants. -/

namespace OMA.WitnessMovingWeight

open OMA.WitnessTwistedCubic (int_cube_of_rat_cube)

abbrev Point := ℤ × ℤ
abbrev Sign := Bool × Bool

structure Rect where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  den : ℤ

def chart (m n : ℤ) : Rect :=
  let l := 7*n^2-m^2
  let j := 2*(763*m-2009*n)
  ⟨238*l+n*j,336*l+n*j,756*l+m*j,770*l+m*j,2*l⟩

theorem chart_conic (m n : ℤ) :
    ((chart m n).u+(chart m n).v)^2-7*((chart m n).x+(chart m n).y)^2 =
    5586*(chart m n).den^2 := by
  unfold chart
  ring

theorem chart_gaps (m n : ℤ) :
    (chart m n).y^3-(chart m n).x^3=(chart m n).v^3-(chart m n).u^3 := by
  unfold chart
  ring

def reflect (p : Point) : Point := (-p.2,-p.1)

def chord (p q : Point) (s : Sign) : Point × ℤ :=
  let q := if s.1 then reflect q else q
  let c := q.1-p.1
  let d := q.2-p.2
  let lead := c^3-d^3
  let shift := 3*(p.1^2*c-p.2^2*d)
  let w := (p.1*lead+c*shift,p.2*lead+d*shift)
  (if s.2 then reflect w else w,lead)

structure Cloud where
  x : ℤ
  r : ℤ
  c : ℤ
  den : ℤ

def unscale (s t : Sign) (m n : ℤ) : Cloud :=
  let F := chart m n
  let (r,R) := chord (F.y,F.x) (F.v,F.u) s
  let (c,C) := chord (F.u,F.x) (F.v,F.y) t
  ⟨F.x*R*C,r.2*C,c.2*R,F.den*R*C⟩

def numerator (g : Cloud) : ℤ := g.r^3+g.c^3-g.x^3

def forced (g : Cloud) : ℚ := ((g.r:ℚ)/g.den)^3+((g.c:ℚ)/g.den)^3-((g.x:ℚ)/g.den)^3

theorem clear_denominator (g : Cloud) (hd : g.den≠0) :
    (numerator g:ℚ)=(g.den:ℚ)^3*forced g := by
  have hd' : (g.den:ℚ)≠0 := by exact_mod_cast hd
  unfold numerator forced
  push_cast
  field_simp [hd']

theorem residual_cube {g : Cloud} {F C : ℤ} (hd : g.den≠0)
    (hf : numerator g=F*C^3) (hp : 0<forced g) {x : ℚ} (hx : x^3=forced g) :
    ∃ r : ℤ, F=r^3 := by
  have e := clear_denominator g hd
  rw [hf,←hx] at e
  push_cast at e
  have hC : (C:ℚ)≠0 := by
    intro h
    rw [h,zero_pow (by decide : 3 ≠ 0),mul_zero, hx] at e
    have hd' : (g.den:ℚ)≠0 := by exact_mod_cast hd
    exact (mul_ne_zero (pow_ne_zero 3 hd') hp.ne') e.symm
  apply int_cube_of_rat_cube (r := ((g.den:ℚ)*x)/(C:ℚ))
  rw [div_pow,mul_pow]
  exact (eq_div_iff (pow_ne_zero 3 hC)).mpr e

def homogeneous : List ℤ → ℤ → ℤ → ℤ
  | [],_,_ => 0
  | c::cs,m,n => c*n^cs.length+m*homogeneous cs m n

theorem homogeneous_congr {p m n m' n' : ℤ} (hm : m ≡ m' [ZMOD p])
    (hn : n ≡ n' [ZMOD p]) (cs : List ℤ) :
    homogeneous cs m n ≡ homogeneous cs m' n' [ZMOD p] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact ((Int.ModEq.refl c).mul (hn.pow cs.length)).add (hm.mul ih)

def cubeResidue (p : ℕ) (N : ℤ) : Bool :=
  (List.range p).any fun r => ((r:ℤ)^3%(p:ℤ)) == N%(p:ℤ)

theorem cubeResidue_of_cube {p : ℕ} (hp : p≠0) (z : ℤ) :
    cubeResidue p (z^3)=true := by
  have hp' : (p:ℤ)≠0 := by exact_mod_cast hp
  have pos := Int.emod_nonneg z hp'
  have lt := Int.emod_lt_of_pos z (by positivity : 0 < (p:ℤ))
  refine List.any_eq_true.mpr ⟨(z%(p:ℤ)).toNat,List.mem_range.mpr (by omega),?_⟩
  apply beq_iff_eq.mpr
  rw [Int.toNat_of_nonneg pos]
  exact (Int.mod_modEq z (p:ℤ)).pow 3

theorem homogeneous_cube_pass {p : ℕ} (hp : p≠0) (cs : List ℤ)
    {m n z : ℤ} (e : homogeneous cs m n=z^3) :
    cubeResidue p (homogeneous cs (m%p) (n%p))=true := by
  have h := homogeneous_congr (Int.mod_modEq m (p:ℤ)) (Int.mod_modEq n (p:ℤ)) cs
  have h' : (homogeneous cs (m%p) (n%p))%(p:ℤ)=z^3%(p:ℤ) := by
    change (homogeneous cs (m%p) (n%p))%(p:ℤ)=homogeneous cs m n%(p:ℤ) at h
    simpa only [e] using h
  simpa only [cubeResidue,h'] using cubeResidue_of_cube hp z

end OMA.WitnessMovingWeight

#print axioms OMA.WitnessMovingWeight.chart_conic
#print axioms OMA.WitnessMovingWeight.chart_gaps
#print axioms OMA.WitnessMovingWeight.clear_denominator
#print axioms OMA.WitnessMovingWeight.residual_cube
#print axioms OMA.WitnessMovingWeight.homogeneous_congr
#print axioms OMA.WitnessMovingWeight.homogeneous_cube_pass
