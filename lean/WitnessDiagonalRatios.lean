import WitnessMovingWeight
import WitnessCubeClassJoin

/-! Reflected secants at varying diagonal-sum ratios. -/

namespace OMA.WitnessDiagonalRatios

open OMA.WitnessTwistedCubic (int_cube_of_rat_cube)

structure Seed where
  A : ℤ
  B : ℤ
  t : ℤ
  b : ℤ
  deriving DecidableEq

def fromRect (x y u v : ℤ) : Seed := ⟨x+v,y+u,v-x,u-y⟩

def Seed.gap (s : Seed) : ℤ := s.B^3-s.A^3
def Seed.OnConic (s : Seed) : Prop := 3*s.A*s.t^2-3*s.B*s.b^2=s.gap

instance (s : Seed) : Decidable s.OnConic :=
  inferInstanceAs (Decidable (_ = _))

theorem seed_on_conic {x y u v : ℤ} (he : x^3+v^3=y^3+u^3) :
    (fromRect x y u v).OnConic := by
  unfold fromRect Seed.OnConic Seed.gap
  dsimp
  linear_combination 4*he

def lineDen (s : Seed) (m n : ℤ) : ℤ := s.B*m^2-s.A*n^2
def lineShift (s : Seed) (m n : ℤ) : ℤ := 2*(s.A*s.t*n-s.B*s.b*m)
def tNum (s : Seed) (m n : ℤ) : ℤ := s.t*lineDen s m n+n*lineShift s m n
def bNum (s : Seed) (m n : ℤ) : ℤ := s.b*lineDen s m n+m*lineShift s m n

theorem chart_on_conic {s : Seed} (hs : s.OnConic) (m n : ℤ) :
    3*s.A*(tNum s m n)^2-3*s.B*(bNum s m n)^2=s.gap*(lineDen s m n)^2 := by
  unfold tNum bNum lineDen lineShift Seed.OnConic at *
  linear_combination (s.B*m^2-s.A*n^2)^2*hs

structure Lift where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  r : ℤ
  s : ℤ
  c : ℤ
  e : ℤ
  den : ℤ

def chart (s : Seed) (m n : ℤ) : Lift :=
  let H := lineDen s m n
  let T := tNum s m n
  let U := bNum s m n
  let K := s.gap
  let P := 3*s.A^2*s.B*T
  let Q := (2*s.B^3+s.A^3)*U
  let R := (2*s.A^3+s.B^3)*T
  let S := 3*s.A*s.B^2*U
  ⟨K*(s.A*H-T),K*(s.B*H-U),K*(s.B*H+U),K*(s.A*H+T),
   P-Q,R-S,P+Q,R+S,2*K*H⟩

def Lift.roots (g : Lift) : List ℤ := [g.x,g.y,g.u,g.v,g.r,g.s,g.c,g.e]
def Lift.ninth (g : Lift) : ℤ := g.r^3+g.c^3-g.x^3
def Lift.value (g : Lift) : ℚ := (g.ninth:ℚ)/(g.den:ℚ)^3

def Lift.Physical (g : Lift) : Prop :=
  g.den≠0 ∧ g.roots.all (fun r => decide (0<r*g.den))=true ∧ 0<g.ninth*g.den ∧
    g.roots.Nodup ∧ g.ninth ∉ g.roots.map (·^3)

instance (g : Lift) : Decidable g.Physical :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem rectangle_cubes {s : Seed} (hs : s.OnConic) (m n : ℤ) :
    let g := chart s m n
    g.x^3+g.v^3=g.y^3+g.u^3 := by
  intro g
  have he := chart_on_conic hs m n
  dsimp [g,chart]
  unfold Seed.gap at he ⊢
  linear_combination 2*(lineDen s m n)*(s.B^3-s.A^3)^3*he

theorem chart_arms {s : Seed} (hs : s.OnConic) (m n : ℤ) :
    let g := chart s m n
    g.s^3-g.r^3=g.y^3-g.x^3 ∧ g.e^3-g.c^3=g.u^3-g.x^3 := by
  intro g
  have he := chart_on_conic hs m n
  dsimp [g,chart]
  unfold Seed.gap at he ⊢
  constructor
  · linear_combination
      ((s.B^3-s.A^3)^2*((s.B^3-s.A^3)*lineDen s m n+
        3*s.A^2*tNum s m n-3*s.B^2*bNum s m n))*he
  · linear_combination
      ((s.B^3-s.A^3)^2*((s.B^3-s.A^3)*lineDen s m n+
        3*s.A^2*tNum s m n+3*s.B^2*bNum s m n))*he

theorem integer_cube_required {g : Lift} (hd : g.den≠0) {z : ℚ} (hz : z^3=g.value) :
    ∃ k : ℤ, g.ninth=k^3 := by
  have he : (g.den:ℚ)≠0 := by exact_mod_cast hd
  apply int_cube_of_rat_cube (r := z*(g.den:ℚ))
  rw [mul_pow,hz,Lift.value,div_mul_cancel₀ _ (pow_ne_zero 3 he)]

def Lift.vals (g : Lift) : Fin 3 → Fin 3 → ℤ :=
  ![![g.e^3,g.y^3,g.r^3],![g.x^3,g.ninth,g.v^3],![g.s^3,g.u^3,g.c^3]]

theorem equal_sums (g : Lift)
    (hrect : g.x^3+g.v^3=g.y^3+g.u^3) (hrow : g.s^3-g.r^3=g.y^3-g.x^3)
    (hcol : g.e^3-g.c^3=g.u^3-g.x^3) :
    (∀ i, ∑ j, g.vals i j=(∑ j, g.vals 0 j)) ∧
    (∀ j, ∑ i, g.vals i j=(∑ j, g.vals 0 j)) := by
  constructor <;> intro i <;> fin_cases i <;>
    simp [Lift.vals,Lift.ninth,Fin.sum_univ_succ] <;> linarith

theorem chart_sums {s : Seed} (hs : s.OnConic) (m n : ℤ) :
    let g := chart s m n
    (∀ i, ∑ j, g.vals i j=(∑ j, g.vals 0 j)) ∧
    (∀ j, ∑ i, g.vals i j=(∑ j, g.vals 0 j)) :=
  equal_sums _ (rectangle_cubes hs m n) (chart_arms hs m n).1 (chart_arms hs m n).2

end OMA.WitnessDiagonalRatios

#print axioms OMA.WitnessDiagonalRatios.seed_on_conic
#print axioms OMA.WitnessDiagonalRatios.chart_on_conic
#print axioms OMA.WitnessDiagonalRatios.rectangle_cubes
#print axioms OMA.WitnessDiagonalRatios.chart_arms
#print axioms OMA.WitnessDiagonalRatios.integer_cube_required
#print axioms OMA.WitnessDiagonalRatios.equal_sums
#print axioms OMA.WitnessDiagonalRatios.chart_sums
