import WitnessMovingDiagonalSections

/-! Diagonal sums move on an elliptic curve with the ordinary diagonal-gap ratio fixed. -/

namespace OMA.WitnessFixedDiagonalGapRatio

open OMA.WitnessDiagonalRatios (Seed fromRect)

abbrev Point := ℚ × ℚ

def c (h u : ℚ) : ℚ := (1-h^2)*u-h^2
def a₃ (h : ℚ) : ℚ := 9*(1-h^2)
def a₂ (h : ℚ) : ℚ := 9*(1-2*h^2)
def a₁ (h : ℚ) : ℚ := 3*(1-4*h^2)
def cubic (h u : ℚ) : ℚ := 3*c h u*(3*u^2+3*u+1)

theorem cubic_coeffs (h u : ℚ) :
    cubic h u=a₃ h*u^3+a₂ h*u^2+a₁ h*u-3*h^2 := by
  unfold cubic c a₃ a₂ a₁
  ring

def OnCurve (h : ℚ) (p : Point) : Prop := p.2^2=cubic h p.1
instance (h : ℚ) (p : Point) : Decidable (OnCurve h p) := inferInstanceAs (Decidable (_ = _))

def add (h : ℚ) : Option Point → Option Point → Option Point
  | none, q => q
  | p, none => p
  | some (x,y), some (u,v) =>
    if x=u ∧ y = -v then none
    else
      let m := if x=u then (3*a₃ h*x^2+2*a₂ h*x+a₁ h)/(2*y) else (v-y)/(u-x)
      let w := (m^2-a₂ h)/a₃ h-x-u
      some (w,m*(x-w)-y)

theorem line_restriction (h x y m z : ℚ) :
    (y+m*(z-x))^2-cubic h z =
      y^2-cubic h x + (z-x)*
        (2*y*m-(3*a₃ h*x^2+2*a₂ h*x+a₁ h) +
         (z-x)*(m^2-a₂ h-a₃ h*(z+2*x))) := by
  simp only [cubic_coeffs]
  ring

def torsion (h : ℚ) : Point := (h^2/(1-h^2),0)

theorem torsion_curve {h : ℚ} (hn : 1-h^2≠0) : OnCurve h (torsion h) := by
  unfold OnCurve torsion cubic c
  dsimp
  rw [mul_div_cancel₀ _ hn]
  ring

def gapRatio (s : Seed) : ℚ := (s.b:ℚ)/s.t

def mark (s : Seed) : Point :=
  let μ := (s.B:ℚ)/s.A
  let t := (s.t:ℚ)/s.A
  let u := 1/(μ-1)
  (u,3*c (gapRatio s) u*u*t)

def multiple (s : Seed) : ℕ → Option Point
  | 0 => none
  | n+1 => add (gapRatio s) (multiple s n) (some (mark s))

def word (s : Seed) (n : ℕ) (tr : Bool) : Option Point :=
  if tr then add (gapRatio s) (multiple s n) (some (torsion (gapRatio s))) else multiple s n

def orbit (s : Seed) : List (Option Point) :=
  (List.range' 1 5).flatMap (fun n => [word s n false,word s n true])

theorem orbit_exact {s : Seed} {p : Option Point} : p ∈ orbit s ↔
    ∃ n : ℕ, 1≤n ∧ n≤5 ∧ (p=word s n false ∨ p=word s n true) := by
  simp only [orbit,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_range'_1]
  constructor
  · rintro ⟨n,⟨hn₀,hn₁⟩,hp⟩
    exact ⟨n,hn₀,by omega,hp⟩
  · rintro ⟨n,hn₀,hn₁,hp⟩
    exact ⟨n,⟨hn₀,by omega⟩,hp⟩

structure Lift where
  μ : ℚ
  t : ℚ
  b : ℚ

def Lift.k (g : Lift) : ℚ := g.μ^3-1

def decode (h : ℚ) (p : Point) : Lift :=
  let t := |p.2/(3*c h p.1*p.1)|
  ⟨1+1/p.1,t,h*t⟩

def physicalWindow (g : Lift) : Prop := 0<g.t ∧ g.t<1 ∧ 1<g.μ ∧ 0<g.k ∧ g.k<3*g.t^2
instance (g : Lift) : Decidable (physicalWindow g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem decoded_conic {h : ℚ} {p : Point} (hh : OnCurve h p)
    (hu : p.1≠0) (hc : c h p.1≠0) :
    let g := decode h p
    3*g.t^2-3*g.μ*g.b^2=g.k := by
  intro g
  have e : 1-g.μ*h^2=c h p.1/p.1 := by
    dsimp [g,decode,c]
    field_simp [hu]
    ring
  have ht : g.t^2=p.2^2/(3*c h p.1*p.1)^2 := by
    dsimp [g,decode]
    rw [sq_abs,div_pow]
  calc
    3*g.t^2-3*g.μ*g.b^2=3*g.t^2*(1-g.μ*h^2) := by dsimp [g,decode]; ring
    _ = g.k := by
      rw [e,ht,show p.2^2=cubic h p.1 from hh]
      dsimp [g,decode,Lift.k]
      unfold cubic
      field_simp [hu,hc]
      ring

def Lift.roots (g : Lift) : List ℚ :=
  let (μ,t,b) := (g.μ,g.t,g.b)
  let k := g.k
  [(1-t)/2,(μ-b)/2,(μ+b)/2,(1+t)/2,
   (3*μ*t-(2*μ^3+1)*b)/(2*k),((2+μ^3)*t-3*μ^2*b)/(2*k),
   (3*μ*t+(2*μ^3+1)*b)/(2*k),((2+μ^3)*t+3*μ^2*b)/(2*k)]

def Lift.scaled (g : Lift) : ℚ :=
  54*g.μ^3*g.t^3+18*g.μ*(2*g.μ^3+1)^2*g.t*g.b^2-(g.k*(1-g.t))^3

def Lift.ninth (g : Lift) : ℚ := g.scaled/(2*g.k)^3

theorem ninth_identity (g : Lift) (hk : g.k≠0) :
    g.ninth=g.roots[4]!^3+g.roots[6]!^3-g.roots[0]!^3 := by
  simp only [Lift.ninth,Lift.scaled,Lift.roots,List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  field_simp [hk]
  ring

def PositiveEight (g : Lift) : Prop :=
  physicalWindow g ∧ g.roots.Nodup ∧ g.roots.all (fun r => decide (0<r))=true ∧
    0<g.ninth ∧ g.ninth ∉ g.roots.map (·^3)

instance (g : Lift) : Decidable (PositiveEight g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def Lift.cells (g : Lift) : Fin 3 → Fin 3 → ℚ :=
  let a := g.roots
  ![![a[7]!^3,a[1]!^3,a[4]!^3],![a[0]!^3,g.ninth,a[3]!^3],
    ![a[5]!^3,a[2]!^3,a[6]!^3]]

end OMA.WitnessFixedDiagonalGapRatio

#print axioms OMA.WitnessFixedDiagonalGapRatio.cubic_coeffs
#print axioms OMA.WitnessFixedDiagonalGapRatio.line_restriction
#print axioms OMA.WitnessFixedDiagonalGapRatio.torsion_curve
#print axioms OMA.WitnessFixedDiagonalGapRatio.orbit_exact
#print axioms OMA.WitnessFixedDiagonalGapRatio.decoded_conic
#print axioms OMA.WitnessFixedDiagonalGapRatio.ninth_identity
