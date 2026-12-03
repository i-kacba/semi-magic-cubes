import WitnessShiftGenusTwoContacts
import WitnessQuadraticDiagonalResidue

/-! Tangent parabolas on the cyclic product quotient of a two-gap curve. -/

namespace OMA.WitnessShiftProductParabolas

open OMA.WitnessShiftGenusTwoContacts (Band Row Pt shift bands)
open OMA.WitnessQuadraticDiagonal (Cubic rejects residue_excludes)

def H (b : Band) := shift b 0 1
def K (b : Band) := shift b 0 2

def product (H K t : ℚ) := t*(t+H)*(t+K)

theorem product_lift {H K t v x y : ℚ} (xn : x≠0) (yn : y≠0)
    (hx : x^3=t) (hy : y^3=t+H) (hv : v^3=product H K t) :
    (v/(x*y))^3=t+K := by
  rw [div_pow,mul_pow]
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero 3 xn) (pow_ne_zero 3 yn))).mpr
  rw [hx,hy,hv]
  unfold product
  ring

def projection (r : Row) : Pt := ((r 0)^3,r 0*r 1*r 2)
def mark (b : Band) (i : Fin 2) : Pt := projection (if i=0 then b.1 else b.2)

def target (b : Band) (i : Fin 2) : Fin 4 → Pt :=
  ![mark b (1-i),(0,0),(-H b,0),(-K b,0)]

structure Parabola where
  x : ℚ
  v : ℚ
  d : ℚ
  m : ℚ
  n : ℚ

def make (b : Band) (i : Fin 2) (j : Fin 4) : Parabola :=
  let (x,v) := mark b i
  let (y,w) := target b i j
  let d := y-x
  let m := (3*x^2+2*(H b+K b)*x+H b*K b)/(3*v^2)
  let n := (w-v-m*d)/d^2
  ⟨x,v,d,m,n⟩

def parabola (p : Parabola) (s : ℚ) : ℚ := p.v+p.m*s+p.n*s^2

def residual (p : Parabola) : Cubic :=
  let a := p.n^3
  let b := 3*p.m*p.n^2+p.d*a
  let c := 3*p.v*p.n^2+3*p.m^2*p.n+p.d*b
  let e := 6*p.v*p.m*p.n+p.m^3-1+p.d*c
  ⟨a,b,c,e⟩

def Valid (p : Parabola) (H K : ℚ) : Prop :=
  p.v^3=product H K p.x ∧
  3*p.v^2*p.m=3*p.x^2+2*(H+K)*p.x+H*K ∧
  3*p.v^2*p.n+3*p.v*p.m^2-3*p.x-H-K = -p.d*(residual p).d
instance (p : Parabola) (H K : ℚ) : Decidable (Valid p H K) := by
  unfold Valid
  infer_instance

theorem residual_identity {p : Parabola} {H K : ℚ} (h : Valid p H K) (s : ℚ) :
    (parabola p s)^3-product H K (p.x+s)=s^2*(s-p.d)*(residual p).eval s := by
  obtain ⟨h0,h1,h2⟩ := h
  unfold parabola product Cubic.eval residual at *
  dsimp only at *
  linear_combination h0+s*h1+s^2*h2

def selected := bands.take 2
def primes : List ℕ := [2,5,7,11,13,29,43,47]

def localTest (p : Parabola) : Bool :=
  primes.any (fun n => decide (1<n) && rejects (residual p).cleared n)

def check (b : Band) (i : Fin 2) (j : Fin 4) : Bool :=
  let p := make b i j
  decide (p.v≠0 ∧ p.d≠0 ∧ Valid p (H b) (K b)) && localTest p

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem checked : selected.length=2 ∧ selected.all (fun b =>
    (List.finRange 2).all fun i => (List.finRange 4).all fun j => check b i j)=true := by
  decide +kernel

theorem no_new_parabola (b : Band) (hb : b∈selected) (i : Fin 2) (j : Fin 4) (s : ℚ)
    (h₀ : s≠0) (h₁ : s≠(make b i j).d) :
    (parabola (make b i j) s)^3≠product (H b) (K b) ((make b i j).x+s) := by
  intro eq
  have he := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked.2 b hb) i (by simp)) j (by simp)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at he
  have h := residual_identity he.1.2.2 s
  rw [eq,sub_self] at h
  have zero := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (pow_ne_zero _ h₀) (sub_ne_zero.mpr h₁))
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp he.2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  exact residue_excludes hp.1 hp.2 zero

end OMA.WitnessShiftProductParabolas

#print axioms OMA.WitnessShiftProductParabolas.product_lift
#print axioms OMA.WitnessShiftProductParabolas.residual_identity
#print axioms OMA.WitnessShiftProductParabolas.checked
#print axioms OMA.WitnessShiftProductParabolas.no_new_parabola
