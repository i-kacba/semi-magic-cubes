import WholeSquareSelmerGlue
import WholeSquarePrymCharacters
/-! Divisibility of norm differences at the rational grid, and the first
residual formal divisors on the complete horizontal and vertical phase orbit. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerOrbit
open WholeSquarePrymCharacters

theorem same_anchor {A : Type*} [AddCommGroup A] {a b f : A} (af : 2 • a=f) (bf : 2 • b=f) :
    2 • (a-b)=0 ∧ 3 • (a-b)=a-b := by
  have two : 2 • (a-b)=0 := by rw [nsmul_sub,af,bf,sub_self]
  exact ⟨two,by rw [show 3=2+1 by rfl,add_nsmul,two,zero_add,one_nsmul]⟩

theorem canonical_base {A : Type*} [AddCommGroup A] (b r f : A) (hf : 2 • r=f) :
    8 • b-f=2 • (4 • b-r) := by rw [←hf]; abel

theorem same_mod_three {A : Type*} [AddCommGroup A] (n m total : A) :
    (3 • n-total)-(3 • m-total)=3 • (n-m) := by abel

theorem base_division {A : Type*} [AddCommGroup A] (n f r : A) (hr : 2 • r=f) :
    2 • n-f=2 • (n-r) := by rw [←hr,nsmul_sub]

theorem saturation_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    {M : Type*} [AddCommGroup M] (t b x : I → M)
    (div3 : ∀ i, 3 • x i=t i+b i)
    (pr : I → M →+ ℚ) (onT : ∀ i j, pr i (t j)=if i=j then 3 else 0)
    (onB : ∀ i j, pr i (b j)=0) (a h k : I → ℤ)
    (rel : (∑ i, a i • x i)=(∑ i, h i • t i)+(∑ i, k i • b i)) :
    ∀ i, (3:ℤ) ∣ a i := by
  intro i
  have onX (j) : pr i (x j)=if i=j then 1 else 0 := by
    have e := congrArg (pr i) (div3 j)
    rw [map_nsmul,map_add,onT,onB,add_zero,nsmul_eq_mul] at e
    by_cases h : i=j <;> simp [h] at e ⊢ <;> linarith
  have e := congrArg (pr i) rel
  simp only [map_add,map_sum,map_zsmul,onX,onT,onB,zsmul_zero,Finset.sum_const_zero,add_zero,
    smul_ite] at e
  simp [zsmul_eq_mul] at e
  exact ⟨h i,by exact_mod_cast (show (a i:ℚ)=3*(h i:ℚ) by linarith)⟩

def rowPhase (h v : G) (i j : Fin 3) : ZMod 3 :=
  (![0,h.1,h.2]:Fin 3 → ZMod 3) i+(![0,v.1,v.2]:Fin 3 → ZMod 3) j

theorem phases_faithful (h v h' v' : G) (eq : ∀ i j, rowPhase h v i j=rowPhase h' v' i j) :
    h=h' ∧ v=v' := by
  have a := eq 1 0; have b := eq 2 0; have c := eq 0 1; have d := eq 0 2
  exact ⟨Prod.ext (by simpa [rowPhase] using a) (by simpa [rowPhase] using b),
    Prod.ext (by simpa [rowPhase] using c) (by simpa [rowPhase] using d)⟩

def residue (i : Fin 3) (g : G) : ZMod 3 := (norm (i.castSucc) g-norm 3 g:ℤ)

/-- Three differences in each orientation remain independent modulo 3 as
formal divisor coefficients on the 81 phases of the same nine roots. -/
theorem six_pivots : ∀ i : Fin 3, ∃ g : G, g≠0 ∧
    ∀ j : Fin 3, residue j g=(if i=j then 1 else 0) := by decide +kernel

theorem separate_axes (a b : Fin 3 → ZMod 3)
    (e : ∀ h v : G, (if v=0 then ∑ i, a i*residue i h else 0)+
      (if h=0 then ∑ i, b i*residue i v else 0)=0) : (∀ i, a i=0) ∧ ∀ i, b i=0 := by
  constructor
  · intro i
    obtain ⟨g,ng,p⟩ := six_pivots i
    simpa [ng,p,mul_ite] using e g 0
  · intro i
    obtain ⟨g,ng,p⟩ := six_pivots i
    simpa [ng,p,mul_ite] using e 0 g

#print axioms same_anchor
#print axioms canonical_base
#print axioms same_mod_three
#print axioms base_division
#print axioms saturation_coordinates
#print axioms phases_faithful
#print axioms six_pivots
#print axioms separate_axes
end OMA.SemiMagicCubes.WholeSquareSelmerOrbit
