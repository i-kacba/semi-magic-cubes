import WholeSquareLineSectionControl
import WholeSquareLineSectionDenominators
import WholeSquareDeterminantCount

/-! Fixed-level incidence and a binary family of integral sections of
the varying diagonal cubic surface. -/
namespace OMA.SemiMagicCubes.WholeSquareCubeFreeLevel

open WholeSquareTransversalSum (Cell Common)
open WholeSquareLineSectionControl (shift)

def chart {R : Type*} [AddGroup R] (T x y u v : R) (ij : Cell) : R :=
  ![![x,y,T-x-y],![u,v,T-u-v],![T-x-u,T-y-v,x+y+u+v-T]] ij.1 ij.2

theorem chart_common {R : Type*} [AddCommGroup R] (T x y u v : R) :
    Common (chart T x y u v) T := by
  constructor
  · intro i
    fin_cases i <;> simp [chart,Fin.sum_univ_three]
    abel
  · intro j
    fin_cases j <;> simp [chart,Fin.sum_univ_three]
    abel

/-- Every fixed-level value table is recovered from one labelled block. -/
theorem chart_unique {R : Type*} [CommRing R] {V : Cell → R} {T : R}
    (h : Common V T) : V=chart T (V (0,0)) (V (0,1)) (V (1,0)) (V (1,1)) := by
  have r₀ := h.1 0
  have r₁ := h.1 1
  have r₂ := h.1 2
  have c₀ := h.2 0
  have c₁ := h.2 1
  simp only [Fin.sum_univ_three] at r₀ r₁ r₂ c₀ c₁
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [chart]
  · linear_combination r₀
  · linear_combination r₁
  · linear_combination c₀
  · linear_combination c₁
  · linear_combination r₂-c₀-c₁

def coefficient (ij : Cell) (i : Fin 4) : ℤ :=
  chart 0 (if i=0 then 1 else 0) (if i=1 then 1 else 0)
    (if i=2 then 1 else 0) (if i=3 then 1 else 0) ij

/-- The private zero hyperplanes can be distinguished by their supports,
with coefficients that remain nonzero in all residue characteristics. -/
theorem coefficient_supports :
    (∀ v i, coefficient v i = -1 ∨ coefficient v i = 0 ∨ coefficient v i = 1) ∧
      (∀ v, ∃ i, coefficient v i ≠ 0) ∧
      (∀ u v : Cell, (∀ i, coefficient u i=0 ↔ coefficient v i=0) → u=v) := by
  decide

def level (a b : ℕ) := a^3+b^3+(a+b)^3

theorem level_factor (a b : ℕ) : level a b=(a+b)*(2*a^2+a*b+2*b^2) := by
  unfold level
  ring

private theorem level_product (a b : ℕ) : level a b+3*(a+b)*(a*b)=2*(a+b)^3 := by
  unfold level
  ring

/-- At a prescribed level the sum distinguishes the ordered positive
representations of this binary family. -/
theorem ordered_pair_unique {a b x y : ℕ} (a0 : 0<a) (ab : a≤b) (xy : x≤y)
    (value : level a b=level x y) (sum : a+b=x+y) : (a,b)=(x,y) := by
  have lhs := level_product a b
  have rhs := level_product x y
  rw [value,sum] at lhs
  have p : a*b=x*y := by
    have eq := Nat.add_left_cancel (lhs.trans rhs.symm)
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<3*(x+y)) eq
  have e : ((x:ℤ)-(a:ℤ))*((x:ℤ)-(b:ℤ))=0 := calc
    _ = (x:ℤ)^2-((a:ℤ)+(b:ℤ))*(x:ℤ)+(a:ℤ)*(b:ℤ) := by ring
    _ = (x:ℤ)^2-((x:ℤ)+(y:ℤ))*(x:ℤ)+(x:ℤ)*(y:ℤ) := by
      rw [show (a:ℤ)+(b:ℤ)=(x:ℤ)+(y:ℤ) by exact_mod_cast sum,
        show (a:ℤ)*(b:ℤ)=(x:ℤ)*(y:ℤ) by exact_mod_cast p]
    _ = _ := by ring
  rcases mul_eq_zero.mp e with h|h
  · have eq : x=a := by exact_mod_cast (sub_eq_zero.mp h)
    exact Prod.ext (by omega) (by omega)
  · have eq : x=b := by exact_mod_cast (sub_eq_zero.mp h)
    exact Prod.ext (by omega) (by omega)

def fibre (B c : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (B+1)).product (Finset.range (B+1))).filter
    (fun p => 0<p.1 ∧ p.1<p.2 ∧ level p.1 p.2=c)

theorem fibre_le_divisors (B : ℕ) {c : ℕ} (cp : 0<c) :
    (fibre B c).card≤c.divisors.card := by
  apply Finset.card_le_card_of_injOn (f:=fun p : ℕ × ℕ => p.1+p.2)
  · intro p hp
    have lev := (Finset.mem_filter.mp hp).2.2.2
    apply Nat.mem_divisors.mpr
    exact ⟨⟨_,lev.symm.trans (level_factor p.1 p.2)⟩,cp.ne'⟩
  · intro p hp q hq same
    obtain ⟨_,pos,ord,lev⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,_,ord',lev'⟩ := Finset.mem_filter.mp hq
    exact ordered_pair_unique pos ord.le ord'.le (lev.trans lev'.symm) same

/-- Roots of the quadratic factor are simple when the fixed second
coordinate and 15 are nonzero. -/
theorem quadratic_simple {F : Type*} [Field F] {a b : F} (b0 : b≠0)
    (fifteen : (15:F)≠0) (root : 2*a^2+a*b+2*b^2=0) : 4*a+b≠0 := by
  intro h
  have eq : (4*a+b)^2+15*b^2=8*(2*a^2+a*b+2*b^2) := by ring
  rw [root,h] at eq
  have nz : 15*b^2≠0 := mul_ne_zero fifteen (pow_ne_zero _ b0)
  exact nz (by simpa using eq)

theorem scale_one {c : ℕ} (free : ∀ p : ℕ, p.Prime → ¬p^3∣c) :
    WholeSquareLineSectionDenominators.CubeScale c 1 := by
  intro m
  constructor
  · intro d
    simp [Nat.dvd_one.mp d]
  · intro d
    by_contra h
    obtain ⟨p,hp,pm⟩ := Nat.exists_prime_and_dvd (fun eq => h (eq ▸ dvd_rfl))
    have pow : p^3∣m^3 := by
      obtain ⟨q,rfl⟩ := pm
      exact ⟨q^3,mul_pow ..⟩
    exact free p hp (pow.trans d)

def seed {R : Type*} [Add R] (a b : R) (v : Cell) : R :=
  ![![a,b,a+b],![b,a+b,a],![a+b,a,b]] v.1 v.2

theorem seed_common {R : Type*} [CommRing R] (a b : R) :
    Common (fun v => (seed a b v)^3) (a^3+b^3+(a+b)^3) := by
  constructor
  · intro i
    fin_cases i <;> simp [seed,Fin.sum_univ_three] <;> ring
  · intro j
    fin_cases j <;> simp [seed,Fin.sum_univ_three] <;> ring

def deform {R : Type*} [Ring R] (a b e : R) (v : Cell) : R :=
  (seed a b v)^3 + e*(shift v.1 v.2 : R)

theorem deform_common {R : Type*} [CommRing R] (a b e : R) :
    Common (deform a b e) (a^3+b^3+(a+b)^3) := by
  constructor
  · intro i
    fin_cases i <;> simp [deform,seed,shift,Fin.sum_univ_three] <;> ring
  · intro j
    fin_cases j <;> simp [deform,seed,shift,Fin.sum_univ_three] <;> ring

private theorem shift_inj : ∀ u v : Cell, shift u.1 u.2=shift v.1 v.2 → u=v := by decide

/-- For each pair of labels the fixed-level deformation has at most
one collision parameter, over every characteristic-zero field. -/
theorem collision_unique {R : Type*} [Field R] [CharZero R] (a b : R)
    {u v : Cell} (distinct : u≠v) {e f : R}
    (he : deform a b e u=deform a b e v)
    (hf : deform a b f u=deform a b f v) : e=f := by
  unfold deform at he hf
  have h : (e-f)*((shift u.1 u.2:R)-(shift v.1 v.2:R))=0 := by
    linear_combination he-hf
  have n : (shift u.1 u.2:R)-(shift v.1 v.2:R)≠0 := by
    intro d
    exact distinct (shift_inj u v (by exact_mod_cast sub_eq_zero.mp d))
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right n)

/-- Bounding the cube scale and its cube-free factor puts every root
in the corresponding absolute height box. -/
theorem root_cube_bound {g : Cell → ℕ} {c k C K : ℕ}
    (line : Common (fun v => (g v)^3) (c*k^3)) (cC : c≤C) (kK : k≤K) (v : Cell) :
    (g v)^3≤C*K^3 := by
  have r : (∑ j : Fin 3, (g (v.1,j))^3)=c*k^3 := line.1 v.1
  have h : (g v)^3 ≤ ∑ j : Fin 3, (g (v.1,j))^3 :=
    Finset.single_le_sum (f:=fun j : Fin 3 => (g (v.1,j))^3)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)
  rw [r] at h
  exact h.trans (Nat.mul_le_mul cC (Nat.pow_le_pow_left kK _))

#print axioms chart_common
#print axioms chart_unique
#print axioms coefficient_supports
#print axioms level_factor
#print axioms ordered_pair_unique
#print axioms fibre_le_divisors
#print axioms quadratic_simple
#print axioms scale_one
#print axioms seed_common
#print axioms deform_common
#print axioms collision_unique
#print axioms root_cube_bound

end OMA.SemiMagicCubes.WholeSquareCubeFreeLevel
