import WholeSquareRectangleGapLocal

/-! A fixed cube class for the entire six-gap product permits a new prime
in all nine mixed cubic classes in a positive additive array with local roots. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicLocal

open ResearchClaims WholeSquareRectangleGapLocal
open WholeSquareRectangleGapClasses (I)

theorem product_class (t : ℤ) :
    six (firstRows t) fixedCols=3458^2*t^3 := by
  rw [six,(first_gaps _).1,fixed_gaps,Fin.prod_univ_three,Fin.prod_univ_three]
  simp [Matrix.cons_val_two]
  ring

private theorem unit_val {p : ℕ} {a : ℤ} (ha : 0<a) (hp : a<p) :
    padicValInt p a=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  exact fun dvd => (not_le_of_gt hp) (Int.le_of_dvd ha dvd)

theorem all_mixed {p : ℕ} [f : Fact p.Prime] (hp : 26<p) (i j : I) :
    padicValInt p (axisGap (firstRows p) i * axisGap fixedCols j)=1 := by
  let h := axisGap fixedCols
  have pos (k : I) : 0<h k := by rw [show h= _ from fixed_gaps]; fin_cases k <;> decide
  have small (k : I) : h k < p := by
    have le : h k ≤ 26 := by rw [show h= _ from fixed_gaps]; fin_cases k <;> decide
    omega
  have eq : axisGap (firstRows p) i=h i*p := by
    rw [(first_gaps _).1,show h= _ from fixed_gaps]
    fin_cases i <;> rfl
  change padicValInt p (axisGap (firstRows p) i*h j)=1
  rw [eq,padicValInt.mul (mul_pos (pos _) (by exact_mod_cast f.out.pos)).ne' (pos _).ne',
    padicValInt.mul (pos _).ne' (by exact_mod_cast f.out.ne_zero),
    unit_val (pos i) (small i),unit_val (pos j) (small j),padicValInt_self]

theorem distinct_values {t : ℤ} (ht : 26<t) : (values (firstRows t) fixedCols).Injective2 := by
  intro i r j c eq
  fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases c <;>
    first | exact ⟨rfl,rfl⟩ | (exfalso; norm_num [values,firstRows,fixedCols,fixedRoots,Matrix.cons_val_two] at eq <;> omega)

theorem nine_local {p : ℕ} [f : Fact p.Prime] (hp : 26<p) :
    ∃ g : Grid ℤ_[p], g.Injective2 ∧
      (∀ i j, g i j^3=(values (firstRows p) fixedCols i j : ℤ_[p])) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧
      (∀ i j, PadicInt.toZMod (g i j)=(fixedRoots j:ZMod p)) := by
  have sm (n : ℕ) (np : 0<n) (bound : n<p) : (n:ZMod p)≠0 := by
    intro z
    exact (not_le_of_gt bound) (Nat.le_of_dvd np ((ZMod.natCast_eq_zero_iff n p).mp z))
  have lift (i j : I) : ∃ t : ℤ_[p], t^3=(values (firstRows p) fixedCols i j:ℤ_[p]) ∧
      PadicInt.toZMod t=(fixedRoots j:ZMod p) := by
    have seed : (fixedRoots j : ZMod p)≠0 := by
      have a : (2:ZMod p)≠0 := by exact_mod_cast sm 2 (by decide) (by omega)
      have b : (3:ZMod p)≠0 := by exact_mod_cast sm 3 (by decide) (by omega)
      fin_cases j <;> simp [fixedRoots,Matrix.cons_val_two,a,b]
    apply RowPrimePatternControl.root_near
    · push_cast
      exact mul_ne_zero (by exact_mod_cast sm 3 (by decide) (by omega)) (pow_ne_zero _ seed)
    · fin_cases i <;> simp [values,fixedCols,firstRows,Matrix.cons_val_two]
  choose g cub res using lift
  refine ⟨g,?_,cub,?_,res⟩
  · intro i r j c e
    apply distinct_values (t:=(p:ℤ)) (by exact_mod_cast hp)
    have h := congrArg (fun n : ℤ_[p] => n^3) e
    rw [cub,cub] at h
    exact_mod_cast h
  · intro i j
    simp only [cub,values,Int.cast_add]
    ring

#print axioms product_class
#print axioms all_mixed
#print axioms distinct_values
#print axioms nine_local
end OMA.SemiMagicCubes.WholeSquareMixedCubicLocal
