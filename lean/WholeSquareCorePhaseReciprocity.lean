import WholeSquareCorePhaseIntegrality

/-! Mark contacts of the two-axis phase charts and cube-class symbol invariance. -/
namespace OMA.SemiMagicCubes.WholeSquareCorePhaseReciprocity

abbrev I := Fin 3

def rowFactor {R : Type*} [CommRing R] (a u v w : R) := (a*u+v)*w-u

def colFactor {R : Type*} [CommRing R] (a b w : R) := 1+(b-a)*w

/-- After multiplication by the column factor, any row difference has
that same column factor as its only moving zero. -/
theorem row_gap_numerator {R : Type*} [CommRing R] (a b u v u' v' w : R) :
    (u'*b+v')*rowFactor a u v w-(u*b+v)*rowFactor a u' v' w =
      (u'*v-u*v')*colFactor a b w := by
  unfold rowFactor colFactor
  ring

/-- The transposed contact occurs at the row factor for every column pair. -/
theorem col_gap_numerator {R : Type*} [CommRing R] (a b b' u v w : R) :
    (u*b'+v)*colFactor a b w-(u*b+v)*colFactor a b' w =
      (b-b')*rowFactor a u v w := by
  unfold rowFactor colFactor
  ring

/-- The two axes cannot hit poles at once if the corresponding seed
cell is a unit in the residue field. -/
theorem separated_poles {F : Type*} [CommRing F] {a b u v w : F}
    (seed : u*b+v ≠ 0) : ¬ (rowFactor a u v w=0 ∧ colFactor a b w=0) := by
  rintro ⟨hr,hc⟩
  apply seed
  have e : (a*u+v)*colFactor a b w-(b-a)*rowFactor a u v w=u*b+v := by
    unfold colFactor rowFactor
    ring
  simpa [hr,hc] using e.symm

/-- The factor model is an additive table at a common pole. -/
theorem pole_value {K : Type*} [Field K] {a b u v w : K}
    (hr : a*u+v ≠ 0) (hc : b-a ≠ 0)
    (hu : rowFactor a u v w ≠ 0) (hv : colFactor a b w ≠ 0) :
    (u*b+v)/(rowFactor a u v w*colFactor a b w) =
      1/(w-u/(a*u+v))-1/(w-(-1/(b-a))) := by
  have e₁ : w-u/(a*u+v)=rowFactor a u v w/(a*u+v) := by
    apply (eq_div_iff hr).mpr
    rw [sub_mul,div_mul_cancel₀ _ hr]
    unfold rowFactor
    ring
  have e₂ : w-(-1/(b-a))=colFactor a b w/(b-a) := by
    unfold colFactor
    field_simp [hc]
    ring
  rw [e₁,e₂]
  field_simp [hu,hv]
  unfold rowFactor colFactor
  ring

def fixedCore : I → I → ℕ :=
  ![![1,1,1], ![48070,13908,13359], ![47728,6954,3111]]

def seedUpper : I → ℚ := ![1265/183,2,73/38]

def seedLower : I → ℚ := ![1256/183,1,17/38]

def seedRoots : I → I → ℚ := ![![1,1,1],seedUpper,seedLower]

def rowScalar : I → ℚ := ![1,1/6954,1/6954]

theorem seed_core (i j : I) : seedRoots i j=rowScalar i*fixedCore i j := by
  fin_cases i <;> fin_cases j <;> norm_num [seedRoots,seedUpper,seedLower,rowScalar,fixedCore]

theorem seed_value (i j : I) :
    (seedRoots i j)^3=(![0,1,1] : I → ℚ) i*(seedLower j)^3+(![1,7,0] : I → ℚ) i := by
  fin_cases i <;> fin_cases j <;> norm_num [seedRoots,seedUpper,seedLower]

theorem fixed_core_primitive_rows (i : I) :
    (fixedCore i 0).gcd ((fixedCore i 1).gcd (fixedCore i 2))=1 := by
  fin_cases i <;> decide

/-- When the first row stays a unit row, shifting the other row depths
preserves the residual matrix once the shifted entries are integral. -/
theorem row_shift_preserves_core {c : I → I → ℤ} {r : I → ℤ}
    (cn : ∀ i j, 0 ≤ c i j) (rn : ∀ i, 0 ≤ r i)
    (c0 : ∀ j, c 0 j=0) (r0 : r 0=0) (rowUnit : ∀ i, ∃ j, c i j=0) :
    (∀ i, IsLeast (Set.range fun j => r i+c i j) (r i)) ∧
      (∀ j, IsLeast (Set.range fun i => r i+c i j) (0:ℤ)) := by
  constructor
  · intro i
    obtain ⟨j,hj⟩ := rowUnit i
    refine ⟨⟨j,by simp [hj]⟩,?_⟩
    rintro _ ⟨l,rfl⟩
    exact le_add_of_nonneg_right (cn i l)
  · intro j
    refine ⟨⟨0,by simp [r0,c0 j]⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact add_nonneg (rn i) (cn i j)

/-- At one opposite mark the three pair phases are related through their
common endpoint. -/
theorem phase_triangle {K : Type*} [Field K] {x y z f g : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h₁ : y/x=f) (h₂ : z/y=g) :
    z/x=f*g := by
  rw [←h₁,←h₂]
  field_simp [hx,hy]

theorem card_phase_choices : Fintype.card (Fin 2 × Fin 3 × Fin 3 × Fin 3) = 54 := by decide

/-- Any cubic bilinear pairing sees only the two cube classes. The additive
notation applies to the exponent of an order-three symbol. -/
theorem cubic_pairing_invariant {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A →+ (B →+ ZMod 3)) (a a' : A) (b b' : B) :
    χ (a+3•a') (b+3•b') = χ a b := by
  have torsion (x : ZMod 3) : (3:ℕ) • x=0 := by
    rw [nsmul_eq_mul,show ((3:ℕ):ZMod 3)=0 by decide,zero_mul]
  have left (a : A) (b : B) : χ (3•a) b=0 := by
    rw [map_nsmul]
    exact torsion (χ a b)
  have right (a : A) (b : B) : χ a (3•b)=0 := by
    rw [map_nsmul,torsion]
  have L : χ (a+3•a')=χ a := by
    ext y
    rw [map_add,AddMonoidHom.add_apply,left,add_zero]
  rw [L,map_add,right,add_zero]

#print axioms row_gap_numerator
#print axioms col_gap_numerator
#print axioms separated_poles
#print axioms pole_value
#print axioms seed_core
#print axioms seed_value
#print axioms fixed_core_primitive_rows
#print axioms row_shift_preserves_core
#print axioms phase_triangle
#print axioms card_phase_choices
#print axioms cubic_pairing_invariant

end OMA.SemiMagicCubes.WholeSquareCorePhaseReciprocity
