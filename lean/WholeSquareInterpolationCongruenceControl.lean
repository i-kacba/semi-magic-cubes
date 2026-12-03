import WholeSquareInterpolationCongruence
import WholeSquareCenterSlopeFilter

/-! Read back two existing primitive eight-cube examples after rounding
the missing root down. Positivity and the bilateral equation survive. -/
namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open ResearchClaims PrimitiveRoots

def roundedCenter : Grid ℤ :=
  fun i j => if (i,j)=(1,1) then 8447111867 else WholeSquareCenterSlopeFilter.control i j

def roundedSide : Grid ℤ :=
  fun i j => if (i,j)=(2,1) then 1815820 else (eightRoots i j : ℤ)

def direction (g : Grid ℤ) : ℚ := bias (rowRat g) (colRat g) / bias (colRat g) (rowRat g)
def edgeDirection (g : Grid ℤ) : ℚ := ((g 2 0:ℚ)-g 0 0)/((g 0 2:ℚ)-g 0 0)

def Rspan (g : Grid ℤ) : ℤ := g 0 2-g 0 0
def Tspan (g : Grid ℤ) : ℤ := g 2 0-g 0 0
def outerMixed (g : Grid ℤ) : ℤ := g 0 2+g 2 0-g 0 0-g 2 2

def bilateral (g : Grid ℤ) : Prop :=
  bias (rowRat g) (colRat g)*(Rspan g:ℚ) - bias (colRat g) (rowRat g)*(Tspan g:ℚ) =
    southeast (rowRat g) (colRat g)*(outerMixed g:ℚ)

theorem rounded_center_primitive : Primitive roundedCenter := by
  intro p hp h
  apply WholeSquareCenterSlopeFilter.control_primitive p hp
  intro i j
  by_cases e : (i,j)=((1,1):Fin 3×Fin 3)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change (p:ℤ) ∣ 0
    exact dvd_zero _
  · simpa only [roundedCenter,if_neg e] using h i j

theorem rounded_side_primitive : Primitive roundedSide := by
  intro p hp h
  have g : p∣Int.gcd (roundedSide 0 0) (roundedSide 0 1) := Int.dvd_gcd (h 0 0) (h 0 1)
  have g' : (p:ℤ)∣(Int.gcd (roundedSide 0 0) (roundedSide 0 1):ℤ) :=
    Int.natCast_dvd_natCast.mpr g
  have one : Int.gcd (Int.gcd (roundedSide 0 0) (roundedSide 0 1):ℤ) (roundedSide 2 0)=1 := by
    decide +kernel
  exact hp.not_dvd_one (one ▸ Int.dvd_gcd g' (h 2 0))

/-- The two sign conditions, exact outer cubic, bilateral equation and
even the strict middle window hold on the rounded center control.
The reduced error exceeds the convergent-size threshold. -/
theorem center_control :
    roundedCenter.Injective2 ∧ (∀ i j, 0<roundedCenter i j) ∧
    (∀ i, StrictMono (roundedCenter i)) ∧ (∀ j, StrictMono (fun i => roundedCenter i j)) ∧
    WholeSquareCenterSlopeFilter.boundaryEquations roundedCenter ∧
    (8447111867:ℤ)^3 < WholeSquareCenterSlopeFilter.values roundedCenter 1 1 ∧
    WholeSquareCenterSlopeFilter.values roundedCenter 1 1 < (8447111868:ℤ)^3 ∧
    WholeSquareCenterSlopeFilter.lower roundedCenter < (roundedCenter 1 1:ℚ) ∧
    (roundedCenter 1 1:ℚ) < WholeSquareCenterSlopeFilter.upper roundedCenter ∧
    0<bias (rowRat roundedCenter) (colRat roundedCenter) ∧
    0<bias (colRat roundedCenter) (rowRat roundedCenter) ∧ bilateral roundedCenter ∧
    edgeDirection roundedCenter=8/9 ∧
    gcdQuot (Int.gcd (Rspan roundedCenter) (Tspan roundedCenter):ℤ) (outerMixed roundedCenter)=1 ∧
    direction roundedCenter=14388609434249440/17229555679099851 ∧
    1 < abs (direction roundedCenter - edgeDirection roundedCenter) * ((direction roundedCenter).den:ℚ)^2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ∀ i k j l : Fin 3, roundedCenter i j=roundedCenter k l → i=k ∧ j=l
    decide +kernel
  · decide +kernel
  · change ∀ i j k : Fin 3, j<k → roundedCenter i j<roundedCenter i k
    decide +kernel
  · change ∀ j i k : Fin 3, i<k → roundedCenter i j<roundedCenter k j
    decide +kernel
  · unfold WholeSquareCenterSlopeFilter.boundaryEquations bilateral
    decide +kernel

/-- The same test with an actual cube at the center and the noncube on the
lower side. The outer cubic is again exact. -/
theorem side_control :
    roundedSide.Injective2 ∧ (∀ i j, 0<roundedSide i j) ∧
    (∀ i, StrictMono (roundedSide i)) ∧ (∀ j, StrictMono (fun i => roundedSide i j)) ∧
    (∀ i j, (i,j)≠(2,1) → (roundedSide i j)^3=(eightCube i j:ℤ)) ∧
    (1815820:ℕ)^3 < eightCube 2 1 ∧ eightCube 2 1 < (1815821:ℕ)^3 ∧
    (roundedSide 0 0)^3+(roundedSide 2 2)^3=(roundedSide 0 2)^3+(roundedSide 2 0)^3 ∧
    0<bias (rowRat roundedSide) (colRat roundedSide) ∧
    0<bias (colRat roundedSide) (rowRat roundedSide) ∧ bilateral roundedSide ∧
    gcdQuot (Int.gcd (Rspan roundedSide) (Tspan roundedSide):ℤ) (outerMixed roundedSide)=1 ∧
    direction roundedSide=921919547554453531/209177466926947344 ∧
    1 < abs (direction roundedSide - edgeDirection roundedSide) * ((direction roundedSide).den:ℚ)^2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ∀ i k j l : Fin 3, roundedSide i j=roundedSide k l → i=k ∧ j=l
    decide +kernel
  · decide +kernel
  · change ∀ i j k : Fin 3, j<k → roundedSide i j<roundedSide i k
    decide +kernel
  · change ∀ j i k : Fin 3, i<k → roundedSide i j<roundedSide k j
    decide +kernel
  · unfold bilateral
    decide +kernel

#print axioms rounded_center_primitive
#print axioms rounded_side_primitive
#print axioms center_control
#print axioms side_control

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
