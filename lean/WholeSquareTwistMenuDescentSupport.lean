import WholeSquareTwistMenuDescentHesse

/-! A cubic residue test for common prime support and an exact Vandermonde
identity at a collision on one axis. These use the ninth cell over the residue field. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentSupport
open ResearchClaims WholeSquareTwistMenuDescent WholeSquareTwistMenuDescentHesse

def axisD {K : Type} [CommRing K] (g : Grid K) :=
  (g 0 1^3-g 0 0^3)*(g 0 2^3-g 0 1^3)*(g 0 2^3-g 0 0^3)
def transpose {K : Type} (g : Grid K) : Grid K := fun i j => g j i
def additive {K : Type} [CommRing K] (g : Grid K) :=
  ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3
def rot {K : Type} (g : Grid K) (i j : I) : Grid K := fun k l => g (i+k) (j+l)
def evD {K : Type} [CommRing K] (g : Grid K) :=
  (evenP g 1^3-evenP g 0^3)*(evenP g 2^3-evenP g 1^3)*(evenP g 2^3-evenP g 0^3)

theorem rotated {K : Type} [CommRing K] (g : Grid K) (i j r : I) :
    evenP (rot g i j) r=evenP g (j+r-i) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> dsimp [evenP,rot] <;> ring

theorem invariant {K : Type} [CommRing K] (g : Grid K) (i j : I) :
    T (rot g i j)=T g ∧ S (rot g i j)=S g := by
  unfold T S pr sc; simp only [rotated]; fin_cases i <;> fin_cases j <;> constructor <;> dsimp <;> ring

theorem some_collision {K : Type} [Field K] {g : Grid K} (ha : additive g) (d : axisD g=0) :
    ∃ j : I, ∀ i, g i (j+1)^3=g i (j+2)^3 := by
  rcases mul_eq_zero.mp d with h|h
  · rcases mul_eq_zero.mp h with h|h
    · refine ⟨2,fun i => ?_⟩; change g i 0^3=g i 1^3
      linear_combination -(ha i 1)-h
    · refine ⟨0,fun i => ?_⟩; change g i 1^3=g i 2^3
      linear_combination (ha i 1)-(ha i 2)-h
  · refine ⟨1,fun i => ?_⟩; change g i 2^3=g i 0^3
    linear_combination (ha i 2)+h

theorem double_collision {K : Type} [Field K] {g : Grid K} (i j : I)
    (rows : ∀ l, g (i+1) l^3=g (i+2) l^3) (cols : ∀ k, g k (j+1)^3=g k (j+2)^3) :
    evenP (rot g i j) 1^3=evenP (rot g i j) 2^3 := by
  let a := rot g i j
  have hr (l : I) : a 1 l^3=a 2 l^3 := rows (j+l)
  have hc (k : I) : a k 1^3=a k 2^3 := cols (i+k)
  change (a 0 1*a 1 2*a 2 0)^3=(a 0 2*a 1 0*a 2 1)^3
  simp only [mul_pow]; rw [hc 0,hc 2,←hr 0,←hr 2]; ring

/-- At a repeated pair of cubed coordinates, the displayed rational
2-division parameter reduces to a root of X³-(S/T)X+2. -/
theorem division_value {K : Type} [Field K] {x y z : K} (xn : x≠0) (yn : y≠0) (zn : z≠0) :
    let t := x*y*z
    let s := x^3+y^3+z^3
    let k := t/y^3
    k^3-s/t*k+2=(x^3-y^3)*(z^3-y^3)/y^6 := by dsimp; field_simp; ring

theorem common_support {K : Type} [Field K] {g : Grid K} (ha : additive g)
    (units : ∀ k l, g k l≠0) (h : axisD g=0) (v : axisD (transpose g)=0) :
    ∃ z : K, z^3-S g/T g*z+2=0 := by
  have trA : additive (transpose g) := fun i j => by simpa [transpose,add_comm] using ha j i
  obtain ⟨i,hi⟩ := some_collision trA v
  obtain ⟨j,hj⟩ := some_collision ha h
  let a := rot g i j
  have pair : evenP a 1^3=evenP a 2^3 := double_collision i j hi hj
  have nz (r : I) : evenP a r≠0 := by dsimp [evenP,a,rot]; exact mul_ne_zero (mul_ne_zero (units _ _) (units _ _)) (units _ _)
  have eq := division_value (nz 0) (nz 1) (nz 2)
  change (T a/(evenP a 1)^3)^3-S a/T a*(T a/(evenP a 1)^3)+2=_ at eq
  obtain ⟨tv,sv⟩ := invariant g i j
  refine ⟨T a/(evenP a 1)^3,?_⟩
  rw [←sv,←tv]; rw [eq,←pair]; simp

/-- At a collision of columns 1 and 2, the Vandermonde product of the even
transversal cubes factors. When this is the only axis collision and all roots
are units, the product is a unit. -/
theorem one_axis {K : Type} [Field K] {g : Grid K} (ha : additive g)
    (same : ∀ i, g i 1^3=g i 2^3) :
    evD g=(g 0 0^3-g 0 1^3)^3*(col g 1)^3*axisD (transpose g) := by
  let d := g 0 0^3-g 0 1^3
  have a (i : I) : g i 0^3=g i 1^3+d := by dsimp [d]; linear_combination -(ha i 1)
  unfold evD axisD transpose col
  dsimp [evenP]
  simp only [mul_pow]
  rw [←same 0,←same 1,←same 2]
  change _=d^3*_*_
  rw [a 0,a 1,a 2]; ring

theorem integral_test {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (units : ∀ i j, (g i j : ZMod p)≠0)
    (h : (p:ℤ) ∣ axisD g) (v : (p:ℤ) ∣ axisD (transpose g)) :
    ∃ z : ZMod p, z^3-((S g : ℤ) : ZMod p)/((T g : ℤ) : ZMod p)*z+2=0 := by
  let a : Grid (ZMod p) := fun i j => (g i j : ZMod p)
  have ha : additive a := by
    intro i j
    simpa [a] using congrArg (Int.castRingHom (ZMod p)) (hg.2.2.2.2 i j)
  have lift (g : Grid ℤ) (d : (p:ℤ) ∣ axisD g) : axisD (fun i j => (g i j : ZMod p))=0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d
    unfold axisD at e ⊢; push_cast at e; exact e
  obtain ⟨z,hz⟩ := common_support ha units (lift g h) (lift (transpose g) v)
  refine ⟨z,?_⟩
  dsimp [S,T,sc,pr,evenP] at hz ⊢; push_cast; exact hz

#print axioms rotated
#print axioms invariant
#print axioms some_collision
#print axioms double_collision
#print axioms division_value
#print axioms common_support
#print axioms one_axis
#print axioms integral_test

end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentSupport
