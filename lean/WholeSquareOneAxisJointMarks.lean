import WholeSquareTwoRectangleLines

/-! Independent phase actions on the three row and column marks at fixed direction. -/
namespace OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks

open scoped BigOperators

/-- This row calculation also applies to a column with the two vertical gaps. -/
theorem fermat_mark {F : Type*} [Field F] {v h k x y z : F}
    (ky : k ≠ 0) (yn : y ≠ 0)
    (ex : x^3=v) (ey : y^3=v+h) (ez : z^3=v+k) :
    (1-h/k)*(x/y)^3+(h/k)*(z/y)^3=1 := by
  field_simp [ky, yn]
  linear_combination (k-h)*ex+h*ez-k*ey

theorem differential_weight (a b c : ZMod 3) :
    (a-b)-2*(c-b)=a+b+c := by
  calc
    _ = a+b+c-3*c := by ring
    _ = _ := by rw [show (3:ZMod 3)=0 by decide, zero_mul, sub_zero]

/-- A phase at one cell affects one row and one column. Two phases in the
same row and different columns isolate that row in any putative relation. -/
theorem row_coefficient_zero {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {ζ : F} (z1 : ζ ≠ 1) (r c : Fin 3 → M) (a b : Fin 3 → F)
    (phase : Fin 3 → Fin 3 → M →ₗ[F] M)
    (rows : ∀ i j k, phase i j (r k) = if i=k then ζ • r k else r k)
    (cols : ∀ i j k, phase i j (c k) = if j=k then ζ • c k else c k)
    {target : M} (fixed : ∀ i j, phase i j target=target)
    (rel : (∑ i, a i • r i)+(∑ j, b j • c j)=target)
    (i : Fin 3) (ri : r i ≠ 0) : a i=0 := by
  let δ (j : Fin 3) : M →ₗ[F] M := phase i j - LinearMap.id
  have dr (j k : Fin 3) : δ j (r k) = if i=k then (ζ-1) • r k else 0 := by
    change phase i j (r k)-r k=_
    rw [rows]
    by_cases h : i=k <;> simp [h, sub_smul]
  have dc (j k : Fin 3) : δ j (c k) = if j=k then (ζ-1) • c k else 0 := by
    change phase i j (c k)-c k=_
    rw [cols]
    by_cases h : j=k <;> simp [h, sub_smul]
  let D := (δ 1).comp (δ 0)
  have rr (k : Fin 3) : D (r k) = if k=i then (ζ-1)^2 • r k else 0 := by
    change δ 1 (δ 0 (r k))=_
    rw [dr]
    by_cases h : k=i
    · subst k
      simp [dr, smul_smul, pow_two]
    · simp [h, Ne.symm h]
  have rc (k : Fin 3) : D (c k)=0 := by
    change δ 1 (δ 0 (c k))=0
    rw [dc]
    by_cases h : (0 : Fin 3)=k
    · subst k
      simp [dc]
    · simp [h]
  have dz : δ 0 target=0 := by
    change phase i 0 target-target=0
    rw [fixed, sub_self]
  have zD : D target=0 := by
    change δ 1 (δ 0 target)=0
    rw [dz, map_zero]
  have eq := congrArg D rel
  simp only [map_add, map_sum, map_smul, zD, rr, rc, smul_zero, Finset.sum_const_zero,
    add_zero, smul_ite] at eq
  have final : (a i*(ζ-1)^2) • r i = 0 := by
    simpa [smul_smul] using eq
  exact (mul_eq_zero.mp ((smul_eq_zero.mp final).resolve_right ri)).resolve_right
    (pow_ne_zero _ (sub_ne_zero.mpr z1))

theorem all_coefficients_zero {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {ζ : F} (z1 : ζ ≠ 1) (r c : Fin 3 → M) (a b : Fin 3 → F)
    (phase : Fin 3 → Fin 3 → M →ₗ[F] M)
    (rows : ∀ i j k, phase i j (r k) = if i=k then ζ • r k else r k)
    (cols : ∀ i j k, phase i j (c k) = if j=k then ζ • c k else c k)
    {target : M} (fixed : ∀ i j, phase i j target=target)
    (rel : (∑ i, a i • r i)+(∑ j, b j • c j)=target)
    (rn : ∀ i, r i ≠ 0) (cn : ∀ j, c j ≠ 0) :
    a=0 ∧ b=0 := by
  constructor
  · funext i
    exact row_coefficient_zero z1 r c a b phase rows cols fixed rel i (rn i)
  · funext j
    exact row_coefficient_zero z1 c r b a (fun j i => phase i j) (fun j i => cols i j)
      (fun j i => rows i j) (fun j i => fixed i j) (by rwa [add_comm]) j (cn j)

private def horizontal : Fin 3 → ℤ := ![0,721,35929]
private def vertical (d : ℤ) : Fin 3 → ℤ := ![0,40000,d]

/-- Every cell in this positive family remains distinct as the last row moves. -/
theorem control_distinct {d : ℤ} (dh : 90000 ≤ d) :
    Function.Injective fun ij : Fin 3 × Fin 3 => vertical d ij.1 + horizontal ij.2 := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [vertical, horizontal] at eq <;> norm_num <;> omega

/-- Every third-row contact modulo a chosen square is preserved when the
last vertical gap is changed by a multiple of that square. -/
theorem contact_preserved {p u e : ℤ} (a : Int.ModEq (p^2) u p) (he : p^2 ∣ e) :
    Int.ModEq (p^2) (u+e) p := by
  simpa using a.add ((Int.modEq_zero_iff_dvd).mpr he)

/-- If an inertia difference is primary for two different primes, it vanishes. -/
theorem killed_by_coprime_orders {G : Type*} [AddCommGroup G] {a b : ℕ}
    (ab : a.Coprime b) {p : G} (ha : a • p=0) (hb : b • p=0) : p=0 := by
  have h := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb)
  rw [ab.gcd_eq_one] at h
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp h

theorem trace_fixed_nine {G : Type*} [AddCommGroup G] (rot : G →+ G)
    (trace : ∀ x, x + rot x + rot (rot x)=0) (p : G)
    (fixed : rot ((3:ℕ) • p) = (3:ℕ) • p) : (9:ℕ) • p=0 := by
  calc
    (9:ℕ) • p = (3:ℕ) • p+(3:ℕ) • p+(3:ℕ) • p := by abel
    _ = 0 := by simpa only [fixed] using trace ((3:ℕ) • p)

def columnRead {F : Type*} [Field F] (x y z : F) : F := (y-x)*z/((z-x)*y)

/-- A fixed upper Fermat reading in one column is an affine plane in
the three reciprocal row starts. -/
theorem column_plane {F : Type*} [Field F] {x y z : F}
    (xn : x ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0) (zx : z ≠ x) :
    (1-columnRead x y z)/x+columnRead x y z/z=1/y := by
  unfold columnRead
  field_simp [xn, yn, zn, sub_ne_zero.mpr zx]
  ring

theorem column_read_interval {x y z : ℝ} (xp : 0<x) (xy : x<y) (yz : y<z) :
    0<columnRead x y z ∧ columnRead x y z<1 := by
  have zp := xp.trans (xy.trans yz)
  have dp := mul_pos (sub_pos.mpr (xy.trans yz)) (xp.trans xy)
  unfold columnRead
  refine ⟨div_pos (mul_pos (sub_pos.mpr xy) zp) dp,(div_lt_one dp).mpr ?_⟩
  nlinarith only [mul_pos xp (sub_pos.mpr yz)]

theorem rebase_row {F : Type*} [Field F] {w z h s : F} (zn : z ≠ 0)
    (eq : w^3=z^3+s*h) : (w/z)^3=1+s*(h/z^3) := by
  rw [div_pow, eq, add_div, div_self (pow_ne_zero _ zn), mul_div_assoc]

theorem finite_from_column_menu {G A : Type*} {S : Set G} (mark : Fin 3 → G → A)
    {T : Set A} (menu : T.Finite)
    (fibre : ∀ j a, {g ∈ S | mark j g=a}.Finite) :
    {g ∈ S | ∃ j, mark j g∈T}.Finite := by
  apply (Set.finite_iUnion fun j : Fin 3 => menu.biUnion fun a _ => fibre j a).subset
  rintro g ⟨hg,j,hj⟩
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨mark j g, hj, hg, rfl⟩⟩

/-- Dividing two transported readings cancels the shared vertical twist. -/
theorem read_ratio {F : Type*} [Field F] {k x y u v : F}
    (kn : k ≠ 0) (yn : y ≠ 0) (un : u ≠ 0) (vn : v ≠ 0) :
    (k*(x/y))/(k*(u/v))=x*v/(y*u) := by
  rw [mul_div_mul_left _ _ kn]
  field_simp [yn, un, vn]

theorem rectangle_products {F : Type*} [CommRing F] {t h k a b c d : F}
    (ea : a^3=t) (eb : b^3=t+h) (ec : c^3=t+k) (ed : d^3=t+h+k) :
    (a*d)^3-(b*c)^3=-h*k := by
  rw [mul_pow, mul_pow, ea, eb, ec, ed]
  ring

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquarePairedRectangleMenus
open WholeSquareProjectiveUniform (ShiftFiniteness)

/-- The two coordinate ratios of the extreme columns give two different
rectangles. The second rectangle contains the ninth cell. -/
theorem finite_from_extreme_columns (curves : FibreFinite) (sh : ShiftFiniteness)
    {T : Set ℚ} (ft : T.Finite) :
    {g ∈ candidates |
       admissible T (crossRatio g 1 (Equiv.swap 1 2) 1) ∧
       admissible T (crossRatio g (Equiv.swap 0 2) (Equiv.swap 1 2) 1)}.Finite := by
  apply (WholeSquareTwoRectangleLines.finite_two_distinct curves sh ft).subset
  rintro g ⟨hg, h₁, h₂⟩
  exact ⟨hg, (2,1), (0,1), by decide,
    ⟨1, Equiv.swap 1 2, by decide, by decide, h₁⟩,
    ⟨Equiv.swap 0 2, Equiv.swap 1 2, by decide, by decide, h₂⟩⟩

end OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks

#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.fermat_mark
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.differential_weight
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.row_coefficient_zero
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.all_coefficients_zero
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.control_distinct
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.contact_preserved
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.killed_by_coprime_orders
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.trace_fixed_nine
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.column_plane
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.column_read_interval
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.rebase_row
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.finite_from_column_menu
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.read_ratio
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.rectangle_products
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.finite_from_extreme_columns
