import WholeSquareOneAxisJointMarks
import WholeSquareSixReadTies

/-! The two cube conditions on a fixed reciprocal-start plane and the dual
surface in the three column factors. -/
namespace OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor

open scoped BigOperators

def Cube {F : Type*} [Field F] (x : F) : Prop := ∃ y : F, y^3=x

theorem cube_of_product {F : Type*} [Field F] {x y : F}
    (xn : x ≠ 0) (p : Cube (x*y)) (cx : Cube x) : Cube y := by
  obtain ⟨r,rr⟩ := p
  obtain ⟨s,ss⟩ := cx
  have sn : s ≠ 0 := by
    rintro rfl
    exact xn (by simpa using ss.symm)
  refine ⟨r/s,?_⟩
  rw [div_pow, rr, ss, mul_comm, mul_div_cancel_right₀ _ xn]

/-- On a rational row projection the two horizontal arms are already cubes.
The quintic gives the product of the other two, so just one arm remains. -/
theorem residual_arm {F : Type*} [Field F] {x y : F}
    (xn : x ≠ 0) (yn : y ≠ 0) (p : Cube (x*y)) : Cube x ↔ Cube y := by
  refine ⟨cube_of_product xn p, cube_of_product yn ?_⟩
  rwa [mul_comm]

/-- These orders are read at the two private reciprocal-coordinate zero lines
and at the line of the middle reciprocal start. -/
def verticalOrders (a b : ZMod 3) : Fin 3 → ZMod 3 := ![-a,-b,a+b]

theorem vertical_orders_independent : ∀ a b : ZMod 3,
    verticalOrders a b=0 ↔ a=0 ∧ b=0 := by decide +kernel

theorem residual_orders_on_plane : ∀ a b : ZMod 3,
    (∃ h : ZMod 3, verticalOrders a b=verticalOrders h h) ↔ a=b := by decide +kernel

theorem row_constant_norm (v : Fin 3 → ZMod 3) (i : Fin 3) :
    -(∑ _j : Fin 3, v i)-(∑ j, v j) = -(∑ j, v j) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((3:ℕ):ZMod 3)=0 by decide, zero_mul, neg_zero, zero_sub]

theorem plane_fermat {F : Type*} [Field F] {s₀ s₁ s₂ t u v : F}
    (h : s₁=(1-t)*s₀+t*s₂) (hu : s₀=s₁*u^3) (hv : s₂=s₁*v^3)
    (s1n : s₁ ≠ 0) : (1-t)*u^3+t*v^3=1 := by
  apply mul_left_cancel₀ s1n
  rw [mul_one]
  linear_combination -h-(1-t)*hu-t*hv

/-- Coordinate of another column when the marked middle column is normalized
to have middle root 1. -/
def columnScale {F : Type*} [Field F] (z p : F) : F := (z-1)/(z-p)

theorem column_recover {F : Type*} [Field F] {t z w p q : F}
    (tn : t ≠ 0) (zn : z ≠ 0) (wn : w ≠ 0) (zp : z ≠ p)
    (origin : (1-t)*z+t*w=1) (mark : (1-t)*p+t*q=1) :
    columnScale z p*(1-p/z)=1-1/z ∧
    columnScale z p*(q/w-1)=1/w-1 := by
  unfold columnScale
  constructor
  · field_simp [zn, sub_ne_zero.mpr zp]
  · have dq : t*(q-w)=(1-t)*(z-p) := by linear_combination mark-origin
    have d0 : (1-t)*(z-1)=t*(1-w) := by linear_combination origin
    have product : (z-1)*(q-w)=(1-w)*(z-p) := by
      apply mul_left_cancel₀ tn
      calc
        _ = (z-1)*(t*(q-w)) := by ring
        _ = ((1-t)*(z-1))*(z-p) := by rw [dq]; ring
        _ = _ := by rw [d0]; ring
    field_simp [wn, sub_ne_zero.mpr zp]
    linear_combination product

def surface {F : Type*} [Field F] (b z p q : F) : F :=
    z*((b-1)*p+q-b)+p+(b-1)*q-b*p*q

theorem surface_equation {F : Type*} [Field F] {b z p q : F} (zp : z ≠ p) (zq : z ≠ q) :
    columnScale z q=(1-b)*columnScale z p+b ↔ surface b z p q=0 := by
  have e : (columnScale z q-(1-b)*columnScale z p-b)*((z-p)*(z-q)) =
      surface b z p q := by
    unfold columnScale surface
    field_simp [sub_ne_zero.mpr zp, sub_ne_zero.mpr zq]
    ring
  rw [←e, mul_eq_zero]
  have np := mul_ne_zero (sub_ne_zero.mpr zp) (sub_ne_zero.mpr zq)
  simp only [np, or_false, sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-- A fibre at q=v is a genuine mixed graph except at the indicated values. -/
theorem third_fibre_matrix {F : Type*} [Field F] (b v : F) :
    (b-1)*((b-1)*v)-(v-b)*(1-b*v)=b*(v-1)^2 := by ring

theorem first_two_fibre_matrices {F : Type*} [Field F] (b v : F) :
    (-b)*(-b*v)-((b-1)*v+1)*(v+b-1)=-(b-1)*(v-1)^2 ∧
    v-((b-1)*v-b)*(b-1-b*v)=b*(b-1)*(v-1)^2 := by
  constructor <;> ring

/-- In the three stationary-coordinate cases, substitution of the only
possible reversal leaves a nonzero quadratic term. -/
theorem complement_second_difference {F : Type*} [Field F] (b v k : F) :
    surface b v 0 k+surface b v 2 (k-2)-2*surface b v 1 (k-1)=2*b ∧
    surface b 0 v k+surface b 2 v (k-2)-2*surface b 1 v (k-1)=-2 ∧
    surface b 0 k v+surface b 2 (k-2) v-2*surface b 1 (k-1) v=-2*(b-1) := by
  unfold surface
  exact ⟨by ring, by ring, by ring⟩

theorem graph_primitive {F : Type*} [Field F] (b p : F) :
    (b*p-(b-1))*((b-1)*p-b)+p=b*(b-1)*(p-1)^2 := by ring

theorem distinct_scale_zeros {F : Type*} [Field F] (b p q : F) :
    surface b 1 p q= -b*(p-1)*(q-1) := by unfold surface; ring

theorem first_branch_distinct {t : ℚ} (tp : 0<t) (t1 : t<1) :
    (1/(1-t)) ≠ 0 ∧ (1/(1-t)) ≠ 1 := by
  have p := sub_pos.mpr t1
  refine ⟨(one_div_pos.mpr p).ne', ?_⟩
  intro eq
  have e := (div_eq_iff p.ne').mp eq
  linarith

/-- The polarizations have three factors of degree nine. -/
theorem surface_degree : (9:ℕ)*(3*2)=54 := by decide

/-- Quadratic norm detects a rational cube class. -/
theorem cube_of_square_cube {F : Type*} [Field F] {x y : F}
    (xn : x ≠ 0) (eq : x^2=y^3) : Cube x := by
  refine ⟨y^2/x, ?_⟩
  rw [div_pow, ←pow_mul, show 2*3=3*2 by decide, pow_mul, ←eq]
  field_simp [xn]

theorem twist_tag {F : Type*} [CommRing F] {t d u v : F}
    (rd : t=d*u^3) (rc : 1-t=(1-d)*v^3) :
    t*(1-t)=d*(1-d)*(u*v)^3 := by
  calc
    _ = (d*u^3)*((1-d)*v^3) := congrArg₂ (· * ·) rd rc
    _ = _ := by ring

theorem fermat_quotient {F : Type*} [CommRing F] {t x y : F}
    (h : (1-t)*x^3+t*y^3=1) :
    (t*y^3)*(1-t*y^3)=t*(1-t)*(x*y)^3 := by
  have e := twist_tag (d:=t) (u:=y) (v:=x) rfl (by linear_combination -h)
  simpa only [mul_comm y x] using e

theorem column_pole_balance {F : Type*} [Field F] {u a t h k : F} (tn : t ≠ 0)
    (hn : t+h ≠ 0) (kn : t+k ≠ 0) :
    let r₀ := u+a/t
    let r₁ := u+a/(t+h)
    let r₂ := u+a/(t+k)
    (r₀-r₁)*(r₂-u)*k=(r₀-r₂)*(r₁-u)*h := by
  dsimp only
  field_simp [tn, hn, kn]
  ring

theorem column_vandermonde {F : Type*} [Field F] {u a t h k : F} (tn : t ≠ 0)
    (hn : t+h ≠ 0) (kn : t+k ≠ 0) :
    let r₀ := u+a/t
    let r₁ := u+a/(t+h)
    let r₂ := u+a/(t+k)
    (r₀-r₁)*(r₁-r₂)*(r₀-r₂)=a^3*(h*(k-h)*k)/(t*(t+h)*(t+k))^2 := by
  dsimp only
  field_simp [tn, hn, kn]
  ring

theorem rational_column_example :
    WholeSquareOneAxisJointMarks.columnRead (1:ℚ) 8 27=189/208 ∧
    (1-(189/208:ℚ))*2^3+(189/208:ℚ)*(2/3)^3=1 := by
  norm_num [WholeSquareOneAxisJointMarks.columnRead]

theorem two_column_example :
    let f := WholeSquareOneAxisJointMarks.columnRead
    let t := f ((15:ℚ)^3) (16^3) (34^3)
    let t₀ := f ((2:ℚ)^3) (9^3) (33^3)
    (721/35929:ℚ)<t ∧ t<t₀ ∧ t₀<1 ∧ t≠1/2 := by
  norm_num [WholeSquareOneAxisJointMarks.columnRead]

theorem projected_class_genus {g : ℤ} (rh : 2*g-2=18*2) : g=19 := by omega

section Characters

variable {F V I G : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq I]

/-- Separate one Kummer character from finitely many others by differences
of Galois operators. The ambient subgroup itself need not be Galois stable. -/
private theorem isolate (v : I → V) (act : G → V →ₗ[F] V) (χ : G → I → F)
    (eig : ∀ g i, act g (v i)=χ g i • v i)
    (sep : ∀ i j, i ≠ j → ∃ g, χ g i ≠ χ g j) (i : I) (s : Finset I)
    (ni : i∉s) : ∃ L : V →ₗ[F] V, ∃ a : F, a ≠ 0 ∧ L (v i)=a • v i ∧
      ∀ j ∈ s, L (v j)=0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,1,one_ne_zero,by simp,by simp⟩
  | @insert j s js ih =>
    have ij : i≠j := fun e => ni (Finset.mem_insert.mpr (Or.inl e))
    have ni' : i∉s := fun h => ni (Finset.mem_insert.mpr (Or.inr h))
    obtain ⟨L,a,an,li,ls⟩ := ih ni'
    obtain ⟨g,gg⟩ := sep i j ij
    let M : V →ₗ[F] V := act g - (χ g j) • LinearMap.id
    have step (k : I) : M (v k)=(χ g k-χ g j) • v k := by
      change act g (v k)-χ g j • v k=_
      rw [eig, sub_smul]
    refine ⟨L.comp M, (χ g i-χ g j)*a,mul_ne_zero (sub_ne_zero.mpr gg) an,?_,?_⟩
    · rw [LinearMap.comp_apply,step,map_smul,li,smul_smul]
    · intro k hk
      change L (M (v k))=0
      rw [step,map_smul]
      rcases Finset.mem_insert.mp hk with kj|ks
      · simp [kj]
      · rw [ls k ks,smul_zero]

theorem character_independent [Fintype I] (v : I → V) (act : G → V →ₗ[F] V)
    (χ : G → I → F) (eig : ∀ g i, act g (v i)=χ g i • v i)
    (sep : ∀ i j, i ≠ j → ∃ g, χ g i ≠ χ g j) (nz : ∀ i, v i≠0) :
    LinearIndependent F v := by
  apply Fintype.linearIndependent_iff.mpr
  intro coeff eq i
  obtain ⟨L,a,an,li,ls⟩ := isolate v act χ eig sep i (Finset.univ.erase i) (by simp)
  have out := congrArg L eq
  rw [map_sum,map_zero] at out
  simp_rw [map_smul] at out
  rw [Finset.sum_eq_single i (fun j hj ji => by
    rw [ls j (Finset.mem_erase.mpr ⟨ji,hj⟩), smul_zero]) (by simp), li, smul_smul] at out
  exact (mul_eq_zero.mp ((smul_eq_zero.mp out).resolve_right (nz i))).resolve_right an

theorem rank_bounds_classes [Fintype I] [FiniteDimensional F V]
    (v : I → V) (act : G → V →ₗ[F] V) (χ : G → I → F)
    (eig : ∀ g i, act g (v i)=χ g i • v i)
    (sep : ∀ i j, i ≠ j → ∃ g, χ g i ≠ χ g j) (nz : ∀ i, v i≠0) :
    Fintype.card I ≤ Module.finrank F V :=
  (character_independent v act χ eig sep nz).fintype_card_le_finrank

end Characters

end OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor

#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.cube_of_product
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.residual_arm
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.vertical_orders_independent
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.residual_orders_on_plane
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.row_constant_norm
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.plane_fermat
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.column_recover
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.surface_equation
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.third_fibre_matrix
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.first_two_fibre_matrices
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.complement_second_difference
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.graph_primitive
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.distinct_scale_zeros
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.first_branch_distinct
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.surface_degree
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.cube_of_square_cube
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.twist_tag
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.fermat_quotient
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.column_pole_balance
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.column_vandermonde
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.rational_column_example
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.two_column_example
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.projected_class_genus
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.character_independent
#print axioms OMA.SemiMagicCubes.WholeSquareReciprocalColumnTorsor.rank_bounds_classes
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.column_plane
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.column_read_interval
#print axioms OMA.SemiMagicCubes.WholeSquareOneAxisJointMarks.rebase_row
#print axioms OMA.SemiMagicCubes.WholeSquareSixReadTies.physical_no_half
