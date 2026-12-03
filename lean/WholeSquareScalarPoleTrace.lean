import WholeSquareScalarMixedTower
import WholeSquareScalarMonodromy

/-! Branch label relations and the physical pole in a cyclic quotient
of the full array on a fixed nonsplit Vandermonde level. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarPoleTrace
open WholeSquareDirectionCharacters (F)

def point {I : Type*} [DecidableEq I] (i j : I) : F := if j=i then 1 else 0

/-- Two differences on three labels stay independent modulo the branch
relation if a fourth label has nonzero weight. -/
theorem two_differences {I : Type*} [DecidableEq I] {i j k l : I} {e : I → F}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (li : l≠i) (lj : l≠j) (lk : l≠k)
    (el : e l≠0) {a b c : F}
    (rel : ∀ n,a*(point i n-point j n)+b*(point i n-point k n)=c*e n) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h := rel l
  simp only [point,if_neg li,if_neg lj,if_neg lk,sub_self,mul_zero,add_zero] at h
  have cz : c=0 := (mul_eq_zero.mp h.symm).resolve_right el
  subst c
  have u := rel j
  have v := rel k
  simp [point,ij.symm,jk] at u
  simp [point,ik.symm,jk.symm] at v
  exact ⟨u,v,rfl⟩

/-- Mixed edges span the degree-zero label lattice: each difference
within an axis is a difference of two incident mixed edges. -/
theorem mixed_edge_span {A : Type*} [AddCommGroup A] (s t : Fin 3 → A) (i j : Fin 3) :
    s i-s j=(s i-t 0)-(s j-t 0) ∧ t i-t j=(s 0-t j)-(s 0-t i) := by
  constructor <;> abel

theorem toric_graph : 6+1-3=4 ∧ 6+1-5=2 ∧ 3^4=81 := by decide

/-- Each colour has total pole weight zero. If two active weights agree,
all three coincide. Otherwise its two active weights are opposite. -/
theorem color_digits : ∀ a b c : F,a+b+c=0 →
    ((a=b ∧ b=c) ∨ (a≠b ∧ b≠c ∧ a≠c ∧ (a=0 ∨ b=0 ∨ c=0))) := by decide +kernel

/-- A collision of respectively equal or opposite active weights
leaves a ramified or an unramified attaching point. -/
theorem node_digits : ∀ a b : F,a≠0 → b≠0 →
    ((a+b=0 ↔ a≠b) ∧ (a=b → a+b≠0)) := by decide +kernel

/-- Pole factors differ by a unit cube when the three ordered marks
are put at 0,1,infinity in a fractional linear coordinate. -/
theorem pole_fermat {K : Type*} [Field K] {x y z : K} (zx : z-x≠0) :
    let v := (z-y)/(z-x)
    v*(1-v)=(z-y)*(y-x)*(z-x)/(z-x)^3 := by
  dsimp only
  field_simp [zx]; ring

/-- All six pole weights are equal in the product of one horizontal
and one vertical physical gap, even if the pivot lies on one gap. -/
theorem normalized_gap {K : Type*} [Field K] {s t a b c d v : K}
    (mixed : s-t≠0) (sv : v-s≠0) (tv : v-t≠0)
    (av : v-a≠0) (bv : v-b≠0) (cv : v-c≠0) (dv : v-d≠0) :
    let raw := fun x y => (x-y)/((v-x)*(v-y))
    ((raw a t-raw b t)/raw s t)*((raw s d-raw s c)/raw s t)=
      (a-b)*(c-d)*(v-s)^2*(v-t)^2/
        ((s-t)^2*(v-a)*(v-b)*(v-c)*(v-d)) := by
  dsimp only
  field_simp [mixed,sv,tv,av,bv,cv,dv]; ring

/-- Each column mark in the three-column chart determines the
physical ratio to the pivot after the pole is specified. -/
theorem affine_reconstruction {K : Type*} [Field K] {s t v : K}
    (s0 : s≠0) (v0 : v≠0) (sv : v-s≠0) (tv : v-t≠0) :
    ((s-t)/((v-s)*(v-t)))/(s/((v-s)*v))=v*(s-t)/(s*(v-t)) := by
  field_simp [s0,v0,sv,tv]

def markedPoleDigit (k a : F) (target label : Fin 3) :=
  a-k+(if label=0 then k else 0)-(if label=target then k else 0)

/-- If just one mixed scalar edge remains after an absolute mark, its
two end weights can be equal and nonzero only in the two listed cases. -/
theorem absolute_active_pair : ∀ k a : F,∀ i j : Fin 3,k≠0 →
    markedPoleDigit k a i i=markedPoleDigit k (-a) j j →
    markedPoleDigit k a i i≠0 → a=0 ∧ (i=0 ↔ j=0) := by decide +kernel

/-- Along a tie line, one same-parity difference on each side has
simple order. The only combination unramified at every line is a
power of the fixed Vandermonde ratio. -/
theorem tie_line_kernel {G : Type*} [AddCommGroup G] (a b : Fin 3 → G) :
    (∀ i j,a i+b j=0) ↔ ∃ k : G,(∀ i,a i=k) ∧ (∀ j,b j= -k) := by
  constructor
  · intro h
    refine ⟨a 0,fun i => ?_,fun j => ?_⟩
    · have u := h i 0
      have v := h 0 0
      exact add_right_cancel (u.trans v.symm)
    · calc
        b j=b j-(a 0+b j) := by rw [h,sub_zero]
        _= -a 0 := by abel
  · rintro ⟨k,ha,hb⟩ i j
    rw [ha,hb,add_neg_cancel]

#print axioms tie_line_kernel
#print axioms absolute_active_pair
#print axioms two_differences
#print axioms mixed_edge_span
#print axioms color_digits
#print axioms node_digits
#print axioms toric_graph
#print axioms pole_fermat
#print axioms normalized_gap
#print axioms affine_reconstruction
end OMA.SemiMagicCubes.WholeSquareScalarPoleTrace
