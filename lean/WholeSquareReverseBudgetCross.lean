import WholeSquarePhysicalScale
import WholeSquareReverseMatchedContent
import WholeSquareReverseRowConjugate

/-! Exact crossed reconstruction and a resultant for the common reduced budgets. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseBudgetCross
open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareArrangementCross
open WholeSquarePhysicalScale WholeSquareReverseRowHeight
open WholeSquareReverseMatchedContent WholeSquareReverseRowConjugate

structure Axis (g : Grid ℤ) where
  h : ℤ
  K : ℤ
  L : ℤ
  Lpos : 0 < L
  KL : L < K
  cop : IsCoprime K L
  cube : Horizontal g h L K
  t : I → ℤ
  m : I → ℤ
  n : I → ℤ
  tpos : ∀ i, 0 < t i
  mpos : ∀ i, 0 < m i
  mn : ∀ i, m i < n i
  reduced : ∀ i, IsCoprime (m i) (n i)
  first : ∀ i, g i 1 - g i 0 = t i*m i
  outer : ∀ i, g i 2 - g i 0 = t i*n i

theorem axis_exists {g : Grid ℤ} (hg : SortedRootGrid g) : Nonempty (Axis g) := by
  obtain ⟨h,L,K,_,Lp,LK,cop,cube⟩ := reduced_ratio hg
  have widths (i : I) := WholeSquareRunge.reduced
    (sub_pos.mpr (hg.2.2.1 i (by decide : (0:I)<1)))
    (sub_pos.mpr (hg.2.2.1 i (by decide : (0:I)<2)))
  choose t m n ht hm hn first outer cop' using widths
  have mn (i : I) : m i<n i := by
    apply (mul_lt_mul_iff_right₀ (ht i)).mp
    have e := hg.2.2.1 i (by decide : (1:I)<2)
    nlinarith only [first i,outer i,e]
  exact ⟨⟨h,K,L,Lp,LK,cop.symm,cube,t,m,n,ht,hm,mn,cop',first,outer⟩⟩

def Axis.E {g : Grid ℤ} (A : Axis g) (i : I) :=
  endpointFactor A.K A.L (A.m i) (A.n i)

def Axis.G {g : Grid ℤ} (A : Axis g) (i : I) :=
  coefficientContent A.K A.L (A.m i) (A.n i)

def Axis.budget {g : Grid ℤ} (A : Axis g) (i : I) := (A.E i / A.G i).natAbs

def transpose (g : Grid ℤ) : Grid ℤ := fun i j => g j i

def Axis.common {g : Grid ℤ} (A : Axis g) := lineContent A.budget

def joint {g : Grid ℤ} (A : Axis g) (B : Axis (transpose g)) :=
  Nat.gcd A.common B.common

theorem matched_budget {g : Grid ℤ} (A : Axis g) (i : I) :
    matched A.K A.L (A.m i) (A.n i) ∣ A.G i ∧
    A.G i ∣ 3*matched A.K A.L (A.m i) (A.n i) :=
  matched_content A.cop (A.reduced i)

private theorem cube_ratio {g : Grid ℤ} (hg : SortedRootGrid g) (A : Axis g) (i : I) :
    A.K*(g i 1^3-g i 0^3)=A.L*(g i 2^3-g i 0^3) := by
  have a := AxialSearch.rectangle hg i 2 1 0
  have b := AxialSearch.rectangle hg i 2 2 0
  linear_combination A.K*a-A.L*b+A.K*A.cube.1-A.L*A.cube.2

/-- Each budget is a positive multiple of its full primitive endpoint.
It also divides the physical endpoint times the indicated quadratic. -/
theorem line_budget {g : Grid ℤ} (hg : SortedRootGrid g) (A : Axis g) (i : I) :
    0 < A.budget i ∧ rowHeight g i ∣ A.budget i ∧
    (A.budget i : ℤ) ∣ g i 2*(g i 2^2-g i 0*g i 1) ∧
    0 < A.G i ∧ A.E i = A.G i*(A.budget i : ℤ) := by
  obtain ⟨d,z,s,dp,zp,sp,hz,hs,co⟩ := WholeSquareRunge.reduced (hg.2.1 i 2) (A.tpos i)
  let x := z-s*A.n i
  let y := z-s*(A.n i-A.m i)
  have ex : g i 0=d*x := by dsimp [x]; linear_combination hz-A.outer i-A.n i*hs
  have ey : g i 1=d*y := by dsimp [y,x] at ex ⊢; linear_combination A.first i+ex+A.m i*hs
  have xp : 0 < x := pos_of_mul_pos_right (ex ▸ hg.2.1 i 0) dp.le
  have left : y=x+s*A.m i := by dsimp [x,y]; ring
  have right : z=x+s*A.n i := by dsimp [x]; ring
  have ratio : A.K*(y^3-x^3)=A.L*(z^3-x^3) := by
    have h := cube_ratio hg A i
    rw [ex,ey,hz] at h
    apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne')
    linear_combination h
  have ep := (endpoint_divisor xp sp (A.mpos i) (A.mn i) (A.Lpos.trans A.KL) co left right ratio).2.1
  have gp := (reduced_endpoint sp co left right ratio ep).1
  change 0 < A.G i at gp
  have fac := conjugate_factor xp sp (A.mpos i) (A.mn i) (A.Lpos.trans A.KL) co left right ratio
  let N := z*A.n i+x*(A.n i-A.m i)
  let v := N/(Int.gcd (x+y+z) N : ℤ)
  have eq : A.E i=A.G i*z*v := fac.2.2.1
  have vp : 0<v := fac.2.2.2.2.1
  have qeq : A.E i / A.G i=z*v := by
    rw [eq,mul_assoc,Int.mul_ediv_cancel_left _ gp.ne']
  have cast : (A.budget i : ℤ)=z*v := by
    unfold Axis.budget
    rw [qeq,Int.natAbs_of_nonneg (mul_nonneg zp.le vp.le)]
  have scale : d.natAbs ∣ rowScale g i := by
    apply Nat.dvd_gcd
    · exact ⟨x.natAbs,by simpa only [row,Int.natAbs_mul] using congrArg Int.natAbs ex⟩
    · apply Nat.dvd_gcd
      · exact ⟨y.natAbs,by simpa only [row,Int.natAbs_mul] using congrArg Int.natAbs ey⟩
      · exact ⟨z.natAbs,by simpa only [row,Int.natAbs_mul] using congrArg Int.natAbs hz⟩
  have endpt : rowHeight g i ∣ z.natAbs := by
    obtain ⟨c,hc⟩ := scale
    have dd : rowScale g i ∣ row g i 2 := by
      exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    have r : d.natAbs*z.natAbs = d.natAbs*(rowHeight g i*c) := by
      calc
        _ = row g i 2 := by simpa only [row,Int.natAbs_mul] using (congrArg Int.natAbs hz).symm
        _ = rowHeight g i*rowScale g i := (Nat.div_mul_cancel dd).symm
        _ = _ := by rw [hc]; ring
    exact ⟨c,Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr dp.ne') r⟩
  have Nv : v ∣ N := ⟨(Int.gcd (x+y+z) N : ℤ),
    (Int.ediv_mul_cancel (Int.gcd_dvd_right (x+y+z) N)).symm⟩
  have Q : s*N=z^2-x*y := by
    dsimp [N]
    linear_combination -(z*right+x*(right-left))
  refine ⟨by exact_mod_cast (show (0:ℤ)<A.budget i by rw [cast]; positivity),?_,?_,gp,?_⟩
  · unfold Axis.budget
    rw [qeq,Int.natAbs_mul]
    exact endpt.trans (dvd_mul_right _ _)
  · rw [cast,ex,ey,hz]
    obtain ⟨k,hk⟩ := Nv
    refine ⟨d^3*s*k,?_⟩
    calc
      _ = d^3*z*(z^2-x*y) := by ring
      _ = _ := by rw [←Q,hk]; ring
  · rw [eq,cast]; ring

/-- The gcd of the three exact crossed multiples still contains the height. -/
theorem grid_budget_divisor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (A : Axis g) (B : Axis (transpose g)) :
    (g 2 2).natAbs ∣ Nat.gcd (Nat.lcm (A.budget 2) (B.budget 2))
      (Nat.gcd (A.budget 2 * B.common) (B.budget 2 * A.common)) := by
  obtain ⟨l,r,c⟩ := height_dvd_endpoint_budgets hg prim A.budget B.budget
    (fun i => (line_budget hg A i).2.1)
    (fun j => (line_budget (AxialSearch.transpose_grid hg) B j).2.1)
  exact Nat.dvd_gcd l (Nat.dvd_gcd r c)

/-- Same-axis product bound, now expressed in the exact positive quotient budgets. -/
theorem grid_budget_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (A : Axis g) :
    (g 2 2).natAbs < A.budget 0*A.budget 1*A.budget 2 := by
  have h := grid_content_height hg prim A.Lpos A.KL A.cube A.m A.n A.mpos A.mn A.reduced
    (fun i => by have h := A.first i; have k := A.outer i; linear_combination A.n i*h-A.m i*k)
  change g 2 2*(A.G 0*A.G 1*A.G 2) < A.E 0*A.E 1*A.E 2 at h
  have f0 := (line_budget hg A 0).2.2.2
  have f1 := (line_budget hg A 1).2.2.2
  have f2 := (line_budget hg A 2).2.2.2
  have mul : 0 < A.G 0*A.G 1*A.G 2 := mul_pos (mul_pos f0.1 f1.1) f2.1
  rw [f0.2,f1.2,f2.2] at h
  have bound : g 2 2 < (A.budget 0:ℤ)*A.budget 1*A.budget 2 := by
    apply (mul_lt_mul_iff_right₀ mul).mp
    calc
      _ = g 2 2*(A.G 0*A.G 1*A.G 2) := by ring
      _ < (A.G 0*(A.budget 0:ℤ))*(A.G 1*A.budget 1)*(A.G 2*A.budget 2) := h
      _ = _ := by ring
  exact_mod_cast (show ((g 2 2).natAbs:ℤ) < (A.budget 0:ℤ)*A.budget 1*A.budget 2 by
    rwa [Int.natAbs_of_nonneg (hg.2.1 2 2).le])

def lastPolynomial (x A B : ℤ) := x*((A+B)*x-A*B)

def vandermonde (x y z : ℤ) := (y-x)*(z-x)*(z-y)

/-- Interpolation with integer multipliers retains the whole modulus. -/
theorem interpolate {d X Y Z A B : ℤ}
    (hx : d ∣ lastPolynomial X A B) (hy : d ∣ lastPolynomial Y A B)
    (hz : d ∣ lastPolynomial Z A B) :
    d ∣ vandermonde X Y Z*(Int.gcd (A+B) (A*B) : ℤ) := by
  have ha : d ∣ vandermonde X Y Z*(A+B) := by
    rw [show vandermonde X Y Z*(A+B) =
      (Z-Y)*lastPolynomial X A B-(Z-X)*lastPolynomial Y A B+
        (Y-X)*lastPolynomial Z A B by unfold vandermonde lastPolynomial; ring]
    exact dvd_add (dvd_sub (hx.mul_left _) (hy.mul_left _)) (hz.mul_left _)
  have hb : d ∣ vandermonde X Y Z*(A*B) := by
    rw [show vandermonde X Y Z*(A*B) =
      (Y+Z)*(Z-Y)*lastPolynomial X A B-(X+Z)*(Z-X)*lastPolynomial Y A B+
        (X+Y)*(Y-X)*lastPolynomial Z A B by unfold vandermonde lastPolynomial; ring]
    exact dvd_add (dvd_sub (hx.mul_left _) (hy.mul_left _)) (hz.mul_left _)
  rw [show vandermonde X Y Z*(Int.gcd (A+B) (A*B) : ℤ) =
    (vandermonde X Y Z*(A+B)) * (A+B).gcdA (A*B) +
    (vandermonde X Y Z*(A*B)) * (A+B).gcdB (A*B) by rw [Int.gcd_eq_gcd_ab]; ring]
  exact dvd_add (ha.mul_right _) (hb.mul_right _)

def outerGap (g : Grid ℤ) := g 2 2^3-g 2 0^3
def tailGap (g : Grid ℤ) := g 2 2^3-g 2 1^3

def resultant (g : Grid ℤ) :=
  vandermonde (g 0 2^3) (g 1 2^3) (g 2 2^3) *
    (Int.gcd (outerGap g+tailGap g) (outerGap g*tailGap g) : ℤ)

private theorem common_dvd_budget {g : Grid ℤ} (A : Axis g) (i : I) :
    A.common ∣ A.budget i := by
  unfold Axis.common lineContent
  fin_cases i
  · exact Nat.gcd_dvd_left _ _
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

/-- The common budget on an axis divides the endpoint polynomial on each line. -/
theorem common_polynomial {g : Grid ℤ} (hg : SortedRootGrid g) (A : Axis g) (i : I) :
    (A.common:ℤ) ∣ lastPolynomial (g i 2^3) (outerGap g) (tailGap g) := by
  have d : (A.common:ℤ) ∣ (A.budget i:ℤ) := by exact_mod_cast common_dvd_budget A i
  have f := d.trans (line_budget hg A i).2.2.1
  have a : g i 2^3-g i 0^3=outerGap g := by
    unfold outerGap
    linear_combination AxialSearch.rectangle hg i 2 2 0
  have b : g i 2^3-g i 1^3=tailGap g := by
    unfold tailGap
    linear_combination AxialSearch.rectangle hg i 2 2 1
  rw [←a,←b]
  have eq : lastPolynomial (g i 2^3) (g i 2^3-g i 0^3) (g i 2^3-g i 1^3) =
      (g i 2*(g i 2^2-g i 0*g i 1)) *
        (g i 2^2*(g i 2^4+g i 2^2*g i 0*g i 1+(g i 0*g i 1)^2)) := by
    unfold lastPolynomial
    ring
  rw [eq]
  exact f.mul_right _

theorem common_resultant {g : Grid ℤ} (hg : SortedRootGrid g) (A : Axis g) :
    (A.common:ℤ) ∣ resultant g :=
  interpolate (common_polynomial hg A 0) (common_polynomial hg A 1) (common_polynomial hg A 2)

theorem joint_resultant {g : Grid ℤ} (hg : SortedRootGrid g)
    (A : Axis g) (B : Axis (transpose g)) :
    (joint A B : ℤ) ∣ (Int.gcd (resultant g) (resultant (transpose g)) : ℤ) := by
  have a : (joint A B : ℤ) ∣ (A.common : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left A.common B.common
  have b : (joint A B : ℤ) ∣ (B.common : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right A.common B.common
  exact Int.dvd_coe_gcd (a.trans (common_resultant hg A))
    (b.trans (common_resultant (AxialSearch.transpose_grid hg) B))

#print axioms axis_exists
#print axioms matched_budget
#print axioms line_budget
#print axioms grid_budget_divisor
#print axioms grid_budget_product
#print axioms interpolate
#print axioms common_polynomial
#print axioms joint_resultant

def edge {F : Type*} [CommRing F] (x a b : F) :=
  (x+b)*((x+b)^2-x*(x+a))

private theorem first_collision {F : Type*} [Field F] {x a b c d : F}
    (h : ¬ (a=0 ∧ b=0)) (v : ¬ (c=0 ∧ d=0))
    (r₀ : edge x a b=0) (r₁ : edge (x+c) a b=0) (r₂ : edge (x+d) a b=0)
    (s₀ : edge x c d=0) (s₁ : edge (x+a) c d=0) (s₂ : edge (x+b) c d=0) :
    a=0 ∧ b≠0 := by
  have bn : b≠0 := by
    intro b0
    have an : a≠0 := fun a0 => h ⟨a0,b0⟩
    have zero {Y : F} (e : edge Y a b=0) : Y=0 := by
      have f : a*Y^2=0 := by unfold edge at e; rw [b0] at e; linear_combination -e
      by_contra yn
      exact (pow_ne_zero 2 yn) ((mul_eq_zero.mp f).resolve_left an)
    exact v ⟨by linear_combination zero r₁-zero r₀,by linear_combination zero r₂-zero r₀⟩
  have ab : a≠b := by
    intro eb
    have zero {Y : F} (e : edge Y a b=0) : Y+b=0 := by
      have f : b*(Y+b)^2=0 := by unfold edge at e; rw [eb] at e; linear_combination e
      by_contra yn
      exact (pow_ne_zero 2 yn) ((mul_eq_zero.mp f).resolve_left bn)
    exact v ⟨by linear_combination zero r₁-zero r₀,by linear_combination zero r₂-zero r₀⟩
  refine ⟨?_,bn⟩
  by_contra an
  have fa : a*((2*d-c)*(2*x+a+d)+d^2)=0 := by
    unfold edge at s₀ s₁
    linear_combination s₁-s₀
  have fb : b*((2*d-c)*(2*x+b+d)+d^2)=0 := by
    unfold edge at s₀ s₂
    linear_combination s₂-s₀
  have A := (mul_eq_zero.mp fa).resolve_left an
  have B := (mul_eq_zero.mp fb).resolve_left bn
  have e : (b-a)*(2*d-c)=0 := by linear_combination B-A
  have k := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ab.symm)
  have dz : d = 0 := by
    rw [k,zero_mul,zero_add] at A
    by_contra hn
    exact (pow_ne_zero 2 hn) A
  exact v ⟨by linear_combination -k+2*dz,dz⟩

/-- All six endpoint equations force a collapsed axis or the stated
exceptional pattern in characteristic three. -/
theorem six_edges_shape {F : Type*} [Field F] {x a b c d : F}
    (r₀ : edge x a b=0) (r₁ : edge (x+c) a b=0) (r₂ : edge (x+d) a b=0)
    (s₀ : edge x c d=0) (s₁ : edge (x+a) c d=0) (s₂ : edge (x+b) c d=0) :
    (a=0 ∧ b=0) ∨ (c=0 ∧ d=0) ∨
      ((3:F)=0 ∧ x=b ∧ b=d ∧ b≠0 ∧ x+b+d=0) := by
  by_cases h : a=0 ∧ b=0
  · exact Or.inl h
  by_cases v : c=0 ∧ d=0
  · exact Or.inr (Or.inl v)
  apply Or.inr
  apply Or.inr
  obtain ⟨rfl,bn⟩ := first_collision h v r₀ r₁ r₂ s₀ s₁ s₂
  obtain ⟨rfl,dn⟩ := first_collision v h s₀ s₁ s₂ r₀ r₁ r₂
  have factor {t u : F} (un : u≠0) (e : edge t 0 u=0) : (t+u)*(2*t+u)=0 := by
    have f : u*((t+u)*(2*t+u))=0 := by unfold edge at e; linear_combination e
    exact (mul_eq_zero.mp f).resolve_left un
  have R₀ := factor bn r₀
  have R₂ := factor bn r₂
  have S₀ := factor dn s₀
  have S₂ := factor dn s₂
  by_cases z : x+b+d=0
  · have xb : x+b≠0 := by intro e; exact dn (by linear_combination z-e)
    have xd : x+d≠0 := by intro e; exact bn (by linear_combination z-e)
    have R := (mul_eq_zero.mp R₀).resolve_left xb
    have S := (mul_eq_zero.mp S₀).resolve_left xd
    have t : (3:F)*d=0 := by linear_combination 2*z+S-2*R
    have three := (mul_eq_zero.mp t).resolve_right dn
    have bd : b=d := by linear_combination R-S
    exact ⟨three,by linear_combination z+bd-b*three,bd,bn,z⟩
  · have R := (mul_eq_zero.mp R₂).resolve_left (by simpa only [add_right_comm] using z)
    have S := (mul_eq_zero.mp S₂).resolve_left z
    have e : d=b := by linear_combination R-S
    have f : 2*x+3*b=0 := by linear_combination R-2*e
    rcases mul_eq_zero.mp R₀ with u|u
    · exact False.elim (bn (by linear_combination f-2*u))
    · have h : (2:F)*b=0 := by linear_combination f-u
      have two := (mul_eq_zero.mp h).resolve_right bn
      exact False.elim (bn (by simpa only [two,zero_mul,zero_add] using u))

private theorem row_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g i j^3-g i 0^3=g 0 j^3-g 0 0^3 := by
  linear_combination AxialSearch.rectangle hg i 0 j 0

private theorem row_edge {g : Grid ℤ} (hg : SortedRootGrid g) (A : Axis g) (i : I) :
    (A.common:ℤ) ∣ edge (g i 0^3) (g 0 1^3-g 0 0^3) (g 0 2^3-g 0 0^3) := by
  let a := g 0 1^3-g 0 0^3
  let b := g 0 2^3-g 0 0^3
  have ea : g i 1^3 = g i 0^3+a := by dsimp [a]; linear_combination row_gap hg i 1
  have eb : g i 2^3 = g i 0^3+b := by dsimp [b]; linear_combination row_gap hg i 2
  have ec : outerGap g=b := row_gap hg 2 2
  have ed : tailGap g=b-a := by
    unfold tailGap
    dsimp [a,b]
    linear_combination row_gap hg 2 2-row_gap hg 2 1
  have m := common_polynomial hg A i
  rw [eb,ec,ed] at m
  convert m using 1
  unfold edge lastPolynomial
  ring

private theorem h_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (A : Axis g) {d : ℤ}
    (a : d ∣ g 0 1^3-g 0 0^3) (b : d ∣ g 0 2^3-g 0 0^3) : d ∣ A.h := by
  rw [←row_gap hg 2 1,A.cube.1] at a
  rw [←row_gap hg 2 2,A.cube.2] at b
  obtain ⟨u,v,e⟩ := A.cop
  rw [show A.h=u*(A.h*A.K)+v*(A.h*A.L) by linear_combination -A.h*e]
  exact dvd_add (b.mul_left _) (a.mul_left _)

private theorem mod_nine_corner {x y z w : ℤ} (eq : x^3+w^3=y^3+z^3)
    (nz : (x:ZMod 3)^3≠0) (hy : (y:ZMod 3)^3=-(x:ZMod 3)^3)
    (hz : (z:ZMod 3)^3=-(x:ZMod 3)^3) (hw : (w:ZMod 3)^3=0) : False := by
  have neg_pair : ∀ x y : ZMod 9, let red := ZMod.castHom (by decide : 3∣9) (ZMod 3)
      (red x)^3≠0 → (red y)^3=-(red x)^3 → y^3= -x^3 := by decide
  have zero_cube : ∀ x : ZMod 9, let red := ZMod.castHom (by decide : 3∣9) (ZMod 3)
      (red x)^3=0 → x^3=0 := by decide
  have nonzero_cube : ∀ x : ZMod 9, let red := ZMod.castHom (by decide : 3∣9) (ZMod 3)
      (red x)^3≠0 → 3*x^3≠0 := by decide
  have y9 := neg_pair (x:ZMod 9) (y:ZMod 9)
  have z9 := neg_pair (x:ZMod 9) (z:ZMod 9)
  have w9 := zero_cube (w:ZMod 9)
  have nz9 := nonzero_cube (x:ZMod 9)
  simp only [map_intCast] at y9 z9 w9 nz9
  have e := congrArg (fun q : ℤ => (q:ZMod 9)) eq
  push_cast at e
  exact nz9 nz (by linear_combination e+y9 nz hy+z9 nz hz-w9 hw)

/-- The joint gcd is supported on the contents of the two axes.
The field exception at three is excluded by the corner identity modulo nine. -/
theorem joint_prime_support {g : Grid ℤ} (hg : SortedRootGrid g)
    (A : Axis g) (B : Axis (transpose g)) {p : ℕ} (hp : p.Prime)
    (div : p ∣ joint A B) : (p:ℤ) ∣ A.h ∨ (p:ℤ) ∣ B.h := by
  let _ : Fact p.Prime := ⟨hp⟩
  have da : (p:ℤ) ∣ (A.common:ℤ) := by
    exact_mod_cast div.trans (Nat.gcd_dvd_left A.common B.common)
  have db : (p:ℤ) ∣ (B.common:ℤ) := by
    exact_mod_cast div.trans (Nat.gcd_dvd_right A.common B.common)
  let x : ZMod p := (g 0 0 : ZMod p)^3
  let a : ZMod p := (g 0 1 : ZMod p)^3-x
  let b : ZMod p := (g 0 2 : ZMod p)^3-x
  let c : ZMod p := (g 1 0 : ZMod p)^3-x
  let d : ZMod p := (g 2 0 : ZMod p)^3-x
  have r (i : I) : edge ((g i 0 : ZMod p)^3) a b=0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (da.trans (row_edge hg A i))
    unfold edge at e ⊢
    dsimp [a,b,x]
    push_cast at e
    exact e
  have s (j : I) : edge ((g 0 j : ZMod p)^3) c d=0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (db.trans (row_edge (AxialSearch.transpose_grid hg) B j))
    unfold edge at e ⊢
    dsimp [c,d,x]
    push_cast at e
    exact e
  have e1 : x+c=(g 1 0 : ZMod p)^3 := by dsimp [x,c]; ring
  have e2 : x+d=(g 2 0 : ZMod p)^3 := by dsimp [x,d]; ring
  have f1 : x+a=(g 0 1 : ZMod p)^3 := by dsimp [x,a]; ring
  have f2 : x+b=(g 0 2 : ZMod p)^3 := by dsimp [x,b]; ring
  have collapse := six_edges_shape (r 0)
    (e1.symm ▸ r 1) (e2.symm ▸ r 2) (s 0) (f1.symm ▸ s 1) (f2.symm ▸ s 2)
  rcases collapse with ⟨a0,b0⟩|⟨c0,d0⟩|⟨h3,xb,bd,bn,t⟩
  · refine Or.inl (h_dvd hg A ?_ ?_)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact a0
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact b0
  · refine Or.inr (h_dvd (AxialSearch.transpose_grid hg) B ?_ ?_)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact c0
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact d0

  · exfalso
    have d3 : (p:ℤ) ∣ (3:ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast h3)
    have p3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (by exact_mod_cast d3)
    subst p
    change x=b at xb
    change x+b+d=0 at t
    have nx : x≠0 := by rw [xb]; exact bn
    have fb : x+b= -x := by linear_combination x*h3-xb
    have fd : x+d= -x := by rw [←bd]; exact fb
    have far := congrArg (fun q : ℤ => (q:ZMod 3)) (AxialSearch.rectangle hg 0 2 0 2)
    push_cast at far
    change x+(g 2 2:ZMod 3)^3=(g 2 0:ZMod 3)^3+(g 0 2:ZMod 3)^3 at far
    have far0 : (g 2 2:ZMod 3)^3=0 := by linear_combination far-f2-e2+t
    exact mod_nine_corner (by simpa only [add_comm] using AxialSearch.rectangle hg 0 2 0 2)
      nx (f2.symm.trans fb) (e2.symm.trans fd) far0

private theorem base_offsets {g : Grid ℤ} (hg : SortedRootGrid g) (A : Axis g) {d : ℤ}
    (dh : d ∣ A.h) (j : I) : d ∣ g 0 j^3-g 0 0^3 := by
  fin_cases j
  · exact (sub_self (g 0 0^3)).symm ▸ dvd_zero d
  · change d ∣ g 0 1^3-g 0 0^3
    rw [←row_gap hg 2 1,A.cube.1]
    exact dh.mul_right _
  · change d ∣ g 0 2^3-g 0 0^3
    rw [←row_gap hg 2 2,A.cube.2]
    exact dh.mul_right _

theorem root_unit_shared {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (A : Axis g) (B : Axis (transpose g)) {p : ℕ} (hp : p.Prime)
    (a : (p:ℤ) ∣ A.h) (b : (p:ℤ) ∣ B.h) : ∀ i j, ¬ (p:ℤ) ∣ g i j :=
  primitive_units_of_gap_content hg prim hp
    (base_offsets (AxialSearch.transpose_grid hg) B b) (base_offsets hg A a)

/-- Every prime shared by the joint budget and the actual height belongs
to exactly one axial gap content. -/
theorem joint_height_prime_support {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (A : Axis g) (B : Axis (transpose g)) {p : ℕ} (hp : p.Prime)
    (div : p ∣ joint A B) (height : (p:ℤ) ∣ g 2 2) :
    ((p:ℤ) ∣ A.h ∧ ¬ (p:ℤ) ∣ B.h) ∨ ((p:ℤ) ∣ B.h ∧ ¬ (p:ℤ) ∣ A.h) := by
  rcases joint_prime_support hg A B hp div with a|b
  · exact Or.inl ⟨a,fun b => root_unit_shared hg prim A B hp a b 2 2 height⟩
  · exact Or.inr ⟨b,fun a => root_unit_shared hg prim A B hp a b 2 2 height⟩

/-- The normalized resonance survives at arbitrary finite depth. -/
theorem endpoint_resonance {M : ℕ} {K L m n : ℤ}
    (hl : (L:ZMod M)=2*(K:ZMod M)) (hm : (m:ZMod M)=2*(n:ZMod M)) :
    (M:ℤ) ∣ endpointFactor K L m n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  unfold endpointFactor
  push_cast
  rw [hl,hm]
  ring

/-- In the centre-missing control all four complete lines meet the
endpoint condition at 19, and both axial contents are units there. -/
theorem exterior_eight_control :
    let c : Grid (ZMod 19) := ![![1,7,8],![11,17,18],![12,18,0]]
    let r : Grid (ZMod 19) := ![![1,4,2],![16,0,8],![15,8,0]]
    (∀ i j, c i j+c 0 0=c i 0+c 0 j) ∧
    (∀ i j, (i,j)≠(1,1) → (r i j)^3=c i j) ∧
    (∀ w : ZMod 19, w^3≠c 1 1) ∧
    (∀ i, i≠1 → r i 2*((r i 2)^2-r i 0*r i 1)=0) ∧
    (∀ j, j≠1 → r 2 j*((r 2 j)^2-r 0 j*r 1 j)=0) ∧
    (∀ i j, i≠j → c 0 i≠c 0 j) ∧
    (∀ i j, i≠j → c i 0≠c j 0) := by
  decide

#print axioms six_edges_shape
#print axioms joint_prime_support
#print axioms root_unit_shared
#print axioms joint_height_prime_support
#print axioms endpoint_resonance
#print axioms exterior_eight_control
end OMA.SemiMagicCubes.WholeSquareReverseBudgetCross
