import WholeSquareAxialSaturationGrid
import Mathlib.RingTheory.Norm.Basic

/-! The 2-Kummer coordinate on the actual gap curves and its two-axis tests. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterTwoDescent

open WeierstrassCurve
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₄)
open ExclusiveDiagonalReduction (addX_c eqn_c equation_c negY_c)
open WholeSquareAxialHeightBridge WholeSquareAxialSaturation

theorem line_square {K : Type*} [Field K] {a b y z m θ k : K}
    (t : θ^3=k) (e : y^2=a^3-k) (chord : z=y+m*(b-a))
    (slope : m*(y+z)=a^2+a*b+b^2) :
    (a-θ)*(b-θ)*(m^2-a-b-θ) = (y+m*(θ-a))^2 := by
  have f : a^2+a*b+b^2-m*(2*y+m*(b-a))=0 := by
    rw [chord] at slope
    linear_combination -slope
  linear_combination -t - e + (θ-a)*f

def kummer {K : Type*} [Field K] (θ : K) {D : ℚ} : Point D → K
  | .zero => 1
  | .some x _ _ => (x:K)-θ

theorem kummer_ne_zero {K : Type*} [Field K] {θ : K}
    (irr : ∀ x : ℚ, (x:K) ≠ θ) {D : ℚ} (P : Point D) : kummer θ P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h => exact sub_ne_zero.mpr (irr x)

theorem kummer_add {K : Type*} [Field K] [CharZero K] {θ : K} {D : ℚ}
    (t : θ^3=((432*D^2:ℚ):K)) (P Q : Point D) :
    IsSquare (kummer θ P * kummer θ Q * kummer θ (P+Q)) := by
  cases P with
  | zero =>
    change IsSquare (kummer θ (0:Point D) * kummer θ Q * kummer θ (0+Q))
    exact ⟨kummer θ Q, by simp [kummer]⟩
  | some a y A =>
    cases Q with
    | zero =>
      change IsSquare (kummer θ (.some a y A) * kummer θ (0:Point D) *
        kummer θ (.some a y A+0))
      exact ⟨(a:K)-θ, by simp [kummer]⟩
    | some b z B =>
      have ea : y^2 = a^3-432*D^2 := by simpa [sub_eq_add_neg] using eqn_c A.1
      have eb : z^2 = b^3-432*D^2 := by simpa [sub_eq_add_neg] using eqn_c B.1
      by_cases ab : a=b
      · subst b
        have split : z=y ∨ z= -y := by
          have sq : z^2=y^2 := eb.trans ea.symm
          exact (sq_eq_sq_iff_eq_or_eq_neg).mp sq
        rcases split with same|opp
        · subst z
          by_cases yy : y=0
          · rw [Affine.Point.add_of_Y_eq rfl (by rw [negY_c,yy,neg_zero])]
            exact ⟨(a:K)-θ, by simp [kummer]⟩
          · have yn : y ≠ (E D).negY a y := by
              rw [negY_c]
              exact fun h => yy (by linarith)
            let m : ℚ := 3*a^2/(2*y)
            have S : (E D).slope a a y y=m := by
              rw [Affine.slope_of_Y_ne rfl yn]
              simp only [negY_c,curve_a₁,curve_a₂,curve_a₄]
              dsimp only [m]
              ring
            have mul : m*(y+y)=a^2+a*a+a^2 := by
              dsimp only [m]
              field_simp [yy]
              ring
            rw [Affine.Point.add_self_of_Y_ne yn]
            refine ⟨(y:K)+(m:K)*(θ-(a:K)), ?_⟩
            simp only [kummer,addX_c,S,Rat.cast_sub,Rat.cast_pow]
            simpa only [pow_two] using
              (line_square (a:=(a:K)) (b:=(a:K)) (y:=(y:K)) (z:=(y:K))
                (m:=(m:K)) t (by exact_mod_cast ea) (by ring) (by exact_mod_cast mul))
        · subst z
          rw [Affine.Point.add_of_Y_eq rfl (by rw [negY_c,neg_neg])]
          exact ⟨(a:K)-θ, by simp [kummer]⟩
      · let m : ℚ := (y-z)/(a-b)
        have S : (E D).slope a b y z=m := Affine.slope_of_X_ne ab
        have chord : z=y+m*(b-a) := by
          dsimp only [m]
          field_simp [sub_ne_zero.mpr ab]
          ring
        have mul : m*(y+z)=a^2+a*b+b^2 := by
          dsimp only [m]
          field_simp [sub_ne_zero.mpr ab]
          linear_combination ea-eb
        rw [Affine.Point.add_of_X_ne ab]
        refine ⟨(y:K)+(m:K)*(θ-(a:K)), ?_⟩
        simp only [kummer,addX_c,S,Rat.cast_sub,Rat.cast_pow]
        rw [←pow_two]
        exact line_square (z:=(z:K)) t (by exact_mod_cast ea) (by exact_mod_cast chord)
          (by exact_mod_cast mul)

private theorem square_remove {K : Type*} [Field K] {a b : K} (b0 : b ≠ 0)
    (h : IsSquare (a*b^2)) : IsSquare a := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q/b,?_⟩
  field_simp
  simpa [pow_two] using hq

theorem square_product_iff {K : Type*} [Field K] {a b : K} (hb : b ≠ 0)
    (hs : IsSquare b) : IsSquare (a*b) ↔ IsSquare a := by
  obtain ⟨z,hz⟩ := hs
  have hz0 : z ≠ 0 := by rintro rfl; apply hb; simpa using hz
  rw [←pow_two] at hz
  rw [hz]
  exact ⟨square_remove hz0,fun h => h.mul ⟨z,pow_two z⟩⟩

theorem triple_kummer_iff {K : Type*} [Field K] [CharZero K] {θ : K} {D : ℚ}
    (t : θ^3=((432*D^2:ℚ):K)) (irr : ∀ x : ℚ, (x:K) ≠ θ) (P Q R : Point D) :
    IsSquare (kummer θ (P+Q+R)) ↔ IsSquare (kummer θ P*kummer θ Q*kummer θ R) := by
  let a := kummer θ (P+Q+R)
  let b := kummer θ P*kummer θ Q*kummer θ R
  let z := kummer θ (P+Q)
  have sq : IsSquare ((a*b)*z^2) := by
    have factor : (a*b)*z^2 =
        (kummer θ P*kummer θ Q*z)*(z*kummer θ R*a) := by
      dsimp only [a,b,z]
      ring
    rw [factor]
    exact (kummer_add t P Q).mul (kummer_add t (P+Q) R)
  have ab := square_remove (kummer_ne_zero irr (P+Q)) sq
  have an := kummer_ne_zero irr (P+Q+R)
  have bn := mul_ne_zero (mul_ne_zero (kummer_ne_zero irr P) (kummer_ne_zero irr Q))
    (kummer_ne_zero irr R)
  change IsSquare a ↔ IsSquare b
  constructor
  · intro hs
    exact (square_product_iff an hs).mp (by rwa [mul_comm])
  · intro hs
    exact (square_product_iff bn hs).mp ab

theorem root_width_class {K : Type*} [Field K] [CharZero K] {t x y : K}
    (s : y-x ≠ 0) (gap : t^3=4*(y^3-x^3)) :
    (3*t^3/(y-x)-3*t^2)*(t^2+t*(y-x)+(y-x)^2) = (3*t*(x+y))^2 := by
  field_simp
  linear_combination t^2*gap

theorem root_width_square_iff {K : Type*} [Field K] [CharZero K] {t x y : K}
    (t0 : t ≠ 0) (s : y-x ≠ 0) (p : x+y ≠ 0) (gap : t^3=4*(y^3-x^3)) :
    IsSquare (3*t^3/(y-x)-3*t^2) ↔ IsSquare (t^2+t*(y-x)+(y-x)^2) := by
  have e := root_width_class s gap
  have c := mul_ne_zero (mul_ne_zero (by norm_num : (3:K) ≠ 0) t0) p
  have prod : IsSquare ((3*t^3/(y-x)-3*t^2)*(t^2+t*(y-x)+(y-x)^2)) :=
    ⟨_, e.trans (pow_two _)⟩
  have an := left_ne_zero_of_mul (e ▸ pow_ne_zero 2 c : _)
  have bn := right_ne_zero_of_mul (e ▸ pow_ne_zero 2 c : _)
  exact ⟨fun h => (square_product_iff an h).mp (by rwa [mul_comm]),
    fun h => (square_product_iff bn h).mp prod⟩

/-- Coordinates in the basis $1,\theta,\theta^2$ of the real cubic field. -/
structure CubicBasis {K : Type*} [Field K] (θ : K) : Prop where
  span : ∀ z : K, ∃ a b c : ℚ, z=(a:K)+(b:K)*θ+(c:K)*θ^2
  independent : ∀ a b c : ℚ, (a:K)+(b:K)*θ+(c:K)*θ^2=0 →
    a=0 ∧ b=0 ∧ c=0

private theorem rational_tangent_preimage {k x a b c : ℚ} (e0 : a^2+2*k*b*c=x)
    (e1 : 2*a*b+k*c^2 = -1) (e2 : b^2+2*a*c=0) :
    ∃ v w : ℚ, w ≠ 0 ∧ w^2=v^3-k ∧ (3*v^2/(2*w))^2-v-v=x := by
  have c0 : c ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := by nlinarith only [e2]
    norm_num [b0] at e1
  let v := b/c
  let w := -1/c
  have w0 : w ≠ 0 := div_ne_zero (by norm_num) c0
  have prod : c^2*(v^3-k)=1 := by
    calc
      _ = -(2*a*b+k*c^2) := by
        dsimp only [v]
        field_simp [c0]
        linear_combination b*e2
      _ = 1 := by rw [e1]; norm_num
  have wEq : w^2=v^3-k := by
    calc
      w^2 = 1/c^2 := by simp [w,div_pow]
      _ = v^3-k := (div_eq_iff (pow_ne_zero _ c0)).mpr (by rw [mul_comm,prod])
  have aEq : a=-(v^2*c)/2 := by
    dsimp only [v]
    field_simp [c0]
    linear_combination e2
  have bEq : b=v*c := (div_mul_cancel₀ _ c0).symm
  have mEq : 3*v^2/(2*w) = -(3*v^2*c)/2 := by
    dsimp only [w]
    field_simp [c0]
  refine ⟨v,w,w0,wEq,?_⟩
  calc
    _ = (v^4/4+2*k*v)*c^2 := by rw [mEq]; linear_combination 2*v*prod
    _ = x := by rw [←e0,aEq,bEq]; ring

private def pointOfEq {D x y : ℚ} (dn : D ≠ 0) (e : y^2=x^3-432*D^2) :
    Point D := .some x y (by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero _).mp
  · apply equation_c
    simpa [sub_eq_add_neg] using e
  · simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,dn])

private def xCoord {D : ℚ} : Point D → Option ℚ
  | .zero => none
  | .some x _ _ => some x

private theorem same_abscissa {D : ℚ} {P Q : Point D} (h : xCoord P=xCoord Q) :
    P=Q ∨ P= -Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => exact Or.inl rfl
    | some x y q => simp [xCoord] at h
  | some x y p =>
    cases Q with
    | zero => simp [xCoord] at h
    | some z w q =>
      have e : x=z := Option.some.inj h
      subst z
      have s : y^2=w^2 := (eqn_c p.1).trans (eqn_c q.1).symm
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp s) with e|e
      · exact Or.inl (by subst y; rfl)
      · exact Or.inr (by subst y; simp [Affine.Point.neg_some])

/-- Over the cubic field itself, the kernel of $x-\theta$ is exactly
doubling on the original rational curve, including infinity. -/
theorem kummer_half_iff {K : Type*} [Field K] [CharZero K] {θ : K} {D : ℚ}
    (dn : D ≠ 0) (t : θ^3=((432*D^2:ℚ):K)) (cb : CubicBasis θ)
    (irr : ∀ x : ℚ, (x:K) ≠ θ) (P : Point D) :
    IsSquare (kummer θ P) ↔ ∃ V : Point D, V+V=P := by
  constructor
  · intro sq
    cases P with
    | zero => exact ⟨0,zero_add _⟩
    | some x y A =>
      obtain ⟨root,h⟩ := sq
      obtain ⟨a,b,c,rep⟩ := cb.span root
      let k := 432*D^2
      have par : ((a^2+2*k*b*c-x:ℚ):K)+((2*a*b+k*c^2+1:ℚ):K)*θ+
          ((b^2+2*a*c:ℚ):K)*θ^2=0 := by
        change (x:K)-θ=root*root at h
        rw [rep] at h
        change θ^3 = (k:K) at t
        push_cast
        linear_combination -h-(2*(b:K)*(c:K)+(c:K)^2*θ)*t
      obtain ⟨e0,e1,e2⟩ := cb.independent _ _ _ par
      obtain ⟨v,w,w0,wEq,xEq⟩ := rational_tangent_preimage
        (sub_eq_zero.mp e0) (by linarith only [e1]) e2
      let V := pointOfEq dn wEq
      have ne : w ≠ (E D).negY v w := by
        rw [negY_c]; exact fun h => w0 (by linarith)
      have slope : (E D).slope v v w w=3*v^2/(2*w) := by
        rw [Affine.slope_of_Y_ne rfl ne]
        simp only [negY_c,curve_a₁,curve_a₂,curve_a₄]
        ring
      have X : xCoord (V+V)=xCoord (Affine.Point.some x y A) := by
        dsimp only [V,pointOfEq]
        rw [Affine.Point.add_self_of_Y_ne ne]
        simp only [xCoord,addX_c,slope,xEq]
      rcases same_abscissa X with e|e
      · exact ⟨V,e⟩
      · refine ⟨-V,?_⟩
        rw [←neg_add,e,neg_neg]
  · rintro ⟨V,rfl⟩
    apply square_remove (kummer_ne_zero irr V)
    rw [mul_comm,pow_two]
    exact kummer_add t V V

theorem triple_half_iff {K : Type*} [Field K] [CharZero K] {θ : K} {D : ℚ}
    (dn : D ≠ 0) (t : θ^3=((432*D^2:ℚ):K)) (cb : CubicBasis θ)
    (irr : ∀ x : ℚ, (x:K) ≠ θ) (P Q R : Point D) :
    IsSquare (kummer θ P*kummer θ Q*kummer θ R) ↔
      ∃ V : Point D, V+V=P+Q+R :=
  (triple_kummer_iff t irr P Q R).symm.trans (kummer_half_iff dn t cb irr _)

/-- On a degree-three side of the compositum, the norm of the opposite
class is already a square. Thus a square product forces this side to split. -/
theorem norm_separates {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (degree : Module.finrank F K=3)
    {a : F} {b : K} (a0 : a ≠ 0) (b0 : Algebra.norm F b ≠ 0)
    (nb : IsSquare (Algebra.norm F b))
    (h : IsSquare (algebraMap F K a*b)) : IsSquare a := by
  have hn := h.map (Algebra.norm F)
  rw [map_mul,Algebra.norm_algebraMap,degree] at hn
  have ha := (square_product_iff b0 nb).mp hn
  rw [show a^3=a*a^2 by ring] at ha
  exact square_remove a0 ha

theorem joint_square_iff {F G K : Type*} [Field F] [Field G] [Field K]
    [Algebra F K] [Algebra G K] [FiniteDimensional F K] [FiniteDimensional G K]
    (df : Module.finrank F K=3) (dg : Module.finrank G K=3)
    {a : F} {b : G} (a0 : a ≠ 0) (b0 : b ≠ 0)
    (nf0 : Algebra.norm F (algebraMap G K b) ≠ 0) (ng0 : Algebra.norm G (algebraMap F K a) ≠ 0)
    (nf : IsSquare (Algebra.norm F (algebraMap G K b)))
    (ng : IsSquare (Algebra.norm G (algebraMap F K a))) :
    IsSquare (algebraMap F K a*algebraMap G K b) ↔ IsSquare a ∧ IsSquare b := by
  constructor
  · intro h
    exact ⟨norm_separates df a0 nf0 nf h,
      norm_separates dg b0 ng0 ng (by rwa [mul_comm])⟩
  · rintro ⟨ha,hb⟩
    exact (ha.map (algebraMap F K)).mul (hb.map (algebraMap G K))

def packetKummer {F : Type*} [Field F] (θ : F) {D : ℚ} (P : Fin 3 → Point D) : F :=
  kummer θ (P 0)*kummer θ (P 1)*kummer θ (P 2)

/-- In the distinct-field case the compositum square test detects both
halvings of the sums of marks. A selected subset is obtained by inserting
infinity at the omitted positions. -/
theorem joint_halves_iff {F G K : Type*} [Field F] [Field G] [Field K]
    [CharZero F] [CharZero G] [Algebra F K] [Algebra G K]
    [FiniteDimensional F K] [FiniteDimensional G K]
    {θ : F} {η : G} {D U : ℚ} (dn : D ≠ 0) (un : U ≠ 0)
    (t : θ^3=((432*D^2:ℚ):F)) (u : η^3=((432*U^2:ℚ):G))
    (cF : CubicBasis θ) (cG : CubicBasis η)
    (iF : ∀ x : ℚ, (x:F) ≠ θ) (iG : ∀ x : ℚ, (x:G) ≠ η)
    (df : Module.finrank F K=3) (dg : Module.finrank G K=3)
    (P : Fin 3 → Point D) (Q : Fin 3 → Point U)
    (nf : IsSquare (Algebra.norm F (algebraMap G K (packetKummer η Q))))
    (ng : IsSquare (Algebra.norm G (algebraMap F K (packetKummer θ P)))) :
    IsSquare (algebraMap F K (packetKummer θ P)*algebraMap G K (packetKummer η Q)) ↔
      (∃ V : Point D, V+V=P 0+P 1+P 2) ∧ (∃ W : Point U, W+W=Q 0+Q 1+Q 2) := by
  have p0 : packetKummer θ P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (kummer_ne_zero iF _) (kummer_ne_zero iF _)) (kummer_ne_zero iF _)
  have q0 : packetKummer η Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (kummer_ne_zero iG _) (kummer_ne_zero iG _)) (kummer_ne_zero iG _)
  have nf0 : Algebra.norm F (algebraMap G K (packetKummer η Q)) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (by simpa only [map_zero] using (algebraMap G K).injective.ne q0)
  have ng0 : Algebra.norm G (algebraMap F K (packetKummer θ P)) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (by simpa only [map_zero] using (algebraMap F K).injective.ne p0)
  rw [joint_square_iff df dg p0 q0 nf0 ng0 nf ng]
  exact and_congr (triple_half_iff dn t cF iF _ _ _) (triple_half_iff un u cG iG _ _ _)

theorem half_mem_of_odd_index {G : Type*} [AddCommGroup G]
    {L : AddSubgroup G} {V : G} (odd : Odd (saturationIndex L))
    (h : (2:ℕ) • V ∈ L) : V ∈ L := by
  have s : V ∈ saturation L := ⟨2,by decide,h⟩
  have ind := L.nsmul_relIndex_mem s
  change saturationIndex L • V ∈ L at ind
  obtain ⟨k,hk⟩ := odd
  rw [hk,add_nsmul,mul_nsmul,one_nsmul] at ind
  have sub := L.sub_mem ind (L.nsmul_mem h k)
  simpa only [add_sub_cancel_left] using sub

theorem even_coeffs_of_half_in_span {G : Type*} [AddCommGroup G]
    {P Q R V : G} {a b c : ℤ}
    (ind : ∀ i j k : ℤ, i • P+j • Q+k • R=0 → i=0 ∧ j=0 ∧ k=0)
    (h : (2:ℤ) • V = a • P+b • Q+c • R) (inSpan : V ∈ markedSpan P Q R) :
    Even a ∧ Even b ∧ Even c := by
  obtain ⟨i,j,k,rfl⟩ := inSpan
  have rel : (2*i-a) • P+(2*j-b) • Q+(2*k-c) • R=0 := by
    calc
      _ = (2:ℤ) • (i • P+j • Q+k • R)-(a • P+b • Q+c • R) := by
        simp only [sub_zsmul,zsmul_add,←mul_zsmul]
        abel
      _ = 0 := by rw [h,sub_self]
  obtain ⟨ea,eb,ec⟩ := ind _ _ _ rel
  exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩⟩

theorem even_coeffs_of_odd_index {G : Type*} [AddCommGroup G]
    {P Q R V : G} {a b c : ℤ}
    (ind : ∀ i j k : ℤ, i • P+j • Q+k • R=0 → i=0 ∧ j=0 ∧ k=0)
    (odd : Odd (saturationIndex (markedSpan P Q R)))
    (h : (2:ℤ) • V = a • P+b • Q+c • R) : Even a ∧ Even b ∧ Even c := by
  have mem : (2:ℤ) • V ∈ markedSpan P Q R := ⟨a,b,c,h⟩
  exact even_coeffs_of_half_in_span ind h (half_mem_of_odd_index odd (by exact_mod_cast mem))

theorem half_mem_iff_even_coeffs {G : Type*} [AddCommGroup G]
    {P Q R V : G} {a b c : ℤ}
    (ind : ∀ i j k : ℤ, i • P+j • Q+k • R=0 → i=0 ∧ j=0 ∧ k=0)
    (two_inj : Function.Injective (fun X : G => (2:ℤ) • X))
    (h : (2:ℤ) • V = a • P+b • Q+c • R) :
    V ∈ markedSpan P Q R ↔ Even a ∧ Even b ∧ Even c := by
  refine ⟨even_coeffs_of_half_in_span ind h,?_⟩
  rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
  refine ⟨i,j,k,two_inj ?_⟩
  change (2:ℤ) • V = (2:ℤ) • (i • P+j • Q+k • R)
  rw [h]
  simp only [add_zsmul,zsmul_add,two_zsmul]

def widthClass {K : Type*} [Field K] (t s : K) : K := t^2+t*s+s^2

theorem marked_width_product {K : Type*} [Field K] [CharZero K]
    {D x y : ℚ} (dn : D ≠ 0) (gap : y^3-x^3=D) {t : K}
    (tEq : t^3=((4*D:ℚ):K)) :
    kummer (3*t^2) (marked dn gap)*widthClass t ((y-x:ℚ):K) =
      (3*t*((x+y:ℚ):K))^2 := by
  have s : y-x ≠ 0 := by
    rintro e
    apply dn
    rw [sub_eq_zero.mp e,sub_self] at gap
    exact gap.symm
  have sK : (y:K)-(x:K) ≠ 0 := by exact_mod_cast s
  have tK : t^3=4*((y:K)^3-(x:K)^3) := by
    rw [tEq]
    exact_mod_cast congrArg ((4:ℚ)*·) gap.symm
  change (((12*D/(y-x):ℚ):K)-3*t^2)*widthClass t ((y-x:ℚ):K) = _
  have a : ((12*D/(y-x):ℚ):K)=3*t^3/((y:K)-(x:K)) := by
    rw [tEq]
    push_cast
    ring
  rw [a]
  simpa only [widthClass,Rat.cast_add,Rat.cast_sub] using root_width_class sK tK

theorem width_scaling {K : Type*} [Field K] {t s m : K} (m0 : m ≠ 0) :
    widthClass (t/m) (s/m)*m^2=widthClass t s := by
  unfold widthClass
  field_simp

open ResearchClaims (Grid SortedRootGrid)

def horizontalWidth (g : Grid ℤ) (i : Fin 3) : ℤ := g i 2-g i 0
def verticalWidth (g : Grid ℤ) (j : Fin 3) : ℤ := g 2 j-g 0 j

/-- The two pairs of corner widths share their signed increment. -/
theorem corner_increment (g : Grid ℤ) :
    horizontalWidth g 2-horizontalWidth g 0 = verticalWidth g 2-verticalWidth g 0 := by
  unfold horizontalWidth verticalWidth
  ring

theorem center_cube {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 1 1^3=g 1 0^3+g 0 1^3-g 0 0^3 ∧
      g 1 1^3=g 1 2^3+g 2 1^3-g 2 2^3 := by
  constructor
  · linarith only [AxialSearch.rectangle hg 1 0 1 0]
  · linarith only [AxialSearch.rectangle hg 1 2 1 2]

/-- The corner pairs give the same width increment in their two quadratic
factors, with separate midpoints and separate cubic fields. -/
theorem corner_factors {K : Type*} [Field K] [CharZero K]
    {s₀ s₂ r₀ r₂ t u : K} (e : s₂-s₀=r₂-r₀) :
    (t-s₀)*(t-s₂)*(u-r₀)*(u-r₂) =
    ((t-(s₀+s₂)/2)^2-((s₂-s₀)/2)^2) *
    ((u-(r₀+r₂)/2)^2-((s₂-s₀)/2)^2) := by
  nth_rw 2 [e]
  ring

#print axioms line_square
#print axioms kummer_add
#print axioms triple_kummer_iff
#print axioms root_width_square_iff
#print axioms kummer_half_iff
#print axioms triple_half_iff
#print axioms norm_separates
#print axioms joint_square_iff
#print axioms joint_halves_iff
#print axioms even_coeffs_of_odd_index
#print axioms half_mem_iff_even_coeffs
#print axioms marked_width_product
#print axioms width_scaling
#print axioms corner_increment
#print axioms center_cube
#print axioms corner_factors

end OMA.SemiMagicCubes.WholeSquareOuterTwoDescent
