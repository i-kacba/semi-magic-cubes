import WholeSquareUnitaryScale
import WholeSquareEisensteinFermatThree
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The three-point Heron surface and finite transfer at a fixed sixth-power class. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronFixedTwist

open WholeSquareUnitaryCubes
open WholeSquareUnitaryScale (ZTable rationalRoots reducedX reducedY)

theorem trace_relation (a b c : ℚ) :
    (a+b-c)*(a+c-b)+(a+b-c)*(b+c-a)+(a+c-b)*(b+c-a) =
      heron a b c := by
  unfold heron
  ring

theorem factored_relation {F : Type*} [CommRing F] {b x y₁ y₂ y₃ : F}
    (curve : y₃^2=x^3+b) :
    (y₁*y₂+y₁*y₃+y₂*y₃= -b) ↔ (y₁+y₃)*(y₂+y₃)=x^3 := by
  constructor
  · intro h
    linear_combination h+curve
  · intro h
    linear_combination h-curve

/-- The order-six polar coefficient at three simultaneous poles. -/
theorem three_pole_coefficient {F : Type*} [Field F] {a b c : F}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (1/a^3)*(1/b^3)+(1/a^3)*(1/c^3)+(1/b^3)*(1/c^3)=0 ↔
      a^3+b^3+c^3=0 := by
  field_simp [ha,hb,hc]
  constructor <;> intro h <;> linear_combination h

theorem three_pole_coefficient_ne {F : Type*} [Field F]
    (σ : CyclotomicField 3 ℚ →+* F) {a b c : CyclotomicField 3 ℚ}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (1/(σ a)^3)*(1/(σ b)^3)+(1/(σ a)^3)*(1/(σ c)^3)+
      (1/(σ b)^3)*(1/(σ c)^3)≠0 := by
  intro h
  have zero := (three_pole_coefficient ((map_ne_zero_iff σ σ.injective).mpr ha)
    ((map_ne_zero_iff σ σ.injective).mpr hb) ((map_ne_zero_iff σ σ.injective).mpr hc)).mp h
  apply WholeSquareEisensteinFermatThree.eisenstein_cube_sum_ne_zero a b c ha hb hc
  apply σ.injective
  simpa only [map_add,map_pow,map_zero] using zero

section LocalPoles

open PowerSeries
variable {F : Type*} [Field F]

/-- For a double pole of `x` and triple pole of `y`, let `v = X²x` and
`u = X³y`. The curve equation and the invariant derivative of `x`
determine the leading coefficient of `y` in the source parameter. -/
theorem pole_ordinate_constant [CharZero F] {α B : F} (αn : α≠0) {v u : PowerSeries F}
    (v₀ : constantCoeff v≠0) (curve : u^2=v^3+C B*X^6)
    (dx : X*derivative F v-C 2*v=C (2*α)*u) :
    constantCoeff u= -(1/α^3) := by
  have vc := congrArg (constantCoeff : PowerSeries F →+* F) curve
  simp at vc
  have vd := congrArg (constantCoeff : PowerSeries F →+* F) dx
  simp at vd
  have relation : constantCoeff v= -α*constantCoeff u := by
    linear_combination -(1/2:F)*vd
  have un : constantCoeff u≠0 := by
    intro h
    exact v₀ (by rw [relation,h,mul_zero])
  have factored : (constantCoeff u)^2*(α^3*constantCoeff u+1)=0 := by
    rw [relation] at vc
    linear_combination vc
  have lin := (mul_eq_zero.mp factored).resolve_left (pow_ne_zero 2 un)
  rw [←neg_div]
  apply (eq_div_iff (pow_ne_zero 3 αn)).mpr
  linear_combination lin

/-- Multiply the Heron equation by the sixth power of the local parameter.
The three nonzero Eisenstein slopes preclude the resulting identity. -/
theorem three_poles_impossible (σ : CyclotomicField 3 ℚ →+* F)
    {a b c : CyclotomicField 3 ℚ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    {B : F} {u₁ u₂ u₃ : PowerSeries F}
    (p₁ : constantCoeff u₁= -(1/(σ a)^3))
    (p₂ : constantCoeff u₂= -(1/(σ b)^3))
    (p₃ : constantCoeff u₃= -(1/(σ c)^3))
    (eq : u₁*u₂+u₁*u₃+u₂*u₃=C (-B)*X^6) : False := by
  apply three_pole_coefficient_ne σ ha hb hc
  simpa [p₁,p₂,p₃] using congrArg (constantCoeff : PowerSeries F →+* F) eq

theorem two_poles_impossible {B : F} {u₁ u₂ q : PowerSeries F}
    (p₁ : constantCoeff u₁≠0) (p₂ : constantCoeff u₂≠0)
    (eq : u₁*u₂+X^3*(u₁+u₂)*q=C (-B)*X^6) : False := by
  apply mul_ne_zero p₁ p₂
  simpa using congrArg (constantCoeff : PowerSeries F →+* F) eq

/-- A pole in the first ordinate makes the other two ordinates opposite
to order at least three, with one more order at a zero abscissa. -/
theorem one_pole_orders {B : F} {u y₂ y₃ : PowerSeries F}
    (u₀ : constantCoeff u≠0)
    (eq : u*(y₂+y₃)+X^3*y₂*y₃=C (-B)*X^3) :
    (X^3 ∣ y₂+y₃) ∧ (constantCoeff y₂*constantCoeff y₃= -B → X^4 ∣ y₂+y₃) := by
  obtain ⟨v,hv⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr u₀)
  let w := ↑v⁻¹ * (C (-B)-y₂*y₃)
  have factor : y₂+y₃=X^3*w := by
    change (v : PowerSeries F)=u at hv
    have inv : (↑v⁻¹ : PowerSeries F)*u=1 := by rw [←hv,Units.inv_mul]
    calc
      _ = (↑v⁻¹ : PowerSeries F)*u*(y₂+y₃) := by rw [inv,one_mul]
      _ = _ := by dsimp [w]; linear_combination (↑v⁻¹ : PowerSeries F)*eq
  refine ⟨⟨w,factor⟩,?_⟩
  intro product
  obtain ⟨q,hq⟩ : X ∣ w := X_dvd_iff.mpr (by simp [w,product])
  exact ⟨q,by rw [factor,hq]; ring⟩

/-- The derivative equations in a source parameter whose multiplier is `α`. -/
def InvariantDerivative (α : F) (x y : PowerSeries F) : Prop :=
  derivative F x=C (2*α)*y ∧ derivative F y=C (3*α)*x^2

variable [CharZero F]

/-- At a zero abscissa, the first useful ordinate coefficient is cubic. -/
theorem ramified_ordinate_coeff {α B : F} {x y : PowerSeries F}
    (dx : InvariantDerivative α x y) (x₀ : constantCoeff x=0)
    (y₀ : (constantCoeff y)^2=B) : coeff 3 y=4*B*α^3 := by
  obtain ⟨w,rfl⟩ := X_dvd_iff.mpr x₀
  have w₀ := congrArg (coeff 0) dx.1
  norm_num [coeff_derivative,coeff_C_mul,coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply] at w₀
  have sq_coeff : coeff 2 ((X*w)^2)=(constantCoeff w)^2 := by
    rw [mul_pow]
    calc
      _ = constantCoeff (w^2) := by
        simpa only [zero_add,coeff_zero_eq_constantCoeff_apply] using
          coeff_X_pow_mul (w^2) 2 0
      _ = _ := constantCoeff.map_pow w 2
  have y₃ := congrArg (coeff 2) dx.2
  simp only [coeff_derivative,coeff_C_mul,sq_coeff] at y₃
  norm_num at y₃
  linear_combination (1/3:F)*y₃ +
    α*(constantCoeff w+(2*α)*constantCoeff y)*w₀ + 4*α^3*y₀

/-- The invariant differential determines the formal germ from the two
initial coordinates. -/
theorem invariant_derivative_unique {α : F} {x y v w : PowerSeries F}
    (h : InvariantDerivative α x y) (k : InvariantDerivative α v w)
    (x₀ : constantCoeff x=constantCoeff v) (y₀ : constantCoeff y=constantCoeff w) :
    x=v ∧ y=w := by
  have same (n : ℕ) : coeff n x=coeff n v ∧ coeff n y=coeff n w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using And.intro x₀ y₀
      | succ n =>
        have square : coeff n (x^2)=coeff n (v^2) := by
          rw [pow_two,pow_two,coeff_mul,coeff_mul]
          apply Finset.sum_congr rfl
          intro p hp
          have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [(ih _ (by omega : p.1<n+1)).1,(ih _ (by omega : p.2<n+1)).1]
        have cancel : (n:F)+1≠0 := by
          exact_mod_cast Nat.succ_ne_zero n
        have hx := congrArg (coeff n) h.1
        have hv := congrArg (coeff n) k.1
        have hy := congrArg (coeff n) h.2
        have hw := congrArg (coeff n) k.2
        simp only [coeff_derivative,coeff_C_mul] at hx hv hy hw
        exact ⟨mul_right_cancel₀ cancel (hx.trans (by rw [(ih n (by omega)).2,←hv])),
          mul_right_cancel₀ cancel (hy.trans (by rw [square,←hw]))⟩
  exact ⟨PowerSeries.ext fun n => (same n).1,PowerSeries.ext fun n => (same n).2⟩

omit [CharZero F] in
private theorem cube_phase {a b : F} (h : b^3=a^3) :
    ∃ ρ : F, ρ^3=1 ∧ b=ρ*a := by
  by_cases ha : a=0
  · have hb : b=0 := eq_zero_of_pow_eq_zero (by simpa [ha] using h : b^3=0)
    exact ⟨1,by simp [ha,hb]⟩
  · refine ⟨b/a,?_ ,?_⟩
    · rw [div_pow,h,div_self (pow_ne_zero _ ha)]
    · field_simp

/-- In the single-pole case the regular coordinates must be the two opposite
points with zero abscissa. This also covers zero derivative multipliers. -/
theorem one_pole_zero_abscissae {B α₂ α₃ : F} {u x₂ x₃ y₂ y₃ : PowerSeries F}
    (u₀ : constantCoeff u≠0) (Bn : B≠0)
    (eq : u*(y₂+y₃)+X^3*y₂*y₃=C (-B)*X^3)
    (curve₂ : y₂^2=x₂^3+C B) (curve₃ : y₃^2=x₃^3+C B)
    (dx₂ : InvariantDerivative α₂ x₂ y₂) (dx₃ : InvariantDerivative α₃ x₃ y₃) :
    x₂=0 ∧ x₃=0 := by
  obtain ⟨order₃, extra⟩ := one_pole_orders u₀ eq
  have opp : constantCoeff y₃= -(constantCoeff y₂) := by
    have e := X_pow_dvd_iff.mp order₃ 0 (by decide)
    simp only [map_add,coeff_zero_eq_constantCoeff_apply] at e
    linear_combination e
  have c₂ := congrArg (constantCoeff : PowerSeries F →+* F) curve₂
  have c₃ := congrArg (constantCoeff : PowerSeries F →+* F) curve₃
  simp only [map_pow,map_add,constantCoeff_C] at c₂ c₃
  rw [opp,neg_sq] at c₃
  have cube : (constantCoeff x₃)^3=(constantCoeff x₂)^3 := by linear_combination c₂-c₃
  obtain ⟨ρ,ρcube,xphase,slope⟩ :
      ∃ ρ : F, ρ^3=1 ∧ constantCoeff x₃=ρ*constantCoeff x₂ ∧ α₃= -ρ*α₂ := by
    by_cases h₂ : constantCoeff x₂=0
    · have h₃ : constantCoeff x₃=0 :=
        eq_zero_of_pow_eq_zero (by simpa [h₂] using cube : (constantCoeff x₃)^3=0)
      simp only [h₂,h₃,zero_pow (by decide : 3≠0),zero_add] at c₂ c₃
      have order₄ := extra (by rw [opp]; linear_combination -c₂)
      have cubic := X_pow_dvd_iff.mp order₄ 3 (by decide)
      simp only [map_add,ramified_ordinate_coeff dx₂ h₂ c₂,
        ramified_ordinate_coeff dx₃ h₃ (by simpa only [opp,neg_sq] using c₃)] at cubic
      have ac : (-α₃)^3=α₂^3 := by
        apply mul_left_cancel₀ (mul_ne_zero (show (4:F)≠0 by norm_num) Bn)
        linear_combination -cubic
      obtain ⟨ρ,hρ,rel⟩ := cube_phase ac
      exact ⟨ρ,hρ,by simp [h₂,h₃],by linear_combination -rel⟩
    · obtain ⟨ρ,hρ,rel⟩ := cube_phase cube
      have first := X_pow_dvd_iff.mp order₃ 1 (by decide)
      simp only [map_add] at first
      have d₂ := congrArg (coeff 0) dx₂.2
      have d₃ := congrArg (coeff 0) dx₃.2
      norm_num [coeff_derivative,coeff_C_mul,coeff_zero_eq_constantCoeff_apply,rel] at d₂ d₃
      refine ⟨ρ,hρ,rel,?_⟩
      apply mul_right_cancel₀ (mul_ne_zero (show (3:F)≠0 by norm_num) (pow_ne_zero 2 h₂))
      linear_combination ρ*(first-d₂-d₃) - 3*α₃*(constantCoeff x₂)^2*hρ
  have ρcube' : (C ρ : PowerSeries F)^3=1 := by rw [←map_pow,ρcube,map_one]
  have sym : InvariantDerivative α₃ (C ρ*x₂) (-y₂) := by
    obtain ⟨h,k⟩ := dx₂
    have cs : (C (2*α₃) : PowerSeries F)= -C ρ*C (2*α₂) := by
      rw [slope,←map_neg,←map_mul]
      congr 1
      ring
    have ct : (C (3*α₃) : PowerSeries F)= -C ρ*C (3*α₂) := by
      rw [slope,←map_neg,←map_mul]
      congr 1
      ring
    constructor
    · simp [Derivation.leibniz,smul_eq_mul,h,cs,mul_assoc]
    · simp only [map_neg,k,ct,mul_pow]
      linear_combination C (3*α₂)*x₂^2*ρcube'
  obtain ⟨xe,ye⟩ := invariant_derivative_unique dx₃ sym (by simpa using xphase)
    (by simpa using opp)
  have elim : X^3*(y₂^2-C B)=0 := by
    rw [ye] at eq
    rw [map_neg] at eq
    linear_combination -eq
  have ys : y₂^2=C B := sub_eq_zero.mp
    ((mul_eq_zero.mp elim).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero))
  have xs : x₂^3=0 := by linear_combination ys-curve₂
  have zero := eq_zero_of_pow_eq_zero xs
  exact ⟨zero,by rw [xe,zero,mul_zero]⟩

end LocalPoles

/-- A line moving only one coordinate has zero abscissae in the constant pair. -/
theorem constant_pair_zero {F : Type*} [Field F] {b u v x₂ x₃ y₂ y₃ : F}
    (different : u≠v)
    (hu : u*(y₂+y₃)+y₂*y₃= -b) (hv : v*(y₂+y₃)+y₂*y₃= -b)
    (curve₂ : y₂^2=x₂^3+b) (curve₃ : y₃^2=x₃^3+b) :
    y₂+y₃=0 ∧ x₂=0 ∧ x₃=0 := by
  have product : (u-v)*(y₂+y₃)=0 := by linear_combination hu-hv
  have zero := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr different)
  have opposite : y₃= -y₂ := by linear_combination zero
  have sq : y₂^2=b := by rw [opposite] at hu zero; linear_combination -hu+u*zero
  have q₂ : x₂^3=0 := by linear_combination sq-curve₂
  have q₃ : x₃^3=0 := by rw [opposite] at curve₃; linear_combination sq-curve₃
  exact ⟨zero,eq_zero_of_pow_eq_zero q₂,eq_zero_of_pow_eq_zero q₃⟩

/-- The three complementary root products are individually determined by
the positive ordered rectangle abscissae. -/
theorem recover_product_square (a b c : ℚ) (hb : b≠0) (hc : c≠0) :
    (4*a*b)*(4*a*c)/(4*(4*b*c))=a^2 := by
  field_simp

theorem column_square (x y z t : ℚ) (hy : y≠0) (hz : z≠0) (ht : t≠0) :
    (x*y/t)*(x*z/t)/(y*z/t)=x^2/t := by
  field_simp

abbrev Packet := I → (ℚ × ℚ)

def Allowed (d : ℚ) (p : Packet) : Prop :=
  (∀ i, 0<(p i).1 ∧ (p i).2^2=(p i).1^3+16*d) ∧
  (p 0).2*(p 1).2+(p 0).2*(p 2).2+(p 1).2*(p 2).2= -16*d

/-- For the signed sixth-power-free integral representative, every
primitive positive grid has an integral positive scale. The Lean transfer
works for any representative with this integral scale. -/
@[ext] structure Model (d : ℚ) where
  roots : ZTable
  scale : ℕ
  positive : ∀ i j, 0<roots i j
  primitive : PrimitiveRoots.Primitive roots
  scale_pos : 0<scale
  common : ∃ S : ℚ, (∀ i, ∑ j, cubes (rationalRoots roots) i j=S) ∧
    (∀ j, ∑ i, cubes (rationalRoots roots) i j=S)
  equation : disc (cubes (rationalRoots roots))=(-d)*(scale:ℚ)^6

theorem model_twist_ne_zero {d : ℚ} (m : Model d) : d≠0 := by
  intro hd
  subst d
  have nz (i j : I) : rationalRoots m.roots i j≠0 := by
    unfold rationalRoots
    exact_mod_cast (m.positive i j).ne'
  exact disc_ne_zero _ nz (by rw [m.equation,neg_zero,zero_mul])

def rowPacket {d : ℚ} (m : Model d) (r : I) : Packet :=
  fun c => (reducedX (rationalRoots m.roots) m.scale r c,
    reducedY (rationalRoots m.roots) m.scale r c)

theorem row_packet_allowed {d : ℚ} (m : Model d) (r : I) :
    Allowed d (rowPacket m r) := by
  obtain ⟨S,rows,cols⟩ := m.common
  have scale_pos : 0<(m.scale:ℚ) := by exact_mod_cast m.scale_pos
  have pos (i j : I) : 0<rationalRoots m.roots i j := by
    unfold rationalRoots
    exact_mod_cast m.positive i j
  constructor
  · intro c
    constructor
    · unfold rowPacket reducedX rectangle pairProduct
      exact div_pos (mul_pos (by norm_num)
        (mul_pos (mul_pos (pos _ _) (pos _ _)) (mul_pos (pos _ _) (pos _ _))))
        (pow_pos scale_pos _)
    · have eq := WholeSquareUnitaryScale.reduced_equation (rationalRoots m.roots)
        S (-d) m.scale scale_pos.ne' rows cols m.equation r c
      dsimp [rowPacket]
      linarith only [eq]
  · let v := cubes (rationalRoots m.roots)
    let T (c : I) := traceTerm v r c
    let a := pairProduct v r 0
    let b := pairProduct v r 1
    let c := pairProduct v r 2
    have t₀ : T 0=a+b-c := by rfl
    have t₁ : T 1=a+c-b := by rfl
    have t₂ : T 2=b+c-a := by rfl
    have rect : rectangle v r 0=a*b := by rfl
    have common := common_discriminant v S rows cols r 0
    change (T 0)^2+disc v=4*rectangle v r 0 at common
    rw [t₀,rect] at common
    have raw : T 0*T 1+T 0*T 2+T 1*T 2=disc v := by
      rw [t₀,t₁,t₂,trace_relation]
      unfold heron
      linear_combination -common
    change (4*T 0/(m.scale:ℚ)^3)*(4*T 1/(m.scale:ℚ)^3)+
      (4*T 0/(m.scale:ℚ)^3)*(4*T 2/(m.scale:ℚ)^3)+
      (4*T 1/(m.scale:ℚ)^3)*(4*T 2/(m.scale:ℚ)^3)= -16*d
    calc
      _ = 16*(T 0*T 1+T 0*T 2+T 1*T 2)/(m.scale:ℚ)^6 := by field_simp; ring
      _ = _ := by rw [raw]; change 16*disc (cubes (rationalRoots m.roots))/(m.scale:ℚ)^6=_
                  rw [m.equation]
                  field_simp

theorem row_packets_injective (d : ℚ) :
    Function.Injective (rowPacket (d := d)) := by
  intro m n e
  have ex : reducedX (rationalRoots m.roots) m.scale =
      reducedX (rationalRoots n.roots) n.scale := by
    funext r c
    exact congrArg (fun (f : I → Packet) => (f r c).1) e
  obtain ⟨scale,roots⟩ := WholeSquareUnitaryScale.reduced_injective
    m.positive n.positive m.primitive n.primitive m.scale_pos n.scale_pos ex
  exact Model.ext roots scale

def colPacket {d : ℚ} (m : Model d) (c : I) : Packet :=
  fun r => rowPacket m r c

theorem col_packet_allowed {d : ℚ} (m : Model d) (c : I) :
    Allowed d (colPacket m c) := by
  obtain ⟨S,rows,cols⟩ := m.common
  let t : Model d := {
    roots := fun i j => m.roots j i
    scale := m.scale
    positive := fun i j => m.positive j i
    primitive := fun p hp h => m.primitive p hp (fun i j => h j i)
    scale_pos := m.scale_pos
    common := ⟨S,cols,rows⟩
    equation := by
      change disc (WholeSquareUnitaryMordellLedger.transpose (cubes (rationalRoots m.roots)))=_
      rw [WholeSquareUnitaryMordellLedger.disc_transpose _ S rows cols,m.equation] }
  have packet : rowPacket t c=colPacket m c := by
    funext r
    change (reducedX _ _ c r,reducedY _ _ c r)=(reducedX _ _ r c,reducedY _ _ r c)
    congr 1
    · unfold reducedX
      change 4*rectangle (WholeSquareUnitaryMordellLedger.transpose (rationalRoots m.roots)) c r /
        (m.scale:ℚ)^2=_
      rw [WholeSquareUnitaryMordellLedger.rectangle_transpose]
    · unfold reducedY
      change 4*traceTerm (WholeSquareUnitaryMordellLedger.transpose (cubes (rationalRoots m.roots))) c r /
        (m.scale:ℚ)^3=_
      rw [WholeSquareUnitaryMordellLedger.trace_transpose _ S rows cols]
  rw [←packet]
  exact row_packet_allowed t c

/-- A finite list for the affine packet surface bounds the number of whole
primitive models by the cube of its size. -/
theorem finite_transfer (d : ℚ) (S : Finset Packet)
    (cover : ∀ p : Packet, Allowed d p → p∈S) :
    Finite (Model d) ∧ Nat.card (Model d)≤S.card^3 := by
  let encode (m : Model d) (r : I) : ↥S := ⟨rowPacket m r,cover _ (row_packet_allowed m r)⟩
  have injective : Function.Injective encode := by
    intro m n e
    apply row_packets_injective d
    funext r
    exact congrArg (fun f : I → ↥S => (f r).val) e
  refine ⟨Finite.of_injective encode injective,?_⟩
  calc
    _ ≤ Nat.card (I → ↥S) := Nat.card_le_card_of_injective encode injective
    _ = _ := by rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_finsetCard]

#print axioms trace_relation
#print axioms factored_relation
#print axioms three_pole_coefficient
#print axioms three_pole_coefficient_ne
#print axioms pole_ordinate_constant
#print axioms three_poles_impossible
#print axioms two_poles_impossible
#print axioms one_pole_orders
#print axioms ramified_ordinate_coeff
#print axioms invariant_derivative_unique
#print axioms one_pole_zero_abscissae
#print axioms constant_pair_zero
#print axioms recover_product_square
#print axioms column_square
#print axioms model_twist_ne_zero
#print axioms row_packet_allowed
#print axioms row_packets_injective
#print axioms col_packet_allowed
#print axioms finite_transfer

end OMA.SemiMagicCubes.WholeSquareHeronFixedTwist
