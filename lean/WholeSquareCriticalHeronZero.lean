import WholeSquareWideArithmetic
import WholeSquareSharpAxialGap

/-! The vanishing leading discriminant forces two commensurable square
roots of ordinary steps and gives an elementary bound on their cube gap. -/
namespace OMA.SemiMagicCubes.WholeSquareCriticalHeron

open ResearchClaims WholeSquareFarArmSteps

def disc (a b c u v w : ℤ) : ℤ :=
  let X := u^2*(b*c)^3
  let Y := v^2*(a*c)^3
  let Z := w^2*(a*b)^3
  (Z-X-Y)^2-4*X*Y

def gridDisc (g : Grid ℤ) : ℤ :=
  disc (g 0 1-g 0 0) (g 1 1-g 1 0) (g 2 1-g 2 0)
    (g 2 2-g 1 2) (g 2 2-g 0 2) (g 1 2-g 0 2)

theorem square_of_zero {a b c u v w : ℤ} (abc : a*b*c≠0) (uv : u*v≠0)
    (hz : disc a b c u v w=0) : ∃ t : ℤ, 0≤t ∧ t^2=a*b := by
  let X := u^2*(b*c)^3
  let Y := v^2*(a*c)^3
  let S := w^2*(a*b)^3-X-Y
  let L := 2*u*v*a*b*c^3
  have eq : S^2=a*b*L^2 := by
    dsimp [S,X,Y,L,disc] at hz ⊢
    linear_combination hz
  obtain ⟨ab,cn⟩ := mul_ne_zero_iff.mp abc
  obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp ab
  obtain ⟨un,vn⟩ := mul_ne_zero_iff.mp uv
  have ln : L≠0 := by dsimp [L]; positivity
  have square : IsSquare ((a*b:ℤ):ℚ) := by
    refine ⟨(S:ℚ)/L,?_⟩
    have e : (S:ℚ)^2=((a*b:ℤ):ℚ)*(L:ℚ)^2 := by exact_mod_cast eq
    have lq : (L:ℚ)≠0 := by exact_mod_cast ln
    field_simp
    nlinarith only [e]
  obtain ⟨t,ht⟩ := Rat.isSquare_intCast_iff.mp square
  exact ⟨|t|,abs_nonneg _,by rw [sq_abs,ht,pow_two]⟩

/-- Two distinct parallel steps with square product bound their common
cube difference. The bound is independent of the two lower endpoints. -/
theorem square_pair_gap {a b x y H t : ℤ} (bp : 0<b) (ba : b<a) (xp : 0<x) (yp : 0<y)
    (tp : 0≤t) (sq : t^2=a*b)
    (ha : (x+a)^3-x^3=H) (hb : (y+b)^3-y^3=H) : H ≤ a^7 := by
  let U := a*(2*x+a)
  let V := t*(2*y+b)
  have ap := bp.trans ba
  have up : 0<U := by dsimp [U]; positivity
  have vp : 0≤V := by dsimp [V]; positivity
  have eq : 3*(V-U)*(V+U) = a*(a^3-b^3) := by
    dsimp [V,U]
    linear_combination 4*a*(hb-ha) + 3*(2*y+b)^2*sq
  have pos : 0<a*(a^3-b^3) := mul_pos ap (sub_pos.mpr
    (pow_lt_pow_left₀ ba bp.le (by decide)))
  have diff : 0<3*(V-U) := pos_of_mul_pos_left (eq.symm ▸ pos) (add_nonneg vp up.le)
  have ge : 1≤V-U := by omega
  have c := mul_le_mul_of_nonneg_right ge (add_nonneg vp up.le)
  have weak : 3*(a*(2*x+a)) ≤ a*(a^3-b^3) := by
    change 3*U ≤ _
    nlinarith only [eq,c,vp]
  have s : 2*x+a ≤ a^3 := by
    have h : a*(2*x+a) ≤ a*a^3 := by
      have low := mul_nonneg ap.le (pow_nonneg bp.le 3)
      change 0 ≤ a*b^3 at low
      dsimp [U] at up
      nlinarith only [weak,up,low]
    exact (mul_le_mul_iff_right₀ ap).mp h
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega : 0≤2*x+a) s 2) ap.le
  have al : a^3≤a^7 := pow_le_pow_right₀ (by omega) (by decide)
  have rel : 4*H=a^3+3*a*(2*x+a)^2 := by rw [←ha]; ring
  nlinarith only [cap,al,rel]

theorem grid_zero {g : Grid ℤ} (hg : SortedRootGrid g) (zero : gridDisc g=0) :
    (height g)^4 < (g 0 1-g 0 0)^21 := by
  let a := g 0 1-g 0 0
  let b := g 1 1-g 1 0
  let c := g 2 1-g 2 0
  let u := g 2 2-g 1 2
  let v := g 2 2-g 0 2
  have ap : 0<a := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have bp : 0<b := sub_pos.mpr (hg.2.2.1 1 (by decide))
  have cp : 0<c := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have up : 0<u := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have vp : 0<v := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have ba : b<a := by
    have e := mixed_difference_pos (g 0 0) (g 0 1) (g 1 0) (g 1 1) (hg.2.1 0 0)
      (hg.2.2.1 0 (by decide)) (hg.2.2.2.1 0 (by decide))
      (by linarith only [AxialSearch.rectangle hg 0 1 0 1])
    dsimp [a,b]
    omega
  have z : disc a b c u v (g 1 2-g 0 2)=0 := zero
  obtain ⟨t,tp,sq⟩ := square_of_zero (by positivity : a*b*c≠0) (by positivity : u*v≠0) z
  let H := g 0 1^3-g 0 0^3
  have h0 : (g 0 0+a)^3-g 0 0^3=H := by dsimp [a,H]; ring
  have h1 : (g 1 0+b)^3-g 1 0^3=H := by
    dsimp [b,H]
    linear_combination AxialSearch.rectangle hg 0 1 0 1
  have hd := square_pair_gap bp ba (hg.2.1 0 0) (hg.2.1 1 0) tp sq h0 h1
  have ax : WholeSquarePrimitiveFiniteness.Axial g H := ⟨0,1,by decide,Or.inl rfl⟩
  have f := WholeSquareSharpAxialGap.axial_bound hg ax
  have hp : 0<H := sub_pos.mpr (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3) (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have zz : 0≤height g ^4 := pow_nonneg (hg.2.1 2 2).le _
  calc
    (height g)^4 ≤ 600*(height g)^4 := by omega
    _ < H^3 := f.2.trans f.1
    _ ≤ (a^7)^3 := pow_le_pow_left₀ hp.le hd 3
    _ = _ := by change (a^7)^3=a^21; ring

#print axioms square_of_zero
#print axioms square_pair_gap
#print axioms grid_zero

end OMA.SemiMagicCubes.WholeSquareCriticalHeron
