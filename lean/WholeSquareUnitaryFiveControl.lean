import WholeSquareUnitaryCubes
import SixGapSharpness

/-! A positive semi-magic table of exact local cubes with no common norm scalar. -/
namespace OMA.SemiMagicCubes.WholeSquareUnitaryFiveControl

open WholeSquareUnitaryCubes
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def values : Fin 3 → Fin 3 → ℤ :=
  ![![226,251,278],![276,301,178],![253,203,299]]

def table : Table := fun i j => values i j

def J : ℤ := 11028112455

theorem value_certificate :
    (∀ i, ∑ j, values i j = 755) ∧ (∀ j, ∑ i, values i j = 755) ∧
    (∀ i j, 0 < values i j ∧ ¬ (5:ℤ) ∣ values i j) ∧
    (∀ i j k l, values i j = values k l → i=k ∧ j=l) := by
  simp only [Fin.sum_univ_three]
  decide +kernel

theorem chart_certificate : table = chart 755 226 251 276 301 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [table,values,chart]

theorem disc_certificate : disc table = J ∧ 0 < J ∧ J % 25 = 5 := by
  decide +kernel

private def seed : Fin 3 → Fin 3 → ℤ := ![![1,1,2],![1,1,2],![2,2,4]]

private theorem seed_certificate (i j : Fin 3) :
    (¬ (5:ℤ) ∣ 3*(seed i j)^2) ∧ (5:ℤ) ∣ (seed i j)^3-values i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem exact_local_cubes :
    ∃ roots : Fin 3 → Fin 3 → ℤ_[5],
      ∀ i j, roots i j ^ 3 = (values i j : ℤ_[5]) ∧ PadicInt.toZMod (roots i j) ≠ 0 := by
  have root (i j : Fin 3) :
      ∃ x : ℤ_[5], x^3=(values i j : ℤ_[5]) ∧ PadicInt.toZMod x ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := seed_certificate i j
    obtain ⟨x,hx⟩ := SixGapSharpness.cube_of_mod_p h₁ h₂
    refine ⟨x,hx,?_⟩
    intro zero
    have eq := congrArg (PadicInt.toZMod (p:=5)) hx
    simp only [map_pow, map_intCast, zero, zero_pow (by decide : (3:ℕ) ≠ 0)] at eq
    exact (value_certificate.2.2.1 i j).2
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp eq.symm)
  choose roots h using root
  exact ⟨roots,h⟩

private theorem val_unit (n : ℕ) (h : ¬ (5:ℕ) ∣ n) :
    Padic.valuation (n : ℚ_[5]) = 0 := by
  rw [Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd h]
  rfl

theorem disc_valuation : Padic.valuation (J : ℚ_[5]) = 1 := by
  rw [show (J:ℚ_[5])=(5:ℚ_[5])*((2205622491:ℕ):ℚ_[5]) by norm_num [J],
    Padic.valuation_mul (by norm_num) (by norm_num),
    val_unit _ (by decide : ¬(5:ℕ)∣2205622491),add_zero]
  exact Padic.valuation_p

noncomputable def ratio : ℚ_[5] := 278/226

private theorem ratio_ne_zero : ratio ≠ 0 := by
  unfold ratio
  exact div_ne_zero (by norm_num) (by norm_num)

private theorem ratio_valuation : Padic.valuation ratio = 0 := by
  unfold ratio
  rw [div_eq_mul_inv,Padic.valuation_mul (by norm_num) (inv_ne_zero (by norm_num)),
    Padic.valuation_inv]
  change Padic.valuation ((278:ℕ):ℚ_[5])-Padic.valuation ((226:ℕ):ℚ_[5])=0
  rw [val_unit _ (by decide : ¬ (5:ℕ) ∣ 278),
    val_unit _ (by decide : ¬ (5:ℕ) ∣ 226),sub_self]

private theorem valuation_of_sum {u v : ℚ_[5]} (un : u ≠ 0) (vn : v ≠ 0)
    (sum : u+v ≠ 0) (ne : u.valuation ≠ v.valuation) :
    (u+v).valuation = min u.valuation v.valuation := by
  have h : Padic.addValuation u ≠ Padic.addValuation v := by
    rw [Padic.addValuation.apply un,Padic.addValuation.apply vn]
    exact fun h => ne (WithTop.coe_injective h)
  have eq := (Padic.addValuation (p:=5)).map_add_of_distinct_val h
  rw [Padic.addValuation.apply sum,Padic.addValuation.apply un,Padic.addValuation.apply vn] at eq
  exact WithTop.coe_injective (by simpa only [WithTop.coe_min] using eq)

private theorem integral_of_unit_norm (x y v : ℚ_[5]) (vn : v ≠ 0) (C : v.valuation=0)
    (eq : x^2+(J:ℚ_[5])*y^2=v) : 0 ≤ x.valuation ∧ 0 ≤ y.valuation := by
  have Jn : (J:ℚ_[5]) ≠ 0 := by norm_num [J]
  have A := Padic.valuation_pow x 2
  by_cases y0 : y=0
  · rw [y0,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at eq
    rw [eq,C] at A
    rw [y0,Padic.valuation_zero]
    norm_num at A ⊢
    omega
  have B : ((J:ℚ_[5])*y^2).valuation=1+2*y.valuation := by
    rw [Padic.valuation_mul Jn (pow_ne_zero _ y0),disc_valuation,Padic.valuation_pow]
    norm_num
  by_cases x0 : x=0
  · rw [x0,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at eq
    rw [eq,C] at B
    omega
  have par : (x^2).valuation ≠ ((J:ℚ_[5])*y^2).valuation := by
    rw [A,B]
    norm_num
    omega
  have min := valuation_of_sum (pow_ne_zero _ x0) (mul_ne_zero Jn (pow_ne_zero _ y0))
    (by rw [eq]; exact vn) par
  rw [eq,C,A,B] at min
  norm_num at min
  have hx := (min_le_left (2*x.valuation) (1+2*y.valuation))
  have hy := (min_le_right (2*x.valuation) (1+2*y.valuation))
  omega

noncomputable def normForm (x y : ℚ_[5]) : ℚ_[5] := x^2+(J:ℚ_[5])*y^2

theorem unit_norm_square_residue {u : ℤ_[5]} (un : u ≠ 0)
    (unit : (u:ℚ_[5]).valuation=0) {x y : ℚ_[5]} (eq : normForm x y=u) :
    IsSquare (PadicInt.toZMod u) := by
  obtain ⟨hx,hy⟩ := integral_of_unit_norm x y u (PadicInt.coe_ne_zero.mpr un) unit eq
  let a : ℤ_[5] := ⟨x,(Padic.norm_le_one_iff_val_nonneg x).mpr hx⟩
  let b : ℤ_[5] := ⟨y,(Padic.norm_le_one_iff_val_nonneg y).mpr hy⟩
  have same : a^2+(J:ℤ_[5])*b^2=u := by
    apply PadicInt.ext
    push_cast
    exact eq
  have J0 : PadicInt.toZMod (J:ℤ_[5])=0 := by rw [map_intCast]; decide +kernel
  have red := congrArg (PadicInt.toZMod (p:=5)) same
  rw [map_add,map_mul,map_pow,J0,zero_mul,add_zero] at red
  exact ⟨PadicInt.toZMod a, by simpa [pow_two] using red.symm⟩

private noncomputable def integralRatio : ℤ_[5] :=
  ⟨ratio,(Padic.norm_le_one_iff_val_nonneg ratio).mpr (by rw [ratio_valuation])⟩

theorem ratio_residue : PadicInt.toZMod integralRatio=3 := by
  have same : (226:ℤ_[5])*integralRatio=278 := by
    apply PadicInt.ext
    push_cast
    change (226:ℚ_[5])*ratio=278
    rw [ratio, mul_div_cancel₀ _ (by norm_num)]
  have a : PadicInt.toZMod (226:ℤ_[5])=1 := by rw [map_ofNat]; decide +kernel
  have b : PadicInt.toZMod (278:ℤ_[5])=3 := by rw [map_ofNat]; decide +kernel
  have red := congrArg (PadicInt.toZMod (p:=5)) same
  rwa [map_mul,a,one_mul,b] at red

theorem ratio_non_norm : ¬ ∃ x y : ℚ_[5], normForm x y=ratio := by
  rintro ⟨x,y,eq⟩
  have un : integralRatio ≠ 0 := PadicInt.coe_ne_zero.mp ratio_ne_zero
  have sq := unit_norm_square_residue un ratio_valuation eq
  rw [ratio_residue] at sq
  exact (by decide +kernel : ¬ IsSquare (3:ZMod 5)) sq

theorem quadratic_generator_nonsquare : ¬ IsSquare (-(J:ℚ_[5])) := by
  rintro ⟨z,h⟩
  rw [←pow_two] at h
  have a : Padic.valuation (-1:ℚ_[5])=0 := by
    change Padic.valuation ((-1:ℤ):ℚ_[5])=0
    rw [Padic.valuation_intCast,padicValInt.eq_zero_of_not_dvd (by decide : ¬(5:ℤ) ∣ -1)]
    rfl
  have eq := congrArg Padic.valuation h
  rw [neg_eq_neg_one_mul,Padic.valuation_mul (by norm_num) (by norm_num [J]),a,disc_valuation,
    Padic.valuation_pow] at eq
  norm_num at eq
  omega

theorem rectangles_are_norms (r c : Fin 3) :
    ∃ x y : ℚ_[5], normForm x y=((rectangle table r c:ℚ):ℚ_[5]) := by
  have rows (i : Fin 3) : ∑ j, table i j=755 := by
    unfold table
    exact_mod_cast value_certificate.1 i
  have cols (j : Fin 3) : ∑ i, table i j=755 := by
    unfold table
    exact_mod_cast value_certificate.2.1 j
  have h := common_discriminant table 755 rows cols r c
  rw [disc_certificate.1] at h
  have eq : (traceTerm table r c/2)^2+(J:ℚ)*(1/2)^2=rectangle table r c := by
    linear_combination h/4
  refine ⟨(traceTerm table r c/2:ℚ),(1/2:ℚ),?_⟩
  unfold normForm
  exact_mod_cast eq

theorem norm_quotient {a b x y u v : ℚ_[5]} (ha : normForm x y=a)
    (hb : normForm u v=b) (a0 : a ≠ 0) :
    normForm ((u*x+(J:ℚ_[5])*v*y)/a) ((v*x-u*y)/a)=b/a := by
  calc
    _ = (normForm x y*normForm u v)/a^2 := by
      unfold normForm
      field_simp [a0]
      ring
    _ = b/a := by rw [ha,hb]; field_simp [a0]

/-- No nonzero scalar can make the entries 226 and 278 simultaneous norms. -/
theorem no_common_scalar (c : ℚ_[5]) (c0 : c ≠ 0) :
    ¬ ((∃ x y : ℚ_[5], normForm x y=c*226) ∧
        (∃ x y : ℚ_[5], normForm x y=c*278)) := by
  rintro ⟨⟨x,y,hx⟩,⟨u,v,hy⟩⟩
  have h := norm_quotient hx hy (mul_ne_zero c0 (by norm_num))
  apply ratio_non_norm
  refine ⟨_,_,h.trans ?_⟩
  unfold ratio
  field_simp [c0]

theorem no_table_scalar (c : ℚ_[5]) (c0 : c ≠ 0) :
    ¬ ∀ i j, ∃ x y : ℚ_[5], normForm x y=c*(values i j : ℚ_[5]) := by
  intro h
  exact no_common_scalar c c0 (by simpa [values] using And.intro (h 0 0) (h 0 2))

#print axioms value_certificate
#print axioms chart_certificate
#print axioms disc_certificate
#print axioms exact_local_cubes
#print axioms disc_valuation
#print axioms unit_norm_square_residue
#print axioms ratio_residue
#print axioms ratio_non_norm
#print axioms quadratic_generator_nonsquare
#print axioms rectangles_are_norms
#print axioms no_common_scalar
#print axioms no_table_scalar

end OMA.SemiMagicCubes.WholeSquareUnitaryFiveControl
