import WholeSquareConnectedDenominators
import WholeSquareInertSpacing

/-! Exact extraction of row and column factors at the largest root,
and the resulting content of the factored cube complements. -/
namespace OMA.SemiMagicCubes.WholeSquareDenominatorCofactorContent

open ResearchClaims PrimitiveRoots WholeSquareConnectedDenominators
open RationalGapDenominator (Q isCoprime_of_primes prime_dvd_of_dvd_cube)

def rowContent (g : Grid ℤ) (i : Fin 3) : ℕ :=
  Nat.gcd ((g 2 2).natAbs) (Nat.gcd ((g i 0).natAbs) (Nat.gcd ((g i 1).natAbs) ((g i 2).natAbs)))

def colContent (g : Grid ℤ) (j : Fin 3) : ℕ := rowContent (fun i j => g j i) j

private theorem row_dvd_iff (g : Grid ℤ) (i : Fin 3) (d : ℕ) :
    d ∣ rowContent g i ↔ (d:ℤ) ∣ g 2 2 ∧ ∀ j, (d:ℤ) ∣ g i j := by
  unfold rowContent
  simp only [Nat.dvd_gcd_iff, ← Int.ofNat_dvd_left]
  constructor
  · rintro ⟨z,a,b,c⟩
    refine ⟨z,fun j => ?_⟩
    fin_cases j
    · exact a
    · exact b
    · exact c
  · rintro ⟨z,h⟩
    exact ⟨z,h 0,h 1,h 2⟩

/-- Any content of another row relative to the maximum is already present
in the far row. This uses all powers and has no residue restriction. -/
theorem all_row_content_dvd_far {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    rowContent g i ∣ rowContent g 2 := by
  let d := rowContent g i
  obtain ⟨z,h⟩ := (row_dvd_iff g i d).mp (dvd_refl _)
  apply (row_dvd_iff g 2 d).mpr
  refine ⟨z,fun j => ?_⟩
  apply (Int.pow_dvd_pow_iff (show (3:ℕ)≠0 by decide)).mp
  rw [show g 2 j^3=g 2 2^3+g i j^3-g i 2^3 by linarith only [AxialSearch.rectangle hg i 2 j 2]]
  exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd z _) (pow_dvd_pow_of_dvd (h j) _))
    (pow_dvd_pow_of_dvd (h 2) _)

theorem all_col_content_dvd_far {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    colContent g j ∣ colContent g 2 := all_row_content_dvd_far (AxialSearch.transpose_grid hg) j

theorem far_contents_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    Nat.Coprime (rowContent g 2) (colContent g 2) := by
  apply Nat.coprime_of_dvd
  intro p hp hr hc
  obtain ⟨zp,dr⟩ := (row_dvd_iff g 2 p).mp hr
  obtain ⟨_,dc⟩ := (row_dvd_iff (fun i j => g j i) 2 p).mp hc
  apply prim p hp
  intro i j
  apply prime_dvd_of_dvd_cube hp
  rw [show g i j^3=g i 2^3+g 2 j^3-g 2 2^3 by linarith only [AxialSearch.rectangle hg i 2 j 2]]
  exact dvd_sub (dvd_add (dvd_pow (dc i) (by decide : 3 ≠ 0)) (dvd_pow (dr j) (by decide : 3 ≠ 0)))
    (dvd_pow zp (by decide : 3 ≠ 0))

def residual (g : Grid ℤ) : ℕ := (g 2 2).natAbs / (rowContent g 2 * colContent g 2)

private theorem far_product_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    rowContent g 2 * colContent g 2 ∣ (g 2 2).natAbs := by
  have r := ((row_dvd_iff g 2 _).mp (dvd_refl (rowContent g 2))).1
  have c := ((row_dvd_iff (fun i j => g j i) 2 _).mp (dvd_refl (colContent g 2))).1
  exact (far_contents_coprime hg prim).mul_dvd_of_dvd_of_dvd
    (Int.ofNat_dvd_left.mp r) (Int.ofNat_dvd_left.mp c)

theorem height_factor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (g 2 2).natAbs = rowContent g 2 * colContent g 2 * residual g := by
  unfold residual
  rw [mul_comm (rowContent g 2 * colContent g 2), Nat.div_mul_cancel (far_product_dvd hg prim)]

private theorem cell_den {g : Grid ℤ} (hg : SortedRootGrid g) (a : Cell) :
    den g a = (g 2 2).natAbs / Int.gcd (g a.1 a.2) (g 2 2) := by
  change ((g a.1 a.2 : ℚ) / (g 2 2 : ℚ)).den = _
  rw [← Rat.divInt_eq_div, Rat.den_divInt]
  simp [(hg.2.1 2 2).ne', Int.gcd_comm (g 2 2)]

theorem row_endpoint_den {g : Grid ℤ} (hg : SortedRootGrid g) :
    Nat.lcm (den g (2,0)) (den g (2,1)) = (g 2 2).natAbs / rowContent g 2 := by
  rw [cell_den hg,cell_den hg]
  change (((g 2 2).natAbs / (g 2 0).natAbs.gcd (g 2 2).natAbs).lcm
    ((g 2 2).natAbs / (g 2 1).natAbs.gcd (g 2 2).natAbs)) = _
  rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)]
  unfold rowContent
  apply congrArg ((g 2 2).natAbs / ·)
  let x := (g 2 0).natAbs
  let y := (g 2 1).natAbs
  let z := (g 2 2).natAbs
  change (x.gcd z).gcd (y.gcd z) = z.gcd (x.gcd (y.gcd z))
  apply Nat.dvd_antisymm
  · have l : (x.gcd z).gcd (y.gcd z) ∣ x.gcd z := Nat.gcd_dvd_left _ _
    have r : (x.gcd z).gcd (y.gcd z) ∣ y.gcd z := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd (l.trans (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd (l.trans (Nat.gcd_dvd_left _ _)) r)
  · have l : z.gcd (x.gcd (y.gcd z)) ∣ z := Nat.gcd_dvd_left _ _
    have r : z.gcd (x.gcd (y.gcd z)) ∣ x.gcd (y.gcd z) := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd (Nat.dvd_gcd (r.trans (Nat.gcd_dvd_left _ _)) l)
      (r.trans (Nat.gcd_dvd_right _ _))

theorem col_endpoint_den {g : Grid ℤ} (hg : SortedRootGrid g) :
    Nat.lcm (den g (0,2)) (den g (1,2)) = (g 2 2).natAbs / colContent g 2 :=
  row_endpoint_den (g := fun i j => g j i) (AxialSearch.transpose_grid hg)

/-- The remainder after all line contents are removed is exactly the
common denominator contribution of the two far arms. -/
theorem residual_eq_arm_gcd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    Nat.gcd (Nat.lcm (den g (2,0)) (den g (2,1))) (Nat.lcm (den g (0,2)) (den g (1,2))) =
      residual g := by
  let A := rowContent g 2
  let B := colContent g 2
  let C := residual g
  have fact : (g 2 2).natAbs = A*B*C := height_factor hg prim
  have zp : 0 < (g 2 2).natAbs := Int.natAbs_pos.mpr (hg.2.1 2 2).ne'
  have hp : 0 < A*B*C := fact ▸ zp
  have ap : 0 < A := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
  have bp : 0 < B := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
  rw [row_endpoint_den hg,col_endpoint_den hg,fact]
  change (A*B*C/A).gcd (A*B*C/B)=C
  rw [mul_assoc, Nat.mul_div_cancel_left _ ap, show A*(B*C)=B*(A*C) by ac_rfl,
    Nat.mul_div_cancel_left _ bp, Nat.gcd_mul_right, (far_contents_coprime hg prim).symm.gcd_eq_one, one_mul]

/-- A simultaneous row and column extraction from the reduced denominators
still leaves the far-arm residual as a divisor of the square of any
common multiple of the remaining magnitudes. -/
theorem residual_dvd_extracted_square {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (r c : Fin 3 → ℕ) (b : Grid ℕ)
    (extract : ∀ i j, den g (i,j) = r i * c j * b i j)
    {M : ℕ} (common : ∀ i j, b i j ∣ M) : residual g ∣ M^2 := by
  let Z := (g 2 2).natAbs
  have zp : 0 < Z := Int.natAbs_pos.mpr (hg.2.1 2 2).ne'
  have pivot : den g (2,2) = 1 := by
    have nz : (g 2 2 : ℚ) ≠ 0 := by exact_mod_cast (hg.2.1 2 2).ne'
    simp [den,denAt,nz]
  have top : r 2*c 2*b 2 2=1 := (extract 2 2).symm.trans pivot
  have rcOne : r 2*c 2=1 := Nat.eq_one_of_mul_eq_one_right top
  have rp : r 2=1 := Nat.eq_one_of_mul_eq_one_right rcOne
  have cp : c 2=1 := Nat.eq_one_of_mul_eq_one_left rcOne
  have four (i j : Fin 3) : den g (2,j)*den g (i,2) ∣ Z*M^2 := by
    have d : den g (i,j) ∣ Z := by
      apply Int.ofNat_dvd_left.mp
      simpa [denAt,Rat.divInt_eq_div] using Rat.den_dvd (g i j) (g 2 2)
    have rc : r i*c j ∣ Z := (show r i*c j ∣ den g (i,j) from ⟨b i j,extract i j⟩).trans d
    have dd := Nat.mul_dvd_mul rc (Nat.mul_dvd_mul (common 2 j) (common i 2))
    simpa only [extract,rp,cp,one_mul,mul_one,pow_two, Nat.mul_assoc,Nat.mul_comm,
      Nat.mul_left_comm] using dd
  have pair (j : Fin 3) : den g (2,j)*((den g (0,2)).lcm (den g (1,2))) ∣ Z*M^2 := by
    rw [←Nat.lcm_mul_left]
    exact Nat.lcm_dvd (four 0 j) (four 1 j)
  have prod : ((den g (2,0)).lcm (den g (2,1)))*((den g (0,2)).lcm (den g (1,2))) ∣
      Z*M^2 := by
    rw [←Nat.lcm_mul_right]
    exact Nat.lcm_dvd (pair 0) (pair 1)
  let A := rowContent g 2
  let B := colContent g 2
  let C := residual g
  have fact : Z = A*B*C := height_factor hg prim
  have hp : 0 < A*B*C := fact ▸ zp
  have ap : 0 < A := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
  have bp : 0 < B := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
  rw [row_endpoint_den hg,col_endpoint_den hg] at prod
  change (Z/A)*(Z/B) ∣ Z*M^2 at prod
  have value : (Z/A)*(Z/B)=Z*C := by
    rw [fact,mul_assoc, Nat.mul_div_cancel_left _ ap, show A*(B*C)=B*(A*C) by ac_rfl,
      Nat.mul_div_cancel_left _ bp]
    ring
  rw [value] at prod
  exact (Nat.mul_dvd_mul_iff_left zp).mp prod

def complement {R : Type*} [CommRing R] (z x : R) : R :=
  (z-x)*(z^2+z*x+x^2)

theorem complement_eq {R : Type*} [CommRing R] (z x : R) : complement z x=z^3-x^3 := by
  unfold complement
  ring

theorem opposite_cofactors_iff {R : Type} [CommRing R] (g : Grid R) :
    (∀ i j, complement (g 2 2) (g i j) = complement (g 2 2) (g i 2)+complement (g 2 2) (g 2 j)) ↔
      (∀ i j, g i j^3+g 2 2^3=g i 2^3+g 2 j^3) := by
  simp only [complement_eq]
  constructor <;> intro h i j <;> linear_combination -(h i j)

private theorem gcd_powers (z x : ℤ) (n : ℕ) : gcd (z^n) (x^n) = (gcd z x)^n := by
  rw [← Int.coe_gcd, ← Int.coe_gcd, ← Nat.cast_pow]
  have h : Int.gcd (z^n) (x^n)=(Int.gcd z x)^n := by
    unfold Int.gcd
    simp only [Int.natAbs_pow]
    exact Nat.pow_gcd_pow
  exact_mod_cast h

theorem complement_gcd (z x : ℤ) : gcd (z^3) (complement z x)=(gcd z x)^3 := by
  rw [complement_eq, gcd_eq_of_dvd_sub_right (c := -x^3) (by
    rw [show z^3-x^3-(-x^3)=z^3 by ring]), gcd_neg, gcd_powers]

theorem linear_factor_gcd (z x : ℤ) : gcd z (z-x)=gcd z x := by
  rw [gcd_eq_of_dvd_sub_right (c := -x) (by rw [show z-x-(-x)=z by ring]), gcd_neg]

theorem quadratic_factor_gcd {z x : ℤ} (zp : 0 < z) :
    gcd (z^2) (Q z x)=(gcd z x)^2 := by
  let d := gcd z x
  have dp : 0 < d := by
    change 0 < gcd z x
    rw [← Int.coe_gcd]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left x zp.ne'
  obtain ⟨u,hu⟩ : d∣z := gcd_dvd_left z x
  obtain ⟨v,hv⟩ : d∣x := gcd_dvd_right z x
  have cp : IsCoprime u v := by
    refine ⟨Int.gcdA z x,Int.gcdB z x,?_⟩
    apply mul_left_cancel₀ dp.ne'
    calc
      _ = (d*u)*Int.gcdA z x+(d*v)*Int.gcdB z x := by ring
      _ = d*1 := by
        rw [←hu,←hv,mul_one]
        exact (Int.gcd_eq_gcd_ab z x).symm
  have cQ : IsCoprime u (Q u v) := by
    apply isCoprime_of_primes
    intro p hp pu h
    have pp := Nat.prime_iff_prime_int.mp hp
    have vd : (p:ℤ)∣v := by
      apply pp.dvd_of_dvd_pow (n:=2)
      rw [show v^2=Q u v-u*(u+v) by unfold Q; ring]
      exact dvd_sub h (pu.mul_right _)
    obtain ⟨a,b,e⟩ := cp
    have dd : (p:ℤ)∣1 := e ▸ dvd_add (pu.mul_left a) (vd.mul_left b)
    exact pp.not_isUnit (isUnit_of_dvd_one dd)
  have one : gcd (u^2) (Q u v) = 1 := by
    rw [← Int.coe_gcd]
    have h : IsCoprime (u^2) (Q u v) := cQ.pow_left
    exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp h
  have eq₁ : z^2=d^2*u^2 := by rw [hu,mul_pow]
  have eq₂ : Q z x=d^2*Q u v := by rw [hu,hv]; unfold Q; ring
  change gcd (z^2) (Q z x)=d^2
  rw [eq₁,eq₂,gcd_mul_left,Int.normalize_of_nonneg (sq_nonneg d),one,mul_one]

def cellScale (g : Grid ℤ) (i j : Fin 3) : ℤ := (rowContent g i : ℤ)*(colContent g j : ℤ)

def scaledComplement (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  complement (g 2 2/cellScale g i j) (g i j/cellScale g i j)

private theorem cell_scale_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) : cellScale g i j ∣ g 2 2 ∧ cellScale g i j ∣ g i j := by
  let a := rowContent g i
  let b := colContent g j
  have h : Nat.Coprime a b := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    have d := Nat.dvd_gcd (pa.trans (all_row_content_dvd_far hg i))
      (pb.trans (all_col_content_dvd_far hg j))
    rw [(far_contents_coprime hg prim).gcd_eq_one] at d
    exact hp.not_dvd_one d
  have cp : IsCoprime (a:ℤ) (b:ℤ) := h.isCoprime
  obtain ⟨ra,r⟩ := (row_dvd_iff g i a).mp (dvd_refl _)
  obtain ⟨cb,c⟩ := (row_dvd_iff (fun i j => g j i) j b).mp (dvd_refl _)
  exact ⟨cp.mul_dvd ra cb,cp.mul_dvd (r j) (c i)⟩

theorem scaled_complement_factor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    complement (g 2 2) (g i j) = (cellScale g i j)^3*scaledComplement g i j := by
  let d := cellScale g i j
  obtain ⟨h₁,h₂⟩ := cell_scale_dvd hg prim i j
  unfold scaledComplement
  calc
    _ = complement (d*(g 2 2/d)) (d*(g i j/d)) := by
      rw [Int.mul_ediv_cancel' h₁, Int.mul_ediv_cancel' h₂]
    _ = _ := by
      change complement (d*(g 2 2/d)) (d*(g i j/d)) = d^3*complement (g 2 2/d) (g i j/d)
      simp only [complement_eq]
      ring

/-- The exact equations after dividing each cell by both full line contents. -/
theorem scaled_opposite {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) : scaledComplement g i j =
      ((colContent g 2 : ℤ)/(colContent g j : ℤ))^3*scaledComplement g i 2+
      ((rowContent g 2 : ℤ)/(rowContent g i : ℤ))^3*scaledComplement g 2 j := by
  let a := (rowContent g 2 : ℤ)/(rowContent g i : ℤ)
  let b := (colContent g 2 : ℤ)/(colContent g j : ℤ)
  have fa : cellScale g 2 j=cellScale g i j*a := by
    have dv : (rowContent g i : ℤ) ∣ (rowContent g 2 : ℤ) := by
      exact_mod_cast all_row_content_dvd_far hg i
    have e : (rowContent g i : ℤ)*a=(rowContent g 2 : ℤ) := Int.mul_ediv_cancel' dv
    unfold cellScale
    linear_combination -(colContent g j : ℤ)*e
  have fb : cellScale g i 2=cellScale g i j*b := by
    have dv : (colContent g j : ℤ) ∣ (colContent g 2 : ℤ) := by
      exact_mod_cast all_col_content_dvd_far hg j
    have e : (colContent g j : ℤ)*b=(colContent g 2 : ℤ) := Int.mul_ediv_cancel' dv
    unfold cellScale
    linear_combination -(rowContent g i : ℤ)*e
  have eq := (opposite_cofactors_iff g).2 (fun k l => by
    linarith only [AxialSearch.rectangle hg k 2 l 2]) i j
  rw [scaled_complement_factor hg prim i j,scaled_complement_factor hg prim i 2,
    scaled_complement_factor hg prim 2 j,fb,fa,mul_pow,mul_pow] at eq
  have dn : cellScale g i j ≠ 0 := by
    intro h
    have dv := (cell_scale_dvd hg prim i j).1
    rw [h,zero_dvd_iff] at dv
    exact (hg.2.1 2 2).ne' dv
  apply mul_left_cancel₀ (pow_ne_zero 3 dn)
  change _ = (cellScale g i j)^3*(b^3*scaledComplement g i 2+a^3*scaledComplement g 2 j)
  linear_combination eq

#print axioms all_row_content_dvd_far
#print axioms all_col_content_dvd_far
#print axioms far_contents_coprime
#print axioms height_factor
#print axioms row_endpoint_den
#print axioms col_endpoint_den
#print axioms residual_eq_arm_gcd
#print axioms residual_dvd_extracted_square
#print axioms opposite_cofactors_iff
#print axioms complement_gcd
#print axioms linear_factor_gcd
#print axioms quadratic_factor_gcd
#print axioms scaled_complement_factor
#print axioms scaled_opposite

end OMA.SemiMagicCubes.WholeSquareDenominatorCofactorContent
