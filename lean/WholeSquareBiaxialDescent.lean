import WholeSquareUniformGap
import WholeSquarePrimitiveFiniteness
import RationalGapDenominator

/-! A simultaneous denominator bound from the eighteen marked axial points
on six Fermat twists. All arithmetic coordinates refer to the affine
difference model X³−Y³ = d. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialDescent

open ResearchClaims

abbrev Axis := Fin 3 ⊕ Fin 3

def inPair (r i : Fin 3) : Prop := i=(indexPair r).1 ∨ i=(indexPair r).2
instance (r i : Fin 3) : Decidable (inPair r i) := inferInstanceAs (Decidable (_ ∨ _))

def onStrip (s : Axis) (i j : Fin 3) : Prop :=
  s.elim (fun r => inPair r i) (fun r => inPair r j)
instance (s : Axis) (i j : Fin 3) : Decidable (onStrip s i j) := by
  cases s <;> exact inferInstanceAs (Decidable (inPair _ _))

def axisGap (g : Grid ℤ) (s : Axis) : ℤ :=
  s.elim (SixGaps.gap g) (SixGaps.gap (SixGaps.transpose g))

theorem prod_axisGap (g : Grid ℤ) : (∏ s, axisGap g s)=SixGaps.gapProduct g :=
  Fintype.prod_sum_type _

private theorem covers_cross : ∀ s t : Axis, s≠t → ∃ k l : Fin 3,
    (∀ i, onStrip s i l ∨ onStrip t i l) ∧ (∀ j, onStrip s k j ∨ onStrip t k j) := by decide

/-- Two distinct strips contain a complete row and column between them.
A common prime then propagates to every cube by the rectangle identities. -/
theorem strip_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {c : Axis → ℤ} (divs : ∀ s i j, onStrip s i j → c s ∣ g i j)
    {s t : Axis} (ne : s≠t) : IsCoprime (c s) (c t) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp ps pt
  obtain ⟨k,l,cols,rows⟩ := covers_cross s t ne
  have dv {i j : Fin 3} (h : onStrip s i j ∨ onStrip t i j) : (p:ℤ) ∣ g i j :=
    h.elim (fun h => ps.trans (divs s i j h)) (fun h => pt.trans (divs t i j h))
  apply prim p hp
  intro i j
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  have eq : g i j^3 = g i l^3+g k j^3-g k l^3 := by
    linarith only [AxialSearch.rectangle hg i k j l]
  rw [eq]
  exact dvd_sub (dvd_add (dvd_pow (dv (cols i)) (by decide)) (dvd_pow (dv (rows j)) (by decide)))
    (dvd_pow (dv (rows l)) (by decide))

private theorem two_rows {g : Grid ℤ} {c : ℤ} {r : Fin 3}
    (dv : ∀ i j, inPair r i → c ∣ g i j) : c^2 ∣ (Matrix.of g).det := by
  let f (i : Fin 3) : ℤ := if inPair r i then c else 1
  have d (i j : Fin 3) : f i ∣ g i j := by
    dsimp [f]
    split_ifs with h
    · exact dv i j h
    · exact one_dvd _
  let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => g i j / f i
  have mat : Matrix.of g = Matrix.of (fun i j => f i*M i j) := by
    ext i j
    exact (Int.mul_ediv_cancel' (d i j)).symm
  have prod : (∏ i, f i)=c^2 := by
    fin_cases r <;> simp +decide [Fin.prod_univ_three,f,inPair,indexPair,pow_two]
  rw [mat,Matrix.det_mul_column,prod]
  exact dvd_mul_right _ _

theorem content_square_dvd_det {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {c : Axis → ℤ} (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    (∏ s, c s)^2 ∣ (Matrix.of g).det := by
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro s _ t _ ne
    exact (strip_coprime hg prim divs ne).pow
  · intro s _
    cases s with
    | inl r => exact two_rows (fun i j hi => divs (.inl r) i j hi)
    | inr r =>
      have h := two_rows (g:=SixGaps.transpose g) (r:=r)
        (fun i j hi => divs (.inr r) j i hi)
      exact (Matrix.det_transpose (Matrix.of g)) ▸ h

/-- Removing the cube of any common six-root divisor independently on every
strip still leaves a product strictly larger than the ninth power of the
largest primitive root. -/
theorem normalized_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {c E : Axis → ℤ} (cp : ∀ s, 0<c s) (ep : ∀ s, 0<E s)
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j)
    (gaps : ∀ s, axisGap g s = c s^3*E s) :
    (g 2 2)^9 < ∏ s, E s := by
  let C := ∏ s, c s
  let R := ∏ s, E s
  have pos : 0<C := Finset.prod_pos fun i _ => cp i
  have rp : 0<R := Finset.prod_pos fun i _ => ep i
  have eq : SixGaps.gapProduct g = C^3*R := by
    rw [← prod_axisGap]
    simp_rw [gaps]
    rw [Finset.prod_mul_distrib,Finset.prod_pow]
  have det := Int.le_of_dvd (RootDeterminant.det_pos_int hg) (content_square_dvd_det hg prim divs)
  have low := (pow_le_pow_left₀ (sq_nonneg C) det 6).trans_lt
    (WholeSquareUniformGap.det_sixth_lt_product hg)
  have c_low : C^9 < R := by
    apply lt_of_mul_lt_mul_left (a:=C^3)
    · calc C^3*C^9 = (C^2)^6 := by ring
           _ < _ := low.trans_eq eq
    · exact pow_nonneg pos.le 3
  have geom := (WholeSquareUniformGap.height_twelfth hg).trans_eq eq
  have h : ((g 2 2)^9)^4 < R^4 := calc
    ((g 2 2)^9)^4 = ((g 2 2)^12)^3 := by ring
    _ < (C^3*R)^3 := pow_lt_pow_left₀ geom (pow_nonneg (hg.2.1 2 2).le _) (by decide)
    _ = C^9*R^3 := by ring
    _ < R*R^3 := mul_lt_mul_of_pos_right c_low (pow_pos rp 3)
    _ = _ := by ring
  exact lt_of_not_ge (fun bad => h.not_ge (pow_le_pow_left₀ rp.le bad 4))

/-- The least common denominator of the six affine coordinates of the three
points on the twist obtained by dividing the original gap by m³. -/
def jointDen (g : Grid ℤ) (s : Axis) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun ij : Fin 3 × Fin 3 => onStrip s ij.1 ij.2).lcm
    (fun ij => ((g ij.1 ij.2:ℚ)/m).den)

theorem jointDen_dvd (g : Grid ℤ) (s : Axis) (m : ℕ) : jointDen g s m ∣ m := by
  apply Finset.lcm_dvd
  intro ij _
  exact_mod_cast (show ((((g ij.1 ij.2:ℚ)/m).den):ℤ) ∣ (m:ℤ) by
    simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd (g ij.1 ij.2) (m:ℤ))

theorem recovered_scale_dvd (g : Grid ℤ) (s : Axis) {m : ℕ} (hm : 0 < m) (i j : Fin 3)
    (h : onStrip s i j) : ((m / jointDen g s m : ℕ):ℤ) ∣ g i j := by
  let q := jointDen g s m
  have qm : q ∣ m := jointDen_dvd g s m
  let r : ℚ := (g i j : ℚ)/m
  have dq : r.den ∣ q := Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),h⟩)
  obtain ⟨a,ha⟩ := dq
  refine ⟨(a:ℤ)*r.num,?_⟩
  have eq : (g i j : ℚ) = r*m := by dsimp [r]; field_simp [Nat.ne_of_gt hm]
  have mf : m / q * q = m := Nat.div_mul_cancel qm
  have qrat : (q:ℚ)=r.den*a := by exact_mod_cast ha
  have mrat : (m:ℚ)=(m/q:ℕ)*q := by exact_mod_cast mf.symm
  have hrat : (g i j:ℚ)=(m/q:ℕ)*((a:ℚ)*r.num) := by
    calc (g i j:ℚ) = r*m := eq
      _ = (m/q:ℕ)*(a*(r*r.den)) := by rw [mrat,qrat]; ring
      _ = _ := by rw [Rat.mul_den_eq_num]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  exact hrat

/-- Uniform in the six twists. The q_s are actual joint affine denominators on
the chosen integral models, with no restriction on their Mordell-Weil ranks. -/
theorem twist_denominator_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (d m : Axis → ℕ) (md : ∀ s, 0 < m s) (dp : ∀ s, 0<d s)
    (models : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) :
    (g 2 2)^9 < (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^3 := by
  let q (s : Axis) := jointDen g s (m s)
  let c (s : Axis) := m s / q s
  have fact (s) : c s*q s = m s := Nat.div_mul_cancel (jointDen_dvd g s _)
  have cp (s) : 0<c s := Nat.pos_of_mul_pos_right (show 0<c s*q s by rw [fact]; exact md s)
  have qp (s) : 0<q s := Nat.pos_of_dvd_of_pos (jointDen_dvd g s _) (md s)
  have h := normalized_product hg prim (c:=fun s => (c s:ℤ))
    (E:=fun s => (d s:ℤ)*(q s:ℤ)^3) (fun s => by exact_mod_cast cp s)
    (fun s => mul_pos (by exact_mod_cast dp s) (pow_pos (by exact_mod_cast qp s) _))
    (fun s i j hs => recovered_scale_dvd g s (md s) i j hs) (fun s => by
      rw [models,← fact s,Nat.cast_mul]; ring)
  simpa only [Finset.prod_mul_distrib,Finset.prod_pow] using h

/-- Every fixed integral gap has three marked affine points on its chosen
model. The unused index need not be zero. -/
theorem marked_points {g : Grid ℤ} (hg : SortedRootGrid g) (f : Axis → ℕ)
    {s : Axis} {d : ℕ} (hm : 0 < f s) (model : axisGap g s=(d:ℤ)*(f s:ℤ)^3) (j : Fin 3) :
    let a := s.elim (fun r => g (indexPair r).1 j) (fun r => g j (indexPair r).1)
    let b := s.elim (fun r => g (indexPair r).2 j) (fun r => g j (indexPair r).2)
    ((b:ℚ)/f s)^3-((a:ℚ)/f s)^3=d := by
  cases s with
  | inl r =>
    let a := (indexPair r).1
    let b := (indexPair r).2
    change (g b j / (f (.inl r):ℚ))^3-(g a j / (f (.inl r):ℚ))^3=d
    change g b 0^3-g a 0^3=_ at model
    have eq : g b j^3-g a j^3=(d:ℤ)*(f (.inl r):ℤ)^3 := by
      linarith only [model,AxialSearch.rectangle hg a b 0 j]
    rw [div_pow,div_pow,←sub_div]
    apply (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hm.ne'))).mpr
    exact_mod_cast eq
  | inr r =>
    let a := (indexPair r).1
    let b := (indexPair r).2
    change (g j b / (f (.inr r):ℚ))^3-(g j a / (f (.inr r):ℚ))^3=d
    change g 0 b^3-g 0 a^3=_ at model
    have eq : g j b^3-g j a^3=(d:ℤ)*(f (.inr r):ℤ)^3 := by
      linarith only [model,AxialSearch.rectangle hg 0 j a b]
    rw [div_pow,div_pow,←sub_div]
    apply (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hm.ne'))).mpr
    exact_mod_cast eq

/-- A subcritical upper estimate would supply the missing absolute cutoff. -/
theorem height_of_cap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {d m : Axis → ℕ} (md : ∀ s, 0 < m s) (dp : ∀ s, 0<d s)
    (models : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) {K : ℤ}
    (cap : (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^3 ≤ K*(g 2 2)^8) :
    g 2 2 < K := by
  have lt := (twist_denominator_product hg prim d m md dp models).trans_le cap
  apply lt_of_mul_lt_mul_right (a:=(g 2 2)^8)
  · simpa only [show (g 2 2)^9=g 2 2*(g 2 2)^8 by ring] using lt
  · exact pow_nonneg (hg.2.1 2 2).le _

theorem finite_of_uniform_cap {K : ℤ}
    (cap : ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates, ∃ d m : Axis → ℕ,
      (∀ s, 0 < m s) ∧ (∀ s, 0<d s) ∧
      (∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) ∧
      (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^3 ≤ K*(g 2 2)^8) :
    WholeSquarePrimitiveFiniteness.candidates.Finite := by
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) K}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply box.subset
  intro g h i j
  obtain ⟨_,_,md,dp,models,bound⟩ := cap g h
  have last := height_of_cap h.1 h.2 md dp models bound
  have order := ((h.1.2.2.1 i).monotone (show j≤2 by omega)).trans
    ((h.1.2.2.2.1 2).monotone (show i≤2 by omega))
  exact ⟨h.1.2.1 i j,order.trans last.le⟩

#print axioms prod_axisGap
#print axioms strip_coprime
#print axioms content_square_dvd_det
#print axioms normalized_product
#print axioms jointDen_dvd
#print axioms recovered_scale_dvd
#print axioms twist_denominator_product
#print axioms marked_points
#print axioms height_of_cap
#print axioms finite_of_uniform_cap

end OMA.SemiMagicCubes.WholeSquareBiaxialDescent
