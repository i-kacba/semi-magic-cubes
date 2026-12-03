import WholeSquareBiaxialDescent
import ThreeRationalTranslates

/-! Cross-axis divisibility on cube-free models of the six twists. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialDescent

open ResearchClaims ThreeRationalTranslates

def perpendicular (s t : Axis) : Prop :=
  match s,t with
  | .inl _,.inr _ | .inr _,.inl _ => True
  | _,_ => False

private theorem cube_div {c m d : ℕ} (cp : 0<c) (mp : 0 < m) (dp : 0<d)
    (df : CubeFree d) (h : c^3 ∣ d*m^3) : c ∣ m := by
  apply (Nat.factorization_le_iff_dvd cp.ne' mp.ne').mp
  intro p
  by_cases hp : p.Prime
  · have v := (Nat.factorization_le_iff_dvd (pow_ne_zero _ cp.ne')
      (mul_ne_zero dp.ne' (pow_ne_zero _ mp.ne'))).mpr h p
    have low : d.factorization p < 3 := by
      by_contra! contra
      exact df p hp.one_lt ((hp.pow_dvd_iff_le_factorization dp.ne').mpr contra)
    simp only [Nat.factorization_pow,Nat.factorization_mul dp.ne' (pow_ne_zero _ mp.ne'),
      Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul] at v
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem perpendicular_gap {g : Grid ℤ} (hg : SortedRootGrid g) {s t : Axis}
    (perp : perpendicular s t) {c : ℤ} (dv : ∀ i j, onStrip s i j → c ∣ g i j) :
    c^3 ∣ axisGap g t := by
  cases s with
  | inl r =>
    cases t with
    | inl t => exact perp.elim
    | inr t =>
      let i := (indexPair r).1
      let a := (indexPair t).1
      let b := (indexPair t).2
      have inside (j) : onStrip (.inl r) i j := Or.inl rfl
      have e : axisGap g (.inr t)=g i b^3-g i a^3 := by
        change g 0 b^3-g 0 a^3=_
        linarith only [AxialSearch.rectangle hg 0 i a b]
      rw [e]
      exact dvd_sub (pow_dvd_pow_of_dvd (dv i b (inside b)) 3)
        (pow_dvd_pow_of_dvd (dv i a (inside a)) 3)
  | inr r =>
    cases t with
    | inr t => exact perp.elim
    | inl t =>
      let j := (indexPair r).1
      let a := (indexPair t).1
      let b := (indexPair t).2
      have inside (i) : onStrip (.inr r) i j := Or.inl rfl
      have e : axisGap g (.inl t)=g b j^3-g a j^3 := by
        change g b 0^3-g a 0^3=_
        linarith only [AxialSearch.rectangle hg a b 0 j]
      rw [e]
      exact dvd_sub (pow_dvd_pow_of_dvd (dv b j (inside b)) 3)
        (pow_dvd_pow_of_dvd (dv a j (inside a)) 3)

private theorem covers_singleton : ∀ s : Axis, ∀ i j : Fin 3, ¬ onStrip s i j →
    ∃ k l : Fin 3, (∀ a, onStrip s a l ∨ (a=i ∧ l=j)) ∧
                  (∀ b, onStrip s k b ∨ (k=i ∧ b=j)) := by decide

/-- A prime occurring in a strip's content divides none of the other three roots. -/
theorem exterior_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {s : Axis} {c : ℤ} (divs : ∀ i j, onStrip s i j → c ∣ g i j)
    {i j : Fin 3} (out : ¬ onStrip s i j) : IsCoprime c (g i j) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pc outside
  obtain ⟨k,l,cols,rows⟩ := covers_singleton s i j out
  have dv {a b : Fin 3} (h : onStrip s a b ∨ (a=i ∧ b=j)) : (p:ℤ) ∣ g a b := by
    rcases h with inside | ⟨rfl,rfl⟩
    · exact pc.trans (divs a b inside)
    · exact outside
  apply prim p hp
  intro a b
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  have e : g a b^3=g a l^3+g k b^3-g k l^3 := by linarith only [AxialSearch.rectangle hg a k b l]
  rw [e]
  exact dvd_sub (dvd_add (dvd_pow (dv (cols a)) (by decide)) (dvd_pow (dv (rows b)) (by decide)))
    (dvd_pow (dv (rows l)) (by decide))

/-- The outside marked point on each perpendicular cube-free twist keeps the
entire strip factor in both of its affine denominators. -/
theorem exterior_denominator {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {s t : Axis} (perp : perpendicular s t) {c m d : ℕ} (cp : 0<c) (mp : 0 < m) (dp : 0<d)
    (free : CubeFree d) (model : axisGap g t=(d:ℤ)*(m:ℤ)^3)
    (divs : ∀ i j, onStrip s i j → (c:ℤ) ∣ g i j)
    {i j : Fin 3} (out : ¬ onStrip s i j) : c ∣ ((g i j:ℚ)/m).den := by
  have cube := perpendicular_gap hg perp divs
  rw [model] at cube
  have cm := cube_div cp mp dp free (by exact_mod_cast cube)
  let r : ℚ := (g i j:ℚ)/m
  have eq : r.den*g i j=r.num*(m:ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    have den := r.mul_den_eq_num
    calc (r.den:ℚ)*(g i j:ℚ) = (r*(r.den:ℚ))*(m:ℚ) := by dsimp [r]; field_simp [mp.ne']
      _ = _ := by rw [den]
  have dvd : (c:ℤ) ∣ (r.den:ℤ)*g i j := eq ▸ dvd_mul_of_dvd_right (by exact_mod_cast cm) _
  change c ∣ r.den
  exact Int.natCast_dvd_natCast.mp ((exterior_coprime hg prim divs out).dvd_of_dvd_mul_right dvd)

private theorem exposed : ∀ r t : Fin 3,
    (∃ i j : Fin 3, ¬ onStrip (.inl r) i j ∧ onStrip (.inr t) i j) ∧
    (∃ i j : Fin 3, ¬ onStrip (.inr r) i j ∧ onStrip (.inl t) i j) := by decide

theorem perpendicular_denominator {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {s t : Axis} (perp : perpendicular s t) {c m d : ℕ} (cp : 0<c) (mp : 0 < m) (dp : 0<d)
    (free : CubeFree d) (model : axisGap g t=(d:ℤ)*(m:ℤ)^3)
    (divs : ∀ i j, onStrip s i j → (c:ℤ) ∣ g i j) : c ∣ jointDen g t m := by
  have has : ∃ i j, ¬ onStrip s i j ∧ onStrip t i j := by
    cases s with
    | inl s => cases t with
               | inl t => exact perp.elim
               | inr t => exact (exposed s t).1
    | inr s => cases t with
               | inl t => exact (exposed s t).2
               | inr t => exact perp.elim
  obtain ⟨i,j,out,inside⟩ := has
  exact (exterior_denominator hg prim perp cp mp dp free model divs out).trans
    (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),inside⟩))

theorem opposite_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (c : Axis → ℕ) (cp : ∀ s, 0<c s)
    (divs : ∀ s i j, onStrip s i j → (c s:ℤ) ∣ g i j)
    (d m : Axis → ℕ) (md : ∀ s, 0 < m s) (dp : ∀ s, 0<d s) (df : ∀ s, CubeFree (d s))
    (models : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) :
    (∏ s, (c s:ℤ))^3 ∣ ∏ t, (jointDen g t (m t):ℤ) := by
  let q (s : Axis) : ℤ := jointDen g s (m s)
  have side (f : Fin 3 → Axis) (fi : Function.Injective f) (t : Axis) (perp : ∀ r, perpendicular (f r) t) :
      (∏ r, (c (f r):ℤ)) ∣ q t := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ ne
      exact strip_coprime hg prim divs (fi.ne ne)
    · intro r _
      exact Int.natCast_dvd_natCast.mpr (perpendicular_denominator hg prim (perp r)
        (cp _) (md _) (dp _) (df _) (models t) (divs (f r)))
  have whole (f h : Fin 3 → Axis) (fi : Function.Injective f)
      (perp : ∀ r t, perpendicular (f r) (h t)) : (∏ r, (c (f r):ℤ))^3 ∣ ∏ t, q (h t) := by
    simpa using Finset.prod_dvd_prod_of_dvd (s:=Finset.univ) (f:=fun _ : Fin 3 => ∏ r, (c (f r):ℤ))
      (g:=fun t => q (h t)) (fun t _ => side f fi (h t) (fun r => perp r t))
  have H := whole Sum.inr Sum.inl Sum.inr_injective (fun _ _ => trivial)
  have V := whole Sum.inl Sum.inr Sum.inl_injective (fun _ _ => trivial)
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,mul_pow]
  simpa only [mul_comm] using mul_dvd_mul V H

/-- Removing the full cubical part of all six gaps forces a denominator
product even larger than the rank-independent arbitrary-model estimate. -/
theorem cubefree_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (d m : Axis → ℕ) (md : ∀ s, 0 < m s) (dp : ∀ s, 0<d s) (df : ∀ s, CubeFree (d s))
    (models : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) :
    (g 2 2)^12 < (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^4 := by
  let q (s : Axis) := jointDen g s (m s)
  let c (s : Axis) := m s/q s
  have fact (s) : c s*q s=m s := Nat.div_mul_cancel (jointDen_dvd g s _)
  have cp (s) : 0<c s := Nat.pos_of_mul_pos_right (show 0<c s*q s by rw [fact]; exact md s)
  have qp (s) : 0<q s := Nat.pos_of_dvd_of_pos (jointDen_dvd g s _) (md s)
  let C := ∏ s, (c s:ℤ)
  let Q := ∏ s, (q s:ℤ)
  let D := ∏ s, (d s:ℤ)
  have Qp : 0<Q := Finset.prod_pos fun i _ => by exact_mod_cast qp i
  have Dp : 0<D := Finset.prod_pos fun i _ => by exact_mod_cast dp i
  have cq : C^3 ≤ Q := Int.le_of_dvd Qp (opposite_product hg prim c cp
    (fun s i j h => recovered_scale_dvd g s (md s) i j h) d m md dp df models)
  have full : SixGaps.gapProduct g = D*(C^3*Q^3) := by
    rw [← prod_axisGap]
    have repr (s) : axisGap g s=(d s:ℤ)*((c s:ℤ)^3*(q s:ℤ)^3) := by
      rw [models,←fact s,Nat.cast_mul,mul_pow]
    simp_rw [repr]
    simp only [Finset.prod_mul_distrib,Finset.prod_pow,C,Q,D]
  calc (g 2 2)^12 < SixGaps.gapProduct g := WholeSquareUniformGap.height_twelfth hg
    _ = D*(C^3*Q^3) := full
    _ ≤ D*(Q*Q^3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cq (pow_nonneg Qp.le _)) Dp.le
    _ = _ := by change D*(Q*Q^3)=D*Q^4; ring

private theorem decompose (n : ℕ) (np : 0<n) :
    ∃ d m : ℕ, 0<d ∧ 0 < m ∧ CubeFree d ∧ n=d*m^3 := by
  classical
  let P (x : ℕ) : Prop := ∃ m : ℕ, 0 < m ∧ n=x*m^3
  have ex : ∃ x, P x := ⟨n,1,by decide,by simp⟩
  let d := Nat.find ex
  obtain ⟨m,mp,eq⟩ := Nat.find_spec ex
  change n=d*m^3 at eq
  have dp : 0<d := by
    by_contra! h
    have dz : d=0 := by omega
    simp [dz] at eq
    omega
  refine ⟨d,m,dp,mp,?_,eq⟩
  intro e ep dv
  obtain ⟨k,ek⟩ := dv
  have kp : 0<k := Nat.pos_of_mul_pos_left (ek ▸ dp)
  have strict : k<d := by
    rw [ek]
    simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ ep (by decide : 3≠0)) kp
  apply (Nat.find_min ex strict)
  exact ⟨e*m,Nat.mul_pos (by omega) mp,by rw [eq,ek]; ring⟩

/-- Every primitive grid supplies the six cube-free models and the bound
simultaneously. No common class list is assumed here. -/
theorem six_cubefree_models {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    ∃ d m : Axis → ℕ, (∀ s, 0<d s ∧ 0 < m s ∧ CubeFree (d s) ∧
      axisGap g s=(d s:ℤ)*(m s:ℤ)^3) ∧
      (g 2 2)^12 < (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^4 := by
  have gap_pos (s : Axis) : 0<axisGap g s := by
    have order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by fin_cases r <;> decide
    have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    cases s with
    | inl r => exact sub_pos.mpr (mono (hg.2.2.2.1 0 (order r)))
    | inr r => exact sub_pos.mpr (mono (hg.2.2.1 0 (order r)))
  have one (s : Axis) : ∃ d m : ℕ, 0<d ∧ 0 < m ∧ CubeFree d ∧ axisGap g s=(d:ℤ)*(m:ℤ)^3 := by
    have pos := gap_pos s
    obtain ⟨d,m,dp,mp,df,eq⟩ := decompose (axisGap g s).toNat (by omega)
    refine ⟨d,m,dp,mp,df,?_⟩
    rw [← Int.toNat_of_nonneg (gap_pos s).le]
    exact_mod_cast eq
  choose d m h using one
  exact ⟨d,m,h,cubefree_height hg prim d m (fun s => (h s).2.1) (fun s => (h s).1)
    (fun s => (h s).2.2.1) (fun s => (h s).2.2.2)⟩

theorem cubefree_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (d m : Axis → ℕ) (md : ∀ s, 0 < m s) (dp : ∀ s, 0<d s) (df : ∀ s, CubeFree (d s))
    (models : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) {K : ℤ}
    (cap : (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^4 ≤ K*(g 2 2)^11) : g 2 2<K := by
  have h := (cubefree_height hg prim d m md dp df models).trans_le cap
  apply lt_of_mul_lt_mul_right (a:=(g 2 2)^11)
  · simpa only [show (g 2 2)^12=g 2 2*(g 2 2)^11 by ring] using h
  · exact pow_nonneg (hg.2.1 2 2).le _

#print axioms perpendicular_gap
#print axioms exterior_coprime
#print axioms exterior_denominator
#print axioms perpendicular_denominator
#print axioms opposite_product
#print axioms cubefree_height
#print axioms six_cubefree_models
#print axioms cubefree_cutoff

end OMA.SemiMagicCubes.WholeSquareBiaxialDescent
