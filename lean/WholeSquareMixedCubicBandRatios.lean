import WholeSquareTwistCouplingBounds

/-! Rational incidence of three rectangle ratios. Indices 2, 0, 1
refer to the ordered pairs 01, 12, 02, respectively. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicBand

open WholeSquareTwistCouplingBounds (raw different_on_axis)

abbrev I := Fin 3
abbrev Ratios := I → ℚ

def incidence (d : Ratios) : Set Ratios :=
  {r | (∀ j, 0 < r j ∧ r j < 1 ∧ ∃ y : ℚ, 1 - (r j)^3 = d j * y^3) ∧
    r 2 * r 0 = r 1}

def box (k : I) (B : Set ℚ × Set Ratios) : Set Ratios :=
  {r | r k ∈ B.1 ∧ Function.update r k 0 ∈ B.2}

/-- Mordell–Lang over ℚ and the rational isogeny decomposition for the three
diagonal cubics. The second projection uses zero in the deleted coordinate. -/
def SplitCover : Prop :=
  ∀ d : Ratios, (∀ j, 0 < d j) → ∀ k : I, (∀ l, l ≠ k → ¬ raw (d k) (d l)) →
    ∃ B : Set (Set ℚ × Set Ratios), B.Finite ∧ incidence d = ⋃ b ∈ B, box k b

def sexticPoints (u v C : ℚ) : Set (ℚ × ℚ) :=
  {p | p.2^3 = C * (p.1^3 - u) * (p.1^3 - v)}

/-- Riemann–Hurwitz and Faltings for the degree-three Kummer cover with
six simple finite branch points and unramified infinity. -/
def SexticFiniteness : Prop :=
  ∀ u v C : ℚ, u ≠ 0 → v ≠ 0 → u ≠ v → C ≠ 0 → (sexticPoints u v C).Finite

open Polynomial in
/-- The Kummer polynomial has degree six and exactly six distinct complex roots. -/
theorem sextic_branch_data {u v c : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (uv : u ≠ v) (hc : c ≠ 0) :
    let p : Polynomial ℂ := C c * ((X^3-C u)*(X^3-C v))
    p.natDegree = 6 ∧ p.roots.card = 6 ∧ p.roots.Nodup := by
  dsimp only
  let f : Polynomial ℂ := X^3-C u
  let g : Polynomial ℂ := X^3-C v
  let p := C c * (f*g)
  change p.natDegree = 6 ∧ p.roots.card = 6 ∧ p.roots.Nodup
  have diff : f - g = C (v-u) := by
    dsimp [f,g]
    rw [map_sub]
    ring
  have cop : IsCoprime f g := by
    refine ⟨C (v-u)⁻¹,-C (v-u)⁻¹,?_⟩
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, diff, ← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr uv.symm), map_one]
  have sep (w : ℂ) (hw : w ≠ 0) : (X^3-C w : Polynomial ℂ).Separable :=
    separable_X_pow_sub_C w (by norm_num : (↑(3:ℕ) : ℂ) ≠ 0) hw
  have hp : p.Separable :=
    Separable.unit_mul ((isUnit_iff_ne_zero.mpr hc).map C) ((sep u hu).mul (sep v hv) cop)
  have deg : p.natDegree = 6 := by
    dsimp [p,f,g]
    rw [natDegree_C_mul hc, natDegree_mul (X_pow_sub_C_ne_zero (by decide) u)
      (X_pow_sub_C_ne_zero (by decide) v), natDegree_X_pow_sub_C, natDegree_X_pow_sub_C]
  exact ⟨deg, (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans deg, nodup_roots hp⟩

private theorem class_symm {c d : ℚ} (h : raw c d) : raw d c := by
  obtain ⟨t,nt,rfl⟩ := h
  exact ⟨t⁻¹, inv_ne_zero nt, by field_simp [nt]⟩

private theorem class_trans {b c d : ℚ} (h : raw b c) (h' : raw c d) : raw b d := by
  obtain ⟨t,nt,rfl⟩ := h
  obtain ⟨s,ns,rfl⟩ := h'
  exact ⟨t*s, mul_ne_zero nt ns, by ring⟩

/-- Fermat at exponent three forces a singleton class among the three
representatives of positive quantities related by the triangle sum. -/
theorem isolated_class {d x : Ratios} (hp : ∀ j, 0 < x j) (sum : x 2 + x 0 = x 1)
    (rep : ∀ j, raw (d j) (x j)) : ∃ k, ∀ l, l ≠ k → ¬ raw (d k) (d l) := by
  have excluded (a : raw (d 0) (d 1)) (b : raw (d 0) (d 2)) : False := by
    have a' := class_trans (class_symm (rep 0)) (class_trans a (rep 1))
    have b' := class_trans (class_symm (rep 0)) (class_trans b (rep 2))
    obtain ⟨s,_,es⟩ := a'
    obtain ⟨t,_,et⟩ := b'
    rcases different_on_axis (hp 0) (hp 2) ((add_comm _ _).trans sum) with h | h
    · exact h ⟨t,et⟩
    · exact h ⟨s,es⟩
  by_cases a : raw (d 0) (d 1) <;> by_cases b : raw (d 0) (d 2)
  · exact (excluded a b).elim
  · refine ⟨2,fun l hl h => b ?_⟩
    fin_cases l
    · exact class_symm h
    · exact class_trans a (class_symm h)
    · exact (hl rfl).elim
  · refine ⟨1,fun l hl h => a ?_⟩
    fin_cases l
    · exact class_symm h
    · exact (hl rfl).elim
    · exact class_trans b (class_symm h)
  · refine ⟨0,fun l hl h => ?_⟩
    fin_cases l
    · exact hl rfl
    · exact a h
    · exact b h

/-- On each box the isolated projection is constant: the other two
nonzero coordinates determine it by the multiplicative relation. -/
theorem finite_isolated_projection (C : SplitCover) {d : Ratios} (hd : ∀ j, 0 < d j)
    {k : I} (isolated : ∀ l, l ≠ k → ¬ raw (d k) (d l)) :
    ((fun r : Ratios => r k) '' incidence d).Finite := by
  obtain ⟨B,hB,cover⟩ := C d hd k isolated
  simp only [cover,Set.image_iUnion]
  apply Set.Finite.biUnion hB
  intro b hb
  apply Set.Subsingleton.finite
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  have inInc {t : Ratios} (ht : t ∈ box k b) : t ∈ incidence d := by
    rw [cover]
    exact Set.mem_iUnion₂.mpr ⟨b,hb,ht⟩
  let t := Function.update r k (s k)
  have ht : t ∈ box k b := by
    change t k ∈ b.1 ∧ Function.update t k 0 ∈ b.2
    exact ⟨by simpa [t,Function.update_self] using hs.1,
      by simpa [t,Function.update_idem] using hr.2⟩
  have er := (inInc hr).2
  have et := (inInc ht).2
  fin_cases k
  · have rn := ((inInc hr).1 2).1.ne'
    change r 0 = s 0
    simp [t] at et
    exact mul_left_cancel₀ rn (er.trans et.symm)
  · change r 1 = s 1
    simp [t] at et
    exact er.symm.trans et
  · have rn := ((inInc hr).1 0).1.ne'
    change r 2 = s 2
    simp [t] at et
    exact mul_right_cancel₀ rn (er.trans et.symm)

private theorem inner_point {a z d e y w : ℚ} (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hy : 1 - z^3 = d*y^3) (hw : 1 - (a*z)^3 = e*w^3) :
    (z,y*w) ∈ sexticPoints 1 (1/a^3) (a^3/(d*e)) := by
  change (y*w)^3 = a^3/(d*e) * (z^3-1) * (z^3-1/a^3)
  calc
    (y*w)^3 = ((d*y^3)*(e*w^3))/(d*e) := by field_simp [hd,he]
    _ = _ := by rw [←hy,←hw]; field_simp [ha,hd,he]; ring

private theorem outer_point {a z t d e y w : ℚ} (hd : d ≠ 0) (he : e ≠ 0)
    (rel : z*t = a) (hy : 1 - z^3 = d*y^3) (hw : 1 - t^3 = e*w^3) :
    (z,z*y*w) ∈ sexticPoints 1 (a^3) (-1/(d*e)) := by
  have hz : z^3*(1-t^3) = z^3-a^3 := by rw [←rel, mul_pow]; ring
  change (z*y*w)^3 = -1/(d*e) * (z^3-1) * (z^3-a^3)
  calc
    (z*y*w)^3 = ((d*y^3)*(e*w^3)*z^3)/(d*e) := by field_simp [hd,he]
    _ = _ := by rw [←hy,←hw,←hz]; field_simp [hd,he]; ring

private theorem determine {d r s : Ratios} (hr : r ∈ incidence d) (hs : s ∈ incidence d)
    (h0 : r 0 = s 0) (h2 : r 2 = s 2) : r = s := by
  have h1 : r 1 = s 1 := by rw [←hr.2,h0,h2,hs.2]
  funext j
  fin_cases j <;> assumption

theorem finite_ratio_slice (F : SexticFiniteness) {d : Ratios} (hd : ∀ j, 0 < d j)
    (k : I) {a : ℚ} (ha : 0 < a) (ha' : a < 1) :
    {r ∈ incidence d | r k = a}.Finite := by
  have pos : 0 < a^3 := pow_pos ha 3
  have lt : a^3 < 1 := by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) ha'
  have inner (j : I) :
      (sexticPoints 1 (1/a^3) (a^3/(d j*d 1))).Finite :=
    F _ _ _ one_ne_zero (div_ne_zero one_ne_zero pos.ne')
      (ne_of_lt ((lt_div_iff₀ pos).mpr (by simpa using lt)))
      (div_ne_zero pos.ne' (mul_ne_zero (hd j).ne' (hd 1).ne'))
  fin_cases k
  · apply Set.Finite.of_injOn (f := fun r => r 2) (ht := (inner 2).image Prod.fst)
    · rintro r ⟨hr,ha0⟩
      obtain ⟨y,hy⟩ := (hr.1 2).2.2
      obtain ⟨w,hw⟩ := (hr.1 1).2.2
      change r 0 = a at ha0
      have rel : a*r 2 = r 1 := by rw [←ha0,mul_comm,hr.2]
      exact ⟨(r 2,y*w), inner_point ha.ne' (hd 2).ne' (hd 1).ne' hy (by simpa only [rel] using hw), rfl⟩
    · rintro r ⟨hr,h⟩ s ⟨hs,h'⟩ eq
      exact determine hr hs (h.trans h'.symm) eq
  · have outer := F 1 (a^3) (-1/(d 2*d 0)) one_ne_zero pos.ne' lt.ne'
      (div_ne_zero (by norm_num) (mul_ne_zero (hd 2).ne' (hd 0).ne'))
    apply Set.Finite.of_injOn (f := fun r => r 2) (ht := outer.image Prod.fst)
    · rintro r ⟨hr,ha⟩
      obtain ⟨y,hy⟩ := (hr.1 2).2.2
      obtain ⟨w,hw⟩ := (hr.1 0).2.2
      exact ⟨(r 2,r 2*y*w),outer_point (hd 2).ne' (hd 0).ne' (hr.2.trans ha) hy hw,rfl⟩
    · rintro r ⟨hr,h⟩ s ⟨hs,h'⟩ eq
      change r 2 = s 2 at eq
      change r 1 = a at h
      change s 1 = a at h'
      have same : r 2 * r 0 = r 2 * s 0 := by rw [hr.2,eq,hs.2,h,h']
      exact determine hr hs (mul_left_cancel₀ (hr.1 2).1.ne' same) eq
  · apply Set.Finite.of_injOn (f := fun r => r 0) (ht := (inner 0).image Prod.fst)
    · rintro r ⟨hr,ha2⟩
      obtain ⟨y,hy⟩ := (hr.1 0).2.2
      obtain ⟨w,hw⟩ := (hr.1 1).2.2
      change r 2 = a at ha2
      have rel : a*r 0 = r 1 := by rw [←ha2,hr.2]
      exact ⟨(r 0,y*w),inner_point ha.ne' (hd 0).ne' (hd 1).ne' hy (by simpa only [rel] using hw),rfl⟩
    · rintro r ⟨hr,h⟩ s ⟨hs,h'⟩ eq
      exact determine hr hs eq (h.trans h'.symm)

theorem finite_incidence (C : SplitCover) (F : SexticFiniteness) {d : Ratios}
    (hd : ∀ j, 0 < d j) {k : I} (isolated : ∀ l, l ≠ k → ¬ raw (d k) (d l)) :
    (incidence d).Finite := by
  have finite := finite_isolated_projection C hd isolated
  have slice (a : ℚ) (ha : a ∈ (fun r : Ratios => r k) '' incidence d) :
      {r ∈ incidence d | r k = a}.Finite := by
    obtain ⟨r,hr,rfl⟩ := ha
    exact finite_ratio_slice F hd k (hr.1 k).1 (hr.1 k).2.1
  apply (finite.biUnion slice).subset
  intro r hr
  exact Set.mem_iUnion₂.mpr ⟨r k,⟨r,hr,rfl⟩,hr,rfl⟩

#print axioms sextic_branch_data
#print axioms isolated_class
#print axioms finite_isolated_projection
#print axioms finite_ratio_slice
#print axioms finite_incidence

end OMA.SemiMagicCubes.WholeSquareMixedCubicBand
