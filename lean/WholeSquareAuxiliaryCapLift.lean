import WholeSquareAuxiliaryCap

/-! Two directions of the determinant pencil persist at unbounded precision. -/
namespace OMA.SemiMagicCubes.WholeSquareAuxiliaryCap

open ResearchClaims
open WholeSquareMixedMinor (minor m)
open WholeSquareInertNonunitControl (gapProduct)
open scoped BigOperators

def distinct31 : Grid (ZMod 31) := ![![1,17,11],![5,22,24],![4,8,6]]

theorem distinct_model :
    Function.Injective (fun ij : Fin 3 × Fin 3 => distinct31 ij.1 ij.2) ∧
      minor distinct31 = 7 ∧ (Matrix.of distinct31).det = 7 := by
  unfold Function.Injective
  decide +kernel

def values31 (L : ℤ) : Grid ℤ :=
  fun i j => (![0,L,2*L+1] : Fin 3 → ℤ) i + (![1,15,60] : Fin 3 → ℤ) j

private theorem offset_two (L : ℤ) : (![0,L,2*L+1] : Fin 3 → ℤ) 2 = 2*L+1 := rfl
private theorem base_two : (![1,15,60] : Fin 3 → ℤ) 2 = 60 := rfl

def axial31 (L : ℤ) : Fin 6 → ℤ :=
  let g := values31 L
  ![g 1 0-g 0 0, g 2 0-g 0 0, g 2 0-g 1 0,
    g 0 1-g 0 0, g 0 2-g 0 0, g 0 2-g 0 1]

private theorem axial31_eq (L : ℤ) :
    axial31 L = ![L,2*L+1,L+1,14,59,45] := by
  funext k
  fin_cases k <;> norm_num [axial31, values31, offset_two, base_two]
  ring

theorem values31_data {L : ℤ} (hL : 60 < L) :
    SixGapSharpness.IsAdditive (values31 L) ∧
    (∀ i j, 0 < values31 L i j) ∧
    (∀ i : Fin 3, StrictMono (values31 L i)) ∧
    (∀ i k : Fin 3, i < k → ∀ j l : Fin 3, values31 L i j < values31 L k l) ∧
    IsLeast (Set.range (axial31 L)) 14 ∧
    (Finset.univ : Finset (Fin 6)).gcd (fun i => (axial31 L i).natAbs) = 1 := by
  have hr : ∀ i : Fin 3, 0 ≤ (![0,L,2*L+1] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i <;> simp <;> omega
  have hc : ∀ j : Fin 3, 1 ≤ (![1,15,60] : Fin 3 → ℤ) j ∧
      (![1,15,60] : Fin 3 → ℤ) j ≤ 60 := by decide
  have mc : StrictMono (![1,15,60] : Fin 3 → ℤ) := by decide
  have row_gap : ∀ i k : Fin 3, i < k →
      L ≤ (![0,L,2*L+1] : Fin 3 → ℤ) k - (![0,L,2*L+1] : Fin 3 → ℤ) i := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> simp_all <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold values31
    ring
  · intro i j
    exact add_pos_of_nonneg_of_pos (hr i) (lt_of_lt_of_le zero_lt_one (hc j).1)
  · intro i j l hjl
    exact add_lt_add_right (mc hjl) _
  · intro i k hik j l
    unfold values31
    have h := row_gap i k hik
    have a := (hc j).2
    have b := (hc l).1
    omega
  · rw [axial31_eq]
    refine ⟨⟨3,rfl⟩, ?_⟩
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp <;> omega
  · rw [axial31_eq]
    apply Nat.dvd_one.mp
    have h := Nat.dvd_gcd
      (Finset.gcd_dvd (f := fun i : Fin 6 => (![L,2*L+1,L+1,14,59,45] i).natAbs)
        (Finset.mem_univ (3 : Fin 6)))
      (Finset.gcd_dvd (f := fun i : Fin 6 => (![L,2*L+1,L+1,14,59,45] i).natAbs)
        (Finset.mem_univ (5 : Fin 6)))
    change _ ∣ Nat.gcd 14 45 at h
    exact h

theorem scale31_gt {s : ℕ} (hs : 2 ≤ s) : (60 : ℤ) < (31 : ℤ)^s :=
  (by decide : (60 : ℤ) < (31 : ℤ)^2).trans_le (pow_le_pow_right₀ (by decide) hs)

theorem no_integer_lift31 (L : ℤ) :
    ¬ ∃ g : Grid ℤ, ∀ i j, g i j^3 = values31 L i j := by
  rintro ⟨g,hg⟩
  have h : g 0 1 ^ 3 = 15 := by simpa [values31] using hg 0 1
  have strict := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have a : 2 < g 0 1 := strict.lt_iff_lt.mp (by rw [h]; decide)
  have b : g 0 1 < 3 := strict.lt_iff_lt.mp (by rw [h]; decide)
  omega

private theorem gap31_eq (L : ℤ) :
    gapProduct (Matrix.of (values31 L)) = L * (37170 * (2*L+1) * (L+1)) := by
  norm_num [gapProduct, values31, offset_two, base_two]
  ring

theorem depth31 {s : ℕ} (hs : 0 < s) :
    padicValInt 31 (gapProduct (Matrix.of (values31 ((31 : ℤ)^s)))) = s := by
  let L : ℤ := 31^s
  have mod : (L : ZMod 31) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr
    exact dvd_pow (dvd_refl 31) hs.ne'
  have unit : ¬ (31 : ℤ) ∣ 37170 * (2*L+1) * (L+1) := by
    intro h
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr h
    push_cast at e
    rw [mod] at e
    exact (by decide : (37170 * (2*0+1) * (0+1) : ZMod 31) ≠ 0) e
  have ne : 37170 * (2*L+1) * (L+1) ≠ 0 := fun h => unit (h ▸ dvd_zero _)
  change padicValInt 31 (gapProduct (Matrix.of (values31 L))) = s
  rw [gap31_eq, padicValInt.mul (pow_ne_zero _ (by decide : (31 : ℤ) ≠ 0)) ne,
    padicValInt.eq_zero_of_not_dvd unit, add_zero]
  change padicValInt 31 ((31 : ℤ)^s) = s
  rw [WholeSquareBlackboard.padicValInt_pow (by decide : (31 : ℤ) ≠ 0),
    show padicValInt 31 (31 : ℤ) = 1 by decide +kernel, mul_one]

local notation "red" => PadicInt.toZMod

def Lifts31 (s : ℕ) (M : Grid (ZMod 31)) (g : Grid ℤ_[31]) : Prop :=
  (∀ i j, g i j^3 = (values31 ((31 : ℤ)^s) i j : ℤ_[31])) ∧
    ∀ i j, red (g i j) = M i j

private theorem lift31 {s : ℕ} (hs : 0 < s) (M : Grid (ZMod 31))
    (hnz : ∀ i j, M i j ≠ 0)
    (cube : ∀ i j, M i j^3 = (values31 0 i j : ZMod 31)) :
    ∃ g : Grid ℤ_[31], Lifts31 s M g := by
  let L : ℤ := 31^s
  have mod : (L : ZMod 31) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr
    exact dvd_pow (dvd_refl 31) hs.ne'
  have eq (i j : Fin 3) : (values31 L i j : ZMod 31) = (values31 0 i j : ZMod 31) := by
    fin_cases i <;> simp [values31, mod]
  have root (i j : Fin 3) : ∃ x : ℤ_[31],
      x^3 = (values31 L i j : ℤ_[31]) ∧ red x = M i j := by
    have cast : (((M i j).val : ℤ) : ZMod 31) = M i j := by
      simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (M i j)
    have nz : ((3 * ((M i j).val : ℤ)^2 : ℤ) : ZMod 31) ≠ 0 := by
      push_cast
      rw [show ((M i j).val : ZMod 31) = M i j from ZMod.natCast_zmod_val _]
      exact mul_ne_zero (by decide) (pow_ne_zero 2 (hnz i j))
    have he : ((((M i j).val : ℤ)^3 - values31 L i j : ℤ) : ZMod 31) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, eq i j, cube i j, sub_self]
    obtain ⟨x, hcube, hx⟩ := RowPrimePatternControl.root_near (p := 31) nz he
    exact ⟨x, hcube, hx.trans cast⟩
  choose g hcube hres using root
  exact ⟨g, hcube, hres⟩

theorem nonconstant_lift {s : ℕ} (hs : 0 < s) : ∃ g, Lifts31 s nonconstant31 g :=
  lift31 hs _ (by decide +kernel) (by decide +kernel)

theorem distinct_lift {s : ℕ} (hs : 0 < s) : ∃ g, Lifts31 s distinct31 g :=
  lift31 hs _ (by decide +kernel) (by decide +kernel)

private theorem minor_red {g : Grid ℤ_[31]} {M : Grid (ZMod 31)}
    (h : ∀ i j, red (g i j) = M i j) : red (minor g) = minor M := by
  simp only [minor, m, map_add, map_sub, map_mul, h]

private theorem det_red {g : Grid ℤ_[31]} {M : Grid (ZMod 31)}
    (h : ∀ i j, red (g i j) = M i j) : red (Matrix.of g).det = (Matrix.of M).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, map_add, map_sub, map_mul, h]

theorem deep_power_obstruction {s : ℕ} (hs : 0 < s) (n : ℕ) (hn : ¬ 3 ∣ n) :
    ∃ (ζ : ℤ_[31]) (g : Grid ℤ_[31]), WholeSquareAllSplitLocal.Realization s (5 : ZMod 31) ζ g ∧
      red (Matrix.of fun i j => (g i j)^n).det ≠ 0 := by
  obtain ⟨ζ,g,hg,_⟩ := WholeSquareAllSplitLocal.at_thirty_one hs
  refine ⟨ζ,g,hg,?_⟩
  rw [det_red (M := fun i j => (deep31 i j)^n) (fun i j => by
    simp only [map_pow, hg.residues, deep31])]
  exact deep_power_unit n hn

theorem root_minor_obstruction {s : ℕ} (hs : 0 < s) (r c : Fin 3) :
    (∃ g, Lifts31 s nonconstant31 g ∧ red (entryMinor g r c) ≠ 0) ∨
      ∃ (ζ : ℤ_[31]) (g : Grid ℤ_[31]), WholeSquareAllSplitLocal.Realization s (5 : ZMod 31) ζ g ∧
        red (entryMinor g r c) ≠ 0 := by
  have map_minor {g : Grid ℤ_[31]} {M : Grid (ZMod 31)}
      (h : ∀ i j, red (g i j) = M i j) : red (entryMinor g r c) = entryMinor M r c := by
    simp only [entryMinor, map_sub, map_mul, h]
  rcases entry_minor_test r c with yes | yes
  · obtain ⟨g,hg⟩ := nonconstant_lift hs
    exact Or.inl ⟨g,hg, by rwa [map_minor hg.2]⟩
  · obtain ⟨ζ,g,hg,_⟩ := WholeSquareAllSplitLocal.at_thirty_one hs
    exact Or.inr ⟨ζ,g,hg, by rwa [map_minor (M := deep31) hg.residues]⟩

theorem distinct_differences {s : ℕ} (hs : 0 < s) :
    ∃ g, Lifts31 s distinct31 g ∧ red (minor g) = 7 ∧ red (Matrix.of g).det = 7 ∧
      ∀ a b : Fin 3 × Fin 3, a ≠ b → red (g a.1 a.2 - g b.1 b.2) ≠ 0 := by
  obtain ⟨g,hg⟩ := distinct_lift hs
  refine ⟨g,hg,(minor_red hg.2).trans distinct_model.2.1,
    (det_red hg.2).trans distinct_model.2.2, ?_⟩
  intro a b hab
  rw [map_sub, hg.2, hg.2]
  exact sub_ne_zero.mpr (distinct_model.1.ne hab)

def pencil {R : Type} [CommRing R] (a b : R) (g : Grid R) : R :=
  a * minor g + b * (Matrix.of g).det

private theorem pencil_red {g : Grid ℤ_[31]} {M : Grid (ZMod 31)} (a b : ℤ)
    (h : ∀ i j, red (g i j) = M i j) :
    red (pencil (a : ℤ_[31]) (b : ℤ_[31]) g) = pencil (a : ZMod 31) (b : ZMod 31) M := by
  simp only [pencil, map_add, map_mul, map_intCast, minor_red h, det_red h]

theorem normalized_pencil_obstruction (a b : ℤ)
    (hp : ¬ (31 : ℤ) ∣ a ∨ ¬ (31 : ℤ) ∣ b) {s : ℕ} (hs : 0 < s) :
    ∃ (M : Grid (ZMod 31)) (g : Grid ℤ_[31]),
      Lifts31 s M g ∧ red (minor g) ≠ 0 ∧ red (Matrix.of g).det ≠ 0 ∧
        red (pencil (a : ℤ_[31]) (b : ℤ_[31]) g) ≠ 0 := by
  obtain ⟨k₁,d₁,_,_⟩ := model_pencils
  by_cases h : pencil (a : ZMod 31) (b : ZMod 31) nonconstant31 = 0
  · obtain ⟨g,hg⟩ := distinct_lift hs
    refine ⟨distinct31,g,hg, ?_, ?_, ?_⟩
    · rw [minor_red hg.2, distinct_model.2.1]; decide
    · rw [det_red hg.2, distinct_model.2.2]; decide
    · rw [pencil_red a b hg.2, pencil, distinct_model.2.1, distinct_model.2.2]
      rw [pencil,k₁,d₁,mul_one] at h
      intro hz
      have bz : (b : ZMod 31) = 0 := by
        have e : (28 : ZMod 31) * (b : ZMod 31) = 0 := by linear_combination 7*h-hz
        exact (mul_eq_zero.mp e).resolve_left (by decide)
      have az : (a : ZMod 31) = 0 := by simpa [bz] using h
      exact hp.elim (fun h => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp az))
        (fun h => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp bz))
  · obtain ⟨g,hg⟩ := nonconstant_lift hs
    refine ⟨nonconstant31,g,hg, ?_, ?_, ?_⟩
    · rw [minor_red hg.2,k₁]; decide
    · rw [det_red hg.2,d₁]; decide
    · rw [pencil_red a b hg.2]; exact h

/-- Every fixed nonzero integer pencil misses arbitrarily deep gap powers in
one of the two models, even after accounting for its own coefficient content. -/
theorem fixed_pencil_obstruction (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ t : ℕ, ∀ s : ℕ, t < s →
      ∃ (M : Grid (ZMod 31)) (g : Grid ℤ_[31]),
        Lifts31 s M g ∧ red (minor g) ≠ 0 ∧ red (Matrix.of g).det ≠ 0 ∧
          ¬ (31 : ℤ_[31])^(t+1) ∣ pencil (a : ℤ_[31]) (b : ℤ_[31]) g := by
  let d : ℤ := Int.gcd a b
  have dp : 0 < d := by
    change 0 < (Int.gcd a b : ℤ)
    rcases hab with h | h
    · exact_mod_cast Int.gcd_pos_of_ne_zero_left b h
    · rw [Int.gcd_comm]
      exact_mod_cast Int.gcd_pos_of_ne_zero_left a h
  let t := padicValInt 31 d
  have hd : (31 : ℤ)^t ∣ d := padicValInt_dvd d
  obtain ⟨a', ha⟩ := hd.trans (Int.gcd_dvd_left a b)
  obtain ⟨b', hb⟩ := hd.trans (Int.gcd_dvd_right a b)
  have primitive : ¬ (31 : ℤ) ∣ a' ∨ ¬ (31 : ℤ) ∣ b' := by
    by_contra! h
    have da : (31 : ℤ)^(t+1) ∣ a := by rw [pow_succ, ha]; exact mul_dvd_mul_left _ h.1
    have db : (31 : ℤ)^(t+1) ∣ b := by rw [pow_succ, hb]; exact mul_dvd_mul_left _ h.2
    have bad : t+1 ≤ t := ((padicValInt_dvd_iff _ d).mp (Int.dvd_coe_gcd da db)).resolve_left dp.ne'
    omega
  refine ⟨t, fun s hs => ?_⟩
  obtain ⟨M,g,hg,hk,hD,hn⟩ := normalized_pencil_obstruction a' b' primitive (by omega : 0 < s)
  refine ⟨M,g,hg,hk,hD, ?_⟩
  have eq : pencil (a : ℤ_[31]) (b : ℤ_[31]) g =
      (31 : ℤ_[31])^t * pencil (a' : ℤ_[31]) (b' : ℤ_[31]) g := by
    rw [ha,hb]
    push_cast
    unfold pencil
    ring
  rw [eq, pow_succ]
  intro h
  obtain ⟨x,hx⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (31 : ℤ_[31]) ≠ 0))).mp h
  have rz : red (31 : ℤ_[31]) = 0 := by
    simp only [map_ofNat, show (31 : ZMod 31) = 0 by decide]
  exact hn (by rw [hx, map_mul, rz, zero_mul])

def featureMinor2 {R : Type} [CommRing R] (x y : R) (a b : Fin 3) : R :=
  x^a.val * y^b.val - x^b.val * y^a.val

def featureMinor3 {R : Type} [CommRing R] (x y z : R) : R :=
  (Matrix.of ![![1,x,x^2], ![1,y,y^2], ![1,z,z^2]]).det

private theorem distinct_features :
    (∀ a b : Fin 3 × Fin 3, a ≠ b → ∀ u v : Fin 3, u < v →
      featureMinor2 (distinct31 a.1 a.2) (distinct31 b.1 b.2) u v ≠ 0) ∧
    (∀ a b c : Fin 3 × Fin 3, a ≠ b → a ≠ c → b ≠ c →
      featureMinor3 (distinct31 a.1 a.2) (distinct31 b.1 b.2) (distinct31 c.1 c.2) ≠ 0) := by
  decide +kernel

/-- Every small minor of the nine-row evaluation matrix with columns
`1, x, x²` is a unit at arbitrary depth. -/
theorem feature_obstruction {s : ℕ} (hs : 0 < s) :
    ∃ g, Lifts31 s distinct31 g ∧
      (∀ a : Fin 3 × Fin 3, ∀ u : Fin 3, red (g a.1 a.2 ^ u.val) ≠ 0) ∧
      (∀ a b : Fin 3 × Fin 3, a ≠ b → ∀ u v : Fin 3, u < v →
        red (featureMinor2 (g a.1 a.2) (g b.1 b.2) u v) ≠ 0) ∧
      (∀ a b c : Fin 3 × Fin 3, a ≠ b → a ≠ c → b ≠ c →
        red (featureMinor3 (g a.1 a.2) (g b.1 b.2) (g c.1 c.2)) ≠ 0) := by
  obtain ⟨g,hg⟩ := distinct_lift hs
  refine ⟨g,hg, ?_, ?_, ?_⟩
  · have nz : ∀ i j, distinct31 i j ≠ 0 := by decide +kernel
    intro a u
    rw [map_pow, hg.2]
    exact pow_ne_zero _ (nz _ _)
  · intro a b hab u v huv
    simp only [featureMinor2, map_sub, map_mul, map_pow, hg.2]
    exact distinct_features.1 a b hab u v huv
  · intro a b c hab hac hbc
    have map_det (x y z : ℤ_[31]) :
        red (featureMinor3 x y z) = featureMinor3 (red x) (red y) (red z) := by
      simp [featureMinor3, Matrix.det_fin_three]
    rw [map_det, hg.2, hg.2, hg.2]
    exact distinct_features.2 a b c hab hac hbc

#print axioms distinct_model
#print axioms values31_data
#print axioms no_integer_lift31
#print axioms depth31
#print axioms nonconstant_lift
#print axioms deep_power_obstruction
#print axioms root_minor_obstruction
#print axioms distinct_differences
#print axioms normalized_pencil_obstruction
#print axioms fixed_pencil_obstruction
#print axioms feature_obstruction

end OMA.SemiMagicCubes.WholeSquareAuxiliaryCap
