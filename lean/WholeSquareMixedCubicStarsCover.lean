import WholeSquareMixedCubicStars
import WholeSquareMixedCubicBlockRatios
import WholeSquareMixedCubicBand

/-! The finite coset cover for the four directed arms, and its consequences
for the physical rectangle ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicStars

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicMarks (I)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquareTwistCouplingBounds (raw)
open WholeSquarePairedRectangleMenus (crossRatio rectangleIn rectangle_in_all)
open WholeSquareMixedCubicBlockRatios (ratio ratio_hit ratio_interval mixed_defect noncube_of_defect)
open WholeSquareCyclicGrowth (b c x y)
open WholeSquareTwoRectangleLines (finite_two_distinct)

abbrev Arm := Fin 4
abbrev Values := Arm → ℚ

private def rotate : Perm := Equiv.addRight 1
private def swapEnds : Perm := Equiv.swap 1 2

def mark (ρ κ : Perm) : Arm → I × I := ![(ρ 0,κ 2),(ρ 0,κ 1),(ρ 2,κ 0),(ρ 1,κ 0)]

private def rows (ρ : Perm) (k : Arm) : Perm := ρ * ![rotate,rotate,1,swapEnds] k
private def cols (κ : Perm) (k : Arm) : Perm := κ * ![1,swapEnds,rotate,rotate] k

def arm (g : Grid ℤ) (ρ κ : Perm) (k : Arm) : ℚ :=
  crossRatio g (rows ρ k) (cols κ k) 1

private theorem mark_charts : ∀ ρ κ k,
    (rows ρ k) 2 = (mark ρ κ k).1 ∧ (cols κ k) 2 = (mark ρ κ k).2 := by decide

theorem mark_injective : ∀ ρ κ, Function.Injective (mark ρ κ) := by decide

theorem mark_in_stars : ∀ ρ κ k,
    ((mark ρ κ k).1=ρ 0 ∧ (mark ρ κ k).2≠κ 0) ∨
    ((mark ρ κ k).1≠ρ 0 ∧ (mark ρ κ k).2=κ 0) := by decide

private theorem root_nonzero {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.2.1 i j).ne'

private theorem cross_orientation {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) :
    let r := ratio g (ρ 2,κ 2)
    crossRatio g ρ κ 1 = r ∨ (crossRatio g ρ κ 1)⁻¹ = r := by
  let r := ratio g (ρ 2,κ 2)
  have h : rectangleIn {r} g (ρ 2) (κ 2) := ratio_hit hg (by rfl : r ∈ ({r} : Set ℚ))
  obtain ⟨t,ht,eq⟩ := rectangle_in_all h ρ κ rfl rfl
  have same : t = r := ht.1
  simpa only [same] using eq

private theorem cross_ne_one {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) :
    crossRatio g ρ κ 1 ≠ 1 := by
  intro eq
  have lt := (ratio_interval hg (ρ 2,κ 2)).2
  rcases cross_orientation hg ρ κ with h | h
  · rw [eq] at h
    linarith only [lt,h]
  · rw [eq,inv_one] at h
    linarith only [lt,h]

theorem arm_orientation {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) (k : Arm) :
    arm g ρ κ k = ratio g (mark ρ κ k) ∨ (arm g ρ κ k)⁻¹ = ratio g (mark ρ κ k) := by
  obtain ⟨hr,hc⟩ := mark_charts ρ κ k
  simpa only [arm,hr,hc] using cross_orientation hg (rows ρ k) (cols κ k)

private theorem arm_nonzero {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) (k : Arm) :
    arm g ρ κ k ≠ 0 := by
  unfold arm crossRatio
  exact div_ne_zero (mul_ne_zero (root_nonzero hg _ _) (root_nonzero hg _ _))
    (mul_ne_zero (root_nonzero hg _ _) (root_nonzero hg _ _))

theorem arms_product {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) :
    arm g ρ κ 1 * arm g ρ κ 2 = arm g ρ κ 0 * arm g ρ κ 3 := by
  let q : Grid ℚ := fun i j => g (ρ i) (κ j)
  have nz (i j : I) := root_nonzero hg (ρ i) (κ j)
  change q 1 0*q 2 2/(q 1 2*q 2 0)*(q 0 1*q 1 2/(q 0 2*q 1 1)) =
    q 1 0*q 2 1/(q 1 1*q 2 0)*(q 0 1*q 2 2/(q 0 2*q 2 1))
  dsimp only [q]
  field_simp [nz]

private theorem same_star_ne {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) :
    arm g ρ κ 0 ≠ arm g ρ κ 1 := by
  let q : Grid ℚ := fun i j => g (ρ i) (κ j)
  have nz (i j : I) := root_nonzero hg (ρ i) (κ j)
  have product : crossRatio g (ρ*rotate) (κ*rotate) 1 * arm g ρ κ 0 = arm g ρ κ 1 := by
    change q 1 1*q 2 2/(q 1 2*q 2 1)*(q 1 0*q 2 1/(q 1 1*q 2 0)) =
      q 1 0*q 2 2/(q 1 2*q 2 0)
    dsimp only [q]
    field_simp [nz]
  intro eq
  apply cross_ne_one hg (ρ*rotate) (κ*rotate)
  apply mul_right_cancel₀ (arm_nonzero hg ρ κ 0)
  simpa only [one_mul,←eq] using product

/-- The four factors of the universal directed relation are B, C, 1/A, 1/D. -/
def term (r : Values) (k : Arm) : ℚ := if k=1 ∨ k=2 then r k else (r k)⁻¹

structure ArmIncidence (d r : Values) : Prop where
  positive : ∀ i, 0 < r i
  defects : ∀ i, ∃ t : ℚ, t ≠ 0 ∧ 1-(r i)^3 = d i*t^3
  relation : r 1*r 2 = r 0*r 3

structure ArmChart where
  perm : Equiv.Perm Arm
  fixedValue : Values

def OnArmChart (d : Values) (ch : ArmChart) (r : Values) : Prop :=
  (∀ i, ch.perm (ch.perm i)=i) ∧ ∀ i,
    (ch.perm i=i → r i=ch.fixedValue i) ∧
    (ch.perm i≠i → term r i * term r (ch.perm i)=1 ∧ raw (d i) (d (ch.perm i)))

/-- Written rational Mordell–Lang input for the directed star incidence.
The divisor argument pairs only equivalent classes and cancels signed
terms, so original abscissae may be equal or reciprocal. -/
def StarCosetPairing : Prop :=
  ∀ d : Values, (∀ i, 0<d i ∧ ¬ ∃ t : ℚ, d i=t^3) →
    ∃ B : Set ArmChart, B.Finite ∧
      ∀ r : Values, ArmIncidence d r → ∃ ch ∈ B, OnArmChart d ch r

def OffTies (g : Grid ℤ) : Prop := b g≠c g ∧ x g≠y g

def ThreeClasses (d : Values) : Prop :=
  ∃ i j k : Arm, ¬ raw (d i) (d j) ∧ ¬ raw (d i) (d k) ∧ ¬ raw (d j) (d k)

private theorem four_involution : ∀ p : Equiv.Perm Arm, (∀ i, p (p i)=i) →
    (∃ i j, i≠j ∧ p i=i ∧ p j=j) ∨
    ((∀ i, p i≠i) ∧ ((p 0=1 ∧ p 2=3) ∨ (p 0=2 ∧ p 1=3) ∨ (p 0=3 ∧ p 1=2))) := by
  decide +kernel

private theorem three_in_pairs : ∀ p : Equiv.Perm Arm,
    (∀ i, p (p i)=i) → (∀ i, p i≠i) → ∀ i j k : Arm,
      (i=j ∨ p i=j) ∨ (i=k ∨ p i=k) ∨ (j=k ∨ p j=k) := by
  decide +kernel

private theorem from_inv_mul {a b : ℚ} (nz : a≠0) (h : a⁻¹*b=1) : a=b := by
  calc
    a = a*(a⁻¹*b) := by rw [h,mul_one]
    _ = b := by rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul]

private theorem from_mul {a b : ℚ} (nz : b≠0) (h : a*b=1) : a=b⁻¹ := by
  calc
    a = a*b*b⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ nz,mul_one]
    _ = b⁻¹ := by rw [h,one_mul]

theorem two_fixed_arms {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm)
    {d : Values} {ch : ArmChart} (chart : OnArmChart d ch (arm g ρ κ))
    (good : OffTies g ∨ ThreeClasses d) :
    ∃ i j : Arm, i≠j ∧ ch.perm i=i ∧ ch.perm j=j := by
  rcases four_involution ch.perm chart.1 with h | ⟨no,pat⟩
  · exact h
  exfalso
  have matched {i j : Arm} (h : ch.perm i=j) :
      term (arm g ρ κ) i * term (arm g ρ κ) j=1 ∧ raw (d i) (d j) := by
    simpa only [h] using (chart.2 i).2 (no i)
  rcases good with off | ⟨i,j,k,ij,ik,jk⟩
  · have nz (i : Arm) := arm_nonzero hg ρ κ i
    have tie (κ' : Perm) (h : cancelled g ρ κ') : False := by
      rcases (cancellation_iff hg ρ κ').mp h with h | h
      · exact off.1 h.2
      · exact off.2 h.2
    rcases pat with ⟨p,_⟩ | ⟨p,q⟩ | ⟨p,q⟩
    · have h : (arm g ρ κ 0)⁻¹*arm g ρ κ 1=1 := by simpa [term] using (matched p).1
      exact same_star_ne hg ρ κ (from_inv_mul (nz 0) h)
    · have h : (arm g ρ κ 0)⁻¹*arm g ρ κ 2=1 := by simpa [term] using (matched p).1
      have h' : (arm g ρ κ 3)⁻¹*arm g ρ κ 1=1 := by simpa [term,mul_comm] using (matched q).1
      exact tie κ ⟨from_inv_mul (nz 0) h,(from_inv_mul (nz 3) h').symm⟩
    · have h : (arm g ρ κ 0)⁻¹*(arm g ρ κ 3)⁻¹=1 := by simpa [term] using (matched p).1
      have h' : arm g ρ κ 1*arm g ρ κ 2=1 := by simpa [term] using (matched q).1
      apply tie (κ*swapEnds)
      let s : Grid ℚ := fun i j => g (ρ i) (κ j)
      change s 1 0*s 2 2/(s 1 2*s 2 0) = s 0 2*s 1 1/(s 0 1*s 1 2) ∧
        s 1 0*s 2 1/(s 1 1*s 2 0) = s 0 2*s 2 1/(s 0 1*s 2 2)
      have e := from_mul (nz 2) h'
      have e' := from_inv_mul (nz 0) h
      change s 1 0*s 2 2/(s 1 2*s 2 0) = (s 0 1*s 1 2/(s 0 2*s 1 1))⁻¹ at e
      change s 1 0*s 2 1/(s 1 1*s 2 0) = (s 0 1*s 2 2/(s 0 2*s 2 1))⁻¹ at e'
      exact ⟨by simpa only [inv_div] using e,by simpa only [inv_div] using e'⟩
  · have related {s t : Arm} (h : s=t ∨ ch.perm s=t) : raw (d s) (d t) := by
      rcases h with rfl | eq
      · exact ⟨1,one_ne_zero,by ring⟩
      · exact (matched eq).2
    rcases three_in_pairs ch.perm chart.1 no i j k with h | h | h
    · exact ij (related h)
    · exact ik (related h)
    · exact jk (related h)

private theorem arm_defect {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) (k : Arm)
    {d z : ℚ} (dp : 0<d) (zp : 0<z)
    (eq : WholeSquareMixedCubicBlockRatios.mixed g (mark ρ κ k)=d*z^3) :
    (0 < arm g ρ κ k ∧ ∃ t : ℚ, t≠0 ∧ 1-(arm g ρ κ k)^3=d*t^3) ∧
      ¬ ∃ t : ℚ, d=t^3 := by
  obtain ⟨u,up,eu⟩ := mixed_defect hg (mark ρ κ k) zp eq
  let r := ratio g (mark ρ κ k)
  have rp : 0<r := (ratio_interval hg (mark ρ κ k)).1
  refine ⟨?_,noncube_of_defect rp dp up eu⟩
  rcases arm_orientation hg ρ κ k with same | inverse
  · rw [same]
    exact ⟨rp,u,up.ne',eu⟩
  · have eq' : arm g ρ κ k=r⁻¹ := by simpa only [inv_inv] using congrArg (fun z : ℚ => z⁻¹) inverse
    rw [eq']
    refine ⟨inv_pos.mpr rp,-u/r,div_ne_zero (neg_ne_zero.mpr up.ne') rp.ne',?_⟩
    field_simp [rp.ne']
    linear_combination -eu

def MarkedArms (g : Grid ℤ) (ρ κ : Perm) (d : Values) : Prop :=
  ∀ k, ∃ z : ℚ, 0<z ∧ WholeSquareMixedCubicBlockRatios.mixed g (mark ρ κ k)=d k*z^3

private def starSlice (ρ κ : Perm) (d : Values) : Set (Grid ℤ) :=
  {g ∈ candidates | MarkedArms g ρ κ d ∧ (OffTies g ∨ ThreeClasses d)}

private theorem fixed_classes_finite (G : StarCosetPairing) (F : FibreFinite) (S : ShiftFiniteness)
    (ρ κ : Perm) {d : Values} (dp : ∀ i, 0<d i) : (starSlice ρ κ d).Finite := by
  have data {g : Grid ℤ} (hg : g ∈ starSlice ρ κ d) (i : Arm) :
      (0 < arm g ρ κ i ∧ ∃ t : ℚ, t≠0 ∧ 1-(arm g ρ κ i)^3=d i*t^3) ∧
        ¬ ∃ t : ℚ, d i=t^3 := by
    obtain ⟨z,zp,eq⟩ := hg.2.1 i
    exact arm_defect hg.1.1 ρ κ i (dp i) zp eq
  by_cases empty : (starSlice ρ κ d).Nonempty
  · obtain ⟨g,hg⟩ := empty
    obtain ⟨B,hB,cover⟩ := G d (fun i => ⟨dp i,(data hg i).2⟩)
    let T := ⋃ ch ∈ B, Set.range ch.fixedValue
    have finite : T.Finite := hB.biUnion fun ch _ => Set.finite_range ch.fixedValue
    apply (finite_two_distinct F S (finite.union (finite.image Inv.inv))).subset
    intro w hw
    have inc : ArmIncidence d (arm w ρ κ) :=
      ⟨fun i => (data hw i).1.1,fun i => (data hw i).1.2,arms_product hw.1.1 ρ κ⟩
    obtain ⟨ch,chB,on⟩ := cover _ inc
    obtain ⟨i,j,ne,hi,hj⟩ := two_fixed_arms hw.1.1 ρ κ on hw.2.2
    have hit (k : Arm) (hk : ch.perm k=k) :
        rectangleIn (T ∪ Inv.inv '' T) w (mark ρ κ k).1 (mark ρ κ k).2 := by
      have v : arm w ρ κ k ∈ T := Set.mem_iUnion₂.mpr ⟨ch,chB,k,((on.2 k).1 hk).symm⟩
      apply ratio_hit hw.1.1
      rcases arm_orientation hw.1.1 ρ κ k with e | e
      · exact Or.inl (e ▸ v)
      · exact Or.inr ⟨_,v,e⟩
    exact ⟨hw.1,mark ρ κ i,mark ρ κ j,(mark_injective ρ κ).ne ne,hit i hi,hit j hj⟩
  · exact Set.finite_empty.subset fun w hw => (empty ⟨w,hw⟩).elim

/-- A fixed finite menu on two stars, with no transversal tie or with at
least three inequivalent marked classes, gives finitely many primitive grids. -/
theorem finite_stars (G : StarCosetPairing) (F : FibreFinite) (S : ShiftFiniteness)
    {T : Set ℚ} (ft : T.Finite) (positive : ∀ d ∈ T, 0<d) :
    {g ∈ candidates | ∃ ρ κ : Perm, ∃ d : Values, (∀ k, d k∈T) ∧
      MarkedArms g ρ κ d ∧ (OffTies g ∨ ThreeClasses d)}.Finite := by
  let D : Set Values := {d | ∀ k, d k∈T}
  have fD : D.Finite := Set.Finite.pi' fun _ => ft
  let U := ⋃ ρ : Perm, ⋃ κ : Perm, ⋃ d ∈ D, starSlice ρ κ d
  have fU : U.Finite := Set.finite_iUnion fun ρ => Set.finite_iUnion fun κ =>
    fD.biUnion fun d hd => fixed_classes_finite G F S ρ κ (fun k => positive _ (hd k))
  apply fU.subset
  rintro g ⟨hg,ρ,κ,d,mem,h,good⟩
  exact Set.mem_iUnion.mpr ⟨ρ,Set.mem_iUnion.mpr ⟨κ,Set.mem_iUnion₂.mpr ⟨d,mem,hg,h,good⟩⟩⟩

#print axioms arms_product
#print axioms two_fixed_arms
#print axioms finite_stars

end OMA.SemiMagicCubes.WholeSquareMixedCubicStars
