import WholeSquareTwoRectangleLines
import WholeSquareTieTorus

/-! Opposite-corner products on two perpendicular strips. -/

namespace OMA.SemiMagicCubes.WholeSquarePivotSlopes

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareCyclicGrowth (a b c x y z comparisons Comparisons cube_balance)
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquarePairedRectangleMenus (Perm rectangleIn crossRatio admissible)

def horizontal (r s : ℚ) : ℚ := -(r*s)^3
def vertical (r s : ℚ) : ℚ := -(s/r)^3

theorem slope_identities {r s : ℚ} (hr : r ≠ 0) (hs : s ≠ 0) :
    horizontal r s / vertical r s = r^6 ∧ horizontal r s * vertical r s = s^6 := by
  constructor <;> unfold horizontal vertical <;> field_simp [hr, hs]

theorem slope_pair_injective {r s r' s' : ℚ}
    (hr : 0 < r) (hs : 0 < s) (hr' : 0 < r') (hs' : 0 < s')
    (h : horizontal r s = horizontal r' s') (v : vertical r s = vertical r' s') :
    r = r' ∧ s = s' := by
  have a := slope_identities hr.ne' hs.ne'
  have b := slope_identities hr'.ne' hs'.ne'
  rw [h, v] at a
  exact ⟨(pow_left_inj₀ hr.le hr'.le (by decide : (6 : ℕ) ≠ 0)).mp (a.1.symm.trans b.1),
    (pow_left_inj₀ hs.le hs'.le (by decide : (6 : ℕ) ≠ 0)).mp (a.2.symm.trans b.2)⟩

def evenRatio (g : Grid ℤ) : ℚ := (b g : ℚ)/c g
def oddRatio (g : Grid ℤ) : ℚ := (y g : ℚ)/z g

/-- Reciprocal root ratios for the two rectangles sharing the lower edge. -/
def leftMark (g : Grid ℤ) : ℚ := (y g : ℚ)/c g
def rightMark (g : Grid ℤ) : ℚ := (b g : ℚ)/z g

/-- Same-line slopes in the two orientations, evaluated on cube values. -/
theorem grid_slopes {g : Grid ℤ} (hg : g ∈ candidates) :
    let F (i j : Fin 3) : ℚ := (g i j : ℚ)^3
    horizontal (evenRatio g) (oddRatio g) =
      -(F 2 1/F 2 0)^2*(F 0 0*F 1 0)/(F 0 1*F 1 1) ∧
    vertical (evenRatio g) (oddRatio g) =
      -(F 1 2/F 0 2)^2*(F 0 0*F 0 1)/(F 1 0*F 1 1) := by
  have nz (i j : Fin 3) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  dsimp [horizontal, vertical, evenRatio, oddRatio, b, c, y, z, cycle, trGrid]
  push_cast
  constructor <;> field_simp [nz]

private theorem score_bounds {g : Grid ℤ} (hg : g ∈ candidates) :
    0 < evenRatio g ∧ 0 < oddRatio g ∧ oddRatio g < evenRatio g ∧
      evenRatio g * oddRatio g < 1 ∧ leftMark g ∈ Set.Ioo 0 1 ∧
      rightMark g ∈ Set.Ioo 0 1 := by
  obtain ⟨ap, _, ay, _, yb, _, yc, bz, cz⟩ := comparisons hg.1
  have py : 0 < (y g : ℚ) := by exact_mod_cast ap.trans ay
  have pb : 0 < (b g : ℚ) := by exact_mod_cast (ap.trans ay).trans yb
  have pc : 0 < (c g : ℚ) := by exact_mod_cast (ap.trans ay).trans yc
  have pz : 0 < (z g : ℚ) := by exact_mod_cast ((ap.trans ay).trans yc).trans cz
  have yl : (y g : ℚ) < c g := by exact_mod_cast yc
  have bl : (b g : ℚ) < z g := by exact_mod_cast bz
  have yb' : (y g : ℚ) < b g := by exact_mod_cast yb
  have cz' : (c g : ℚ) < z g := by exact_mod_cast cz
  have L : leftMark g ∈ Set.Ioo 0 1 := ⟨div_pos py pc, (div_lt_one pc).mpr yl⟩
  have R : rightMark g ∈ Set.Ioo 0 1 := ⟨div_pos pb pz, (div_lt_one pz).mpr bl⟩
  refine ⟨div_pos pb pc, div_pos py pz, ?_, ?_, L, R⟩
  · apply (div_lt_div_iff₀ pz pc).mpr
    exact (mul_lt_mul_of_pos_right yb' pc).trans (mul_lt_mul_of_pos_left cz' pb)
  · have eq : evenRatio g * oddRatio g = leftMark g * rightMark g := by
      unfold evenRatio oddRatio leftMark rightMark
      ring
    rw [eq]
    exact (mul_lt_mul_of_pos_right L.2 R.1).trans_le (by simpa using R.2.le)

theorem single_slope_normal_form (m v u w : ℚ) :
    (1+u-(m+u)*v=(1-m*v^2)*w) ↔
      (1-v)*u-(1-m*v^2)*w=m*v-1 := by
  constructor <;> intro h <;> linear_combination h

theorem common_branch {K : Type*} [Field K] {A B t : K}
    (hn : A+1=(B+1)*t) (hd : B*t^2=A) :
    (B-A)*(1-A*B)=0 := by
  calc
    (B-A)*(1-A*B) = B*(A+1)^2-A*(B+1)^2 := by ring
    _ = 0 := by rw [hn, ← hd]; ring

private theorem normalized_curve {r s t w k : ℚ} (hr : r ≠ 0)
    (prod : k*r=(s*t)*t*w) (sum : k^3+r^3+1=(s*t)^3+t^3+w^3) :
    (1-(s/r)^3*t^6)*w^3=r^3+1-(s^3+1)*t^3 := by
  have hk : k=(s/r)*t^2*w := by
    apply (eq_div_iff hr).2 at prod
    rw [prod]
    ring
  rw [hk] at sum
  linear_combination -sum

def curvePoints (r s : ℚ) : Set (ℚ × ℚ) :=
  {p | (1-(s/r)^3*p.1^6)*p.2^3=r^3+1-(s^3+1)*p.1^3}

def chart (g : Grid ℤ) : ℚ × ℚ :=
  ((z g : ℚ)/c g,(x g : ℚ)/c g)

theorem grid_curve {g : Grid ℤ} (hg : g ∈ candidates) :
    chart g ∈ curvePoints (evenRatio g) (oddRatio g) := by
  have pos (i j : Fin 3) : 0 < (g i j : ℚ) := by exact_mod_cast hg.1.2.1 i j
  have cn : (c g : ℚ) ≠ 0 := by
    dsimp [c, cycle, trGrid]
    push_cast
    exact (mul_pos (mul_pos (pos 2 0) (pos 0 1)) (pos 1 2)).ne'
  have zn : (z g : ℚ) ≠ 0 := by
    dsimp [z]
    push_cast
    exact (mul_pos (mul_pos (pos 0 2) (pos 1 1)) (pos 2 0)).ne'
  have sy : oddRatio g * (chart g).1 = (y g : ℚ)/c g := by
    dsimp [oddRatio, chart]
    field_simp [zn]
  change (1-(oddRatio g/evenRatio g)^3*(chart g).1^6)*(chart g).2^3 =
    (evenRatio g)^3+1-((oddRatio g)^3+1)*(chart g).1^3
  apply normalized_curve (score_bounds hg).1.ne' (k := (a g : ℚ)/c g)
  · rw [sy]
    have h := WholeSquareTieTorus.grid_prod g
    dsimp [evenRatio, chart]
    field_simp [cn]
    linear_combination h
  · rw [sy]
    have h : (a g : ℚ)^3+(b g : ℚ)^3+(c g : ℚ)^3 =
        (x g : ℚ)^3+(y g : ℚ)^3+(z g : ℚ)^3 := by exact_mod_cast cube_balance hg.1
    dsimp [evenRatio, chart]
    field_simp [cn]
    linear_combination h

/-- Faltings for the genus-seven curves in the note. -/
def CurveFinite : Prop := ∀ r s : ℚ, 0 < r → 0 < s → r ≠ s →
  r*s ≠ 1 → (curvePoints r s).Finite

private theorem rectangle_marks {g : Grid ℤ} (hg : g ∈ candidates) {T : Set ℚ}
    (l : leftMark g ∈ T) (r : rightMark g ∈ T) :
    rectangleIn T g 1 2 ∧ rectangleIn T g 0 2 := by
  have nz (i j : Fin 3) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have h₁ : crossRatio g (Equiv.swap 1 2) 1 1 = leftMark g := by
    change (g 0 0 : ℚ)*g 2 1/((g 0 1 : ℚ)*g 2 0) = leftMark g
    unfold leftMark y c cycle trGrid
    push_cast
    field_simp [nz]
  have h₂ : crossRatio g (Equiv.addRight 1) 1 1 = rightMark g := by
    change (g 1 0 : ℚ)*g 2 1/((g 1 1 : ℚ)*g 2 0) = rightMark g
    unfold rightMark b z cycle
    push_cast
    field_simp [nz]
  obtain ⟨_, _, _, _, L, R⟩ := score_bounds hg
  exact ⟨⟨Equiv.swap 1 2, 1, by decide, rfl, leftMark g, ⟨l,L⟩, Or.inl h₁⟩,
    ⟨Equiv.addRight 1, 1, by decide, rfl, rightMark g, ⟨r,R⟩, Or.inl h₂⟩⟩

theorem finite_ratios (C : CurveFinite) (R : FibreFinite) (S : ShiftFiniteness)
    (r s : ℚ) : {g ∈ candidates | evenRatio g=r ∧ oddRatio g=s}.Finite := by
  let F := {g ∈ candidates | evenRatio g=r ∧ oddRatio g=s}
  by_cases hempty : F = ∅
  · change F.Finite
    rw [hempty]
    exact Set.finite_empty
  obtain ⟨g, hg, er, es⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨rp, sp, lt, mul, _, _⟩ := score_bounds hg
  rw [er] at rp
  rw [es] at sp
  rw [er, es] at lt mul
  have ft := C r s rp sp lt.ne' mul.ne
  let T := ((fun p : ℚ × ℚ => s*p.1) '' curvePoints r s) ∪
    ((fun p : ℚ × ℚ => r/p.1) '' curvePoints r s)
  have fT : T.Finite := (ft.image _).union (ft.image _)
  apply (WholeSquareTwoRectangleLines.finite_two_distinct R S fT).subset
  rintro h ⟨hh, e₁, e₂⟩
  have pts := grid_curve hh
  rw [e₁, e₂] at pts
  have cn : (c h : ℚ) ≠ 0 := fun eq => (score_bounds hh).1.ne' (by simp [evenRatio, eq])
  have zn : (z h : ℚ) ≠ 0 := fun eq => (score_bounds hh).2.1.ne' (by simp [oddRatio, eq])
  have l : leftMark h ∈ T := by
    apply Or.inl
    refine ⟨chart h, pts, ?_⟩
    rw [← e₂]
    dsimp [chart, oddRatio, leftMark]
    field_simp [zn]
  have rmem : rightMark h ∈ T := by
    apply Or.inr
    refine ⟨chart h, pts, ?_⟩
    rw [← e₁]
    dsimp [chart, evenRatio, rightMark]
    field_simp [cn, zn]
  obtain ⟨L, H⟩ := rectangle_marks hh l rmem
  exact ⟨hh, (1, 2), (0, 2), by decide, L, H⟩

def gridHorizontal (g : Grid ℤ) : ℚ := horizontal (evenRatio g) (oddRatio g)
def gridVertical (g : Grid ℤ) : ℚ := vertical (evenRatio g) (oddRatio g)

theorem finite_slopes (C : CurveFinite) (R : FibreFinite) (S : ShiftFiniteness)
    (m n : ℚ) : {g ∈ candidates | gridHorizontal g=m ∧ gridVertical g=n}.Finite := by
  let F := {g ∈ candidates | gridHorizontal g=m ∧ gridVertical g=n}
  by_cases hempty : F = ∅
  · change F.Finite
    rw [hempty]
    exact Set.finite_empty
  obtain ⟨g, hg, em, en⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  apply (finite_ratios C R S (evenRatio g) (oddRatio g)).subset
  rintro h ⟨hh, em', en'⟩
  obtain ⟨r, s, _⟩ := score_bounds hg
  obtain ⟨r', s', _⟩ := score_bounds hh
  exact ⟨hh, slope_pair_injective r' s' r s (em'.trans em.symm) (en'.trans en.symm)⟩

theorem finite_level_iff (C : CurveFinite) (R : FibreFinite) (S : ShiftFiniteness) (m : ℚ) :
    let F := {g ∈ candidates | gridHorizontal g=m}
    F.Finite ↔ (gridVertical '' F).Finite := by
  dsimp only
  constructor
  · exact fun f => f.image _
  · intro f
    apply (f.biUnion fun n _ => finite_slopes C R S m n).subset
    rintro g ⟨hg, hm⟩
    exact Set.mem_iUnion₂.mpr ⟨gridVertical g, ⟨g, ⟨hg, hm⟩, rfl⟩, hg, hm, rfl⟩

theorem transpose_slope (g : Grid ℤ) :
    gridHorizontal (trGrid g) = gridVertical g := by
  have eb : b (trGrid g) = c g := rfl
  have ec : c (trGrid g) = b g := rfl
  have oy : y (trGrid g) = y g := by unfold y trGrid; ring
  have oz : z (trGrid g) = z g := by unfold z trGrid; ring
  simp only [gridHorizontal, gridVertical, horizontal, vertical, evenRatio, oddRatio, eb, ec, oy, oz]
  rw [div_eq_mul_inv ((y g : ℚ)/z g), inv_div, mul_comm]

/-- A finite range for one fixed outer orientation covers both orientations. -/
theorem finite_global_iff (C : CurveFinite) (R : FibreFinite) (S : ShiftFiniteness) :
    candidates.Finite ↔ (gridHorizontal '' candidates).Finite := by
  constructor
  · exact fun f => f.image _
  · intro hm
    have hn : (gridVertical '' candidates).Finite := hm.subset (by
      rintro n ⟨g, hg, rfl⟩
      exact ⟨trGrid g, ⟨AxialSearch.transpose_grid hg.1,
        fun p hp all => hg.2 p hp (fun i j => all j i)⟩, transpose_slope g⟩)
    apply (hm.biUnion fun m _ => (finite_level_iff C R S m).mpr (hn.subset (by
      rintro n ⟨g, hg, rfl⟩
      exact ⟨g, hg.1, rfl⟩))).subset
    intro g hg
    exact Set.mem_iUnion₂.mpr ⟨gridHorizontal g, ⟨g, hg, rfl⟩, hg, rfl⟩

theorem balanced_control {X V : ℚ} (xp : X ≠ 0) (vp : V ≠ 0) (h : 26*V^3-7*X^3=19) :
    (1 : ℚ)*(X/2)*(3*V/2) = (3/2)*(V/2)*X ∧
    (1 : ℚ)^3+(X/2)^3+(3*V/2)^3 = (3/2)^3+(V/2)^3+X^3 ∧
    horizontal ((X/2)/(3*V/2)) ((V/2)/X) = -(1/6)^3 ∧
    vertical ((X/2)/(3*V/2)) ((V/2)/X) = -(3*V^2/(2*X^2))^3 := by
  refine ⟨by ring, by linear_combination h/8, ?_, ?_⟩
  · unfold horizontal
    field_simp [xp, vp]
    ring
  · unfold vertical
    field_simp [xp, vp]

private def controlPointsMod (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun q => 26*q.2^3-7*q.1^3=19)).card +
  ((Finset.univ : Finset (ZMod p)).filter (fun X => 26-7*X^3=0)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The first summand counts the affine chart and the second the line at infinity. -/
theorem control_points_mod : controlPointsMod 5 = 6 ∧ controlPointsMod 31 = 39 := by
  decide +kernel

#print axioms slope_identities
#print axioms slope_pair_injective
#print axioms grid_slopes
#print axioms single_slope_normal_form
#print axioms common_branch
#print axioms grid_curve
#print axioms finite_slopes
#print axioms finite_level_iff
#print axioms transpose_slope
#print axioms finite_global_iff
#print axioms balanced_control
#print axioms control_points_mod

end OMA.SemiMagicCubes.WholeSquarePivotSlopes
