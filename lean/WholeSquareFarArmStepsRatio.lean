import WholeSquareFarArmStepsAdaptive
import WholeSquarePrimitiveFiniteness

/-! A fixed ratio of the two small gaps cuts out a curve using all four
interior cubes. Arithmetic finiteness inputs are explicit premises. -/
namespace OMA.SemiMagicCubes.WholeSquareFarArmSteps

open ResearchClaims

theorem disjoint_closure {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 0 1^3 = g 0 0^3+gapH g 0 1 ∧
    g 1 0^3 = g 0 0^3+gapV g 0 1 ∧
    g 1 1^3 = g 0 0^3+gapH g 0 1+gapV g 0 1 ∧
    (height g)^3 = (farH g 1)^3+(farV g 1)^3-g 1 1^3 := by
  have h := AxialSearch.rectangle hg 0 2 0 1
  have v := AxialSearch.rectangle hg 0 1 0 2
  have n := AxialSearch.rectangle hg 0 1 0 1
  have z := ninth_cube hg 1 1
  unfold corner at z
  dsimp [gapH,gapV,farH,farV] at z ⊢
  exact ⟨by linarith only [h],by linarith only [v],by linarith only [h,v,n],
    by linarith only [z]⟩

private theorem disjoint_gaps_pos {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < gapH g 0 1 ∧ 0 < gapV g 0 1 := by
  have strict := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  exact ⟨sub_pos.mpr (strict (hg.2.2.1 2 (show (0:Fin 3)<1 by decide))),
    sub_pos.mpr (strict (hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide)))⟩

def ratioCoordinates (r : ℚ) : Set ℚ :=
  {t | 0 < t ∧ ∃ y : ℚ, y^3=t*(t+1)*(t+r)^2*(t+1+r)^2}

theorem ratio_point {g : Grid ℤ} (hg : SortedRootGrid g) :
    let A : ℚ := gapH g 0 1
    let B : ℚ := gapV g 0 1
    0 < B/A ∧ B/A ≠ 1 ∧ (g 0 0 : ℚ)^3/A ∈ ratioCoordinates (B/A) := by
  dsimp only
  let A : ℚ := gapH g 0 1
  let B : ℚ := gapV g 0 1
  let x : ℚ := g 0 0
  let y : ℚ := g 0 1
  let z : ℚ := g 1 0
  let d : ℚ := g 1 1
  let t := x^3/A
  let r := B/A
  change 0 < r ∧ r ≠ 1 ∧ t ∈ ratioCoordinates r
  have ap : 0 < A := by dsimp [A]; exact_mod_cast (disjoint_gaps_pos hg).1
  have bp : 0 < B := by dsimp [B]; exact_mod_cast (disjoint_gaps_pos hg).2
  have xp : 0 < x := by dsimp [x]; exact_mod_cast hg.2.1 0 0
  obtain ⟨hy,hz,hd,_⟩ := disjoint_closure hg
  have ey : y^3=x^3+A := by dsimp [y,x,A]; exact_mod_cast hy
  have ez : z^3=x^3+B := by dsimp [z,x,B]; exact_mod_cast hz
  have ed : d^3=x^3+A+B := by dsimp [d,x,A,B]; exact_mod_cast hd
  refine ⟨div_pos bp ap, ?_, div_pos (pow_pos xp 3) ap, x*y*z^2*d^2/A^2, ?_⟩
  · intro h
    have e : B=A := by
      have hh := (div_eq_iff ap.ne').mp h
      simpa only [one_mul] using hh
    have same := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
      (show y^3=z^3 by linarith only [ey,ez,e])
    have eq : g 0 1 = g 1 0 := by dsimp [y,z] at same; exact_mod_cast same
    exact (by decide : (0:Fin 3) ≠ 1) (hg.1 eq).1
  have vy : t+1=y^3/A := by dsimp [t]; rw [ey,add_div,div_self ap.ne']
  have vz : t+r=z^3/A := by dsimp [t,r]; rw [ez,add_div]
  have vd : t+1+r=d^3/A := by dsimp [r]; rw [vy,ed,← ey,add_div]
  rw [vd,vy,vz]
  dsimp [t]
  field_simp [ap.ne']

/-- The same cyclic-cover condition also yields a hyperelliptic equation
whose coefficient depends only on the chosen ratio. -/
theorem ratio_sextic {r t : ℚ} (rp : 0 < r) (ht : t ∈ ratioCoordinates r) :
    ∃ w v : ℚ, 0 < w ∧ w < 1 ∧
      t*(t+1)=w^3*(t+r)*(t+r+1) ∧
      v=2*(1-w^3)*t+1-(2*r+1)*w^3 ∧ v^2=w^6+(4*r^2-2)*w^3+1 := by
  obtain ⟨tp, y, hy⟩ := ht
  let Q := (t+r)*(t+r+1)
  have qp : 0 < Q := by dsimp [Q]; positivity
  have y3 : y^3=t*(t+1)*Q^2 := by dsimp [Q]; linear_combination hy
  have yp : 0 < y := by
    have h : 0 < y^3 := y3.symm ▸ (by positivity)
    exact (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using h)
  let w := y/Q
  let v := 2*(1-w^3)*t+1-(2*r+1)*w^3
  have wq : w^3*Q=t*(t+1) := by
    dsimp [w]
    rw [div_pow,y3]
    field_simp [qp.ne']
  have ltq : t*(t+1) < Q := by
    dsimp [Q]
    nlinarith only [mul_pos tp rp, pow_pos rp 2,rp]
  have w3 : w^3 < 1 := by
    apply lt_of_mul_lt_mul_right ?_ qp.le
    simpa only [one_mul,wq] using ltq
  have wt : w < 1 := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using w3)
  have e : t*(t+1)=w^3*(t+r)*(t+r+1) := by
    dsimp [Q] at wq
    linear_combination -wq
  refine ⟨w,v,div_pos yp qp,wt,e,rfl,?_⟩
  dsimp [v]
  linear_combination 4*(1-w^3)*e

/-- The polynomial in the hyperelliptic equation is squarefree in
characteristic zero when the normalized gaps are positive and distinct. -/
theorem sextic_no_common_zero {F : Type*} [Field F] [CharZero F] {r w : F}
    (rn : r ≠ 0) (rs : r^2 ≠ 1)
    (h : w^6+(4*r^2-2)*w^3+1=0) :
    3*w^2*(2*w^3+4*r^2-2) ≠ 0 := by
  have wn : w ≠ 0 := by intro e; simp [e] at h
  intro dv
  have lin : 2*w^3+4*r^2-2=0 :=
    (mul_eq_zero.mp dv).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ wn))
  have k : 16*r^2*(1-r^2)=0 := by
    linear_combination 4*h-(2*w^3+4*r^2-2)*lin
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ rn)) (sub_ne_zero.mpr (Ne.symm rs)) k

/-- External rational-point finiteness on the smooth model of the
degree-three cover with four distinct finite branch points. -/
abbrev RatioCurveFiniteness :=
  ∀ r : ℚ, 0 < r → r ≠ 1 → (ratioCoordinates r).Finite

/-- External effective integral-point bound for a square equal to a
separable constant-shifted cubic with fixed rational coefficients. -/
abbrev CubicSquareCap :=
  ∀ (a : ℤ) (c : ℚ), 0 < a → 0 < c → ∃ B : ℤ, ∀ (x w : ℤ), 0 < x →
    4*c*(x:ℚ)^3 = 3*(a:ℚ)*(w:ℚ)^2+(a:ℚ)^3 → c*(x:ℚ)^3 ≤ (B:ℚ)

/-- An enumerated finite menu of the normalized northwest cube values
gives an effective bound using just the fixed horizontal step. -/
theorem coordinate_height (mordell : CubicSquareCap) {a : ℤ} (ap : 0 < a)
    {t : ℚ} (tp : 0 < t) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g → stepH g 0 1 = a →
      (g 0 0 : ℚ)^3/(gapH g 0 1 : ℚ) = t → height g ≤ B := by
  obtain ⟨B,hB⟩ := mordell a (1/t) ap (div_pos one_pos tp)
  refine ⟨B,?_⟩
  intro g hg hs ht
  let A := gapH g 0 1
  let U := g 2 1
  let x := g 0 0
  let w := 2*U-a
  have aq : 0 < (A:ℚ) := by exact_mod_cast (disjoint_gaps_pos hg).1
  have mul := (div_eq_iff aq.ne').mp ht
  have scale : (1/t)*(x:ℚ)^3=(A:ℚ) := by
    change (x:ℚ)^3=t*(A:ℚ) at mul
    rw [mul]
    field_simp
  have gap : 4*A=3*a*w^2+a^3 := by
    have hi : 4*A = (U-g 2 0)*(3*(U+g 2 0)^2+(U-g 2 0)^2) := gap_identity _ _
    change U-g 2 0=a at hs
    have lo : g 2 0=U-a := by omega
    rw [hs,lo] at hi
    dsimp [w]
    linear_combination hi
  have gq : 4*(A:ℚ)=3*(a:ℚ)*(w:ℚ)^2+(a:ℚ)^3 := by exact_mod_cast gap
  have ar := hB x w (hg.2.1 0 0) (by rw [mul_assoc,scale]; exact gq)
  rw [scale] at ar
  have ab : A ≤ B := by exact_mod_cast ar
  have axis : WholeSquarePrimitiveFiniteness.Axial g A := by
    refine ⟨0,1,by decide,Or.inl ?_⟩
    linarith only [(disjoint_closure hg).1]
  exact ((WholeSquarePrimitiveFiniteness.below_gap hg axis 2 2).le).trans ab

/-- Fixing the ratio of the small gaps gives a height bound. The rational
curve finiteness premise supplies the coordinate menu without an algorithm. -/
theorem fixed_ratio_height (rat : RatioCurveFiniteness) (mordell : CubicSquareCap)
    {a : ℤ} (ap : 0 < a) {r : ℚ} (rp : 0 < r) (rn : r ≠ 1) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g → stepH g 0 1 = a →
      (gapV g 0 1 : ℚ)/(gapH g 0 1 : ℚ) = r → height g ≤ B := by
  classical
  have each (t : ℚ) : ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g → stepH g 0 1 = a →
      (g 0 0 : ℚ)^3/(gapH g 0 1 : ℚ) = t → height g ≤ B := by
    by_cases tp : 0 < t
    · exact coordinate_height mordell ap tp
    refine ⟨0,?_⟩
    intro g hg _ he
    have xp : 0 < (g 0 0 : ℚ) := by exact_mod_cast hg.2.1 0 0
    have gp : 0 < (gapH g 0 1 : ℚ) := by exact_mod_cast (disjoint_gaps_pos hg).1
    exact (tp (he ▸ div_pos (pow_pos xp 3) gp)).elim
  choose B hB using each
  obtain ⟨T,ht⟩ := ((rat r rp rn).image B).bddAbove
  refine ⟨T,?_⟩
  intro g hg hs hr
  let t : ℚ := (g 0 0 : ℚ)^3/(gapH g 0 1 : ℚ)
  have mem : t ∈ ratioCoordinates r := by
    rw [← hr]
    exact (ratio_point hg).2.2
  exact (hB t g hg hs rfl).trans (ht ⟨t,mem,rfl⟩)


/-- A finite menu of transverse ratios and a uniform bound only on the
first horizontal far step suffice in the disjoint position. -/
theorem ratio_menu_height (rat : RatioCurveFiniteness) (mordell : CubicSquareCap)
    {K : ℤ} {S : Set ℚ} (fin : S.Finite) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g → stepH g 0 1 ≤ K →
      (gapV g 0 1 : ℚ)/(gapH g 0 1 : ℚ) ∈ S → height g ≤ B := by
  classical
  have bounded (s : ℤ × ℚ) : ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g →
      stepH g 0 1 = s.1 → (gapV g 0 1 : ℚ)/(gapH g 0 1 : ℚ) = s.2 → height g ≤ B := by
    by_cases ok : 0 < s.1 ∧ 0 < s.2 ∧ s.2 ≠ 1
    · exact fixed_ratio_height rat mordell ok.1 ok.2.1 ok.2.2
    refine ⟨0,?_⟩
    intro g hg eq er
    have ap : 0 < stepH g 0 1 := sub_pos.mpr (hg.2.2.1 2 (show (0:Fin 3)<1 by decide))
    have w := ratio_point hg
    dsimp only at w
    rw [er] at w
    exact (ok ⟨eq ▸ ap,w.1,w.2.1⟩).elim
  choose B hB using bounded
  have fb : ((Set.Icc (1:ℤ) K) ×ˢ S).Finite := (Set.finite_Icc _ _).prod fin
  obtain ⟨T,ht⟩ := (fb.image B).bddAbove
  refine ⟨T,?_⟩
  intro g hg kh sr
  have ap : 0 < stepH g 0 1 := sub_pos.mpr (hg.2.2.1 2 (show (0:Fin 3)<1 by decide))
  have one : 1 ≤ stepH g 0 1 := ap
  let s : ℤ × ℚ := (stepH g 0 1,(gapV g 0 1 : ℚ)/(gapH g 0 1 : ℚ))
  exact (hB s g hg rfl rfl).trans (ht ⟨s,⟨⟨one,kh⟩,sr⟩,rfl⟩)


/-- A concrete selection theorem sufficient to bound every primitive grid.
In the disjoint branch the ratio menu may be used in either orientation. -/
theorem primitive_height_of_cover (par : ParallelCap) (rat : RatioCurveFiniteness)
    (mordell : CubicSquareCap) {K : ℤ} (kp : 0 < K) {S : Set ℚ} (fin : S.Finite)
    (cover : ∀ g : Grid ℤ, SortedRootGrid g → PrimitiveRoots.Primitive g →
      (∃ i k j l : Fin 3, i < k ∧ j < l ∧ (k = 2 ∨ l = 2) ∧
        stepH g j l ≤ K ∧ stepV g i k ≤ K) ∨
      (stepH g 0 1 ≤ K ∧ (gapV g 0 1 : ℚ)/(gapH g 0 1 : ℚ) ∈ S) ∨
      (stepV g 0 1 ≤ K ∧ (gapH g 0 1 : ℚ)/(gapV g 0 1 : ℚ) ∈ S)) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g → PrimitiveRoots.Primitive g → height g ≤ B := by
  obtain ⟨B,hB⟩ := bounded_incident par kp
  obtain ⟨T,hT⟩ := ratio_menu_height rat mordell (K := K) fin
  refine ⟨max B T,?_⟩
  intro g hg prim
  have tr : SortedRootGrid (fun i j => g j i) := AxialSearch.transpose_grid hg
  rcases cover g hg prim with meet | dis | dis
  · apply le_trans ?_ (le_max_left _ _)
    obtain ⟨i,k,j,l,ik,jl,rfl|rfl,h,v⟩ := meet
    · exact hB g hg i j l ik jl h v
    · exact hB (fun i j => g j i) tr j i k jl ik v h
  · exact (hT g hg dis.1 dis.2).trans (le_max_right _ _)
  · exact (hT (fun i j => g j i) tr dis.1 dis.2).trans (le_max_right _ _)

#print axioms disjoint_closure
#print axioms ratio_point
#print axioms ratio_sextic
#print axioms sextic_no_common_zero
#print axioms coordinate_height
#print axioms fixed_ratio_height
#print axioms ratio_menu_height
#print axioms primitive_height_of_cover
end OMA.SemiMagicCubes.WholeSquareFarArmSteps
