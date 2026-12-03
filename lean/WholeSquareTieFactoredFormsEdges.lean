import WholeSquareTieFactoredForms
import WholeSquareProjectiveUniform
import CubeProgressions

/-! Reconstruction in the two opposing middle-edge ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareTieFactoredForms

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareTieTranslation

def edgeCubes (g : Grid ℤ) : Grid ℚ := fun i j => ((g i j : ℚ)/g 0 1)^3
def edgeA (g : Grid ℤ) : ℚ := ((g 1 2 : ℚ)/g 1 0)^3
def edgeB (g : Grid ℤ) : ℚ := ((g 2 1 : ℚ)/g 0 1)^3

private theorem cast_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) : (0 : ℚ) < g i j := by
  exact_mod_cast hg.2.1 i j

private theorem ratio_gt_one {x y : ℚ} (yp : 0 < y) (lt : y < x) : 1 < (x/y)^3 :=
  (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (show (1:ℚ) < x/y by
    exact (lt_div_iff₀ yp).mpr (by simpa using lt))

theorem edge_ratios_gt_one {g : Grid ℤ} (hg : SortedRootGrid g) : 1 < edgeA g ∧ 1 < edgeB g :=
  ⟨ratio_gt_one (cast_pos hg 1 0) (by exact_mod_cast hg.2.2.1 1 (show (0:I)<2 by decide)),
   ratio_gt_one (cast_pos hg 0 1) (by exact_mod_cast hg.2.2.2.1 1 (show (0:I)<2 by decide))⟩

def edgeGrid (A B y p : ℚ) : Grid ℚ :=
  ![![p,1,p+(A-1)*y],![y,1+y-p,A*y],![p+(B-1),B,p+(A-1)*y+(B-1)]]

theorem edge_grid {g : Grid ℤ} (hg : SortedRootGrid g) :
    edgeCubes g = edgeGrid (edgeA g) (edgeB g) (edgeCubes g 1 0) (edgeCubes g 0 0) := by
  let q := edgeCubes g
  let A := edgeA g
  let B := edgeB g
  have add (i j : I) : q i j+q 0 0 = q i 0+q 0 j := by
    simp only [q,edgeCubes,div_pow,←add_div]
    exact congrArg (fun z : ℚ => z/(g 0 1 : ℚ)^3) (by exact_mod_cast hg.2.2.2.2 i j)
  have ex : q 0 1=1 := by simp [q,edgeCubes,(cast_pos hg 0 1).ne']
  have ea : q 1 2=A*q 1 0 := by
    simp only [q,A,edgeCubes,edgeA,←mul_pow]
    rw [div_mul_div_comm]
    congr 1
    field_simp [(cast_pos hg 1 0).ne',(cast_pos hg 0 1).ne']
  have eb : q 2 1=B := rfl
  change q = edgeGrid A B (q 1 0) (q 0 0)
  funext i j
  fin_cases i <;> fin_cases j <;> simp [edgeGrid,Matrix.cons_val_two] <;> first | rfl | linarith only [ex,ea,eb,add 1 1,add 1 2,add 2 1,add 2 2]

private theorem physical_edge_products {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Holds .diagonal g → edgeCubes g 2 2*edgeCubes g 0 1*edgeCubes g 1 0 =
      edgeCubes g 0 0*edgeCubes g 1 2*edgeCubes g 2 1) ∧
    (Holds .offDiagonal g → edgeCubes g 0 2*edgeCubes g 1 0*edgeCubes g 2 1 =
      edgeCubes g 2 0*edgeCubes g 0 1*edgeCubes g 1 2) := by
  have nz (i j : I) := (cast_pos hg i j).ne'
  constructor
  · intro h
    change (g 0 0:ℚ)*g 1 1/((g 0 1:ℚ)*g 1 0) =
      (g 1 1:ℚ)*g 2 2/((g 1 2:ℚ)*g 2 1) at h
    have e : (g 2 2:ℚ)*g 0 1*g 1 0 = (g 0 0:ℚ)*g 1 2*g 2 1 := by
      apply mul_left_cancel₀ (nz 1 1)
      linear_combination -(div_eq_div_iff (mul_ne_zero (nz 0 1) (nz 1 0))
        (mul_ne_zero (nz 1 2) (nz 2 1))).mp h
    simpa only [edgeCubes,←mul_pow,div_mul_div_comm] using
      congrArg (fun x : ℚ => (x/((g 0 1:ℚ)*g 0 1*g 0 1))^3) e
  · intro h
    change (g 0 1:ℚ)*g 1 2/((g 0 2:ℚ)*g 1 1) =
      (g 1 0:ℚ)*g 2 1/((g 1 1:ℚ)*g 2 0) at h
    have e : (g 0 2:ℚ)*g 1 0*g 2 1 = (g 2 0:ℚ)*g 0 1*g 1 2 := by
      apply mul_left_cancel₀ (nz 1 1)
      linear_combination -(div_eq_div_iff (mul_ne_zero (nz 0 2) (nz 1 1))
        (mul_ne_zero (nz 1 1) (nz 2 0))).mp h
    simpa only [edgeCubes,←mul_pow,div_mul_div_comm] using
      congrArg (fun x : ℚ => (x/((g 0 1:ℚ)*g 0 1*g 0 1))^3) e

/-- The two linear equations for the normalized near corner in the edge-ratio chart. -/
theorem edge_tie_equations {g : Grid ℤ} (hg : SortedRootGrid g) :
    let A := edgeA g
    let B := edgeB g
    let y := edgeCubes g 1 0
    let p := edgeCubes g 0 0
    (Holds .diagonal g → (A*B-1)*p=(A-1)*y+(B-1)) ∧
    (Holds .offDiagonal g → (A-B)*p=B*(A-1)*y-A*(B-1)) := by
  dsimp only
  have yne : edgeCubes g 1 0 ≠ 0 := pow_ne_zero _ (div_ne_zero (cast_pos hg 1 0).ne' (cast_pos hg 0 1).ne')
  have chart := edge_grid hg
  have equations := physical_edge_products hg
  constructor
  · intro h
    have eq := equations.1 h
    rw [chart] at eq
    simp [edgeGrid,Matrix.cons_val_two] at eq
    apply mul_left_cancel₀ yne
    linear_combination -eq
  · intro h
    have eq := equations.2 h
    rw [chart] at eq
    simp [edgeGrid,Matrix.cons_val_two] at eq
    apply mul_left_cancel₀ yne
    linear_combination -eq

theorem edge_off_ne {g : Grid ℤ} (hg : SortedRootGrid g) (h : Holds .offDiagonal g) :
    edgeA g ≠ edgeB g := by
  intro hab
  have eq := (edge_tie_equations hg).2 h
  have nzA := (lt_trans zero_lt_one (edge_ratios_gt_one hg).1).ne'
  have nzAd := (sub_pos.mpr (edge_ratios_gt_one hg).1).ne'
  have z : edgeA g*(edgeA g-1)*(edgeCubes g 1 0-1)=0 := by
    rw [←hab] at eq
    linear_combination -eq
  have y : edgeCubes g 1 0=1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero nzA nzAd))
  have eq' : edgeCubes g 1 0 = edgeCubes g 0 1 := by
    simpa [edgeCubes,(cast_pos hg 0 1).ne'] using y
  have q := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective eq'
  have zz : g 1 0 = g 0 1 := by
    exact_mod_cast (div_left_inj' (cast_pos hg 0 1).ne').mp q
  exact (show (1:I) ≠ 0 by decide) (hg.1 zz).1

def slope (A B : ℚ) : Tie → ℚ
  | .diagonal => (A-1)/(A*B-1)
  | .offDiagonal => B*(A-1)/(A-B)

def intercept (A B : ℚ) : Tie → ℚ
  | .diagonal => (B-1)/(A*B-1)
  | .offDiagonal => -A*(B-1)/(A-B)

private theorem ab_gt_one {A B : ℚ} (ha : 1<A) (hb : 1<B) : 1 < A*B := by
  have h := mul_lt_mul_of_pos_left hb (lt_trans zero_lt_one ha)
  linarith only [h,ha]

/-- At fixed opposing edge ratios, the two selected corner cubes lie on
two lines with different slopes and the same nonzero intercept. -/
theorem edge_affine {g : Grid ℤ} (hg : SortedRootGrid g) {e : Tie} (h : Holds e g) :
    let A := edgeA g
    let B := edgeB g
    let y := edgeCubes g 1 0
    edgeCubes g 0 0=slope A B e*y+intercept A B e ∧
    edgeCubes g 0 2=(slope A B e+(A-1))*y+intercept A B e := by
  dsimp only
  have ch := congrFun (congrFun (edge_grid hg) 0) 2
  simp [edgeGrid,Matrix.cons_val_two] at ch
  have p : edgeCubes g 0 0=slope (edgeA g) (edgeB g) e*edgeCubes g 1 0+
      intercept (edgeA g) (edgeB g) e := by
    cases e
    · have hAB := (sub_pos.mpr (ab_gt_one (edge_ratios_gt_one hg).1 (edge_ratios_gt_one hg).2)).ne'
      simp only [slope,intercept]
      field_simp [hAB]
      linear_combination (edge_tie_equations hg).1 h
    · have hAB := sub_ne_zero.mpr (edge_off_ne hg h)
      simp only [slope,intercept]
      field_simp [hAB]
      linear_combination (edge_tie_equations hg).2 h
  exact ⟨p,by rw [ch,p]; ring⟩

/-- The three affine functions whose rational cube values are required have
nonzero slopes and distinct zeros, for either tie in its physical domain. -/
theorem edge_branch_points {A B : ℚ} (ha : 1<A) (hb : 1<B) {e : Tie}
    (hne : e=.offDiagonal → A≠B) :
    let s := slope A B e
    let t := slope A B e+(A-1)
    let v := intercept A B e
    s≠0 ∧ t≠0 ∧ v≠0 ∧ (-v/s)≠0 ∧ (-v/t)≠0 ∧ (-v/s)≠(-v/t) := by
  dsimp only
  have asub := (sub_pos.mpr ha).ne'
  have bsub := (sub_pos.mpr hb).ne'
  have ap := (lt_trans zero_lt_one ha).ne'
  have bp := (lt_trans zero_lt_one hb).ne'
  have pn := (sub_pos.mpr (ab_gt_one ha hb)).ne'
  have facts : slope A B e≠0 ∧ slope A B e+(A-1)≠0 ∧ intercept A B e≠0 := by
    cases e
    · have f : slope A B .diagonal+(A-1)=A*B*(A-1)/(A*B-1) := by
        simp only [slope]
        field_simp [pn]
        ring
      exact ⟨div_ne_zero asub pn, f ▸ div_ne_zero (mul_ne_zero (mul_ne_zero ap bp) asub) pn,
        div_ne_zero bsub pn⟩
    · have sn := sub_ne_zero.mpr (hne rfl)
      have f : slope A B .offDiagonal+(A-1)=A*(A-1)/(A-B) := by
        simp only [slope]
        field_simp [sn]
        ring
      exact ⟨div_ne_zero (mul_ne_zero bp asub) sn, f ▸ div_ne_zero (mul_ne_zero ap asub) sn,
        div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ap) bsub) sn⟩
  obtain ⟨sn,tn,vn⟩ := facts
  refine ⟨sn,tn,vn,div_ne_zero (neg_ne_zero.mpr vn) sn,div_ne_zero (neg_ne_zero.mpr vn) tn,?_⟩
  intro he
  have em := (div_eq_div_iff sn tn).mp he
  have ee : slope A B e+(A-1)=slope A B e := mul_left_cancel₀ (neg_ne_zero.mpr vn) em
  exact asub (by linarith only [ee])

/-- Both ties would make the center cube the harmonic mean of the two
top and bottom middle-edge cubes. Their reciprocal roots would give a positive cube AP. -/
theorem not_both_ties_from_edges {g : Grid ℤ} (hg : SortedRootGrid g) :
    ¬ (Holds .diagonal g ∧ Holds .offDiagonal g) := by
  rintro ⟨hd,ho⟩
  let A := edgeA g
  let B := edgeB g
  let y := edgeCubes g 1 0
  let p := edgeCubes g 0 0
  obtain ⟨ha,hb⟩ := edge_ratios_gt_one hg
  have ed : (A*B-1)*p = (A-1)*y+(B-1) := (edge_tie_equations hg).1 hd
  have eo : (A-B)*p = B*(A-1)*y-A*(B-1) := (edge_tie_equations hg).2 ho
  have ey : A*(B+1)*y = (A+1)*B := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr ha).ne' (sub_pos.mpr hb).ne')
    linear_combination (A-B)*ed-(A*B-1)*eo
  have ep : A*(B+1)*p = A+B := by
    apply mul_left_cancel₀ (sub_pos.mpr (ab_gt_one ha hb)).ne'
    linear_combination A*(B+1)*ed+(A-1)*ey
  have hz : (B+1)*(1+y-p)=2*B := by
    apply mul_left_cancel₀ (lt_trans zero_lt_one ha).ne'
    linear_combination ey-ep
  have hc := congrFun (congrFun (edge_grid hg) 1) 1
  simp only [edgeGrid,Matrix.cons_val_one] at hc
  change edgeCubes g 1 1=1+y-p at hc
  let v : ℚ := (g 2 1 : ℚ)/g 0 1
  let w : ℚ := (g 1 1 : ℚ)/g 0 1
  have vp : 0<v := div_pos (cast_pos hg 2 1) (cast_pos hg 0 1)
  have wp : 0<w := div_pos (cast_pos hg 1 1) (cast_pos hg 0 1)
  have eq : (v^3+1)*w^3 = 2*v^3 := by
    change (B+1)*edgeCubes g 1 1=2*B
    rw [hc]
    exact hz
  have prog : (v⁻¹)^3+(1:ℚ)^3=2*(w⁻¹)^3 := by
    field_simp [vp.ne',wp.ne']
    linear_combination eq
  rcases CubeProgressions.rational_cube_progression.mp prog with ⟨e,f⟩ | ⟨e,_⟩
  · have zz : v=1 := inv_eq_one.mp (e.trans f)
    have hB : B=1 := by change v^3=1; rw [zz,one_pow]
    exact hb.ne' hB
  · exact (inv_ne_zero wp.ne') e

/-- The only external finiteness input is finiteness of the rational
parameters satisfying the three cubical affine conditions. -/
theorem finite_edge_fiber (A B : ℚ) (e : Tie)
    (fin : Set.Finite {y : ℚ | CubeProgressions.CubeValue y ∧
      CubeProgressions.CubeValue (slope A B e*y+intercept A B e) ∧
      CubeProgressions.CubeValue ((slope A B e+(A-1))*y+intercept A B e)}) :
    Set.Finite {g : Grid ℤ | g ∈ candidates ∧ edgeA g=A ∧ edgeB g=B ∧ Holds e g} := by
  let key (g : Grid ℤ) := edgeCubes g 1 0
  have inj : Set.InjOn key {g : Grid ℤ | g ∈ candidates ∧ edgeA g=A ∧ edgeB g=B ∧ Holds e g} := by
    intro g hg h hh same
    rcases (show g ∈ candidates ∧ edgeA g=A ∧ edgeB g=B ∧ Holds e g from hg) with ⟨gp,ga,gb,gt⟩
    rcases (show h ∈ candidates ∧ edgeA h=A ∧ edgeB h=B ∧ Holds e h from hh) with ⟨hp,ha,hb,ht⟩
    have pg := (edge_affine gp.1 gt).1
    have ph := (edge_affine hp.1 ht).1
    rw [ga,gb] at pg
    rw [ha,hb] at ph
    have all : edgeCubes g=edgeCubes h := by
      have gch := edge_grid gp.1
      have hch := edge_grid hp.1
      have y : edgeCubes g 1 0=edgeCubes h 1 0 := same
      rw [gch,hch,ga,gb,ha,hb,pg,ph,y]
    apply WholeSquareProjectiveUniform.normalize_inj gp hp
    have roots (i j : I) : (g i j : ℚ)/g 0 1=(h i j : ℚ)/h 0 1 :=
      (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective (congrFun (congrFun all i) j)
    funext i j
    unfold WholeSquareProjectiveUniform.normalize
    have q := congrArg₂ (· / ·) (roots i j) (roots 0 0)
    field_simp [(cast_pos gp.1 0 1).ne',(cast_pos hp.1 0 1).ne',
      (cast_pos gp.1 0 0).ne',(cast_pos hp.1 0 0).ne'] at q ⊢
    exact q
  apply Set.Finite.of_finite_image (f:=key) (fin.subset ?_) inj
  rintro _ ⟨g,hg,rfl⟩
  rcases (show g ∈ candidates ∧ edgeA g=A ∧ edgeB g=B ∧ Holds e g from hg) with ⟨gp,ga,gb,gt⟩
  have f := edge_affine gp.1 gt
  rw [ga,gb] at f
  exact ⟨⟨_,rfl⟩,⟨_,f.1⟩,⟨_,f.2⟩⟩

/-- The diagonal tie has equal opposing ratios precisely on the gap
product locus ac = bd. -/
theorem equal_edges_iff_gap_products {s : Shape} (hs : Admissible s) {g : Grid ℤ}
    (hg : g ∈ candidates) {G : ℤ} (Gp : 0 < G) (m : Matches s G g)
    (h : Holds .diagonal g) : edgeA g=edgeB g ↔ s.a*s.c=s.b*s.d := by
  let a := (s.a:ℚ)
  let b := (s.b:ℚ)
  let c := (s.c:ℚ)
  let d := (s.d:ℚ)
  have ap : 0 < a := by dsimp [a]; exact_mod_cast (show 0<s.a from hs.1 0)
  have bp : 0 < b := by dsimp [b]; exact_mod_cast (show 0<s.b from hs.1 1)
  have cp : 0 < c := by dsimp [c]; exact_mod_cast (show 0<s.c from hs.1 2)
  have dp : 0 < d := by dsimp [d]; exact_mod_cast (show 0<s.d from hs.1 3)
  have ed := diagonal_edges hs hg Gp m h
  have ea' : (g 1 0:ℚ)^3*(c*(a+d))=(g 1 2:ℚ)^3*(a*(b+c)) := by
    dsimp [a,b,c,d]
    exact_mod_cast ed.2.2.1
  have eb' : (g 0 1:ℚ)^3*(d*(b+c))=(g 2 1:ℚ)^3*(b*(a+d)) := by
    dsimp [a,b,c,d]
    exact_mod_cast ed.2.2.2
  have ea : edgeA g*(a*(b+c))=c*(a+d) := by
    simp only [edgeA,div_pow]
    field_simp [(cast_pos hg.1 1 0).ne']
    linear_combination -ea'
  have eb : edgeB g*(b*(a+d))=d*(b+c) := by
    simp only [edgeB,div_pow]
    field_simp [(cast_pos hg.1 0 1).ne']
    linear_combination -eb'
  have eq : (edgeA g-edgeB g)*(a*(b+c))*(b*(a+d)) = (a*b-c*d)*(a*c-b*d) := by
    linear_combination b*(a+d)*ea-a*(b+c)*eb
  have dn : a*b-c*d ≠ 0 := by
    have z := (translation_eq hs hg.1 Gp m h).1
    change s.c*s.d-s.a*s.b ≠ 0 at z
    have r : s.a*s.b-s.c*s.d ≠ 0 := fun h => z (by linarith only [h])
    dsimp [a,b,c,d]
    exact_mod_cast r
  constructor
  · intro e
    rw [e,sub_self,zero_mul,zero_mul,eq_comm,mul_eq_zero] at eq
    have z := sub_eq_zero.mp (eq.resolve_left dn)
    dsimp [a,b,c,d] at z
    exact_mod_cast z
  · intro e
    have ex : a*c=b*d := by dsimp [a,b,c,d]; exact_mod_cast e
    rw [ex,sub_self,mul_zero] at eq
    have z := (mul_eq_zero.mp eq).resolve_right (mul_pos bp (add_pos ap dp)).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (mul_pos ap (add_pos bp cp)).ne')

/-- Coincident edge ratios force a common prime in the opposite products
on the diagonal tie. The off-diagonal tie already requires distinct ratios. -/
theorem equal_edges_force_common_factor {s : Shape} (hs : Admissible s) {g : Grid ℤ}
    (hg : g ∈ candidates) {G : ℤ} (Gp : 0 < G) (m : Matches s G g)
    (h : Holds .diagonal g) (e : edgeA g=edgeB g) : Int.gcd (s.a*s.b) (s.c*s.d) ≠ 1 := by
  intro o
  have eq := (equal_edges_iff_gap_products hs hg Gp m h).mp e
  obtain ⟨u,v,bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr o
  have ac : IsCoprime s.a s.d := ⟨u*s.b,v*s.c,by linear_combination bez⟩
  have bc : IsCoprime s.b s.c := ⟨u*s.a,v*s.d,by linear_combination bez⟩
  have ab := ac.dvd_of_dvd_mul_right (show s.a ∣ s.b*s.d from ⟨s.c,eq.symm⟩)
  have ba := bc.dvd_of_dvd_mul_right (show s.b ∣ s.a*s.c from ⟨s.d,eq⟩)
  have ap : 0<s.a := hs.1 0
  have bp : 0<s.b := hs.1 1
  have same := le_antisymm (Int.le_of_dvd bp ab) (Int.le_of_dvd ap ba)
  apply (show (0:I) ≠ 1 by decide)
  exact (hs.2.2 (a₁ := 0) (a₂ := 1) (b₁ := 1) (b₂ := 0)
    (by change 0+s.b=s.a+0; omega)).1

#print axioms edge_ratios_gt_one
#print axioms edge_grid
#print axioms edge_tie_equations
#print axioms edge_off_ne
#print axioms edge_affine
#print axioms edge_branch_points
#print axioms not_both_ties_from_edges
#print axioms finite_edge_fiber
#print axioms equal_edges_iff_gap_products
#print axioms equal_edges_force_common_factor

end OMA.SemiMagicCubes.WholeSquareTieFactoredForms
