import PlaneEquation
import AdditiveGrid

/-! Branch classes of additive value lines and scheme-theoretic exclusion
of their low-branch lifts through the positive distinct chamber. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementLines

open MvPolynomial PlaneEquation

abbrev Cell := Fin 3 × Fin 3
abbrev Array (F : Type*) := Fin 3 → Fin 3 → F

def Magic {F : Type*} [AddCommMonoid F] (u : Array F) : Prop :=
  ∀ i j, (∑ k, u i k) = ∑ k, u k j

def Additive {F : Type*} [Add F] (u : Array F) : Prop :=
  ∀ i j, u i j + u 0 0 = u i 0 + u 0 j

def square {F : Type*} (u : Array F) : Array F := fun i j => u (cell (i,j)).1 (cell (i,j)).2

private theorem square_table {F : Type*} (u : Array F) :
    square u = ![![u 1 2,u 0 1,u 2 0],![u 0 0,u 2 2,u 1 1],![u 2 1,u 1 0,u 0 2]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem additive_magic {F : Type*} [AddCommGroup F] {u : Array F} (h : Additive u) :
    Magic (square u) := by
  have form (i j : Fin 3) : u i j = u i 0 + u 0 j - u 0 0 := eq_sub_of_add_eq (h i j)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [square_table,Fin.sum_univ_three,
    form 1 1,form 1 2,form 2 1,form 2 2] <;> abel

/-- A nonzero binary form can be normalized by its nonzero value `a`
at the chosen first basis vector. Its zero is `[-t:1]`. -/
theorem common_zero_iff {F : Type*} [Field F] {a b t u : F} (ha : a≠0) (hb : b≠0) :
    (∃ x y : F, (x≠0 ∨ y≠0) ∧ a*(x+t*y)=0 ∧ b*(x+u*y)=0) ↔ t=u := by
  constructor
  · rintro ⟨x,y,nz,ax,bx⟩
    have e := (mul_eq_zero.mp ax).resolve_left ha
    have f := (mul_eq_zero.mp bx).resolve_left hb
    have yn : y≠0 := by
      intro z
      have xn : x=0 := by simpa [z] using e
      exact nz.elim (fun h => h xn) (fun h => h z)
    apply mul_right_cancel₀ yn
    linear_combination e-f
  · rintro rfl
    exact ⟨-t,1,Or.inr one_ne_zero,by ring,by ring⟩

/-- An exact normal form for a line with pivot `u` in the arrangement
complement. The two arrays of binary coefficients lie in the additive space. -/
def scaled {F : Type*} [Mul F] {ι : Type*} (u : Array F)
    (label : Cell → ι) (s : ι → F) : Array F := fun i j => u i j * s (label (i,j))

theorem directions_of_additive {F ι : Type*} [Field F] {u v : Array F}
    (h : ∀ i j, u i j≠0) (label : Cell → ι) (s : ι → F)
    (slopes : ∀ e : Cell, v e.1 e.2/u e.1 e.2 = s (label e)) :
    (Additive u ∧ Additive v) ↔ (Additive u ∧ Additive (scaled u label s)) := by
  have eq : v=scaled u label s := by
    funext i j
    have e := (div_eq_iff (h i j)).mp (slopes (i,j))
    exact e.trans (mul_comm _ _)
  rw [← eq]

/-- If every restricted form has the same zero, the apparent direction
is a scalar multiple of the pivot, so there is no projective line. -/
theorem one_class {F : Type*} [Field F] {u v : Array F} (nz : ∀ i j, u i j≠0)
    {t : F} (h : ∀ i j, v i j/u i j=t) : v=fun i j => t*u i j := by
  funext i j
  exact (div_eq_iff (nz i j)).mp (h i j)

/-- The third form is the sum of nonzero rescalings of the first two.
The latter are a basis since their original slopes differ. -/
theorem three_form_basis {F : Type*} [Field F] {a b c : F}
    (ab : a≠b) (ca : c≠a) (bc : b≠c) :
    ∃ l m : F, l≠0 ∧ m≠0 ∧ l*m*(b-a)≠0 ∧
      ∀ x y : F, l*(x+a*y)+m*(x+b*y)=x+c*y := by
  have ba : b-a≠0 := sub_ne_zero.mpr ab.symm
  have hn := div_ne_zero (sub_ne_zero.mpr bc) ba
  have hm := div_ne_zero (sub_ne_zero.mpr ca) ba
  refine ⟨(b-c)/(b-a),(c-a)/(b-a),hn,hm,mul_ne_zero (mul_ne_zero hn hm) ba,?_⟩
  intro x y
  field_simp [ba]
  ring

/-- The basis changes for two and three branch classes reduce the
additivity test to two linear equations on the three support arrays.
For two classes take the third array zero. -/
theorem support_normal_form {F : Type*} [CommRing F] (a b c : Array F) :
    (∀ x y : F, Additive (fun i j => x*a i j+y*b i j+(x+y)*c i j)) ↔
    Additive (fun i j => a i j+c i j) ∧ Additive (fun i j => b i j+c i j) := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0,by simpa using h 0 1⟩
  · rintro ⟨ha,hb⟩ x y i j
    linear_combination x*ha i j+y*hb i j

private theorem sum_groups (w x : Fin 3 → ℝ) (label : Fin 3 → Fin 3) :
    (∑ k, (∑ l, if label l=k then w l else 0)*x k)=∑ l, w l*x (label l) := by
  classical
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

noncomputable def frame (r : R9) (label : Cell → Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] R9 where
  toFun x i j := r i j * x (label (i,j))
  map_add' x y := by funext i j; exact mul_add _ _ _
  map_smul' c x := by funext i j; change r i j*(c*x (label (i,j)))=c*(r i j*x (label (i,j))); ring

theorem frame_injective {r : R9} (rn : ∀ i j, r i j≠0) {label : Cell → Fin 3}
    (onto : Function.Surjective label) : Function.Injective (frame r label) := by
  intro x y e
  funext k
  obtain ⟨⟨i,j⟩,h⟩ := onto k
  have v := congrFun (congrFun e i) j
  change r i j*x (label (i,j))=r i j*y (label (i,j)) at v
  exact h ▸ mul_left_cancel₀ (rn i j) v

private noncomputable def weights (u : R9) (label : Cell → Fin 3) (i j k : Fin 3) : ℝ :=
  (∑ l, if label (i,l)=k then u i l else 0) - (∑ l, if label (l,j)=k then u l j else 0)

private theorem sum_weights (u : R9) (label : Cell → Fin 3) (x : Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k, weights u label i j k * x k) =
      (∑ l, u i l * x (label (i,l))) - ∑ l, u l j * x (label (l,j)) := by
  simp only [weights,sub_mul,Finset.sum_sub_distrib,sum_groups]

private noncomputable def form (w : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ k, C (w k) * X k^3

private theorem eval_form (w x : Fin 3 → ℝ) :
    eval x (form w) = ∑ k, w k*x k^3 := by
  simp [form]

private theorem form_hom (w : Fin 3 → ℝ) : (form w).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ fun k _ => (isHomogeneous_X_pow k 3).C_mul (w k)

private theorem restrict_eq (r : R9) (label : Cell → Fin 3) (i j : Fin 3) :
    restrict (frame r label) (rcA i j) = form (weights (fun i j => r i j^3) label i j) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_restrict,eval_form,sum_weights]
  simp only [rcA,map_sub,map_sum,map_pow,eval_X,frame,LinearMap.coe_mk,AddHom.coe_mk,mul_pow]

private def normal (s : Fin 3 → ℝ) : Fin 3 → ℝ := ![s 1-s 2,s 2-s 0,s 0-s 1]

private theorem weights_parallel (s w : Fin 3 → ℝ) (sep : s 0≠s 1)
    (zero : ∑ k, w k = 0) (moment : ∑ k, w k*s k = 0) :
    ∃ c : ℝ, w = fun k => c*normal s k := by
  rw [Fin.sum_univ_three] at zero moment
  have nz : s 0-s 1≠0 := sub_ne_zero.mpr sep
  refine ⟨w 2/(s 0-s 1),?_⟩
  funext k
  fin_cases k <;> simp [normal] <;> field_simp [nz]
  · linear_combination moment-s 1*zero
  · linear_combination s 0*zero-moment

/-- The diagonal cubic equation is a common factor of all restricted
row-minus-column equations. Equal slopes in two labels are allowed. -/
theorem grouped_containment (r : R9) (label : Cell → Fin 3) (s : Fin 3 → ℝ)
    (sep : s 0≠s 1) (base : Magic (fun i j => r i j^3))
    (dir : Magic (scaled (fun i j => r i j^3) label s)) :
    Contained (frame r label) (form (normal s)) := by
  intro i j
  let u : R9 := fun i j => r i j^3
  let w := weights u label i j
  have z : ∑ k, w k = 0 := by
    have eq := sum_weights u label (fun _ => 1) i j
    exact (by simpa only [w,mul_one] using eq : ∑ k, w k = (∑ l, u i l)-(∑ l, u l j)).trans
      (sub_eq_zero.mpr (base i j))
  have m : ∑ k, w k*s k = 0 := by
    have eq := sum_weights u label s i j
    exact eq.trans (sub_eq_zero.mpr (dir i j))
  obtain ⟨c,hc⟩ := weights_parallel s w sep z m
  rw [restrict_eq,show weights (fun i j => r i j^3) label i j=w from rfl,hc]
  apply Ideal.mem_span_singleton.mpr
  refine ⟨C c,?_⟩
  simp only [form,map_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Every label is used, so this is a real projective plane even when
a single zero class was split between two labels. -/
theorem no_positive_grouped (r : R9) (label : Cell → Fin 3) (s : Fin 3 → ℝ)
    (onto : Function.Surjective label) (sep : s 0≠s 1)
    (base : Magic (fun i j => r i j^3)) (dir : Magic (scaled (fun i j => r i j^3) label s))
    (pos : ∀ i j, 0<r i j) (distinct : Function.Injective2 r) : False := by
  refine no_plane_curve (frame r label) (frame_injective (fun i j => (pos i j).ne') onto)
    (form (normal s)) (form_hom _) (grouped_containment r label s sep base dir)
    (fun _ => 1) ?_ ?_ ?_
  · rw [eval_form,Fin.sum_univ_three]
    simp [normal]
  · intro i j
    simpa [frame] using pos i j
  · have eq : frame r label (fun _ => 1) = r := by funext i j; exact mul_one _
    rwa [eq]

/-- At most three values of a nonconstant slope function can be labeled
surjectively by three labels on nine cells. For two values, split one class. -/
theorem three_labels {F : Type*} [DecidableEq F] (s : Cell → F)
    (sep : ∃ a b, s a≠s b) (small : (Finset.univ.image s).card≤3) :
    ∃ (label : Cell → Fin 3) (t : Fin 3 → F),
      Function.Surjective label ∧ t 0≠t 1 ∧ ∀ e, s e=t (label e) := by
  classical
  obtain ⟨a,b,ab⟩ := sep
  by_cases three : ∃ c, s c≠s a ∧ s c≠s b
  · obtain ⟨c,ca,cb⟩ := three
    let L : Cell → Fin 3 := fun e => if s e=s a then 0 else if s e=s b then 1 else 2
    have cover : {s a,s b,s c} = Finset.univ.image s := by
      apply Finset.eq_of_subset_of_card_le
      · intro t h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> exact Finset.mem_image_of_mem s (Finset.mem_univ _)
      · simpa [ab,Ne.symm ab,ca,Ne.symm ca,cb,Ne.symm cb] using small
    refine ⟨L,![s a,s b,s c],?_,ab,?_⟩
    · intro k
      fin_cases k
      · exact ⟨a,by simp [L]⟩
      · exact ⟨b,by simp [L,Ne.symm ab]⟩
      · exact ⟨c,by simp [L,ca,cb]⟩
    · intro e
      have h : s e ∈ ({s a,s b,s c} : Finset F) := by rw [cover]; exact Finset.mem_image_of_mem s (Finset.mem_univ e)
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h|h
      · simp [L,h]
      · simp [L,h,Ne.symm ab]
      · simp [L,h,ca,cb]
  · have two (e : Cell) : s e=s a ∨ s e=s b := by
      by_cases h : s e=s a
      · exact Or.inl h
      · exact Or.inr (by by_contra hb; exact three ⟨e,h,hb⟩)
    have pick : ∃ c : Cell, c≠a ∧ c≠b := by
      by_contra h
      have sub : (Finset.univ : Finset Cell) ⊆ {a,b} := by
        intro e _
        by_cases ea : e=a
        · simp [ea]
        · have eb : e=b := by by_contra eb; exact h ⟨e,ea,eb⟩
          simp [eb]
      have d := Finset.card_le_card sub
      have e : ({a,b} : Finset Cell).card≤2 := Finset.card_insert_le _ _
      have f : (Finset.univ : Finset Cell).card=9 := by decide
      omega
    obtain ⟨c,ca,cb⟩ := pick
    let L : Cell → Fin 3 := fun e => if e=c then 2 else if s e=s a then 0 else 1
    refine ⟨L,![s a,s b,s c],?_,ab,?_⟩
    · intro k
      fin_cases k
      · exact ⟨a,by simp [L,Ne.symm ca]⟩
      · exact ⟨b,by simp [L,Ne.symm cb,Ne.symm ab]⟩
      · exact ⟨c,by simp [L]⟩
    · intro e
      by_cases h : e=c
      · subst e; simp [L]
      · rcases two e with ea|eb
        · simp [L,h,ea]
        · simp [L,h,eb,Ne.symm ab]

private theorem complex_projection (t : Fin 3 → ℂ) (sep : t 0≠t 1) :
    ∃ f : ℂ →ₗ[ℝ] ℝ, f (t 0)≠f (t 1) := by
  by_cases h : (t 0).re=(t 1).re
  · exact ⟨Complex.imCLM.toLinearMap,fun e => sep (Complex.ext h e)⟩
  · exact ⟨Complex.reCLM.toLinearMap,h⟩

/-- Every value line through a positive distinct real root square has at
least four directions, even when the value line is taken over `ℂ`. -/
theorem no_small_value_line (r : R9) (v : Array ℂ)
    (base : Additive (fun i j => r i j^3)) (dir : Additive v)
    (pos : ∀ i j, 0<r i j) (distinct : Function.Injective2 r)
    (sep : ∃ a b : Cell, v a.1 a.2/(r a.1 a.2:ℂ)^3 ≠ v b.1 b.2/(r b.1 b.2:ℂ)^3)
    (small : (Finset.univ.image (fun e : Cell => v e.1 e.2/(r e.1 e.2:ℂ)^3)).card≤3) : False := by
  classical
  obtain ⟨label,t,onto,apart,slopes⟩ := three_labels _ sep small
  obtain ⟨f,hn⟩ := complex_projection t apart
  have eq (i j : Fin 3) : r i j^3*f (t (label (i,j))) = f (v i j) := by
    have dn : (r i j:ℂ)^3≠0 := pow_ne_zero _ (by exact_mod_cast (pos i j).ne')
    have ht := ((div_eq_iff dn).mp (slopes (i,j))).symm
    rw [mul_comm] at ht
    rw [← ht]
    change r i j^3*f (t (label (i,j)))=f ((r i j:ℂ)^3 * t (label (i,j)))
    rw [← Complex.ofReal_pow]
    exact (f.map_smul (r i j^3) _).symm
  let w : R9 := fun i j => f (v i j)
  have wAdd : Additive w := by
    intro i j
    simpa only [w,map_add] using congrArg f (dir i j)
  have scaledEq : scaled (fun i j => (square r i j)^3) (label ∘ cell) (fun k => f (t k)) =
      square w := by
    funext i j
    exact eq (cell (i,j)).1 (cell (i,j)).2
  have d : Function.Injective2 (square r) := by
    intro i j k l e
    have h := distinct e
    have h' := cell.injective (Prod.ext h.1 h.2)
    exact Prod.mk.inj h'
  exact no_positive_grouped (square r) (label ∘ cell) (fun k => f (t k))
    (onto.comp cell.surjective) hn (additive_magic base)
    (by rw [scaledEq]; exact additive_magic wAdd) (fun i j => pos _ _) d

/-- On a genuine complex line through a physical point, the nine
restrictions have at least four distinct projective zeros. -/
theorem physical_value_line_four (r : R9) (v : Array ℂ)
    (base : Additive (fun i j => r i j^3)) (dir : Additive v)
    (pos : ∀ i j, 0<r i j) (distinct : Function.Injective2 r)
    (line : ∀ t : ℂ, v≠fun i j => t*(r i j:ℂ)^3) :
    4≤(Finset.univ.image (fun e : Cell => v e.1 e.2/(r e.1 e.2:ℂ)^3)).card := by
  classical
  by_contra! h
  have sep : ∃ a b : Cell, v a.1 a.2/(r a.1 a.2:ℂ)^3 ≠ v b.1 b.2/(r b.1 b.2:ℂ)^3 := by
    by_contra hs
    let t := v 0 0/(r 0 0:ℂ)^3
    have nz (i j : Fin 3) : (r i j:ℂ)^3≠0 := pow_ne_zero _ (by exact_mod_cast (pos i j).ne')
    apply line t
    apply one_class nz
    intro i j
    by_contra hn
    exact hs ⟨(i,j),(0,0),hn⟩
  exact no_small_value_line r v base dir pos distinct sep (by omega)

/-- Over a genus-zero image, private simple zeros make the degree
`3^(d-1)` and Riemann--Hurwitz gives exactly this branch table. -/
theorem line_genus_table (d g : ℕ) (hd : 2≤d)
    (RH : (g:ℤ)-1=(3:ℤ)^(d-2)*((d:ℤ)-3)) :
    (d=2 ∧ g=0) ∨ (d=3 ∧ g=1) ∨ (4≤d ∧ 4≤g) := by
  by_cases two : d=2
  · subst d; norm_num at RH; omega
  by_cases three : d=3
  · subst d; norm_num at RH; omega
  have four : 4≤d := by omega
  have e : (3:ℤ)≤3^(d-2) := calc
    (3:ℤ) = 3^1 := by norm_num
    _ ≤ 3^(d-2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have diff : (1:ℤ)≤(d:ℤ)-3 := by omega
  have prod := mul_le_mul e diff (by norm_num : (0:ℤ)≤1) (by positivity : 0≤(3:ℤ)^(d-2))
  right; right
  exact ⟨four,by omega⟩

/-- The order of a projective ratio is a difference of orders. When
one section is a unit the branch test is independent of the pivot. -/
theorem branch_iff {ord : Cell → ℕ} (unit : ∃ e, ord e=0) (pivot : Cell) :
    (∃ e, ((ord e:ℤ)-(ord pivot:ℤ))%3≠0) ↔ ∃ e, ord e%3≠0 := by
  obtain ⟨u,hu⟩ := unit
  constructor
  · rintro ⟨e,he⟩
    by_cases h : ord e%3=0
    · refine ⟨pivot,?_⟩
      omega
    · exact ⟨e,h⟩
  · rintro ⟨e,he⟩
    by_cases h : ord pivot%3=0
    · refine ⟨e,?_⟩
      omega
    · refine ⟨u,?_⟩
      omega

/-- Numerical test on a normalized curve that meets the arrangement
complement. Each branch point contributes `2*degree/3` in RH. -/
theorem low_genus_image (b gBase g degree : ℕ) (hn : 0<degree) (low : g≤1)
    (RH : 3*(2*(g:ℤ)-2)=(degree:ℤ)*(6*(gBase:ℤ)-6+2*b)) :
    (gBase=0 ∧ b≤3) ∨ (gBase=1 ∧ b=0) := by
  have dpos : 0<(degree:ℤ) := by exact_mod_cast hn
  have rhs : 6*(gBase:ℤ)-6+2*b≤0 := by
    by_contra! h
    have p := mul_pos dpos h
    omega
  omega


/-- A low-genus lift of a conic with three branch points and Kummer
rank at most two can only have root degree six once the plane case
is excluded. The degree equality is the hyperplane pullback formula. -/
theorem conic_three_branch (g r rootDegree : ℕ) (rk : 1≤r ∧ r≤2)
    (RH : 3*(2*(g:ℤ)-2)=0) (deg : 2*3^r=3*rootDegree)
    (outsidePlane : rootDegree≠2) : g=1 ∧ r=2 ∧ rootDegree=6 := by
  have g1 : g=1 := by omega
  have rr : r=1 ∨ r=2 := by omega
  rcases rr with rfl|rfl <;> norm_num at deg ⊢ <;> omega

end OMA.SemiMagicCubes.WholeSquareArrangementLines

open OMA.SemiMagicCubes.WholeSquareArrangementLines
#print axioms additive_magic
#print axioms common_zero_iff
#print axioms directions_of_additive
#print axioms one_class
#print axioms three_form_basis
#print axioms support_normal_form
#print axioms frame_injective
#print axioms grouped_containment
#print axioms no_positive_grouped
#print axioms three_labels
#print axioms no_small_value_line
#print axioms physical_value_line_four
#print axioms line_genus_table
#print axioms branch_iff
#print axioms low_genus_image
#print axioms conic_three_branch
