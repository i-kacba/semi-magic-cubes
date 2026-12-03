import WholeSquareSixReadTies

/-! A stationary coordinate on either split elliptic direction forces an
affine relation on the other elliptic line. -/
namespace OMA.SemiMagicCubes.WholeSquareSixReadSplit
open WholeSquareCommonTwistProjection (columns)

def chart (i : Fin 3) (t : ℚ) : ℚ := ![1/(1-t),t,1/t] i

theorem affine_reads {x y z : ℚ} (xy : y<x) (yz : z<y) (zp : 0<z) (x1 : x<1)
    (i : Fin 3) :
    chart i y = (1-columns x y z i)*chart i x + columns x y z i*chart i z := by
  have xz := (sub_pos.mpr (yz.trans xy)).ne'
  have xn := (zp.trans (yz.trans xy)).ne'
  have yn := (zp.trans yz).ne'
  have y1 := (sub_pos.mpr (xy.trans x1)).ne'
  have z1 := (sub_pos.mpr (yz.trans (xy.trans x1))).ne'
  fin_cases i <;> dsimp [columns,chart] <;> field_simp [xz,xn,yn,zp.ne',y1,z1,(sub_pos.mpr x1).ne'] <;> ring

/-- Two other proper kernel intersections cannot cover a maximal pole fibre. -/
theorem shared_pole_fibre {α : Type*} [DecidableEq α] (M A B : Finset α)
    (pos : 0<M.card) (cover : M⊆A∪B)
    (left : A=M ∨ 3*(M∩A).card≤M.card)
    (right : B=M ∨ 3*(M∩B).card≤M.card) : A=M ∨ B=M := by
  rcases left with h|h
  · exact Or.inl h
  rcases right with k|k
  · exact Or.inr k
  have sub : M ⊆ M∩A ∪ (M∩B) := by
    intro x hx
    rcases Finset.mem_union.mp (cover hx) with ha|hb
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hb⟩)
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem no_three_orbit {x y z t : ℚ} (xy : y<x) (yz : z<y)
    (a : x=t ∨ x=1-t) (b : y=t ∨ y=1-t) (c : z=t ∨ z=1-t) : False := by
  rcases a with h|h <;> rcases b with k|k <;> rcases c with l|l <;> linarith

/-- An affine identity in the branch chart between two complementary
moving reads is possible only in the middle chart. The three samples
are evaluations of a rational function identity, not specializations
required of the physical point. -/
theorem complementary_chart (i : Fin 3) {a b : ℚ}
    (eq : ∀ t : ℚ, 0<t → t<1 → chart i (1-t)=a*chart i t+b) : i=1 := by
  have p := eq (1/2) (by norm_num) (by norm_num)
  have q := eq (1/3) (by norm_num) (by norm_num)
  have r := eq (1/4) (by norm_num) (by norm_num)
  fin_cases i <;> norm_num [chart] at p q r ⊢ <;> linarith

theorem stationary_middles {r c t s : ℚ} (ne : t≠s)
    (eq : c=(1-r)*t+r*(1-t)) (eq' : c=(1-r)*s+r*(1-s)) : r=1/2 ∧ c=1/2 := by
  have h : (1-2*r)*(t-s)=0 := by linear_combination eq'-eq
  have hh := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne)
  have half : r=1/2 := by linarith
  refine ⟨half,?_⟩
  rw [half] at eq
  linarith only [eq]

/-- Passing to the torsion-free CM rational vector space, two entire
triples lying on torsion translates of lines span at most a plane. -/
theorem split_rank_bound {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p q : V) (R C : Set V)
    (row : R⊆Submodule.span K {p}) (col : C⊆Submodule.span K {q}) :
    Submodule.span K (R∪C) ≤ Submodule.span K {p,q} := by
  apply Submodule.span_le.mpr
  apply Set.union_subset
  · exact row.trans (Submodule.span_mono (by simp))
  · exact col.trans (Submodule.span_mono (by simp))

/-- A connected elementary cubic cover with at most two branch places
on a rational base is trivial or cyclic with two branch places. The
relative-class cubic then has six simple branch places upstairs. -/
theorem rooted_rational_curve {g N b : ℕ} (pos : 0<N) (small : b≤2)
    (rh : 6*g+6*N=6+2*N*b) (ram : 0<b → 3∣N) :
    g=0 ∧ ((b=0 ∧ N=1) ∨ (b=2 ∧ N=3)) ∧ N*(6-2*b)=6 := by
  interval_cases b <;> simp_all <;> omega

#print axioms rooted_rational_curve
#print axioms affine_reads
#print axioms shared_pole_fibre
#print axioms no_three_orbit
#print axioms complementary_chart
#print axioms stationary_middles
#print axioms split_rank_bound
end OMA.SemiMagicCubes.WholeSquareSixReadSplit
