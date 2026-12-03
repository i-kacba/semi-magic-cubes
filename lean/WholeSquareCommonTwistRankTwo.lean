import WholeSquareCommonTwistProjection
import WholeSquareTieAnomalous

/-! Tangents, elliptic direction dimensions and the branch collision at
a shared flex on the two elliptic quotients of a profile curve. -/
namespace OMA.SemiMagicCubes.WholeSquareCommonTwistRankTwo

open WholeSquareCommonTwistProjection (columns)
open WholeSquareTieAnomalous (anomaly)

theorem index_four {d h : ℕ} (a : anomaly 6 4 d h) (galois : 2*d≤h) :
    d=1 ∧ h=2 := by unfold anomaly at a; omega

variable {K : Type*} [Field K]

/-- At a physical point the column tangent reads have the form λ times a
rational invertible matrix applied to the row tangents. Use that matrix to
identify the two three-spaces. Distinct scalar graphs are disjoint. -/
theorem graph_disjoint (p q : K) (ne : p≠q) (u : Fin 3 → K)
    (eq : ∀ i,p*u i=q*u i) : u=0 := by
  funext i
  exact (mul_eq_zero.mp (show (p-q)*u i=0 by linear_combination eq i)).resolve_left (sub_ne_zero.mpr ne)

theorem tangent_dimension {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H U V' : Submodule K V) (u : U≤H) (v : V'≤H) (separate : Disjoint U V') {d : ℕ}
    (du : d≤Module.finrank K U) (dv : d≤Module.finrank K V') : 2*d≤Module.finrank K H := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U V'
  rw [separate.eq_bot] at eq
  have le := Submodule.finrank_mono (sup_le u v)
  simp only [finrank_bot,add_zero] at eq
  omega

/-- A third line in the third scalar graph lying in the span of the first
two forces their row vectors to be proportional. -/
theorem graph_proportional {p q r a b : K} (qr : q≠r) (bn : b≠0)
    (u v w : Fin 3 → K) (rows : ∀ i,w i=a*u i+b*v i)
    (cols : ∀ i,r*w i=a*(p*u i)+b*(q*v i)) :
    ∀ i,v i=(a*(r-p)/(b*(q-r)))*u i := by
  intro i
  have n := mul_ne_zero bn (sub_ne_zero.mpr qr)
  field_simp [n]
  linear_combination r*rows i-cols i

/-- Two distinct graph vectors with the same row direction span the two
pure axial vectors. This is the split abelian surface tangent. -/
theorem split_axes {p q : K} (ne : p≠q) (a : K) :
    (-q/(p-q))*a+(p/(p-q))*a=a ∧
    (-q/(p-q))*(p*a)+(p/(p-q))*(q*a)=0 ∧
    (1/(p-q))*a-(1/(p-q))*a=0 ∧
    (1/(p-q))*(p*a)-(1/(p-q))*(q*a)=a := by
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [sub_ne_zero.mpr ne] <;> ring

/-- A projective root and its complement have different order pairs at
the three branch values (zero, infinity, one respectively). -/
def flexOrders : Fin 3 → ZMod 3 × ZMod 3 := ![(1,0),(-1,-1),(0,1)]

theorem order_pair_identifies : Function.Injective flexOrders := by decide +kernel

/-- Distinct local leading coefficients give the middle column reading
(x-y)/(x-z) a finite value different from zero and one. The same
calculation applies to common poles, using their Laurent coefficients. -/
theorem shared_flex {a b c : K} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    a-c≠0 ∧ (a-b)/(a-c)≠0 ∧ (a-b)/(a-c)≠1 := by
  have n := sub_ne_zero.mpr ac
  refine ⟨n,div_ne_zero (sub_ne_zero.mpr ab) n,?_⟩
  intro one
  exact bc (by simpa using sub_right_inj.mp ((div_eq_one_iff_eq n).mp one))

theorem leading_deck {a b z : K} (zz : z^2+z+1=0) (e : a^3=b^3) :
    a=b ∨ a=z*b ∨ a=z^2*b := by
  have z3 : z^3=1 := by linear_combination (z-1)*zz
  have eq : (a-b)*(a-z*b)*(a-z^2*b)=0 := by
    calc _ = (a-b)*(a^2+a*b+b^2) := by
               rw [mul_assoc]
               apply congrArg ((a-b)*·)
               linear_combination -(a*b)*zz+(b^2)*z3
         _ = 0 := by linear_combination e
  rcases mul_eq_zero.mp eq with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

open Filter Topology
/-- Removing the common leading power is valid for zeros and poles. -/
theorem middle_limit {I : Type*} {L : Filter I} {x y z u : I → ℂ} {a b c : ℂ}
    (hx : Tendsto x L (𝓝 a)) (hy : Tendsto y L (𝓝 b)) (hz : Tendsto z L (𝓝 c))
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (formula : u =ᶠ[L] (fun i => (x i-y i)/(x i-z i))) :
    Tendsto u L (𝓝 ((a-b)/(a-c))) ∧ (a-b)/(a-c)≠0 ∧ (a-b)/(a-c)≠1 := by
  have flex := shared_flex ab ac bc
  exact ⟨((hx.sub hy).div (hx.sub hz) flex.1).congr' formula.symm,flex.2⟩

/-- If the two size-three branch divisors differ, the union of the
relative-class branch points and the rooted branch points has size at
least four, including the case of two shared flexes. -/
theorem joint_branch_budget {α : Type*} [DecidableEq α] (H V P : Finset α)
    (hH : H.card=3) (hV : V.card=3) (ne : H≠V)
    (relative : (H \ V) ∪ (V \ H) ⊆ P) (roots : H ∩ V ⊆ P) : 4≤P.card := by
  have sub : H ∪ V ⊆ P := by
    intro x hx
    by_cases h : x∈H
    · by_cases v : x∈V
      · exact roots (Finset.mem_inter.mpr ⟨h,v⟩)
      · exact relative (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,v⟩))
    · exact relative (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left h,h⟩))
  have larger : 3<(H ∪ V).card := by
    by_contra! h
    have eqH := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁:=H) (s₂:=V)) (h.trans hH.ge)
    have eqV := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁:=H) (s₂:=V)) (h.trans hV.ge)
    exact ne (eqH.trans eqV.symm)
  exact larger.trans_le (Finset.card_le_card sub)

theorem kummer_genus {g N b : ℕ} (positive : 0<N) (budget : 4≤b)
    (rh : 6*g+6*N=6+2*N*b) : 2≤g := by
  have low := Nat.mul_le_mul_left (2*N) budget
  omega

/-- Faltings transfer on a fixed split base. H and V are the branch
triples, P the branch set of the simultaneous rooted relative-class cover.
Each smooth component is treated over its fixed field of definition. -/
theorem finite_split_curve {α Point Profile : Type*} [DecidableEq α]
    (H V P : Finset α) (hH : H.card=3) (hV : V.card=3) (ne : H≠V)
    (rel : (H \ V) ∪ (V \ H) ⊆ P) (roots : H ∩ V ⊆ P)
    {g N : ℕ} (pos : 0<N) (rh : 6*g+6*N=6+2*N*P.card)
    (rational : Set Point) (Faltings : 2≤g → rational.Finite)
    (read : Point → Profile) {profiles : Set Profile} (lift : profiles ⊆ read '' rational) :
    profiles.Finite := by
  have genus := kummer_genus pos (joint_branch_budget H V P hH hV ne rel roots) rh
  exact ((Faltings genus).image read).subset lift

/-- A row pair held fixed allows the other row to move. The induced pair
of column functions has a common limiting value zero or one at collision. -/
theorem two_row_limits {x y z : ℚ} (xy : y<x) (yz : z<y) (zp : 0<z) (x1 : x<1) :
    columns y y z=0 ∧ columns x x z=0 ∧ columns x y y=fun _ => 1 := by
  have xn := (sub_pos.mpr xy).ne'
  have y1 := (sub_pos.mpr (xy.trans x1)).ne'
  have yn := (zp.trans yz).ne'
  constructor
  · funext i; fin_cases i <;> simp [columns]
  constructor <;> funext i <;> fin_cases i <;> simp [columns,xn,y1,yn]

/-- A scalar of order three with no fixed tangent has no map to a constant
tangent in characteristic zero that intertwines it with the identity. -/
theorem no_constant_map {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {z : K} (zn : z≠1) (f : V →ₗ[K] W)
    (equivariance : ∀ v, f (z • v)=f v) : f=0 := by
  ext v
  have h : (z-1) • f v=0 := by
    rw [sub_smul,one_smul,←map_smul,equivariance,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr zn)

#print axioms tangent_dimension
#print axioms leading_deck
#print axioms middle_limit
#print axioms finite_split_curve
#print axioms index_four
#print axioms graph_disjoint
#print axioms graph_proportional
#print axioms split_axes
#print axioms order_pair_identifies
#print axioms shared_flex
#print axioms joint_branch_budget
#print axioms kummer_genus
#print axioms two_row_limits
#print axioms no_constant_map
end OMA.SemiMagicCubes.WholeSquareCommonTwistRankTwo
