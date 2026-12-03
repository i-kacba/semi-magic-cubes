import WholeSquareFourBranchParameter
import WholeSquareTwoRectangleLines

/-! A single level or shifted cubic class for two arbitrarily chosen oriented rectangles. -/
namespace OMA.SemiMagicCubes.WholeSquareAnyRectangleProduct
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquarePairedRectangleMenus
open WholeSquareCornerComplementProduct (level pairs mark marked)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness no_multiple_root shift_finiteness)
open WholeSquareFourBranchParameter (shifted balanced relation values values_finite)

abbrev Chart := Perm × Perm
def value (g : Grid ℤ) (c : Chart) := crossRatio g c.1 c.2 1
def omitted (c : Chart) := (c.1 2, c.2 2)

theorem rectangle_regular {g : Grid ℤ} (hg : g∈candidates) (o : Chart) :
    0<value g o ∧ value g o≠1 := by
  let a : ℚ := g (o.1 0) (o.2 0)
  let b : ℚ := g (o.1 0) (o.2 1)
  let c : ℚ := g (o.1 1) (o.2 0)
  let d : ℚ := g (o.1 1) (o.2 1)
  change 0<a*d/(b*c) ∧ a*d/(b*c)≠1
  have pos (i j : Fin 3) : (0:ℚ)<g i j := by exact_mod_cast hg.1.2.1 i j
  have bp : 0<b := pos _ _
  have cp : 0<c := pos _ _
  refine ⟨div_pos (mul_pos (pos _ _) (pos _ _)) (mul_pos bp cp),?_⟩
  have step (i j : Fin 3) :
      (g i j:ℚ)^3+(g 0 0:ℚ)^3=(g i 0:ℚ)^3+(g 0 j:ℚ)^3 := by
    exact_mod_cast hg.1.2.2.2.2 i j
  have eq : d^3+a^3=c^3+b^3 := by
    dsimp [a,b,c,d]
    linear_combination step (o.1 1) (o.2 1) + step (o.1 0) (o.2 0) -
      step (o.1 1) (o.2 0) - step (o.1 0) (o.2 1)
  have ba : b≠a := by
    intro h
    dsimp [a,b] at h
    have e : g (o.1 0) (o.2 1)=g (o.1 0) (o.2 0) := by exact_mod_cast h
    exact (by decide : (1:Fin 3)≠0) (o.2.injective ((hg.1.2.2.1 _).injective e))
  have ca : c≠a := by
    intro h
    dsimp [a,c] at h
    have e : g (o.1 1) (o.2 0)=g (o.1 0) (o.2 0) := by exact_mod_cast h
    exact (by decide : (1:Fin 3)≠0) (o.1.injective ((hg.1.2.2.2.1 _).injective e))
  intro e
  have eq' : a*d=b*c := by simpa using (div_eq_iff (mul_pos bp cp).ne').mp e
  have det := WholeSquareCanonicalFibres.rectangle_det eq
  rw [eq',sub_self] at det
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  exact (mul_ne_zero (sub_ne_zero.mpr (inj.ne ba)) (sub_ne_zero.mpr (inj.ne ca))) det.symm

theorem level_ne_one {u v : ℚ} (un : u≠0) (vn : v≠0) : level u v≠1 := by
  intro eq
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) u v (u*v) un vn (mul_ne_zero un vn)
  unfold level at eq
  linear_combination -eq

theorem regular_pairs (F : SmoothSexticFiniteness) {Q : ℚ} (qn : Q≠0) (qo : Q≠1) :
    (pairs Q).Finite := by
  have disc : (4*Q-2)^2≠4*(1:ℚ) := by
    intro h
    apply (mul_ne_zero qn (sub_ne_zero.mpr qo))
    linear_combination h/16
  have fs := F (4*Q-2) 1 (no_multiple_root (by norm_num) (by exact_mod_cast disc))
  apply Set.Finite.of_injOn (f:=mark) (ht:=fs)
  · intro p hp
    exact marked hp.2.1.ne' hp.2.2
  · rintro ⟨u,v⟩ hu ⟨a,b⟩ ha eq
    obtain ⟨t,s⟩ := Prod.mk.inj eq
    change u/v=a/b at t
    change 2*u^3-((u/v)^3+1)=2*a^3-((a/b)^3+1) at s
    rw [t] at s
    have ua : u=a := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      (by linarith only [s])
    subst a
    have p : u≠0 := hu.1.ne'
    have a1 := (div_mul_cancel₀ u hu.2.1.ne')
    have b1 := (div_mul_cancel₀ u ha.2.1.ne')
    rw [←t] at b1
    have vb : v=b := mul_left_cancel₀ (div_ne_zero p hu.2.1.ne') (a1.trans b1.symm)
    rw [vb]

def hit (S : Set ℚ) (g : Grid ℤ) : Prop :=
  ∃ o p : Chart, omitted o≠omitted p ∧ level (value g o) (value g p)∈S

theorem finite_levels (F : SmoothSexticFiniteness) {S : Set ℚ} (fs : S.Finite) :
    {g∈candidates | hit S g}.Finite := by
  let P := ⋃ q ∈ S ∩ {q : ℚ | q≠0 ∧ q≠1}, pairs q
  have fp : P.Finite := (fs.subset Set.inter_subset_left).biUnion fun q h =>
    regular_pairs F h.2.1 h.2.2
  let V := Prod.fst '' P ∪ Prod.snd '' P
  have fv : V.Finite := (fp.image Prod.fst).union (fp.image Prod.snd)
  let T := V ∪ (fun x : ℚ => x⁻¹) '' V
  have ft : T.Finite := fv.union (fv.image _)
  apply (WholeSquareTwoRectangleLines.finite_two_distinct (WholeSquareScoreSexticLift.rectangle_finite F)
    (shift_finiteness F) ft).subset
  rintro g ⟨hg,o,p,ne,hs⟩
  obtain ⟨up,uo⟩ := rectangle_regular hg o
  obtain ⟨vp,vo⟩ := rectangle_regular hg p
  let u := value g o
  let v := value g p
  have nr {z : ℚ} (h : z≠1) : 1-z^3≠0 := by
    intro e
    apply h
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    simp only [one_pow]
    linarith only [e]
  have point : (u,v)∈P := Set.mem_iUnion₂.mpr ⟨level u v,
    ⟨hs,mul_ne_zero (nr uo) (nr vo),level_ne_one up.ne' vp.ne'⟩,up,vp,rfl⟩
  have rect (c : Chart) (mem : value g c∈V) : rectangleIn T g (omitted c).1 (omitted c).2 := by
    refine ⟨c.1,c.2,rfl,rfl,?_⟩
    obtain ⟨pos,neq⟩ := rectangle_regular hg c
    rcases lt_or_gt_of_ne neq with h|h
    · exact ⟨_,⟨Or.inl mem,pos,h⟩,Or.inl rfl⟩
    · exact ⟨_,⟨Or.inr ⟨_,mem,rfl⟩,inv_pos.mpr pos,inv_lt_one_of_one_lt₀ h⟩,Or.inr rfl⟩
  exact ⟨hg,omitted o,omitted p,ne,rect o (Or.inl ⟨_,point,rfl⟩),
    rect p (Or.inr ⟨_,point,rfl⟩)⟩

/-- All rational levels, including the zeros and poles of the shifted expression
(the totalized rational division takes value zero at a pole). -/
theorem shifted_all (F : SmoothSexticFiniteness) {d : ℚ} (dn : d≠0) :
    {q : ℚ | ∃ w : ℚ, shifted q=d*w^3}.Finite := by
  let V := values 2 1 (-1) d
  have fv : V.Finite := values_finite F (k:=3) (by norm_num) dn (by norm_num) (by norm_num)
  apply (((fv.image (fun r : ℚ => 3*r-1)).insert (-4)).insert 5).subset
  rintro q ⟨w,eq⟩
  let r := (1+q)/3
  have recover : 3*r-1=q := by dsimp [r]; ring
  by_cases hn : (1+r)*(2-r)=0
  · rcases mul_eq_zero.mp hn with hz|hz
    · right; left; linarith only [hz,recover]
    · left; linarith only [hz,recover]
  change r*(1-r)/((1+r)*(2-r))=d*w^3 at eq
  have h := (div_eq_iff hn).mp eq
  right; right
  refine ⟨r,⟨w,?_,?_⟩,recover⟩
  · unfold relation
    linear_combination h
  · intro z
    have one : d*w^3=1 := by linarith only [z]
    rw [one,one_mul] at h
    linarith only [h]

def classLevels (D : Set ℚ) : Set ℚ := {q | ∃ d ∈ D, d≠0 ∧ ∃ w : ℚ, shifted q=d*w^3}

theorem finite_iff_one_class (F : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ D : Set ℚ, D.Finite ∧ ∀ g∈candidates, hit (classLevels D) g := by
  constructor
  · intro finite
    let o : Chart := (1,1)
    let p : Chart := (Equiv.swap 1 2,Equiv.swap 1 2)
    let k (g : Grid ℤ) := shifted (level (value g o) (value g p))
    refine ⟨insert 1 (k '' candidates),(finite.image _).insert _,?_⟩
    intro g hg
    refine ⟨o,p,by decide,?_⟩
    by_cases zero : k g=0
    · exact ⟨1,Set.mem_insert _ _,one_ne_zero,0,by simpa [k] using zero⟩
    · exact ⟨k g,Set.mem_insert_of_mem _ ⟨g,hg,rfl⟩,zero,1,by simp [k]⟩
  · rintro ⟨D,fd,hitD⟩
    have fl : (classLevels D).Finite := by
      apply ((fd.subset Set.inter_subset_left : (D ∩ {d : ℚ | d≠0}).Finite).biUnion
        fun d hd => shifted_all F hd.2).subset
      rintro q ⟨d,hd,dn,w,e⟩
      exact Set.mem_iUnion₂.mpr ⟨d,⟨hd,dn⟩,w,e⟩
    exact (finite_levels F fl).subset (fun g hg => ⟨hg,hitD g hg⟩)

/-- The affine intercept for two pivots sharing the missing arm uses only the
two rectangle ratios and is independent of the missing arm. -/
theorem intercept {a b s t : ℚ} (an : a≠0) (bs : b+s≠0) (bt : b+t≠0) :
    (1-b/a)^2*(s*t/((b+s)*(b+t))) =
      (1-b*(a+s)/(a*(b+s)))*(1-b*(a+t)/(a*(b+t))) := by
  field_simp [an,bs,bt]
  ring

#print axioms rectangle_regular
#print axioms level_ne_one
#print axioms regular_pairs
#print axioms finite_levels
#print axioms shifted_all
#print axioms finite_iff_one_class
#print axioms intercept
end OMA.SemiMagicCubes.WholeSquareAnyRectangleProduct
