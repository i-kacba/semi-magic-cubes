import WholeSquareIdentityHesse
import WholeSquareShiftFinitenessBridge
import WholeSquareCrossedTaxicab
import WholeSquareCyclicGrowth
import CubeProgressions

/-! Two successive smooth sextics from a single ratio of opposite scores. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreSumRatio
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareIdentityHesse
open WholeSquareShiftFinitenessBridge (points SmoothSexticFiniteness no_multiple_root)
open WholeSquareCyclicGrowth (a x y z)
open WholeSquareProjectiveUniform (normalize)
open WholeSquareTwistMenuDescent (evenP oddP)

def weight (t : ℚ) := t^3*(1+t^3)
def parameterOf (g : Grid ℤ) := weight (oddKey g).2.1 / weight (oddKey g).2.2

def firstPairs (r : ℚ) : Set Pair := {p | 1<p.1 ∧ p.1<p.2 ∧ weight p.1=r*weight p.2}

def firstPoint (s t : ℚ) : ℚ × ℚ := (1/t,(2*s^3+1)/t^3)

theorem first_point {r s t : ℚ} (ht : t≠0) (eq : weight s=r*weight t) :
    firstPoint s t ∈ points (4*r) (4*r) := by
  change ((2*s^3+1)/t^3)^2=(1/t)^6+(4*r)*(1/t)^3+4*r
  unfold weight at eq
  have sq : (2*s^3+1)^2=1+4*r*t^3+4*r*t^6 := by linear_combination 4*eq
  rw [div_pow,sq]
  field_simp [ht] <;> ring

theorem finite_first (F : SmoothSexticFiniteness) {r : ℚ} (pos : 0<r) (small : r<1) :
    (firstPairs r).Finite := by
  have n : 4*r≠0 := by positivity
  have disc : (4*r)^2≠4*(4*r) := by nlinarith only [mul_neg_of_pos_of_neg pos (sub_neg.mpr small)]
  have fin := F (4*r) (4*r) (no_multiple_root (by exact_mod_cast n) (by exact_mod_cast disc))
  let f (p : Pair) := firstPoint p.1 p.2
  apply Set.Finite.of_finite_image (f:=f) (fin.subset ?_)
  · rintro ⟨s,t⟩ h ⟨S,T⟩ H eq
    have ts := congrArg Prod.fst eq
    change 1/t=1/T at ts
    have same : t=T := by simpa using ts
    subst T
    have nz : t≠0 := (lt_trans (by norm_num : (0:ℚ)<1) (h.1.trans h.2.1)).ne'
    have vals := congrArg Prod.snd eq
    change (2*s^3+1)/t^3=(2*S^3+1)/t^3 at vals
    have num := (div_left_inj' (pow_ne_zero 3 nz)).mp vals
    have powers : s^3=S^3 := by linarith
    have sameS := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective powers
    simp [sameS]
  · rintro _ ⟨⟨s,t⟩,hp,rfl⟩
    exact first_point (lt_trans (by norm_num : (0:ℚ)<1) (hp.1.trans hp.2.1)).ne' hp.2.2

def completions (s t : ℚ) : Set (Pair × ℚ) := {k |
  k.1.1*k.1.2=k.2*s*t ∧ k.1.1^3+k.1.2^3=k.2^3+s^3+t^3-1}

def secondPoint (k : Pair × ℚ) := (k.2,k.1.1^3-k.1.2^3)

theorem second_point {s t : ℚ} {k : Pair × ℚ} (hk : k∈completions s t) :
    secondPoint k ∈ points (2*(s^3+t^3-1)-4*s^3*t^3) ((s^3+t^3-1)^2) := by
  rcases k with ⟨⟨u,v⟩,w⟩
  obtain ⟨hp,hs⟩ := hk
  change u*v=w*s*t at hp
  change u^3+v^3=w^3+s^3+t^3-1 at hs
  change (u^3-v^3)^2=w^6+_ *w^3+_
  have h := congrArg (fun q : ℚ => q^3) hp
  have e := congrArg (fun q : ℚ => q^2) hs
  linear_combination e-4*h

theorem second_discriminant (s t : ℚ) :
    (2*(s^3+t^3-1)-4*s^3*t^3)^2-4*(s^3+t^3-1)^2 =
    16*s^3*t^3*(s^3-1)*(t^3-1) := by ring

theorem finite_completions (F : SmoothSexticFiniteness) {s t : ℚ} (sp : 1<s) (tp : 1<t) :
    (completions s t).Finite := by
  have sm : 1<s^3 := by simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) sp
  have tm : 1<t^3 := by simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) tp
  have c : (s^3+t^3-1)^2≠0 := pow_ne_zero 2 (by linarith)
  have ss : 0<s := by linarith
  have tt : 0<t := by linarith
  have disc : (2*(s^3+t^3-1)-4*s^3*t^3)^2≠4*(s^3+t^3-1)^2 := by
    have dp := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℚ)<16) (pow_pos ss 3))
      (pow_pos tt 3)) (sub_pos.mpr sm)) (sub_pos.mpr tm)
    linarith only [second_discriminant s t,dp]
  have fin := F (2*(s^3+t^3-1)-4*s^3*t^3) ((s^3+t^3-1)^2)
    (no_multiple_root (by exact_mod_cast c) (by exact_mod_cast disc))
  apply Set.Finite.of_finite_image (f:=secondPoint) (fin.subset ?_)
  · rintro ⟨⟨u,v⟩,w⟩ h ⟨⟨U,V⟩,W⟩ H eq
    obtain ⟨rfl,diff⟩ := Prod.mk.inj (show (w,u^3-v^3)=(W,U^3-V^3) from eq)
    have hu := h.2
    have hU := H.2
    dsimp at hu hU
    have mono := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    have ueq : u=U := mono (by linarith only [hu,hU,diff])
    have veq : v=V := mono (by linarith only [hu,hU,diff])
    simp [ueq,veq]
  · rintro _ ⟨k,h,rfl⟩
    exact second_point h

theorem grid_pair {g : Grid ℤ} (hg : g∈candidates) :
    (oddKey g).2.1=(x g:ℚ)/(a g:ℚ) ∧ (oddKey g).2.2=(z g:ℚ)/(a g:ℚ) := by
  have h (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  constructor <;> dsimp [oddKey,WholeSquareProjectiveUniform.normalize,evenP,oddP,x,z,a] <;>
    push_cast <;> field_simp [h] <;> ring

theorem grid_order {g : Grid ℤ} (hg : g∈candidates) :
    1<(oddKey g).2.1 ∧ (oddKey g).2.1<(oddKey g).2.2 := by
  obtain ⟨xp,zp⟩ := grid_pair hg
  rw [xp,zp]
  obtain ⟨ap,ax,_,xb,_,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have an : (0:ℚ)<a g := by exact_mod_cast ap
  constructor
  · apply (lt_div_iff₀ an).mpr
    simpa using (show (a g : ℚ)<x g by exact_mod_cast ax)
  · exact (div_lt_div_iff_of_pos_right an).mpr (by exact_mod_cast xb.trans bz)

theorem raw_ratio {g : Grid ℤ} (hg : g∈candidates) :
    parameterOf g=(x g:ℚ)^3*((a g:ℚ)^3+(x g:ℚ)^3)/
      ((z g:ℚ)^3*((a g:ℚ)^3+(z g:ℚ)^3)) := by
  obtain ⟨px,pz⟩ := grid_pair hg
  obtain ⟨ap,ax,_,xb,_,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have pa : (0:ℚ)<a g := by exact_mod_cast ap
  have pz' : (0:ℚ)<z g := by exact_mod_cast ((ap.trans ax).trans xb).trans bz
  unfold parameterOf
  rw [px,pz]
  unfold weight
  have hz : (a g:ℚ)^3+(z g:ℚ)^3≠0 := by positivity
  field_simp [pa.ne',pz'.ne',hz]

theorem grid_parameter {g : Grid ℤ} (hg : g∈candidates) :
    0<parameterOf g ∧ parameterOf g<1 ∧
    ((oddKey g).2.1,(oddKey g).2.2)∈firstPairs (parameterOf g) := by
  obtain ⟨sp,st⟩ := grid_order hg
  let s := (oddKey g).2.1
  let t := (oddKey g).2.2
  have ps : 0<s := lt_trans (by norm_num) sp
  have pt : 0<t := ps.trans st
  have ws : 0<weight s := by unfold weight; positivity
  have wt : 0<weight t := by unfold weight; positivity
  have cube := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) st
  have lt : weight s<weight t := by
    change s^3*(1+s^3)<t^3*(1+t^3)
    have incr : 1+s^3<1+t^3 := by linarith only [cube]
    exact (mul_lt_mul_of_pos_right cube (show 0<1+s^3 by positivity)).trans
      (mul_lt_mul_of_pos_left incr (pow_pos pt 3))
  change 0<weight s/weight t ∧ weight s/weight t<1 ∧ _
  exact ⟨div_pos ws wt,(div_lt_one wt).mpr lt,sp,st,(div_mul_cancel₀ _ wt.ne').symm⟩

theorem finite_from_menu (F : SmoothSexticFiniteness) (lift : TransversalFinite)
    {R : Set ℚ} (fin : R.Finite) : {g∈candidates | parameterOf g∈R}.Finite := by
  let admissible := R ∩ Set.Ioo 0 1
  have fa : admissible.Finite := fin.subset Set.inter_subset_left
  let family (s t : ℚ) (k : Pair × ℚ) :=
    {g∈candidates | evenKey g=k.1 ∧ oddKey g=(k.2,s,t)}
  have all : (⋃ r∈admissible, ⋃ p∈firstPairs r, ⋃ k∈completions p.1 p.2, family p.1 p.2 k).Finite := by
    apply fa.biUnion
    intro r hr
    apply (finite_first F hr.2.1 hr.2.2).biUnion
    intro p hp
    apply (finite_completions F hp.1 (hp.1.trans hp.2.1)).biUnion
    intro k _
    exact lift _ _
  apply all.subset
  rintro g ⟨hg,hr⟩
  obtain ⟨rp,rs,fp⟩ := grid_parameter hg
  let q := oddKey g
  let k := (evenKey g,q.1)
  have cm : k∈completions q.2.1 q.2.2 := by
    obtain ⟨_,_,_,prod,sum⟩ := key_equations hg
    refine ⟨prod.symm,?_⟩
    change q.1^3+q.2.1^3+q.2.2^3=1+(evenKey g).1^3+(evenKey g).2^3 at sum
    change (evenKey g).1^3+(evenKey g).2^3=q.1^3+q.2.1^3+q.2.2^3-1
    linarith only [sum]
  exact Set.mem_iUnion₂.mpr ⟨_,⟨hr,rp,rs⟩,Set.mem_iUnion₂.mpr ⟨_,fp,Set.mem_iUnion₂.mpr
    ⟨k,cm,hg,rfl,rfl⟩⟩⟩

theorem finite_iff_denominator_bound (F : SmoothSexticFiniteness) (lift : TransversalFinite) :
    candidates.Finite ↔ ∃ b : ℕ, ∀ g∈candidates, (parameterOf g).den≤b := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (h.image (fun g => (parameterOf g).den)).bddAbove
    exact ⟨b,fun g hg => hb ⟨g,hg,rfl⟩⟩
  · rintro ⟨b,hb⟩
    apply (finite_from_menu F lift (WholeSquareCrossedTaxicab.smallRationals_finite b)).subset
    intro g hg
    exact ⟨hg,(grid_parameter hg).1,(grid_parameter hg).2.1,hb g hg⟩

/-- The two arguments of the first curve are already inverse ratios
of the two corner rectangles that recover a normalized grid. -/
theorem rectangle_ratios {g : Grid ℤ} (hg : g∈candidates) :
    WholeSquareCanonicalFibres.ratio g 1=((oddKey g).2.1)⁻¹ ∧
    WholeSquareCanonicalFibres.ratio g 2=((oddKey g).2.2)⁻¹ := by
  obtain ⟨sx,tz⟩ := grid_pair hg
  rw [sx,tz]
  have nz (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  constructor <;> dsimp [WholeSquareCanonicalFibres.ratio,a,x,z] <;> push_cast <;>
    rw [inv_div] <;> field_simp [nz] <;> ring

theorem finite_from_rectangle_menu (F : SmoothSexticFiniteness)
    (rect : WholeSquareCanonicalFibres.FibreFinite) {R : Set ℚ} (fin : R.Finite) :
    {g∈candidates | parameterOf g∈R}.Finite := by
  let valid := R ∩ Set.Ioo 0 1
  let pairs := ⋃ r∈valid, firstPairs r
  have fv : valid.Finite := fin.subset Set.inter_subset_left
  have fp : pairs.Finite := fv.biUnion fun r hr => finite_first F hr.2.1 hr.2.2
  let t1 (p : Pair) := p.1⁻¹
  let t2 (p : Pair) := p.2⁻¹
  let T := t1 '' pairs ∪ t2 '' pairs
  have ft : T.Finite := (fp.image t1).union (fp.image t2)
  apply (WholeSquareCanonicalFibres.finite_two_ratios rect ft).subset
  rintro g ⟨hg,hr⟩
  obtain ⟨pos,small,hpair⟩ := grid_parameter hg
  let p := ((oddKey g).2.1,(oddKey g).2.2)
  have mem : p∈pairs := Set.mem_iUnion₂.mpr ⟨_,⟨hr,pos,small⟩,hpair⟩
  obtain ⟨r1,r2⟩ := rectangle_ratios hg
  exact ⟨hg,Or.inl ⟨p,mem,r1.symm⟩,Or.inr ⟨p,mem,r2.symm⟩⟩

#print axioms first_point
#print axioms finite_first
#print axioms second_point
#print axioms second_discriminant
#print axioms finite_completions
#print axioms grid_pair
#print axioms grid_order
#print axioms raw_ratio
#print axioms grid_parameter
#print axioms finite_from_menu
#print axioms finite_iff_denominator_bound
#print axioms rectangle_ratios
#print axioms finite_from_rectangle_menu
end OMA.SemiMagicCubes.WholeSquareScoreSumRatio
