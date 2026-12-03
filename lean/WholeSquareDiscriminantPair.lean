import WholeSquareIdentityHesse

/-! The discriminant model of the split Hesse cubic and the finite-menu reduction on either tie. -/
namespace OMA.SemiMagicCubes.WholeSquareDiscriminantPair

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareIdentityHesse

def second (a b c : ℚ) := a*b+a*c+b*c
def oriented (a b c : ℚ) := (b-a)*(c-b)*(a-c)
def discriminant (s p u : ℚ) := 4*u^3+s^2*u^2-18*s*p*u-4*s^3*p-27*p^2

theorem discriminant_coordinates (a b c : ℚ) :
    oriented a b c ^ 2 = discriminant (a+b+c) (a*b*c) (-second a b c) := by
  unfold oriented discriminant second
  ring

theorem tate_discriminant (s p u v : ℚ) (h : v^2=discriminant s p u) :
    let y := (v-s*u-p)/2
    y^2+s*u*y+p*y=u^3-5*s*p*u-p*(s^3+7*p) := by
  dsimp
  unfold discriminant at h
  linear_combination h/4

theorem ordered_tate (a b c : ℚ) :
    let u := -a*b
    let v := a^2*b
    v^2+(a+b+c)*u*v+(a*b*c)*v=u^3 := by
  dsimp
  ring

theorem ordered_tate_inverse {s p u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : v^2+s*u*v+p*v=u^3) :
    let a := -v/u
    let b := u^2/v
    let c := -p/u
    a+b+c=s ∧ a*b*c=p ∧ -a*b=u ∧ a^2*b=v := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hu, hv]
    linear_combination -h
  · field_simp [hu, hv]
  · field_simp [hu, hv]
  · field_simp [hu, hv]

theorem normalized_values {a b c m : ℚ} (hm : m≠0) (h : a*b*c=m^3) :
    (a/m)*(b/m)*(c/m)=1 ∧
    second (a/m) (b/m) (c/m)=second a b c/m^2 ∧
    oriented (a/m) (b/m) (c/m)=oriented a b c/m^3 := by
  unfold second oriented
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hm]
    linear_combination h
  · field_simp [hm]
  · field_simp [hm]

theorem hesse_chart {a b c l : ℚ} (hn : a+b+l*c≠0)
    (h : a^3+b^3+c^3=3*l*a*b*c) :
    let t := c/(a+b+l*c)
    let w := (a-b)/(a+b+l*c)
    3*w^2=4*(l^3-1)*t^3-9*l^2*t^2+6*l*t-1 := by
  dsimp
  field_simp [hn]
  linear_combination 4*h

theorem hesse_isomorphism_coordinates {l t w : ℚ}
    (h : 3*w^2=4*(l^3-1)*t^3-9*l^2*t^2+6*l*t-1) :
    (9*(l^3-1)*w)^2=discriminant (3*l) 1 (3*(l^3-1)*t-3*l^2) := by
  unfold discriminant
  linear_combination 27*(l^3-1)^2*h

def tied (x : Pair) : Prop := x.1=1 ∨ x.2=1 ∨ x.1=x.2

theorem discriminant_tie (u v : ℚ) :
    oriented 1 (u^3) (v^3)=0 ↔ tied (u,v) := by
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  change (u^3-1)*(v^3-u^3)*(1-v^3)=0 ↔ u=1 ∨ v=1 ∨ u=v
  simp only [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((hu | huv) | hv)
    · exact Or.inl (inj (show u^3=(1:ℚ)^3 by simpa using hu))
    · exact Or.inr (Or.inr (inj huv.symm))
    · exact Or.inr (Or.inl (inj (show v^3=(1:ℚ)^3 by simpa using hv.symm)))
  · rintro (rfl | rfl | rfl) <;> simp

def tiedKeys (l : ℚ) : Set Pair := {x | 0<x.1 ∧ 0<x.2 ∧ parameter x=l ∧ tied x}

theorem finite_tied_keys (l : ℚ) : (tiedKeys l).Finite := by
  let f : Polynomial ℚ := Polynomial.monomial 0 1 +
    Polynomial.monomial 3 2 - Polynomial.monomial 2 (3*l)
  have fn : f≠0 := by
    intro hz
    have hc : f.coeff 3=2 := by
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_monomial] <;>
        norm_num
    rw [hz] at hc
    norm_num at hc
  let roots : Set ℚ := {t | Polynomial.IsRoot f t}
  have rf : roots.Finite := Polynomial.finite_setOfPred_isRoot fn
  let im (f : ℚ → Pair) := f '' roots
  have fin : (im (fun t => (t,t)) ∪ im (fun t => (1,1/t)) ∪ im (fun t => (1/t,1))).Finite :=
    ((rf.image _).union (rf.image _)).union (rf.image _)
  apply fin.subset
  rintro ⟨u,v⟩ ⟨up,vp,hl,ht⟩
  have he : 1+u^3+v^3=3*l*u*v := by
    have h := (div_eq_iff (show 3*u*v ≠ 0 by positivity)).mp hl
    linear_combination h
  have root (t : ℚ) (h : 1+2*t^3=3*l*t^2) : t ∈ roots := by
    change Polynomial.eval t f = 0
    simp [f]
    linear_combination h
  rcases ht with h | h | h
  · change u=1 at h
    subst u
    have he' : 1+2*(1/v)^3=3*l*(1/v)^2 := by
      field_simp [vp.ne']
      linear_combination he
    exact Or.inl (Or.inr ⟨1/v, root _ he', by simp⟩)
  · change v=1 at h
    subst v
    have he' : 1+2*(1/u)^3=3*l*(1/u)^2 := by
      field_simp [up.ne']
      linear_combination he
    exact Or.inr ⟨1/u, root _ he', by simp⟩
  · change u=v at h
    subst v
    exact Or.inl (Or.inl ⟨u, root _ (by linear_combination he), rfl⟩)

def oddProjective (t : Triple) : Pair := (t.2.1/t.1,t.2.2/t.1)
def rescaleEven (x : Pair) (a : ℚ) : Triple := (1/a,x.1/a,x.2/a)

theorem reverse_companion {x : Pair} {t : Triple} (xp : 0<x.1) (yp : 0<x.2)
    (tp : 0<t.1) (up : 0<t.2.1) (vp : 0<t.2.2) (h : t ∈ companions x) :
    0<(oddProjective t).1 ∧ 0<(oddProjective t).2 ∧
    parameter (oddProjective t)=parameter x ∧ rescaleEven x t.1 ∈ companions (oddProjective t) := by
  rcases x with ⟨x,y⟩
  rcases t with ⟨a,b,c⟩
  rcases h with ⟨hp,hs⟩
  dsimp at xp yp tp up vp hp hs
  refine ⟨div_pos up tp,div_pos vp tp,?_,?_,?_⟩
  · dsimp [parameter, oddProjective]
    field_simp [xp.ne', yp.ne', tp.ne', up.ne', vp.ne']
    linear_combination (x*y)*hs-(1+x^3+y^3)*hp
  · dsimp [oddProjective, rescaleEven]
    field_simp [tp.ne']
    linear_combination -hp
  · dsimp [oddProjective, rescaleEven]
    field_simp [tp.ne']
    linear_combination -hs

theorem odd_positive {g : Grid ℤ} (hg : g ∈ candidates) :
    0<(oddKey g).1 ∧ 0<(oddKey g).2.1 ∧ 0<(oddKey g).2.2 := by
  have hp := (WholeSquareProjectiveUniform.normalize_mem hg).1.2.1
  unfold oddKey
  dsimp [WholeSquareTwistMenuDescent.evenP, WholeSquareTwistMenuDescent.oddP]
  have base := mul_pos (mul_pos (hp 0 0) (hp 1 1)) (hp 2 2)
  exact ⟨div_pos (mul_pos (mul_pos (hp 0 0) (hp 1 2)) (hp 2 1)) base,
    div_pos (mul_pos (mul_pos (hp 0 1) (hp 1 0)) (hp 2 2)) base,
    div_pos (mul_pos (mul_pos (hp 0 2) (hp 1 1)) (hp 2 0)) base⟩

/-- The two Faltings inputs are exactly the earlier companion and full-fibre statements. -/
theorem finite_parameter_ties (L : Set ℚ) (lf : L.Finite)
    (genus10 : CompanionFinite) (genus82 : TransversalFinite) :
    {g ∈ candidates | parameter (evenKey g) ∈ L ∧
      (tied (evenKey g) ∨ tied (oddProjective (oddKey g)))}.Finite := by
  let profiles := {p : Pair × Triple | 0<p.1.1 ∧ 0<p.1.2 ∧ 1<parameter p.1 ∧
    parameter p.1 ∈ L ∧ 0<p.2.1 ∧ 0<p.2.2.1 ∧ 0<p.2.2.2 ∧ p.2 ∈ companions p.1}
  let pairs := ⋃ l ∈ L, tiedKeys l
  have pf : pairs.Finite := lf.biUnion fun l _ => finite_tied_keys l
  let eligible := {p ∈ pairs | 1<parameter p}
  have ef : eligible.Finite := pf.subset fun _ h => h.1
  let pool := ⋃ p ∈ eligible, ({p} : Set Pair) ×ˢ companions p
  have poolf : pool.Finite := by
    apply ef.biUnion
    rintro p ⟨hp,hs⟩
    obtain ⟨l,_,xp,yp,_,_⟩ := Set.mem_iUnion₂.mp hp
    exact (Set.finite_singleton p).prod (genus10 p xp yp hs)
  let swap (p : Pair × Triple) : Pair × Triple :=
    (oddProjective p.2,rescaleEven p.1 p.2.1)
  have swf : {p ∈ profiles | swap p ∈ pool}.Finite := by
    apply Set.Finite.of_injOn (f:=swap) (ht:=poolf) (fun _ h => h.2)
    rintro ⟨x,t⟩ ⟨hx,_⟩ ⟨y,s⟩ ⟨hy,_⟩ h
    have hp : t.1≠0 := hx.2.2.2.2.1.ne'
    have hq : s.1≠0 := hy.2.2.2.2.1.ne'
    have eq : t.1=s.1 := by
      have e : 1/t.1=1/s.1 := congrArg (fun p : Pair × Triple => p.2.1) h
      field_simp [hp, hq] at e
      linear_combination -e
    have ex : x=y := by
      apply Prod.ext
      · have e : x.1/t.1=y.1/s.1 := congrArg (fun p : Pair × Triple => p.2.2.1) h
        rw [← eq] at e
        exact (div_left_inj' hp).mp e
      · have e : x.2/t.1=y.2/s.1 := congrArg (fun p : Pair × Triple => p.2.2.2) h
        rw [← eq] at e
        exact (div_left_inj' hp).mp e
    refine Prod.ext ex (Prod.ext eq (Prod.ext ?_ ?_))
    · have e : t.2.1/t.1=s.2.1/s.1 := congrArg (fun p : Pair × Triple => p.1.1) h
      rw [← eq] at e
      exact (div_left_inj' hp).mp e
    · have e : t.2.2/t.1=s.2.2/s.1 := congrArg (fun p : Pair × Triple => p.1.2) h
      rw [← eq] at e
      exact (div_left_inj' hp).mp e
  have full : (⋃ p ∈ pool ∪ {p ∈ profiles | swap p ∈ pool},
      {g ∈ candidates | evenKey g=p.1 ∧ oddKey g=p.2}).Finite :=
    (poolf.union swf).biUnion fun p _ => genus82 p.1 p.2
  apply full.subset
  rintro g ⟨hg,hl,ht⟩
  obtain ⟨xp,yp,hs,hc⟩ := key_equations hg
  obtain ⟨ap,bp,cp⟩ := odd_positive hg
  refine Set.mem_iUnion₂.mpr ⟨(evenKey g,oddKey g),?_,hg,rfl,rfl⟩
  rcases ht with h | h
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨_,
      ⟨Set.mem_iUnion₂.mpr ⟨_,hl,xp,yp,rfl,h⟩,hs⟩,Set.mem_singleton _,hc⟩)
  · obtain ⟨op,oq,oe,oc⟩ := reverse_companion xp yp ap bp cp hc
    exact Or.inr ⟨⟨xp,yp,hs,hl,ap,bp,cp,hc⟩,
      Set.mem_iUnion₂.mpr ⟨oddProjective (oddKey g),
      ⟨Set.mem_iUnion₂.mpr ⟨_,hl,op,oq,oe,h⟩,oe.symm ▸ hs⟩,
      Set.mem_singleton _,oc⟩⟩

/-- For the normalized Tate model, the Weierstrass discriminant is a cube
of the factor of bad reduction. -/
theorem curve_discriminant (s : ℚ) :
    let b₂ := s^2
    let b₄ := -9*s
    let b₆ := -4*s^3-27
    let b₈ := -s^5-27*s^2;
    -b₂^2*b₈-8*b₄^3-27*b₆^2+9*b₂*b₄*b₆=(s^3-27)^3 := by
  dsimp
  ring

/-- A fixed affine point on the normalized model can occur at only finitely many
parameters, even when it is marked by a sum or difference. -/
theorem finite_marked_parameters (u v : ℚ) :
    {s : ℚ | v^2=discriminant s 1 u}.Finite := by
  let f : Polynomial ℚ := Polynomial.monomial 3 (-4) +
    Polynomial.monomial 2 (u^2) - Polynomial.monomial 1 (18*u) +
    Polynomial.monomial 0 (4*u^3-27-v^2)
  have hn : f≠0 := by
    intro hz
    have hc : f.coeff 3= -4 := by
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_monomial] <;>
        norm_num
    rw [hz] at hc
    norm_num at hc
  apply (Polynomial.finite_setOfPred_isRoot hn).subset
  intro s h
  change v^2=discriminant s 1 u at h
  change Polynomial.eval s f=0
  simp [f]
  unfold discriminant at h
  linear_combination -h

/-- The projective score chart for the four anchored rectangle characters. -/
theorem profile_torus (a b c d : ℚ) :
    (a*d)^3+b^3+c^3-((b*c)^3+d^3+a^3) =
      (1-a^3)*(1-d^3)-(1-b^3)*(1-c^3) := by
  ring

namespace Local17

abbrev K := ZMod 17
abbrev Aff := K × K

def even : Aff := (16,12)
def odd : Aff := (4,0)
def diff : Aff := (0,4)

def rhs (x : K) := x^3+15*x^2+5*x+16

/-- Division by a nonzero residue, computed by Fermat's little theorem. -/
def quot (x y : K) := x*y^15

def point (a b c : K) : Aff :=
  (-(a*b+a*c+b*c),quot ((b-a)*(c-b)*(a-c)) 2)

def addDistinct (p q : Aff) : Aff :=
  let m := quot (q.2-p.2) (q.1-p.1)
  let x := m^2-15-p.1-q.1
  (x,m*(p.1-x)-p.2)

def twice (p : Aff) : Aff :=
  let m := quot (3*p.1^2+30*p.1+5) (2*p.2)
  let x := m^2-15-2*p.1
  (x,m*(p.1-x)-p.2)

theorem score_residues :
    (quot 112 2,quot 270 2,quot 224 2) = (5,16,10) ∧
    (quot 120 2,quot 192 2,quot 294 2) = (9,11,11) ∧
    (5+16+10 : K)=14 ∧ (9+11+11 : K)=14 ∧
    (5*16*10 : K)=1 ∧ (9*11*11 : K)=1 ∧
    point 5 16 10=even ∧ point 9 11 11=odd := by
  decide

theorem reduction_data :
    even.2^2=rhs even.1 ∧ odd.2^2=rhs odd.1 ∧ diff.2^2=rhs diff.1 ∧
    even.1≠odd.1 ∧ addDistinct even odd=diff ∧
    (2:K)*even.2≠0 ∧ (2:K)*diff.2≠0 ∧
    twice even=(0,13) ∧ twice diff=(0,13) := by
  decide

def valueResidues : List ℕ := [1,6,14,2,7,15,3,8,16]

theorem unit_cubes :
    valueResidues.all (fun a =>
      (List.range 17).any (fun b => decide (0<b ∧ b^3%17=a)))=true := by
  decide

def affineResidues : List (ℕ × ℕ) :=
  (List.range 17).flatMap (fun x =>
    ((List.range 17).filter (fun y => y^2%17=(x^3+15*x^2+5*x+16)%17)).map
      (fun y => (x,y)))

theorem affine_count : affineResidues.length=17 := by
  decide

theorem smooth_reduction : ((14 : K)^3-27)≠0 := by
  decide

#print axioms score_residues
#print axioms reduction_data
#print axioms unit_cubes
#print axioms affine_count
#print axioms smooth_reduction

/-- A second nine-unit residue grid, whose group difference is not a double. -/
theorem nondouble_data :
    let a : Aff := (4,7)
    let b : Aff := (13,10)
    let double (p : Aff) : Aff :=
      let m := quot (3*p.1^2+8*p.1+1) (2*p.2)
      let x := m^2-4-2*p.1
      (x,m*(p.1-x)-p.2)
    let on (p : Aff) := p.2^2=p.1^3+4*p.1^2+p.1+2
    (quot 75 15,quot 168 15,quot 156 15)=(5,1,7) ∧
    (quot 84 15,quot 120 15,quot 195 15)=(9,8,13) ∧
    point 5 1 7=a ∧ point 9 8 13=b ∧ on a ∧ on b ∧ on (3,0) ∧
    (2:K)*a.2≠0 ∧ (2:K)*b.2≠0 ∧ double b=a ∧ double a=(3,0) ∧
    ((13:K)^3-27)≠0 := by
  decide

theorem affine_count_nondouble :
    (((List.range 17).flatMap (fun x =>
      (List.range 17).filter (fun y => y^2%17=(x^3+4*x^2+x+2)%17))).length)=23 := by
  decide

theorem halving_seed_unit_cubes :
    ([1,4,13,2,5,14,3,6,15] : List ℕ).all (fun a =>
      (List.range 17).any (fun b => decide (0<b ∧ b^3%17=a)))=true := by
  decide

theorem local_hensel_data :
    (quot (3*321) 399 -
      (1+quot 1 4+quot 1 13+quot 1 2+quot 1 5+quot 1 14+quot 1 3+quot 1 6+quot 1 15))=1 ∧
    (quot (3*444) 606 -
      (1+quot 1 6+quot 1 14+quot 1 2+quot 1 7+quot 1 15+quot 1 3+quot 1 8+quot 1 16))=10 := by
  decide

theorem private_depth_seed :
    ((9-7 : K)^3+6^3*8*7)=0 ∧
    (-3*(9-7 : K)^2+6^3*8)=16 ∧
    ((6 : K)^3-27)≠0 := by
  decide

#print axioms nondouble_data
#print axioms affine_count_nondouble
#print axioms halving_seed_unit_cubes
#print axioms local_hensel_data
#print axioms private_depth_seed

end Local17

end OMA.SemiMagicCubes.WholeSquareDiscriminantPair

#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.discriminant_coordinates
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.tate_discriminant
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.ordered_tate
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.ordered_tate_inverse
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.normalized_values
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.hesse_chart
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.hesse_isomorphism_coordinates
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.finite_tied_keys
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.discriminant_tie
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.reverse_companion
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.finite_parameter_ties
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.profile_torus
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.curve_discriminant
#print axioms OMA.SemiMagicCubes.WholeSquareDiscriminantPair.finite_marked_parameters
