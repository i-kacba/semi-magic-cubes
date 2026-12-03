import WholeSquareCofactorCenterCRT
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The nine centered readings are linear coordinates. The cubic grid
relations cannot turn their product into a polynomial of smaller degree. -/
namespace OMA.SemiMagicCubes.WholeSquareCenterWidthPolynomial

open ResearchClaims WholeSquareCofactorCenterCRT MvPolynomial
open scoped BigOperators

noncomputable section

abbrev Form := MvPolynomial Cell ℚ

def root (a : Cell) : Form := C (1/6) * (∑ b : Cell, X b) - X a

def Balanced (q : Cell → ℚ) : Prop :=
  (∀ i, ∑ j : Fin 3, q (i,j)=0) ∧ (∀ j, ∑ i : Fin 3, q (i,j)=0)

def relation (q : Cell → ℚ) : Form := ∑ a, C (q a) * root a ^ 3

def width : Form := ∏ a : Cell, X a

private theorem sum_balanced {q : Cell → ℚ} (h : Balanced q) : ∑ a, q a=0 := by
  rw [Fintype.sum_prod_type]
  simp only [h.1,Finset.sum_const_zero]

theorem root_evaluation (g : Grid ℚ) (a : Cell) :
    eval (fun b : Cell => (∑ c : Cell, g c.1 c.2)/3 - g b.1 b.2) (root a) = g a.1 a.2 := by
  simp only [root,map_sub,map_mul,map_sum,eval_C,eval_X]
  rw [Finset.sum_sub_distrib,Finset.sum_const]
  norm_num [nsmul_eq_mul]
  ring

theorem relation_vanishes (g : Grid ℚ)
    (add : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    {q : Cell → ℚ} (h : Balanced q) :
    eval (fun b : Cell => (∑ c : Cell, g c.1 c.2)/3 - g b.1 b.2) (relation q)=0 := by
  simp only [relation,map_sum,map_mul,map_pow,eval_C,root_evaluation]
  have term (a : Cell) :
      q a * g a.1 a.2^3 = q a*g a.1 0^3+q a*g 0 a.2^3-q a*g 0 0^3 := by
    rw [eq_sub_of_add_eq (add a.1 a.2)]
    ring
  simp_rw [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,sum_balanced h,zero_mul,sub_zero]
  have row : ∑ x : Cell, q x * g x.1 0 ^ 3 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [←Finset.sum_mul,h.1,zero_mul,Finset.sum_const_zero]
  have col : ∑ x : Cell, q x * g 0 x.2 ^ 3 = 0 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [←Finset.sum_mul,h.2,zero_mul,Finset.sum_const_zero]
  linarith only [row,col]

theorem relation_isHomogeneous (q : Cell → ℚ) : (relation q).IsHomogeneous 3 := by
  apply IsHomogeneous.sum
  intro a _
  apply IsHomogeneous.C_mul
  have hh : (root a).IsHomogeneous 1 := by
    unfold root
    apply IsHomogeneous.sub _ (isHomogeneous_X _ _)
    apply IsHomogeneous.C_mul
    exact IsHomogeneous.sum _ _ _ (fun b _ => isHomogeneous_X _ _)
  simpa only [one_mul] using hh.pow 3

private def probe (b : Cell) (a : Cell) : ℚ := if a=b then 6 else 0

private theorem probe_relation {q : Cell → ℚ} (h : Balanced q) (b : Cell) :
    eval (probe b) (relation q) = -126 * q b := by
  have s : ∑ a : Cell, probe b a = 6 := by simp [probe]
  have er (a : Cell) : eval (probe b) (root a) = 1-probe b a := by
    simp only [root,map_sub,map_mul,map_sum,eval_C,eval_X,s]
    norm_num
  have t (a : Cell) : q a * (1-probe b a)^3 =
      q a + (if a=b then -126*q b else 0) := by
    by_cases e : a=b
    · subst a
      simp [probe]
      ring
    · simp [probe,e]
  simp only [relation,map_sum,map_mul,map_pow,eval_C,er,t,Finset.sum_add_distrib,
    sum_balanced h,zero_add]
  simp

private theorem supported_pair_zero {q : Cell → ℚ} (h : Balanced q) {a b : Cell}
    (different : a≠b) (other : ∀ c, c≠a → c≠b → q c=0) : q=0 := by
  have at_first (a b : Cell) (different : a≠b)
      (other : ∀ c, c≠a → c≠b → q c=0) : q a=0 := by
    by_cases first : a.1=b.1
    · have ne : a.2≠b.2 := fun e => different (Prod.ext first e)
      rw [←h.2 a.2]
      exact (Finset.sum_eq_single a.1
        (fun i _ hi => other (i,a.2)
          (fun e => hi (congrArg Prod.fst e))
          (fun e => by have k := congrArg (fun c : Cell => c.2) e; exact ne k))
        (by simp)).symm
    · rw [←h.1 a.1]
      exact (Finset.sum_eq_single a.2
        (fun j _ hj => other (a.1,j)
          (fun e => hj (congrArg Prod.snd e))
          (fun e => by have k := congrArg (fun c : Cell => c.1) e; exact first k))
        (by simp)).symm
  funext c
  by_cases ca : c=a
  · subst c
    exact at_first a b different other
  by_cases cb : c=b
  · subst c
    exact at_first b a different.symm (fun c h₁ h₂ => other c h₂ h₁)
  exact other c ca cb

/-- Two missing coordinates cannot annihilate a nonzero balanced cubic. -/
theorem pair_rigidity {q : Cell → ℚ} (h : Balanced q) {a b : Cell} (different : a≠b)
    (cut : ∀ x : Cell → ℚ, x a=0 → x b=0 → eval x (relation q)=0) : q=0 := by
  apply supported_pair_zero h different
  intro c ca cb
  have e := cut (probe c) (by simp [probe,Ne.symm ca]) (by simp [probe,Ne.symm cb])
  rw [probe_relation h] at e
  linarith only [e]

private theorem balanced_sub {q t : Cell → ℚ} (hq : Balanced q) (ht : Balanced t) :
    Balanced (q-t) := by
  constructor
  · intro i
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,hq.1,ht.1,sub_zero]
  · intro j
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,hq.2,ht.2,sub_zero]

private theorem relation_sub (q t : Cell → ℚ) : relation (q-t)=relation q-relation t := by
  simp only [relation,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

private theorem X_dvd_prod_iff (s : Finset Cell) (a : Cell) :
    (X a : Form) ∣ (∏ b ∈ s, X b) ↔ a∈s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.notMem_empty,iff_false]
    intro h
    simpa using totalDegree_le_of_dvd_of_isDomain h (one_ne_zero : (1:Form)≠0)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb,MvPolynomial.X_dvd_mul_iff,MvPolynomial.X_dvd_X,ih,Finset.mem_insert]

private theorem product_dvd {f : Form} (h : ∀ a, X a ∣ f) (s : Finset Cell) :
    (∏ a ∈ s, X a) ∣ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    have d := h a
    rw [hk,X_dvd_mul_iff,X_dvd_prod_iff] at d
    obtain ⟨l,rfl⟩ := d.resolve_left ha
    rw [Finset.prod_insert ha,hk]
    exact ⟨l,by ring⟩

private def diagonal : Form →ₐ[ℚ] MvPolynomial Unit ℚ := rename (fun _ : Cell => ())

private theorem diagonal_rel {q : Cell → ℚ} (h : Balanced q) : diagonal (relation q)=0 := by
  have er (a : Cell) : diagonal (root a)=(C (1/2) : MvPolynomial Unit ℚ)*X () := by
    simp only [diagonal,root,map_sub,map_mul,map_sum,rename_C,rename_X,Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    calc
      _ = (C (1/6) * C (9:ℚ)-C (1:ℚ))*X () := by
        rw [map_ofNat C 9,map_one]
        ring
      _ = _ := by rw [←map_mul,←map_sub]; norm_num
  simp only [relation,map_sum,map_mul,map_pow,er]
  suffices (∑ a : Cell, diagonal (C (q a))) * ((C (1/2) : MvPolynomial Unit ℚ) * X ()) ^ 3 = 0 by
    simpa only [Finset.sum_mul] using this
  rw [←map_sum,←map_sum,sum_balanced h,map_zero,map_zero,zero_mul]

private theorem diagonal_width : diagonal width=(X () : MvPolynomial Unit ℚ)^9 := by
  simp [diagonal,width,Finset.prod_const,Fintype.card_prod]

private theorem width_degree : width.totalDegree=9 := by
  have low := totalDegree_rename_le (R := ℚ) (fun _ : Cell => ()) width
  change (diagonal width).totalDegree ≤ width.totalDegree at low
  rw [diagonal_width,totalDegree_X_pow] at low
  have high := MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset Cell) (fun a => (X a : Form))
  apply Nat.le_antisymm _ low
  simpa [width,Fintype.card_prod] using high

def gridIdeal : Ideal Form := Ideal.span {f | ∃ q, Balanced q ∧ relation q=f}

/-- In the full grid ring, the nine-factor polynomial has no lower-degree representative. -/
theorem no_reduction {f : Form} (id : width-f∈gridIdeal) : 9 ≤ f.totalDegree := by
  have vanish : gridIdeal ≤ RingHom.ker diagonal.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    exact RingHom.mem_ker.mpr (diagonal_rel hq)
  have e := RingHom.mem_ker.mp (vanish id)
  change diagonal (width-f)=0 at e
  rw [map_sub,sub_eq_zero,diagonal_width] at e
  have h := totalDegree_rename_le (R := ℚ) (fun _ : Cell => ()) f
  change (diagonal f).totalDegree ≤ f.totalDegree at h
  rw [←e,totalDegree_X_pow] at h
  exact h

/-- A cubic polynomial simultaneously divisible by all nine readings
modulo balanced cubics represents zero on the full grid locus. -/
theorem no_cubic_common_multiple {f : Form} (deg : f.totalDegree≤3)
    (certificate : ∀ a : Cell, ∃ q, Balanced q ∧ X a ∣ f-relation q) :
    ∃ q, Balanced q ∧ f=relation q := by
  choose q balanced divs using certificate
  let center : Cell := (0,0)
  have same (a : Cell) : q a=q center := by
    by_cases eq : a=center
    · rw [eq]
    have z : q a-q center=0 := by
      apply pair_rigidity (balanced_sub (balanced a) (balanced center)) eq
      intro x ha hb
      obtain ⟨u,hu⟩ := divs a
      obtain ⟨v,hv⟩ := divs center
      have z₁ := congrArg (eval x) hu
      have z₂ := congrArg (eval x) hv
      simp only [map_sub,map_mul,eval_X,ha,hb,zero_mul,sub_eq_zero] at z₁ z₂
      rw [relation_sub,map_sub,←z₁,←z₂,sub_self]
    exact sub_eq_zero.mp z
  have d : width∣f-relation (q center) :=
    product_dvd (fun a => by simpa only [same a] using divs a) Finset.univ
  have bound : (f-relation (q center)).totalDegree≤3 :=
    (totalDegree_sub _ _).trans (max_le deg (relation_isHomogeneous _).totalDegree_le)
  refine ⟨q center,balanced center,sub_eq_zero.mp ?_⟩
  by_contra ne
  have le := totalDegree_le_of_dvd_of_isDomain d ne
  rw [width_degree] at le
  omega

private def low : Form →ₗ[ℚ] Form := ∑ d ∈ Finset.range 4, homogeneousComponent d

private theorem low_eq_self {f : Form} (h : f.totalDegree≤3) : low f=f := by
  ext d
  simp only [low,LinearMap.sum_apply,coeff_sum,coeff_homogeneousComponent]
  by_cases small : d.degree<4
  · simp [small]
  · have z : coeff d f=0 := coeff_eq_zero_of_totalDegree_lt (by
      rw [Finsupp.degree_apply] at small
      omega)
    simp [z]

private theorem low_homogeneous {f : Form} {n : ℕ} (h : f.IsHomogeneous n) :
    low f = if n<4 then f else 0 := by
  simp only [low,LinearMap.sum_apply,homogeneousComponent_of_mem h,
    Finset.sum_ite_eq',Finset.mem_range]

private theorem relation_add (q t : Cell → ℚ) : relation (q+t)=relation q+relation t := by
  simp only [relation,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

private theorem relation_const_mul (q : Cell → ℚ) (k : ℚ) :
    C k*relation q=relation (fun a => k*q a) := by
  simp only [relation,Finset.mul_sum,map_mul,mul_assoc]

private theorem low_mul_relation (f : Form) (q : Cell → ℚ) :
    low (f*relation q)=C (constantCoeff f)*relation q := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d k =>
    by_cases zero : d=0
    · subst d
      rw [monomial_zero',constantCoeff_C,low_homogeneous ((relation_isHomogeneous q).C_mul k)]
      simp
    · have nonzero : d.degree≠0 := fun h => zero ((Finsupp.degree_eq_zero_iff d).mp h)
      have hd : ¬d.degree+3<4 := by omega
      rw [low_homogeneous ((isHomogeneous_monomial k rfl).mul (relation_isHomogeneous q))]
      simp [hd,constantCoeff_monomial,zero]
  | add p q hp hq =>
    simp only [add_mul,map_add,hp,hq]

private theorem low_mul_X (f : Form) (a : Cell) : X a ∣ low (X a*f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d k =>
    rw [low_homogeneous ((isHomogeneous_X ℚ a).mul (isHomogeneous_monomial k rfl))]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  | add p q hp hq =>
    rw [mul_add,map_add]
    exact dvd_add hp hq

private theorem low_gridIdeal {f : Form} (member : f∈gridIdeal) :
    ∃ q, Balanced q ∧ low f=relation q := by
  change f∈Submodule.span Form {v | ∃ q, Balanced q ∧ relation q=v} at member
  suffices all : ∀ h : Form, ∃ q, Balanced q ∧ low (h*f)=relation q by
    simpa using all 1
  induction member using Submodule.span_induction with
  | mem f member =>
    obtain ⟨q,hq,rfl⟩ := member
    intro k
    refine ⟨fun a => constantCoeff k*q a,⟨?_,?_⟩,?_⟩
    · intro i
      rw [←Finset.mul_sum,hq.1,mul_zero]
    · intro j
      rw [←Finset.mul_sum,hq.2,mul_zero]
    · rw [low_mul_relation,relation_const_mul]
  | zero =>
    intro h
    exact ⟨0,by simp [Balanced],by simp [relation]⟩
  | add p q hp hq ip iq =>
    intro h
    obtain ⟨u,hu,eu⟩ := ip h
    obtain ⟨v,hv,ev⟩ := iq h
    refine ⟨u+v,⟨?_,?_⟩,?_⟩
    · intro i
      simp only [Pi.add_apply,Finset.sum_add_distrib,hu.1,hv.1,add_zero]
    · intro j
      simp only [Pi.add_apply,Finset.sum_add_distrib,hu.2,hv.2,add_zero]
    · rw [mul_add,map_add,eu,ev,relation_add]
  | smul k f _ ih =>
    intro h
    simpa only [smul_eq_mul,mul_assoc] using ih (h*k)

/-- Every polynomial of degree at most three divisible by each reading
in the actual quotient ring already lies in the grid ideal. -/
theorem no_cubic_in_quotient {f : Form} (degree : f.totalDegree≤3)
    (divides : ∀ a : Cell, ∃ u : Form, f-X a*u∈gridIdeal) : f∈gridIdeal := by
  obtain ⟨q,hq,eq⟩ := no_cubic_common_multiple degree (fun a => by
    obtain ⟨u,hu⟩ := divides a
    obtain ⟨q,hq,eq⟩ := low_gridIdeal hu
    rw [map_sub,low_eq_self degree] at eq
    exact ⟨q,hq,by simpa only [←eq,sub_sub_cancel] using low_mul_X u a⟩)
  exact Ideal.subset_span ⟨q,hq,eq.symm⟩

theorem pair_cancel_of_difference {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (different : b-a≠0) (cut : ∀ v, b-a ∣ a*v → b-a ∣ v)
    {u : R} (h : a ∣ b*u) : a∣u := by
  have d : a∣(b-a)*u := by
    rw [sub_mul]
    exact dvd_sub h (dvd_mul_right a u)
  obtain ⟨v,hv⟩ := d
  obtain ⟨w,hw⟩ := cut v ⟨u,hv.symm⟩
  refine ⟨w,mul_left_cancel₀ different ?_⟩
  calc
    (b-a)*u = a*v := hv
    _ = (b-a)*(a*w) := by rw [hw]; ring

/-- Pairwise cancellation on the reading cuts turns universal
divisibility by individual readings into divisibility by their product. -/
theorem product_dvd_of_pair_cancel {R : Type*} [CommRing R] {a : Cell → R} {f : R}
    (cut : ∀ i j, i≠j → ∀ u, a i ∣ a j*u → a i ∣ u)
    (individual : ∀ i, a i∣f) :
    (∏ i : Cell, a i)∣f := by
  classical
  have cancel (i : Cell) (s : Finset Cell) (out : i∉s) (u : R)
      (d : a i ∣ (∏ j ∈ s,a j)*u) : a i∣u := by
    induction s using Finset.induction_on with
    | empty => simpa using d
    | insert j s hj ih =>
      rw [Finset.prod_insert hj,mul_assoc] at d
      simp only [Finset.mem_insert,not_or] at out
      exact ih out.2 (cut i j out.1 _ d)
  have each (s : Finset Cell) : (∏ i ∈ s, a i)∣f := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨u,hu⟩ := ih
      have d := individual i
      rw [hu] at d
      obtain ⟨v,hv⟩ := cancel i s hi u d
      rw [Finset.prod_insert hi,hu,hv]
      exact ⟨v,by ring⟩
  exact each Finset.univ

def widthValue (g : Grid ℤ) (r : ℤ) := ∏ a : Cell, (r - g a.1 a.2)

theorem width_value_bounds {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ}
    (lo : g 2 2<r) (hi : r≤3*g 2 2) :
    0 < widthValue g r ∧ widthValue g r ≤ (3*g 2 2)^9 := by
  have pos (a : Cell) : 0 < r-g a.1 a.2 := by
    have d := ((hg.2.2.1 a.1).monotone (by omega : a.2≤2)).trans
      ((hg.2.2.2.1 2).monotone (by omega : a.1≤2))
    omega
  refine ⟨Finset.prod_pos fun a _ => pos a,?_⟩
  calc
    _ ≤ ∏ _ : Cell, 3*g 2 2 :=
      Finset.prod_le_prod (fun a _ => (pos a).le) (fun a _ => by have := hg.2.1 a.1 a.2; omega)
    _ = _ := by simp [Finset.prod_const,Fintype.card_prod]

theorem width_carries_packet {g : Grid ℤ} (hg : SortedRootGrid g)
    (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell)
    (primes : ∀ p ∈ T, p.Prime) (away : ∀ p ∈ T, p≠3)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2)) :
    ∃ r : ℤ, total g=3*r ∧ 0 < widthValue g r ∧ widthValue g r ≤ (3*g 2 2)^9 ∧
      modulus T s ∣ widthValue g r := by
  obtain ⟨r,hr,lo,hi,classes⟩ := full_crt_lattice hg T s c primes away localCenter
  have d := (classes r).mpr (by simp)
  have size := width_value_bounds hg lo hi
  refine ⟨r,hr,size.1,size.2,?_⟩
  apply DeterminantCredit.combine_primes _ primes
  intro p hp
  exact (d p hp).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))

#print axioms root_evaluation
#print axioms relation_vanishes
#print axioms pair_rigidity
#print axioms no_reduction
#print axioms no_cubic_common_multiple
#print axioms no_cubic_in_quotient
#print axioms pair_cancel_of_difference
#print axioms product_dvd_of_pair_cancel
#print axioms width_value_bounds
#print axioms width_carries_packet

end

end OMA.SemiMagicCubes.WholeSquareCenterWidthPolynomial
