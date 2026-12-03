import WholeSquareSexticWeightedGrid

/-! Average the actual line scores and complementary contents before using
the weighted mixed minor. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticActualAverage

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight WholeSquareRunge.Joint
open WholeSquareSexticWeightedGrid WholeSquareSexticPrivateCredit
open WholeSquareCyclicContent (strip strip_pos strip_iff)
open WholeSquareCanonicalFibres (content)

def across {α : Type*} (h v : I → α) : Axis → α := Sum.elim h v

def scale {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) := (lineAt hg a).d
def privateScale {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : ℤ :=
  privateProduct (lineAt hg a)

def comp {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : ℤ :=
  match a with
  | .inl r => scale hg (.inl (leftCol r))*scale hg (.inl (rightCol r))
  | .inr c => scale hg (.inr (leftCol c))*scale hg (.inr (rightCol c))

def fCross {g : Grid ℤ} (hg : SortedRootGrid g) (r c : I) := comp hg (.inl r)*comp hg (.inr c)

theorem div_content {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) {d : ℤ}
    (h : ∀ j, d∣g i j) : d∣(WholeSquareAdaptiveLineRadical.rowLine hg i).d := by
  change d ∣ (WholeSquareArrangementCross.lineContent (WholeSquareArrangementCross.row g i):ℤ)
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr (h 0))
    (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr (h 1)) (Int.natAbs_dvd_natAbs.mpr (h 2)))

private theorem lne (i : I) : leftCol i≠rightCol i := by fin_cases i <;> decide

private theorem private_dvd_comp {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) :
    privateScale hg a ∣ comp hg a := by
  have one {f : Grid ℤ} (hf : SortedRootGrid f) (r : I) :
      (privateProduct (WholeSquareAdaptiveLineRadical.rowLine hf r):ℤ) ∣
        (WholeSquareAdaptiveLineRadical.rowLine hf (leftCol r)).d*
        (WholeSquareAdaptiveLineRadical.rowLine hf (rightCol r)).d := by
    let L := WholeSquareAdaptiveLineRadical.rowLine hf r
    have d := factor_strip hf L
    change (oppositeFactor L (leftCol r):ℤ) ∣ (strip f (rightCol r):ℤ) ∧
      (oppositeFactor L (rightCol r):ℤ) ∣ (strip f (leftCol r):ℤ) at d
    unfold privateProduct
    change (((oppositeFactor L (leftCol r))*(oppositeFactor L (rightCol r)):ℕ):ℤ) ∣ _
    push_cast
    exact mul_dvd_mul
      (div_content hf _ fun j => (strip_iff f _ _).mp d.1 _ _ (lne r))
      (div_content hf _ fun j => (strip_iff f _ _).mp d.2 _ _ (lne r).symm)
  cases a with
  | inl i => exact one hg i
  | inr j => exact one (AxialSearch.transpose_grid hg) j

def axisA {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) := comp hg a/privateScale hg a
def totalC {g : Grid ℤ} (hg : SortedRootGrid g) := ∏ a : Axis, scale hg a
def totalG {g : Grid ℤ} (hg : SortedRootGrid g) : ℤ := sharedProduct hg

private theorem content_eq {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (a : Axis) :
    privateScale hg a*(shared hg a:ℤ)=scale hg a := by
  calc
    _ = ((lineAt hg a).d.toNat:ℤ) := by
      unfold privateScale shared
      exact_mod_cast private_scale (sortedAxis hg a) (primitiveAxis prim a) (lineAt hg a)
    _ = _ := Int.toNat_of_nonneg (lineAt hg a).pos.le

private theorem scale_pos {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : 0<scale hg a :=
  (lineAt hg a).pos

private theorem privateScale_pos {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (a : Axis) : 0<privateScale hg a := by
  apply pos_of_mul_pos_left (b:=(shared hg a:ℤ)) _ (by positivity)
  rw [content_eq hg prim]
  exact scale_pos hg a

private theorem comp_pos {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) : 0<comp hg a := by
  cases a with
  | inl i => exact mul_pos (scale_pos hg _) (scale_pos hg _)
  | inr j => exact mul_pos (scale_pos hg _) (scale_pos hg _)

theorem axisA_factor {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) :
    axisA hg a*privateScale hg a=comp hg a := Int.ediv_mul_cancel (private_dvd_comp hg a)

private theorem axisA_pos {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (a : Axis) : 0<axisA hg a := by
  apply pos_of_mul_pos_left (b:=privateScale hg a) _ (privateScale_pos hg prim a).le
  rw [axisA_factor]
  exact comp_pos hg a

private theorem comp_prod {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ a : Axis, comp hg a)=(totalC hg)^2 := by
  unfold totalC
  simp only [Fintype.prod_sum_type,Fin.prod_univ_three]
  change ((scale hg (.inl 1)*scale hg (.inl 2))*(scale hg (.inl 0)*scale hg (.inl 2))*
    (scale hg (.inl 0)*scale hg (.inl 1)))*
    ((scale hg (.inr 1)*scale hg (.inr 2))*(scale hg (.inr 0)*scale hg (.inr 2))*
    (scale hg (.inr 0)*scale hg (.inr 1)))=_
  ring

theorem axisA_prod {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (∏ a : Axis,axisA hg a)=totalC hg*totalG hg := by
  have q : ∏ a : Axis, privateScale hg a>0 := Finset.prod_pos fun i _ => privateScale_pos hg prim i
  have d : totalC hg=(∏ a : Axis,privateScale hg a)*totalG hg := by
    unfold totalC totalG sharedProduct
    push_cast
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    exact (content_eq hg prim a).symm
  have A : (∏ a : Axis,axisA hg a)*(∏ a : Axis,privateScale hg a)=(totalC hg)^2 := by
    rw [←Finset.prod_mul_distrib,←comp_prod hg]
    exact Finset.prod_congr rfl fun i _ => axisA_factor hg i
  apply mul_right_cancel₀ q.ne'
  rw [A]
  linear_combination (totalC hg)*d

theorem cross_prod (h v : I → ℤ) :
    (∏ p : I × I, h p.1*v p.2)=((∏ a : Axis, across h v a))^3 := by
  simp only [Fintype.prod_prod_type,Fintype.prod_sum_type,Fin.prod_univ_three,across,Sum.elim_inl,Sum.elim_inr]
  ring

theorem across_prod (f : Axis → ℤ) :
    (∏ p : I × I, f (.inl p.1)*f (.inr p.2))=(∏ a : Axis,f a)^3 := by
  have e : across (fun i => f (.inl i)) (fun i => f (.inr i))=f := by
    funext a
    cases a <;> rfl
  simpa only [e] using cross_prod (fun i => f (.inl i)) (fun i => f (.inr i))

def gap {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) := outer (lineAt hg a)

def difference (g : Grid ℤ) (r c : I) : ℤ :=
  g (leftCol r) (rightCol c)*g (rightCol r) (leftCol c)-
    g (leftCol r) (leftCol c)*g (rightCol r) (rightCol c)

private theorem corner_range {g : Grid ℤ} (hg : SortedRootGrid g) (r c : I) :
    0<difference g r c ∧ difference g r c<g 2 2^2 := by
  let a := g (leftCol r) (leftCol c)
  let b := g (leftCol r) (rightCol c)
  let d := g (rightCol r) (leftCol c)
  let e := g (rightCol r) (rightCol c)
  have ord (i : I) : leftCol i<rightCol i := by fin_cases i <;> decide
  have rect : a^3+e^3=b^3+d^3 := by
    have h := AxialSearch.rectangle hg (leftCol r) (rightCol r) (leftCol c) (rightCol c)
    change a^3+e^3=b^3+d^3
    dsimp [a,b,d,e]
    linear_combination h
  have cb := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have x : a^3<b^3 := cb (hg.2.2.1 _ (ord c))
  have y : a^3<d^3 := cb (hg.2.2.2.1 _ (ord r))
  have eq : (b*d)^3-(a*e)^3=(b^3-a^3)*(d^3-a^3) := by linear_combination -a^3*rect
  constructor
  · change 0<b*d-a*e
    apply sub_pos.mpr
    apply cb.lt_iff_lt.mp
    nlinarith only [eq,mul_pos (sub_pos.mpr x) (sub_pos.mpr y)]
  · have mx (i j : I) : g i j≤g 2 2 :=
      ((hg.2.2.2.1 j).monotone (Fin.le_last i)).trans ((hg.2.2.1 2).monotone (Fin.le_last j))
    have sz : b*d≤g 2 2*g 2 2 :=
      mul_le_mul (mx _ _) (mx _ _) (hg.2.1 _ _).le (hg.2.1 2 2).le
    have ap : 0<a*e := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
    change b*d-a*e < g 2 2^2
    nlinarith only [sz,ap]

def score {g : Grid ℤ} (hg : SortedRootGrid g) (a : Axis) (P Q : Data) :=
  gap hg a ^ 9 * residual (scale hg a) (slopeDet P Q)^3 * residual (scale hg a) (valueDet P Q)

private theorem private_le_strips {g : Grid ℤ} (hg : SortedRootGrid g)
    (a : Axis) :
    privateScale hg a≤∏ i : I, (strip (atAxis g a) i:ℤ) := by
  let f := atAxis g a
  let L := lineAt hg a
  have ds := factor_strip (sortedAxis hg a) L
  have perm (r : I) :
      (strip f (rightCol r):ℤ)*(strip f (leftCol r):ℤ)*(strip f r:ℤ)=
        ∏ i : I,(strip f i:ℤ) := by
    rw [Fin.prod_univ_three]
    fin_cases r
    · change (strip f 2:ℤ)*(strip f 1:ℤ)*(strip f 0:ℤ)=_
      ring
    · change (strip f 2:ℤ)*(strip f 0:ℤ)*(strip f 1:ℤ)=_
      ring
    · change (strip f 1:ℤ)*(strip f 0:ℤ)*(strip f 2:ℤ)=_
      ring
  have div : privateScale hg a ∣ ∏ i : I, (strip f i:ℤ) := by
    rw [←perm L.r]
    change (privateProduct L:ℤ) ∣ _
    unfold privateProduct
    push_cast
    exact (mul_dvd_mul ds.1 ds.2).mul_right _
  exact Int.le_of_dvd (Finset.prod_pos fun i _ => by exact_mod_cast strip_pos (sortedAxis hg a).2.1 i) div

theorem scores_exist {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (a : Axis) :
    ∃ P Q : Data, (∀ j, entry P j=atAxis g a (leftCol (index a)) j) ∧
      (∀ j, entry Q j=atAxis g a (rightCol (index a)) j) ∧
      P.d=scale hg a ∧ Q.d=scale hg a ∧
      (∏ i : I,(strip (fun i j => atAxis g a j i) i:ℤ))^4*g 2 2^4 < 9*score hg a P Q := by
  let f := atAxis g a
  let t (i j : I) := f j i
  let L := lineAt hg a
  let c (i : I) : ℤ := strip t i
  have pos (i : I) : 0<c i := by
    change 0<(strip t i:ℤ)
    exact_mod_cast strip_pos (g:=t) (fun i j => (sortedAxis hg a).2.1 j i) i
  have keep (j i l : I) (ne : l≠j) : c j ∣ f i l :=
    (strip_iff t _ _).mp dvd_rfl _ _ ne
  obtain ⟨P,Q,pe,qe,pd,qd,pg,_,_,_,_,h⟩ :=
    transverse_credit (sortedAxis hg a) (primitiveAxis prim a) L c pos keep
  have z : atAxis g a 2 2=g 2 2 := by cases a <;> rfl
  refine ⟨P,Q,pe,qe,pd,qd,?_⟩
  rw [z,pg] at h
  simpa only [score,gap,scale,outer,Fin.prod_univ_three,c,t,f,L,←mul_assoc] using h

/-- The arithmetic inputs here are the certified matched parts for the
actual complementary rectangles and their prime-phase multiplicities. -/
theorem actual_average {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (N U : I × I → ℤ) (J L Jb J0 : ℤ)
    (positive : ∀ p, 0<N p ∧ 0<U p)
    (partition : ∀ p, N p*U p=(shared hg (.inl p.1):ℤ)*(shared hg (.inr p.2):ℤ))
    (matched : ∀ p, fCross hg p.1 p.2*(N p)^3 ∣ 3*difference g p.1 p.2)
    (counts : (∏ p, U p)=J^3*L^2)
    (total : J*L ∣ totalG hg) (posJL : 0<J*L)
    (splitJ : J=Jb*J0) (jbpos : 0<Jb)
    (subpart : Jb ∣ (onePowerPart hg prim:ℤ)) :
    ∃ P Q : Axis → Data,
      (∀ a j, entry (P a) j=atAxis g a (leftCol (index a)) j) ∧
      (∀ a j, entry (Q a) j=atAxis g a (rightCol (index a)) j) ∧
      (∀ a, (P a).d=scale hg a ∧ (Q a).d=scale hg a) ∧
      16*((totalC hg/(J*L))*(totalG hg/(J*L))*
        ((ordinaryPart hg prim:ℤ)^4*((onePowerPart hg prim:ℤ)/Jb)*(content g:ℤ)*
          (ordinaryStrip hg prim:ℤ)))^2*g 2 2^32 <
        3^20*(∏ a : Axis,gap hg a)^2*(∏ a : Axis,score hg a (P a) (Q a))*J0^2 := by
  classical
  choose P Q pe qe pd qd hS using scores_exist hg prim
  let Z := g 2 2
  let A (p : I × I) := axisA hg (.inl p.1)*axisA hg (.inr p.2)
  let k (p : I × I) := gap hg (.inl p.1)*gap hg (.inr p.2)
  let s (p : I × I) := score hg (.inl p.1) (P (.inl p.1)) (Q (.inl p.1))*
    score hg (.inr p.2) (P (.inr p.2)) (Q (.inr p.2))
  have zp : 0<Z := hg.2.1 2 2
  have ap (p : I × I) : 0<A p := mul_pos (axisA_pos hg prim _) (axisA_pos hg prim _)
  have credit (a : Axis) : 0<score hg a (P a) (Q a) := by
    have d := hS a
    have wh : 0 ≤ (∏ i : I, (strip (fun i j => atAxis g a j i) i:ℤ))^4*g 2 2^4 := by positivity
    omega
  have per (p : I × I) : A p^2*Z^12<3^6*k p^2*(U p)^6*s p := by
    let r := p.1
    let c := p.2
    let a : Axis := .inl r
    let b : Axis := .inr c
    let T := privateScale hg a*privateScale hg b
    have tp : 0<T := mul_pos (privateScale_pos hg prim _) (privateScale_pos hg prim _)
    have F : T*A p=fCross hg r c := by
      dsimp [T,A,a,b,r,c,fCross]
      rw [show (privateScale hg (.inl p.1)*privateScale hg (.inr p.2))*
          (axisA hg (.inl p.1)*axisA hg (.inr p.2))=
          (axisA hg (.inl p.1)*privateScale hg (.inl p.1))*
          (axisA hg (.inr p.2)*privateScale hg (.inr p.2)) by ring,axisA_factor,axisA_factor]
    have eq : scale hg a*scale hg b=T*(N p*U p) := by
      rw [partition p,←content_eq hg prim a,←content_eq hg prim b]
      dsimp [T,a,b,r,c]
      ring
    have h := exact_cross_gap hg prim (lineAt hg a) (lineAt hg b)
    change Z^4 < k p*(scale hg a*scale hg b)^3 at h
    rw [eq] at h
    have kp : 0<k p := pos_of_mul_pos_left ((pow_pos zp 4).trans h)
      (pow_nonneg (mul_nonneg tp.le (mul_nonneg (positive p).1.le (positive p).2.le)) 3)
    have fn : fCross hg r c*(N p)^3<3*Z^2 := by
      have hh := corner_range hg r c
      exact (Int.le_of_dvd (mul_pos (by decide) hh.1) (matched p)).trans_lt
        (mul_lt_mul_of_pos_left hh.2 (by decide))
    have h1 := mul_lt_mul_of_pos_left h (mul_pos tp (ap p))
    have h2 := mul_lt_mul_of_pos_left fn (mul_pos kp (pow_pos (mul_pos tp (positive p).2) 3))
    have bound : (T*A p)*Z^2<3*k p*(T*U p)^3 := by
      apply lt_of_mul_lt_mul_left (a:=Z^2) _ (sq_nonneg Z)
      rw [F]
      rw [F] at h1
      linear_combination (norm := (ring_nf; omega)) h1+h2
    have hv (x y : Axis) (he : atAxis g y = fun i j => atAxis g x j i) :
        (privateScale hg y)^4*Z^4<9*score hg x (P x) (Q x) := by
      have le := private_le_strips hg y
      rw [he] at le
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Int.natCast_nonneg _) le 4) (by positivity)).trans_lt (hS x)
    have hhor := hv a b rfl
    have hver := hv b a rfl
    have ht := mul_lt_mul'' hhor hver (by positivity) (by positivity)
    have credits : T^4*Z^8 < 81*s p := by
      unfold T s
      dsimp only [a,b,r,c] at ht ⊢
      linear_combination (norm := (ring_nf; omega)) ht
    exact private_compensated_sharp zp tp (ap p).le bound credits
  have aa : (∏ p, A p)=(totalC hg*totalG hg)^3 := by
    rw [show (∏ p, A p)=((∏ a : Axis, axisA hg a))^3 from across_prod _,axisA_prod hg prim]
  have kk : (∏ p, k p)=((∏ a : Axis,gap hg a))^3 := across_prod _
  have ss : (∏ p, s p)=((∏ a : Axis,score hg a (P a) (Q a)))^3 :=
    across_prod (fun a => score hg a (P a) (Q a))
  have nine := nine_crossings zp ap per aa kk counts ss
  have cc : J*L∣totalC hg := by
    have d : totalG hg ∣ totalC hg := by
      unfold totalG sharedProduct totalC
      push_cast
      apply Finset.prod_dvd_prod_of_dvd
      intro a _
      exact ⟨privateScale hg a,by rw [mul_comm,content_eq hg prim]⟩
    exact total.trans d
  have av := averaged_phase_cancel_sharp
    (show totalC hg=(totalC hg/(J*L))*(J*L) from (Int.ediv_mul_cancel cc).symm)
    (show totalG hg=(totalG hg/(J*L))*(J*L) from (Int.ediv_mul_cancel total).symm) nine
  have av' : ((totalC hg/(J*L))*(totalG hg/(J*L)))^2*Z^36 <
      3^18*(∏ a : Axis,gap hg a)^2*(∏ a : Axis,score hg a (P a) (Q a))*(Jb*J0)^2 := by
    rw [←splitJ]
    exact av
  let R := (ordinaryPart hg prim:ℤ)^4*((onePowerPart hg prim:ℤ)/Jb)*(content g:ℤ)*
    (ordinaryStrip hg prim:ℤ)
  have be : ((onePowerPart hg prim:ℤ)/Jb)*Jb=(onePowerPart hg prim:ℤ) := Int.ediv_mul_cancel subpart
  have bp : 0<((onePowerPart hg prim:ℤ)/Jb) := by
    apply pos_of_mul_pos_left (b:=Jb) _ jbpos.le
    rw [be]
    exact_mod_cast supportedPart_pos _ _
  have rp : 0<R := by
    unfold R
    exact mul_pos (mul_pos (mul_pos
      (pow_pos (by exact_mod_cast supportedPart_pos _ _) 4) bp) (by exact_mod_cast content_pos hg prim))
      (by exact_mod_cast supportedPart_pos _ _)
  have w := weighted_height hg prim
  have rwB : R*Jb=(ordinaryPart hg prim:ℤ)^4*(onePowerPart hg prim:ℤ)*
      (content g:ℤ)*(ordinaryStrip hg prim:ℤ) := by
    unfold R
    linear_combination (ordinaryPart hg prim:ℤ)^4*(content g:ℤ)*(ordinaryStrip hg prim:ℤ)*be
  rw [←rwB] at w
  exact ⟨P,Q,pe,qe,fun a => ⟨pd a,qd a⟩,
    WholeSquareSexticMixedCredit.combined_marking_budget zp rp jbpos.le
      (Finset.prod_nonneg fun a _ => (credit a).le) av' w⟩

#print axioms axisA_prod
#print axioms scores_exist
#print axioms actual_average

end OMA.SemiMagicCubes.WholeSquareSexticActualAverage
