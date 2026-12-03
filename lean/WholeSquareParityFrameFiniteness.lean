import WholeSquareParityMordellRelations
import WholeSquareTieTorusDivisors
import WholeSquareTieDemjanenko
import WholeSquareScoreFrames
import WholeSquareParityFrameDirection

/-! The two parity Mordell frames, their open incidence graph and the single-tie boundary. -/
namespace OMA.SemiMagicCubes.WholeSquareParityFrameFiniteness

section
variable {F : Type*} [Field F]

def frame (u v w s : F) := (v-w)*(s-u)/((v-u)*(s-w))
def last (u v w : F) := (v-w)/(v-u)

theorem mordell_frame [CharZero F] {p q t : F} (pq : p≠q) (pn : p≠0) (tn : t≠0) (tp : t≠p) :
    let y := WholeSquareParityMordellRelations.ordinate p q t
    (y-1)/(y+1) = p*(t-q)/(q*(t-p)) := by
  by_cases qn : q=0
  · subst q; simp [WholeSquareParityMordellRelations.ordinate,pn]
  · have yd : WholeSquareParityMordellRelations.ordinate p q t+1 =
        -2*q*(t-p)/(t*(p-q)) := by
      unfold WholeSquareParityMordellRelations.ordinate
      field_simp [tn,sub_ne_zero.mpr pq]; ring
    dsimp only
    rw [yd]
    unfold WholeSquareParityMordellRelations.ordinate
    field_simp [tn,qn,sub_ne_zero.mpr pq,sub_ne_zero.mpr tp]
    ring

/-- Physical normalized ordinate, sending the nonpivot entries B,C and
pivot A to 0,1,infinity in that order. -/
theorem physical_frame [CharZero F] {p q t : F} (dn : p-q≠0) (tn : t≠0) :
    (1+WholeSquareParityMordellRelations.ordinate p q t)/2 =
      q*(p-t)/((p-q)*t) := by
  unfold WholeSquareParityMordellRelations.ordinate
  field_simp [dn,tn]; ring

theorem physical_kummer [CharZero F] {x y k : F} (kn : k≠0) (h : y^2=x^3+k^2) :
    let f := (1+y/k)/2
    x^3=4*k^2*f*(f-1) := by
  dsimp only
  field_simp [kn]
  linear_combination -4*h

def crossInc (u v w U V W : F) : Prop :=
  U*w=W*u ∧ V*(1-w)=W*(1-u) ∧ (1-U)*w=(1-W)*v ∧ (1-V)*(1-w)=(1-W)*(1-v)

theorem frame_graph {u v w : F} (uv : v≠u) (w0 : w≠0) (w1 : 1-w≠0) :
    crossInc u v w (frame u v w 0) (frame u v w 1) (last u v w) := by
  unfold crossInc frame last
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [sub_ne_zero.mpr uv,w0,w1] <;> ring

theorem graph_unique {u v w U V W : F} (h : crossInc u v w U V W)
    (uv : v≠u) (w0 : w≠0) (w1 : 1-w≠0) :
    W=last u v w ∧ U=W*u/w ∧ V=W*(1-u)/(1-w) := by
  refine ⟨(eq_div_iff (sub_ne_zero.mpr uv)).mpr ?_, (eq_div_iff w0).mpr h.1,
    (eq_div_iff w1).mpr h.2.1⟩
  linear_combination h.1+h.2.2.1

theorem graph_symmetric {u v w U V W : F} (h : crossInc u v w U V W) :
    crossInc U V W u v w := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨by linear_combination -h1, by linear_combination -h3, by linear_combination -h2, by linear_combination -h4⟩

def branch (t : F) := t*(1-t)

theorem six_radical_relation {u v w U V W : F} (h : crossInc u v w U V W) :
    branch U*branch V*(branch w)^2 = branch u*branch v*(branch W)^2 := by
  unfold branch
  obtain ⟨a,b,c,d⟩ := h
  calc
    _ = (U*w)*(V*(1-w))*((1-U)*w)*((1-V)*(1-w)) := by ring
    _ = _ := by rw [a,b,c,d]; ring

theorem radical_ratios {u v w U V W : F} (h : crossInc u v w U V W) :
    branch U*w^2=branch W*u*v ∧ branch V*(1-w)^2=branch W*(1-u)*(1-v) := by
  obtain ⟨a,b,c,d⟩ := h
  unfold branch
  constructor
  · calc
      _ = (U*w)*((1-U)*w) := by ring
      _ = _ := by rw [a,c]; ring
  · calc
      _ = (V*(1-w))*((1-V)*(1-w)) := by ring
      _ = _ := by rw [b,d]; ring

/-- The divisors v=w,u=1,v=1,w=1,u=0 detect the five generator exponents. -/
theorem kummer_pivots {a b c d e : ZMod 3}
    (vw : d=0) (u1 : a=0) (v1 : b=0) (w1 : c=0) (u0 : a+e=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 :=
  ⟨u1,v1,w1,vw,by simpa only [u1,zero_add] using u0⟩

/-- Rationality picks one of the three geometric Kummer components. -/
theorem rational_component {u v w U V W a b c A B C ke ko : ℚ}
    (h : crossInc u v w U V W) (ha : a^3= -4*ke^2*branch u)
    (hb : b^3= -4*ke^2*branch v) (hc : c^3= -4*ke^2*branch w)
    (hA : A^3= -4*ko^2*branch U) (hB : B^3= -4*ko^2*branch V)
    (hC : C^3= -4*ko^2*branch W) :
    A*B*C*ke^2*branch w = a*b*c*ko^2*branch W := by
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  simp only [mul_pow,ha,hb,hc,hA,hB,hC]
  linear_combination -64*ko^6*ke^6*(branch W)*(branch w)*(six_radical_relation h)

theorem kummer_coord {x y k : F} (curve : y^2=x^3+k^2) (yn : y+k≠0) :
    let t := (y-k)/(y+k)
    2*k*(x/(y+k))^3 = branch t := by
  dsimp [branch]
  field_simp [yn]
  linear_combination -2*k*curve

/-- At an ordinary parameter value any collision in the odd frame is triple. -/
theorem collision {u v w U V W : F} (h : crossInc u v w U V W)
    (W0 : W≠0) (W1 : W≠1) (two : u=v ∨ v=w ∨ w=u) : u=v ∧ v=w := by
  have e : W*(v-u)=v-w := by linear_combination h.1+h.2.2.1
  rcases two with d|d|d
  · rw [d,sub_self,mul_zero] at e
    exact ⟨d,sub_eq_zero.mp e.symm⟩
  · rw [d,sub_self] at e
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left W0)).symm.trans d.symm,d⟩
  · have zero : (W-1)*(v-u)=0 := by rw [d] at e; linear_combination e
    have := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr W1))
    exact ⟨this.symm,this.trans d.symm⟩

theorem special_fibres {x k t : ℚ} (curve : x^3=4*k^2*t*(t-1)) (kn : k≠0)
    (ht : t = -1 ∨ t = 2 ∨ t = 1/2) : ∃ q : ℚ,k=q^3 := by
  have takeCube {z : ℚ} (h : z^3=k^2) : ∃ q : ℚ,k=q^3 := by
    refine ⟨z^2/k,?_⟩
    field_simp [kn]
    linear_combination -(z^3+k^2)*h
  rcases ht with ht|ht|ht <;> subst t
  · exact takeCube (z:= x/2) (by linarith only [curve])
  · exact takeCube (z:= x/2) (by linarith only [curve])
  · exact takeCube (z:= -x) (by linarith only [curve])

end

/-- The six actions on the three real complementary intervals. -/
def arc (t : ℚ) : Fin 3 := if t<0 then 0 else if t<1 then 1 else 2

def cyc (t : ℚ) := 1/(1-t)
def cyc2 (t : ℚ) := (t-1)/t

theorem cycle_intervals {t : ℚ} (t0 : t≠0) (t1 : t≠1) :
    arc t ≠ arc (cyc t) ∧ arc t ≠ arc (cyc2 t) ∧ arc (cyc t) ≠ arc (cyc2 t) := by
  have left {z : ℚ} (h : z<0) : arc z=0 := if_pos h
  have middle {z : ℚ} (h : 0<z) (l : z<1) : arc z=1 := by rw [arc,if_neg (not_lt.mpr h.le),if_pos l]
  have right {z : ℚ} (h : 1<z) : arc z=2 := by rw [arc,if_neg (by linarith : ¬z<0),if_neg (not_lt.mpr h.le)]
  unfold cyc cyc2
  rcases lt_or_gt_of_ne t0 with h|h
  · have a : 0 < 1/(1-t) := div_pos (by norm_num) (by linarith)
    have b : 1/(1-t)<1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have c : 1 < (t-1)/t := (lt_div_iff_of_neg h).mpr (by linarith)
    rw [left h,middle a b,right c]; decide
  · rcases lt_or_gt_of_ne t1 with l|l
    · have a : 1 < 1/(1-t) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
      have b : (t-1)/t < 0 := div_neg_of_neg_of_pos (by linarith) h
      rw [middle h l,right a,left b]; decide
    · have a : 1/(1-t)<0 := div_neg_of_pos_of_neg (by norm_num) (by linarith)
      have b : 0 < (t-1)/t := div_pos (by linarith) h
      have c : (t-1)/t < 1 := (div_lt_iff₀ h).mpr (by linarith)
      rw [right l,left a,middle b c]; decide

/-- At a positive point the repeated arc rule is stable under every
permutation of the three complementary intervals. -/
theorem physical_arcs {a b c : Fin 3} (repeatArc : a=b ∨ b=c ∨ c=a)
    (allDifferent : a≠b ∧ a≠c ∧ b≠c) : False := by rcases repeatArc with h|h|h <;> grind

def anh (i : Fin 6) (t : ℚ) : ℚ := ![t,1-t,1/t,t/(t-1),1/(1-t),(t-1)/t] i

theorem fixed_tests {t : ℚ} (t0 : t≠0) (t1 : t≠1) :
    (anh 1 t=t → t=1/2) ∧ (anh 2 t=t → t = -1) ∧ (anh 3 t=t → t=2) ∧
    anh 4 t≠t ∧ anh 5 t≠t := by
  change (1-t=t → _) ∧ (1/t=t → _) ∧ (t/(t-1)=t → _) ∧ (1/(1-t)≠t) ∧ ((t-1)/t≠t)
  have tn : t-1 ≠ 0 := sub_ne_zero.mpr t1
  have nt : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm t1)
  refine ⟨by intro h; linarith,?_,?_,?_,?_⟩
  · intro h
    have hh := (div_eq_iff t0).mp h
    have z : (t-1)*(t+1)=0 := by linear_combination -hh
    exact (by have := (mul_eq_zero.mp z).resolve_left tn; linarith)
  · intro h
    have hh := (div_eq_iff tn).mp h
    have z : t*(t-2)=0 := by linear_combination -hh
    have := (mul_eq_zero.mp z).resolve_left t0
    linarith
  · intro h
    have hh := (div_eq_iff nt).mp h
    nlinarith [sq_nonneg (2*t-1)]
  · intro h
    have hh := (div_eq_iff t0).mp h
    nlinarith [sq_nonneg (2*t-1)]

theorem fixed_witnesses : ∀ i : Fin 6, i=1 ∨ i=2 ∨ i=3 →
    ∃ t : ℚ, t≠0 ∧ t≠1 ∧ anh i t=t ∧ ∀ j : Fin 6, anh j t=t → j=0 ∨ j=i := by
  intro i hi
  rcases hi with rfl|rfl|rfl
  · refine ⟨1/2,by norm_num,by norm_num,?_,?_⟩
    · change 1-(1/2:ℚ)=1/2; norm_num
    · intro j h
      obtain ⟨f1,f2,f3,f4,f5⟩ := fixed_tests (t:=(1/2:ℚ)) (by norm_num) (by norm_num)
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have bad := f2 h; norm_num at bad
      · have bad := f3 h; norm_num at bad
      · exact (f4 h).elim
      · exact (f5 h).elim
  · refine ⟨-1,by norm_num,by norm_num,?_,?_⟩
    · change 1/(-1:ℚ)= -1; norm_num
    · intro j h
      obtain ⟨f1,f2,f3,f4,f5⟩ := fixed_tests (t:=(-1:ℚ)) (by norm_num) (by norm_num)
      fin_cases j
      · exact Or.inl rfl
      · have bad := f1 h; norm_num at bad
      · exact Or.inr rfl
      · have bad := f3 h; norm_num at bad
      · exact (f4 h).elim
      · exact (f5 h).elim
  · refine ⟨2,by norm_num,by norm_num,?_,?_⟩
    · change (2:ℚ)/(2-1)=2; norm_num
    · intro j h
      obtain ⟨f1,f2,f3,f4,f5⟩ := fixed_tests (t:=(2:ℚ)) (by norm_num) (by norm_num)
      fin_cases j
      · exact Or.inl rfl
      · have bad := f1 h; norm_num at bad
      · have bad := f2 h; norm_num at bad
      · exact Or.inr rfl
      · exact (f4 h).elim
      · exact (f5 h).elim

/-- If all three odd functions move, set the first to t. Triple
collision excludes every transposition from the two remaining actions. -/
theorem all_moving {i j : Fin 6} (i0 : i≠0) (j0 : j≠0) (ij : i≠j)
    (coll : ∀ t : ℚ,t≠0 → t≠1 → ((anh i t=t ∨ anh j t=t) → anh i t=t ∧ anh j t=t)) :
    (i=4 ∧ j=5) ∨ (i=5 ∧ j=4) := by
  have no (a b : Fin 6) (bn : b≠0) (ab : a≠b)
      (imp : ∀ t : ℚ, t≠0 → t≠1 → anh a t=t → anh b t=t) : ¬ (a=1 ∨ a=2 ∨ a=3) := by
    intro h
    obtain ⟨t,t0,t1,ta,unique⟩ := fixed_witnesses a h
    rcases unique b (imp t t0 t1 ta) with hb|hb
    · exact bn hb
    · exact ab hb.symm
  have hi := no i j j0 ij (fun t a b h => (coll t a b (Or.inl h)).2)
  have hj := no j i i0 ij.symm (fun t a b h => (coll t a b (Or.inr h)).1)
  omega

/-- Extracting any one moving orbit leaves one of these three possibilities
for the other odd-frame entries after changing the parameter and labels. -/
def ordinary (t : ℚ) := t≠0 ∧ t≠1
def tripleOnly (f g : ℚ → ℚ) := ∀ t : ℚ, ordinary t →
  (t=f t ∨ f t=g t ∨ g t=t) → t=f t ∧ f t=g t

theorem one_moving {a b : ℚ} (aOrd : ordinary a) (ab : a≠b) :
    ¬ tripleOnly (fun _ => a) (fun _ => b) := by
  intro h; exact ab (h a aOrd (Or.inl rfl)).2

theorem two_moving {a : ℚ} (aOrd : ordinary a) {i : Fin 6} (in' : i≠0)
    (coll : tripleOnly (anh i) (fun _ => a)) : a = -1 ∨ a=2 ∨ a=1/2 := by
  have fix := (coll a aOrd (Or.inr (Or.inr rfl))).1.symm
  obtain ⟨f1,f2,f3,f4,f5⟩ := fixed_tests aOrd.1 aOrd.2
  fin_cases i <;> first | exact (in' rfl).elim | exact Or.inr (Or.inr (f1 fix)) |
    exact Or.inl (f2 fix) | exact Or.inr (Or.inl (f3 fix)) | exact (f4 fix).elim | exact (f5 fix).elim

theorem three_moving {i j : Fin 6} (i0 : i≠0) (j0 : j≠0) (ij : i≠j)
    (coll : tripleOnly (anh i) (anh j)) {t : ℚ} (ot : ordinary t) :
    let a := arc t
    let b := arc (anh i t)
    let c := arc (anh j t)
    ¬(a=b ∨ b=c ∨ c=a) := by
  have h := all_moving i0 j0 ij (fun q q0 q1 d => by
    have r := coll q ⟨q0,q1⟩ (d.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inr h)))
    exact ⟨r.1.symm,r.2.symm.trans r.1.symm⟩)
  obtain ⟨a,b,c⟩ := cycle_intervals ot.1 ot.2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [anh,cyc,cyc2] at * <;> tauto

/-- Each case records functions after freezing every other translation
orbit at a rational physical base point. -/
inductive Released : Prop
  | one (a b : ℚ) (ordinaryA : ordinary a) (different : a≠b)
      (collisions : tripleOnly (fun _ => a) (fun _ => b)) : Released
  | two (a x k : ℚ) (i : Fin 6) (oi : i≠0) (oa : ordinary a)
      (eqn : x^3=4*k^2*a*(a-1)) (kn : k≠0) (noncube : ¬∃ r : ℚ,k=r^3)
      (collisions : tripleOnly (anh i) (fun _ => a)) : Released
  | three (i j : Fin 6) (i0 : i≠0) (j0 : j≠0) (ij : i≠j)
      (collisions : tripleOnly (anh i) (anh j)) (t : ℚ) (ot : ordinary t)
      (repeatArc : arc t=arc (anh i t) ∨ arc (anh i t)=arc (anh j t) ∨ arc (anh j t)=arc t) : Released

theorem no_released : ¬Released := by
  rintro (⟨a,b,oa,h,c⟩ | ⟨a,x,k,i,oi,oa,e,kn,nc,c⟩ | ⟨i,j,i0,j0,ij,c,t,ot,r⟩)
  · exact one_moving oa h c
  · exact nc (special_fibres e kn (two_moving oa oi c))
  · exact three_moving i0 j0 ij c ot r

theorem finite_open {G M : Type*} (P : Set G) (marks : G → M)
    (cosets : Set (Set M)) (ml : cosets.Finite)
    (cover : ∀ g∈P,∃ z∈cosets,marks g∈z)
    (release : ∀ z∈cosets, ¬z.Subsingleton → (∃ g∈P, marks g∈z) → Released)
    (fibres : ∀ m : M,{g∈P | marks g=m}.Finite) : P.Finite := by
  classical
  let small := {z∈cosets | z.Subsingleton}
  have fs : small.Finite := ml.subset fun _ h => h.1
  have fm : (⋃ z∈small,z).Finite := fs.biUnion fun z hz => hz.2.finite
  apply (fm.biUnion fun m _ => fibres m).subset
  intro g hg
  obtain ⟨z,hz,mg⟩ := cover g hg
  have sub : z.Subsingleton := by
    by_contra h
    exact no_released (release z hz h ⟨g,hg,mg⟩)
  exact Set.mem_iUnion₂.mpr ⟨marks g,Set.mem_iUnion₂.mpr ⟨z,⟨hz,sub⟩,mg⟩,hg,rfl⟩

theorem finite_separate {A B : Type*} (P : Set (A×B)) (pieces : Set (Set A × Set B))
    (fp : pieces.Finite) (cover : ∀ p∈P,∃ q∈pieces,p∈q.1 ×ˢ q.2)
    (left : ∀ q∈pieces,∀ a∈q.1, q.2.Finite)
    (right : ∀ q∈pieces,∀ b∈q.2, q.1.Finite) : P.Finite := by
  apply (fp.biUnion (fun q hq => show (q.1 ×ˢ q.2).Finite from by
    by_cases ha : q.1.Nonempty
    · by_cases hb : q.2.Nonempty
      · exact (right q hq _ hb.choose_spec).prod (left q hq _ ha.choose_spec)
      · simp [Set.not_nonempty_iff_eq_empty.mp hb]
    · simp [Set.not_nonempty_iff_eq_empty.mp ha])).subset
  intro p hp
  obtain ⟨q,hq,h⟩ := cover p hp
  exact Set.mem_iUnion₂.mpr ⟨q,hq,h⟩

def framePair (a b : Fin 3 → ℚ) : Prop :=
  (a 1≠a 0 ∧ a 2≠0 ∧ 1-a 2≠0) ∧ (b 1≠b 0 ∧ b 2≠0 ∧ 1-b 2≠0) ∧
  crossInc (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)

theorem pair_symmetric {a b : Fin 3 → ℚ} (h : framePair a b) : framePair b a :=
  ⟨h.2.1,h.1,graph_symmetric h.2.2⟩

theorem pair_right_unique {a b c : Fin 3 → ℚ} (h : framePair a b) (h' : framePair a c) : b=c := by
  obtain ⟨x,y,z⟩ := graph_unique h.2.2 h.1.1 h.1.2.1 h.1.2.2
  obtain ⟨X,Y,Z⟩ := graph_unique h'.2.2 h'.1.1 h'.1.2.1 h'.1.2.2
  funext i; fin_cases i
  · change b 0=c 0; rw [y,Y,x,X]
  · change b 1=c 1; rw [z,Z,x,X]
  · exact x.trans X.symm

/-- The nonisogenous case supplies finitely many products of the two rational
projection sets. The incidence graph itself bounds both sides of any nonempty product. -/
theorem finite_split_frames (P : Set ((Fin 3 → ℚ) × (Fin 3 → ℚ)))
    (pieces : Set (Set (Fin 3 → ℚ) × Set (Fin 3 → ℚ))) (fp : pieces.Finite)
    (cover : ∀ p∈P,∃ q∈pieces,p∈q.1 ×ˢ q.2)
    (inc : ∀ q∈pieces,∀ a∈q.1,∀ b∈q.2,framePair a b) : P.Finite := by
  apply finite_separate P pieces fp cover
  · intro q hq a ha
    exact Set.Subsingleton.finite (fun _ hx _ hy => pair_right_unique (inc q hq a ha _ hx) (inc q hq a ha _ hy))
  · intro q hq b hb
    exact Set.Subsingleton.finite (fun _ hx _ hy => pair_right_unique (pair_symmetric (inc q hq _ hx b hb))
      (pair_symmetric (inc q hq _ hy b hb)))

section Tie
variable {F : Type*} [Field F]

def tieN (u w p : F) := p^2*(p+u-2)-w*((2*u-1)*p-u)
def tieNum (u p : F) := p^2*(p+u-2)
def tieDen (u p : F) := (2*u-1)*p-u

theorem critical_factor (u w p : F) :
    (2*p-1)*(p-u)^2*(p-w)-p*(p-1)*(2*(p-u)*(p-w)+(p-u)^2)
      = -(p-u)*tieN u w p := by unfold tieN; ring

theorem critical_fibres (u w p : F) :
    tieNum u p-tieDen u p=(p-1)^2*(p+u) ∧
    tieN u w p=(p^2-2*w*p+w)*u+p*(p^2-2*p+w) := by
  unfold tieN tieNum tieDen; constructor <;> ring

theorem reverse_fibres (w p : F) :
    p*(p^2-2*p+w)-(-p^2+2*w*p-w)=(p-1)*(p^2-w) := by ring

theorem critical_no_base [CharZero F] {u p : F} (u0 : u≠0) (u1 : u≠1) (num : tieNum u p=0) :
    tieDen u p≠0 := by
  intro den
  rcases mul_eq_zero.mp num with z|z
  · have pz : p=0 := pow_eq_zero_iff (by decide : 2≠0) |>.mp z
    subst p; simp [tieDen] at den; exact u0 den
  · have pz : p=2-u := by linear_combination z
    have bad : 2*(u-1)^2=0 := by rw [pz] at den; dsimp [tieDen] at den; linear_combination -den
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr u1))) bad

theorem tie_genus_counts :
    2*(4:ℤ)-2=3*(-2)+2*6 ∧ 2*(2:ℤ)-2=3*(-2)+2*4 ∧
    2*(7:ℤ)-2=3*(-2)+2*9 := by decide

/-- The two relevant cubic twists on the tie are generally independent. -/
def tieK (P Q : F) := 4*(Q-P)*(2-Q-P*Q)*(2-P-P*Q)
def tieC (P Q : F) := 4*(1-Q)*(1-P*Q)*(P-1)

theorem tie_twist_factor {P Q R : F} (h : (1-P*Q)*R=2-P-Q) :
    let j := (1-P)*(1-Q)*(1-R)
    let v := (Q-P)*(R-P)*(Q-R)
    (1-P*Q)^3*(4*j*v)=tieK P Q*((1-P)*(1-Q))^3 := by
  dsimp [tieK]
  have a : (1-P*Q)*(1-R) = -(1-P)*(1-Q) := by linear_combination -h
  have b : (1-P*Q)*(R-P) = (1-P)*(2-Q-P*Q) := by linear_combination h
  have c : (1-P*Q)*(Q-R) = -(1-Q)*(2-P-P*Q) := by linear_combination -h
  calc
    _ = 4*(1-P)*(1-Q)*(Q-P)*((1-P*Q)*(1-R))*((1-P*Q)*(R-P))*((1-P*Q)*(Q-R)) := by ring
    _ = _ := by rw [a,b,c]; ring

theorem boundary_orders (s : F) :
    tieC s s=4*(1-s)*(1-s^2)*(s-1) ∧
    tieK 1 s=4*(s-1)*(2-2*s)*(1-s) ∧
    (2-s-s*s)*(2-s-s*s)=(2-s-s^2)^2 ∧
    4*(1-s)*(1-1*s)=4*(1-s)^2 := by
  unfold tieC tieK; exact ⟨by ring,by ring,by ring,by ring⟩

end Tie


open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareScoreFrames
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquareParityMordell (evenK oddK)

def sameClass (K k : ℚ) : Prop := ∃ s : ℚ, s≠0 ∧ K=k*s^3

def classPair (e o : ℚ) : Set (Grid ℤ) :=
  {g ∈ candidates | sameClass (evenK g) e ∧ sameClass (oddK g) o}

/-- The projective matrix of the frame with labelled anchors A,B,C. -/
def frameMatrix (a b c : ℚ) : Fin 4 → ℚ :=
  ![a-c,(c-a)*b,b-c,(c-b)*a]

def frameGood (v : Fin 3 → ℚ) :=
  v 2-v 0≠0 ∧ v 1-v 2≠0 ∧ v 0-v 1≠0

def chartCoords (g : Grid ℤ) (i : Fin 3) : ℚ :=
  WholeSquareParityFrameCosetChecks.frameAt (E g 0) (E g 1) (E g 2) (O g i)

theorem physical_frame_open {e o : ℚ} (en : e≠0) {g : Grid ℤ} (hg : g∈classPair e o) :
    frameGood (E g) ∧ ∀ i,O g i ≠ E g 0 := by
  obtain ⟨r,rn,eq⟩ := hg.2.1
  have nz : evenK g≠0 := eq ▸ mul_ne_zero en (pow_ne_zero _ rn)
  change 4*(E g 1-E g 0)*(E g 2-E g 0)*(SixGaps.gapProduct g:ℚ)*
    ((E g 1-E g 0)-(E g 2-E g 0))≠0 at nz
  obtain ⟨_,ax,ay,xb,_,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1.1
  constructor
  · refine ⟨fun h => nz (by rw [h]; ring),?_,?_⟩
    · intro h; apply nz; rw [sub_eq_zero.mp h]; ring
    · intro h; apply nz; rw [sub_eq_zero.mp h]; ring
  · have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    have lift {a b : ℤ} (h : a<b) : (b:ℚ)^3≠(a:ℚ)^3 :=
      (mono (show (a:ℚ)<b by exact_mod_cast h)).ne'
    intro i; fin_cases i
    · exact lift ax
    · exact lift ay
    · exact lift ((ax.trans xb).trans bz)

theorem frame_matrix_det (a b c : ℚ) :
    let L := frameMatrix a b c
    L 0*L 3-L 1*L 2=(c-a)*(b-c)*(a-b) := by dsimp [frameMatrix]; ring

/-- Invert the second homogeneous frame on the first. The cross product
also applies at the pole anchors, so all six outputs are certified finite. -/
theorem same_coords_orbit {g h : Grid ℤ} (good : frameGood (E g)) (good' : frameGood (E h))
    (away : ∀ i,O g i≠E g 0) (away' : ∀ i,O h i≠E h 0)
    (coord : chartCoords g=chartCoords h) : sameOrbit g h := by
  let L := frameMatrix (E g 0) (E g 1) (E g 2)
  let R := frameMatrix (E h 0) (E h 1) (E h 2)
  let A := R 3*L 0-R 1*L 2
  let B := R 3*L 1-R 1*L 3
  let C := R 0*L 2-R 2*L 0
  let D := R 0*L 3-R 2*L 1
  have det : A*D-B*C≠0 := by
    have fac : A*D-B*C=(L 0*L 3-L 1*L 2)*(R 0*R 3-R 1*R 2) := by dsimp only [A,B,C,D]; ring
    rw [fac,show L 0*L 3-L 1*L 2=_ from frame_matrix_det _ _ _,show R 0*R 3-R 1*R 2=_ from frame_matrix_det _ _ _]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero good.1 good.2.1) good.2.2)
      (mul_ne_zero (mul_ne_zero good'.1 good'.2.1) good'.2.2)
  let cross := fun s t : ℚ => (L 0*s+L 1)*(R 2*t+R 3)=(L 2*s+L 3)*(R 0*t+R 1)
  have send {s t : ℚ} (eq : cross s t) : C*s+D≠0 ∧ t=mobius A B C D s := by
    have coord' : A*s+B=t*(C*s+D) := by dsimp only [A,B,C,D]; dsimp only [cross] at eq; linear_combination eq
    have den : C*s+D≠0 := by
      intro z; rw [z,mul_zero] at coord'; apply det; linear_combination A*z-C*coord'
    exact ⟨den,(eq_div_iff den).mpr coord'.symm⟩
  have anchors (i : Fin 3) : cross (E g i) (E h i) := by
    fin_cases i <;> dsimp [cross,L,R,frameMatrix] <;> ring
  have opposite (i : Fin 3) : cross (O g i) (O h i) := by
    have e := congrFun coord i
    change _/_=_/_ at e
    have ea := (div_eq_div_iff (mul_ne_zero good.2.1 (sub_ne_zero.mpr (away i)))
      (mul_ne_zero good'.2.1 (sub_ne_zero.mpr (away' i)))).mp e
    dsimp [cross,L,R,frameMatrix]
    linear_combination ea
  exact ⟨A,B,C,D,det,fun i => (send (anchors i)).1,fun i => (send (opposite i)).1,
    funext (fun i => (send (anchors i)).2),funext (fun i => (send (opposite i)).2)⟩

theorem finite_chart_fibre {e o : ℚ} (en : e≠0)
    (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness) (t : Fin 3 → ℚ) :
    {g∈classPair e o | chartCoords g=t}.Finite := by
  by_cases ex : ∃ g∈classPair e o, chartCoords g=t
  · obtain ⟨g,hg,gt⟩ := ex
    have sub : ({g} : Set (Grid ℤ)) ⊆ candidates := Set.singleton_subset_iff.mpr hg.1
    apply (finite_from_orbits G RF SF (Set.finite_singleton g) sub).subset
    rintro h ⟨hh,ht⟩
    obtain ⟨go,ga⟩ := physical_frame_open en hg
    obtain ⟨ho,ha⟩ := physical_frame_open en hh
    exact ⟨hh.1,g,Set.mem_singleton g,same_coords_orbit go ho ga ha (gt.trans ht.symm)⟩
  · apply Set.finite_empty.subset
    rintro g ⟨hg,gt⟩
    exact (ex ⟨g,hg,gt⟩).elim

/-- The arithmetic geometry supplies the cosets and their elliptic directions.
The four-model theorem transfers each surviving configuration to full grids. -/
theorem finite_class_pair {M : Type*} {e o : ℚ} (en : e≠0) (on' : o≠0)
    (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (marks : Grid ℤ → M) (cosets : Set (Set M)) (ml : cosets.Finite)
    (cover : ∀ g∈classPair e o,∃ z∈cosets,marks g∈z)
    (release : e≠0 → o≠0 → ∀ z∈cosets, ¬z.Subsingleton →
      (∃ g∈classPair e o, marks g∈z) → Released)
    (project : M → Fin 3 → ℚ) (coords : ∀ g∈classPair e o,project (marks g)=chartCoords g) :
    (classPair e o).Finite := by
  apply finite_open _ marks cosets ml cover (release en on')
  intro t
  apply (finite_chart_fibre (o:=o) en G RF SF (project t)).subset
  rintro g ⟨hg,gt⟩
  exact ⟨hg,(coords g hg).symm.trans (congrArg project gt)⟩

theorem finite_with_split_pieces {e o : ℚ} (en : e≠0)
    (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (other : Grid ℤ → Fin 3 → ℚ)
    (pieces : Set (Set (Fin 3 → ℚ) × Set (Fin 3 → ℚ))) (fp : pieces.Finite)
    (cover : ∀ g∈classPair e o,∃ q∈pieces,chartCoords g∈q.1 ∧ other g∈q.2)
    (inc : ∀ q∈pieces,∀ a∈q.1,∀ b∈q.2,framePair a b) : (classPair e o).Finite := by
  let P := (fun g => (chartCoords g,other g)) '' classPair e o
  have fin : P.Finite := finite_split_frames P pieces fp (by
    rintro _ ⟨g,hg,rfl⟩; exact cover g hg) inc
  apply ((fin.image Prod.fst).biUnion fun t _ => finite_chart_fibre (o:=o) en G RF SF t).subset
  intro g hg
  exact Set.mem_iUnion₂.mpr ⟨chartCoords g,⟨_,⟨g,hg,rfl⟩,rfl⟩,hg,rfl⟩

theorem finite_class_menu {menu : Set (ℚ × ℚ)} (fm : menu.Finite)
    (pair : ∀ k∈menu,(classPair k.1 k.2).Finite) :
    {g | ∃ k∈menu,g∈classPair k.1 k.2}.Finite :=
  (fm.biUnion pair).subset (fun _ ⟨k,hk,h⟩ => Set.mem_iUnion₂.mpr ⟨k,hk,h⟩)


open WholeSquareParityFrameDirection

theorem class_pair_strict {e o : ℚ} (en : e≠0) (on' : o≠0) {g : Grid ℤ} (hg : g∈classPair e o) :
    WholeSquareCyclicGrowth.b g≠WholeSquareCyclicGrowth.c g ∧
    WholeSquareCyclicGrowth.x g≠WholeSquareCyclicGrowth.y g := by
  obtain ⟨r,rn,eq⟩ := hg.2.1
  obtain ⟨t,tn,eq'⟩ := hg.2.2
  have ez : evenK g≠0 := eq ▸ mul_ne_zero en (pow_ne_zero _ rn)
  have oz : oddK g≠0 := eq' ▸ mul_ne_zero on' (pow_ne_zero _ tn)
  constructor
  · intro h; apply ez; unfold evenK WholeSquareParityMordell.twist; rw [h]; ring
  · intro h; apply oz; unfold oddK WholeSquareParityMordell.twist; rw [h]; ring

/-- The arithmetic geometry supplies an elliptic direction and the pullbacks
of the four products of nonzero rational functions along it. -/
structure DirectionData (G H : Type*) [AddCommGroup G] [CommGroup H] (v : Fin 6 → ℚ) where
  mult : WholeSquareMixedCubicDivisors.MultiplicationData G
  chart : FlexChart G
  proj : Fin 6 → Projection G
  base : ∀ i,(proj i).read chart=v i
  factors : Fin 6 → Bool → H
  divisor : Additive H →+ (G → ℤ)
  incidence : FunctionEquations factors
  pullback : ∀ i w Q, divisor (Additive.ofMul (factors i w)) Q=3*((proj i).term chart w).ord Q
  moving : ∃ i,(proj i).level≠0

theorem direction_impossible {G H : Type*} [AddCommGroup G] [CommGroup H] {e o : ℚ}
    (en : e≠0) (on' : o≠0) {g : Grid ℤ} (hg : g∈classPair e o)
    (d : DirectionData G H (gridFrameReads g)) : False := by
  obtain ⟨bc,xy⟩ := class_pair_strict en on' hg
  obtain ⟨i,hi⟩ := d.moving
  exact hi (no_physical_grid_direction hg.1.1 bc xy d.mult d.chart d.proj d.base
    d.factors d.divisor d.incidence d.pullback i)

/-- The remaining inputs are the geometrically defined Mordell–Lang pieces,
their elliptic directions through physical points and the full-lift finiteness inputs. -/
theorem finite_with_directions {M G H : Type*} [AddCommGroup G] [CommGroup H]
    {e o : ℚ} (en : e≠0) (on' : o≠0)
    (S : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (marks : Grid ℤ → M) (cosets : Set (Set M)) (ml : cosets.Finite)
    (cover : ∀ g∈classPair e o,∃ z∈cosets,marks g∈z)
    (direction : ∀ z∈cosets, ¬z.Subsingleton → ∀ g∈classPair e o,marks g∈z →
      Nonempty (DirectionData G H (gridFrameReads g)))
    (project : M → Fin 3 → ℚ) (coords : ∀ g∈classPair e o,project (marks g)=chartCoords g) :
    (classPair e o).Finite := by
  apply finite_class_pair en on' S RF SF marks cosets ml cover _ project coords
  rintro _ _ z hz hn ⟨g,hg,hz'⟩
  obtain ⟨d⟩ := direction z hz hn g hg hz'
  exact (direction_impossible en on' hg d).elim

def gapClass (d : ℚ) : Set (Grid ℤ) :=
  {g ∈ candidates | (evenK g=0 ∨ oddK g=0) ∧ sameClass (SixGaps.gapProduct g) d}

theorem tie_iff {g : Grid ℤ} (hg : g∈candidates) :
    (evenK g=0 ↔ WholeSquareCyclicGrowth.b g=WholeSquareCyclicGrowth.c g) ∧
    (oddK g=0 ↔ WholeSquareCyclicGrowth.x g=WholeSquareCyclicGrowth.y g) := by
  obtain ⟨e,o⟩ := WholeSquareParityMordell.grid_marks hg
  refine ⟨⟨fun h => Classical.byContradiction (fun neq => (e neq).2 h),?_⟩,
    ⟨fun h => Classical.byContradiction (fun neq => (o neq).2 h),?_⟩⟩
  · intro h; unfold evenK WholeSquareParityMordell.twist; rw [h]; ring
  · intro h; unfold oddK WholeSquareParityMordell.twist; rw [h]; ring

/-- A single criterion for an arbitrary collection of full grids. Only
the tied stratum uses the gap-product menu. -/
theorem finite_iff_menus {S : Set (Grid ℤ)} (sub : S⊆candidates)
    (strictFibres : ∀ e o : ℚ,e≠0 → o≠0 → (classPair e o).Finite)
    (tieFibres : ∀ d : ℚ,(gapClass d).Finite) :
    S.Finite ↔ ∃ pairs : Set (ℚ×ℚ), ∃ gaps : Set ℚ, pairs.Finite ∧ gaps.Finite ∧
      (∀ k∈pairs,k.1≠0 ∧ k.2≠0) ∧ ∀ g∈S,
        (∃ k∈pairs,g∈classPair k.1 k.2) ∨ ∃ d∈gaps,g∈gapClass d := by
  classical
  have refl (x : ℚ) : sameClass x x := ⟨1,one_ne_zero,by ring⟩
  constructor
  · intro fin
    let A := {g∈S | evenK g≠0 ∧ oddK g≠0}
    have fa : A.Finite := fin.subset fun _ h => h.1
    refine ⟨(fun g => (evenK g,oddK g)) '' A,(fun g => (SixGaps.gapProduct g:ℚ)) '' S,
      fa.image _,fin.image _,?_,?_⟩
    · rintro k ⟨g,hg,rfl⟩; exact hg.2
    · intro g hg
      by_cases reg : evenK g≠0 ∧ oddK g≠0
      · left; exact ⟨_,⟨g,⟨hg,reg⟩,rfl⟩,sub hg,refl _,refl _⟩
      · right
        have tied : evenK g=0 ∨ oddK g=0 := by tauto
        exact ⟨_,⟨g,hg,rfl⟩,sub hg,tied,refl _⟩
  · rintro ⟨pairs,gaps,fp,fd,nz,covered⟩
    have f1 := fp.biUnion fun k hk => strictFibres k.1 k.2 (nz k hk).1 (nz k hk).2
    have f2 := fd.biUnion fun d _ => tieFibres d
    apply (f1.union f2).subset
    intro g hg
    rcases covered g hg with ⟨k,hk,h⟩|⟨d,hd,h⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨k,hk,h⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨d,hd,h⟩)

#print axioms mordell_frame
#print axioms physical_frame
#print axioms physical_kummer
#print axioms frame_graph
#print axioms graph_unique
#print axioms graph_symmetric
#print axioms six_radical_relation
#print axioms radical_ratios
#print axioms kummer_pivots
#print axioms rational_component
#print axioms kummer_coord
#print axioms collision
#print axioms special_fibres
#print axioms cycle_intervals
#print axioms physical_arcs
#print axioms fixed_tests
#print axioms fixed_witnesses
#print axioms all_moving
#print axioms one_moving
#print axioms two_moving
#print axioms three_moving
#print axioms no_released
#print axioms finite_open
#print axioms finite_separate
#print axioms pair_symmetric
#print axioms pair_right_unique
#print axioms finite_split_frames
#print axioms critical_factor
#print axioms critical_fibres
#print axioms reverse_fibres
#print axioms critical_no_base
#print axioms tie_genus_counts
#print axioms tie_twist_factor
#print axioms boundary_orders
#print axioms physical_frame_open
#print axioms frame_matrix_det
#print axioms same_coords_orbit
#print axioms finite_chart_fibre
#print axioms finite_class_pair
#print axioms finite_with_split_pieces
#print axioms finite_class_menu
#print axioms class_pair_strict
#print axioms direction_impossible
#print axioms finite_with_directions
#print axioms tie_iff
#print axioms finite_iff_menus

end OMA.SemiMagicCubes.WholeSquareParityFrameFiniteness
