import WholeSquareSpectralDenominator
import WholeSquareFibreArithmetic

/-! Counting transfers from the two safe spectral charts. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralCount

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSpectralNorm (centered invariant normParameter)
open WholeSquareCyclicGrowth (a b c x y z)

/-- Normalize the pivot score to one and retain the labels on the other five. -/
structure Scores where
  lower : ℚ
  upper : ℚ
  first : ℚ
  middle : ℚ
  last : ℚ

structure Valid (R : ℚ) (p : Scores) : Prop where
  ordered : p.lower < p.upper
  separate : p.first < p.middle
  firstPivot : p.first ≠ 1
  middlePivot : p.middle ≠ 1
  firstNonzero : p.first ≠ 0
  middleNonzero : p.middle ≠ 0
  sum : 1+p.lower^3+p.upper^3=p.first^3+p.middle^3+p.last^3
  product : p.lower^3*p.upper^3=p.first^3*p.middle^3*p.last^3
  parameter : normParameter
    (invariant 1 (p.lower^3) (p.upper^3) (p.first^3) (p.middle^3) (p.last^3))
    (p.lower^3) (p.upper^3) = R

def chart (R : ℚ) := {p : Scores // Valid R p}
def sextic (R : ℚ) := {q : ℚ × ℚ // q.2^2=(1-q.1^3)*(1+R-q.1^3)}

def mark (l h u : ℚ) : ℚ × ℚ := (u⁻¹,(1-(u⁻¹)^3)*centered (l^3) (h^3) (u^3))

private theorem mark_point {R : ℚ} {p : Scores} (hp : Valid R p) {u : ℚ}
    (un : u≠0) (e : u=p.first ∨ u=p.middle) : (mark p.lower p.upper u).2^2 =
      (1-(mark p.lower p.upper u).1^3)*(1+R-(mark p.lower p.upper u).1^3) := by
  have dn := sub_ne_zero.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) hp.ordered).ne
  have hp' : (1:ℚ)*p.lower^3*p.upper^3=p.first^3*p.middle^3*p.last^3 := by
    simpa using hp.product
  have fact : (1-1/u^3)*(u^3-p.lower^3)*(u^3-p.upper^3)=
      invariant 1 (p.lower^3) (p.upper^3) (p.first^3) (p.middle^3) (p.last^3) := by
    rcases e with rfl|rfl
    · exact WholeSquareSpectralNorm.at_opposite hp.sum hp' (pow_ne_zero 3 un)
    · rw [show invariant 1 (p.lower^3) (p.upper^3) (p.first^3) (p.middle^3) (p.last^3) =
        invariant 1 (p.lower^3) (p.upper^3) (p.middle^3) (p.first^3) (p.last^3) by
          unfold invariant WholeSquareSpectralNorm.e₂
          ring]
      apply WholeSquareSpectralNorm.at_opposite _ _ (pow_ne_zero 3 un)
      · linear_combination hp.sum
      · linear_combination hp'
  have point := WholeSquareSpectralNorm.spectral_point dn (pow_ne_zero 3 un) fact
  rw [hp.parameter, one_div, ← inv_pow] at point
  exact WholeSquareSpectralNorm.hyperelliptic_form point

def marks {R : ℚ} (p : chart R) : sextic R × sextic R :=
  (⟨mark p.1.lower p.1.upper p.1.first, mark_point p.2 p.2.firstNonzero (Or.inl rfl)⟩,
   ⟨mark p.1.lower p.1.upper p.1.middle, mark_point p.2 p.2.middleNonzero (Or.inr rfl)⟩)

private theorem read_center {l h l' h' u v : ℚ}
    (lo : l<h) (lo' : l'<h') (sep : u<v)
    (u1 : u≠1) (v1 : v≠1)
    (eu : mark l h u=mark l' h' u) (ev : mark l h v=mark l' h' v) :
    l=l' ∧ h=h' := by
  let mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have read {w : ℚ} (w1 : w≠1) (e : mark l h w=mark l' h' w) :
      centered (l^3) (h^3) (w^3)=centered (l'^3) (h'^3) (w^3) := by
    have n : 1-(w⁻¹)^3≠0 := by
      intro e
      apply w1
      apply inv_injective
      apply mono.injective
      simpa using (sub_eq_zero.mp e).symm
    exact mul_left_cancel₀ n (congrArg Prod.snd e)
  have d := sub_ne_zero.mpr (mono lo).ne
  have d' := sub_ne_zero.mpr (mono lo').ne
  have du := (div_eq_div_iff d d').mp (read u1 eu)
  have dv := (div_eq_div_iff d d').mp (read v1 ev)
  have eqd : l^3-h^3=l'^3-h'^3 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (mono sep).ne')
    linear_combination (1/2:ℚ)*du-(1/2:ℚ)*dv
  rw [←eqd] at du
  have eql := mul_right_cancel₀ d du
  exact ⟨mono.injective (by linarith),mono.injective (by linarith)⟩

theorem marks_injective (R : ℚ) : Function.Injective (@marks R) := by
  intro p q eq
  have ea := congrArg (fun w : sextic R × sextic R => w.1.1) eq
  have eb := congrArg (fun w : sextic R × sextic R => w.2.1) eq
  change mark p.1.lower p.1.upper p.1.first=mark q.1.lower q.1.upper q.1.first at ea
  change mark p.1.lower p.1.upper p.1.middle=mark q.1.lower q.1.upper q.1.middle at eb
  have uu : p.1.first=q.1.first := inv_injective (congrArg Prod.fst ea)
  have vv : p.1.middle=q.1.middle := inv_injective (congrArg Prod.fst eb)
  rw [←uu] at ea
  rw [←vv] at eb
  obtain ⟨ll,hh⟩ := read_center p.2.ordered q.2.ordered p.2.separate p.2.firstPivot
    p.2.middlePivot ea eb
  have ff := p.2.sum
  rw [uu,vv,ll,hh] at ff
  have ww : p.1.last=q.1.last := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    (by linarith only [ff,q.2.sum])
  apply Subtype.ext
  cases p with
  | mk p hp =>
    cases q with
    | mk q hq =>
      cases p
      cases q
      congr

def readings (k l h s t u : ℚ) : Scores := ⟨l/k,h/k,s/k,t/k,u/k⟩

theorem valid_readings {k l h s t u D : ℚ} (kp : 0<k) (lh : l<h)
    (sp : 0<s) (sk : s<k) (kt : k<t)
    (sum : k^3+l^3+h^3=s^3+t^3+u^3)
    (prod : k*l*h=s*t*u)
    (gap : invariant (k^3) (l^3) (h^3) (s^3) (t^3) (u^3) = -D) :
    Valid (-4*D/(h^3-l^3)^2) (readings k l h s t u) := by
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have dn : h^3-l^3≠0 := sub_ne_zero.mpr (mono lh).ne'
  refine ⟨(div_lt_div_iff_of_pos_right kp).mpr lh,
    (div_lt_div_iff_of_pos_right kp).mpr (sk.trans kt),
    (div_lt_one kp |>.mpr sk).ne, (lt_div_iff₀ kp |>.mpr (by simpa using kt)).ne',
    (div_pos sp kp).ne', (div_pos (kp.trans kt) kp).ne', ?_, ?_, ?_⟩
  · dsimp [readings]
    simp only [div_pow]
    field_simp [kp.ne']
    linear_combination sum
  · dsimp [readings]
    simp only [div_pow]
    field_simp [kp.ne']
    linear_combination (congrArg (fun w : ℚ => w^3) prod)
  · have delta : invariant 1 ((l/k)^3) ((h/k)^3) ((s/k)^3) ((t/k)^3) ((u/k)^3) =
        -D/k^6 := by
      unfold invariant WholeSquareSpectralNorm.e₂ at gap ⊢
      simp only [div_pow]
      field_simp [kp.ne']
      linear_combination gap
    dsimp [readings]
    unfold normParameter
    have diff : (l/k)^3-(h/k)^3=(l^3-h^3)/k^3 := by rw [div_pow,div_pow,sub_div]
    rw [delta,diff,div_pow]
    have dn' : l^3-h^3≠0 := sub_ne_zero.mpr (mono lh).ne
    field_simp [kp.ne',dn,dn']
    ring

theorem physical_readings {g : Grid ℤ} (hg : g∈candidates) :
    Valid (WholeSquareSpectralDenominator.first g) (readings (x g) (y g) (z g) (a g) (b g) (c g)) ∧
    Valid (WholeSquareSpectralDenominator.second g) (readings (y g) (x g) (z g) (a g) (b g) (c g)) := by
  obtain ⟨ap,ax,ay,xb,yb,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have sum : (a g:ℚ)^3+(b g:ℚ)^3+(c g:ℚ)^3=(x g:ℚ)^3+(y g:ℚ)^3+(z g:ℚ)^3 :=
    by exact_mod_cast WholeSquareCyclicGrowth.cube_balance hg.1
  have prod := WholeSquareTieTorus.grid_prod g
  have d := WholeSquareTieTorus.grid_disc hg
  have firstD : invariant ((x g:ℚ)^3) ((y g:ℚ)^3) ((z g:ℚ)^3)
      ((a g:ℚ)^3) ((b g:ℚ)^3) ((c g:ℚ)^3) = -(SixGaps.gapProduct g:ℚ) := by
    change invariant ((a g:ℚ)^3) ((b g:ℚ)^3) ((c g:ℚ)^3)
      ((x g:ℚ)^3) ((y g:ℚ)^3) ((z g:ℚ)^3) = (SixGaps.gapProduct g:ℚ) at d
    unfold invariant WholeSquareSpectralNorm.e₂ at d ⊢
    linear_combination -d
  have secondD : invariant ((y g:ℚ)^3) ((x g:ℚ)^3) ((z g:ℚ)^3)
      ((a g:ℚ)^3) ((b g:ℚ)^3) ((c g:ℚ)^3) = -(SixGaps.gapProduct g:ℚ) := by
    rw [←firstD]
    unfold invariant WholeSquareSpectralNorm.e₂
    ring
  constructor
  · unfold WholeSquareSpectralDenominator.first WholeSquareSpectralDenominator.parameter
    push_cast
    exact valid_readings (by exact_mod_cast ap.trans ax) (by exact_mod_cast yb.trans bz)
      (by exact_mod_cast ap) (by exact_mod_cast ax) (by exact_mod_cast xb)
      sum.symm prod.symm firstD
  · unfold WholeSquareSpectralDenominator.second WholeSquareSpectralDenominator.parameter
    push_cast
    exact valid_readings (by exact_mod_cast ap.trans ay) (by exact_mod_cast xb.trans bz)
      (by exact_mod_cast ap) (by exact_mod_cast ay) (by exact_mod_cast yb)
      (by linear_combination -sum) (by linear_combination -prod) secondD

theorem model_count (R : ℚ) [Finite (sextic R)] :
    Nat.card (chart R) ≤ (Nat.card (sextic R))^2 := by
  simpa only [Nat.card_prod,pow_two] using Nat.card_le_card_of_injective _ (marks_injective R)

theorem spectral_monic {m n X Y : ℚ} (eq : Y^2=(1-X^3)*(1-m/n-X^3)) (nn : n≠0) :
    (n^3*Y)^2=((n*X)^3-n^3)*((n*X)^3-n^2*(n-m)) := by
  rw [mul_pow,eq]
  field_simp [nn]
  ring

theorem odd_chart {m n T Y : ℚ} (nn : n≠0) (tn : T≠0)
    (eq : Y^2=(1-(1+1/T)^3)*(1-m/n-(1+1/T)^3)) :
    (n*T^3*Y)^2 = n*(3*T^2+3*T+1)*(m*T^3+n*(3*T^2+3*T+1)) := by
  calc
    _ = n^2*T^6*Y^2 := by ring
    _ = _ := by rw [eq]; field_simp [nn,tn]; ring

open Polynomial (X C Monic monic_X_pow_sub_C natDegree_mul natDegree_X_pow_sub_C)

theorem split_sextic_degree {K : Type*} [CommRing K] [IsDomain K] (A D : K) :
    let f : Polynomial K := (X^3-C A)*(X^3-C D)
    f.Monic ∧ f.natDegree=6 := by
  have a : (X^3-C A : Polynomial K).Monic := monic_X_pow_sub_C A (by decide)
  have d : (X^3-C D : Polynomial K).Monic := monic_X_pow_sub_C D (by decide)
  exact ⟨a.mul d,by rw [natDegree_mul a.ne_zero d.ne_zero,natDegree_X_pow_sub_C,natDegree_X_pow_sub_C]⟩

theorem spectral_discriminant (m n : ℕ) :
    (3^6:ℤ)*(n^3:ℤ)^2*(n^2*(n-m):ℤ)^2*(n^3-n^2*(n-m):ℤ)^6 =
      (3^6:ℤ)*n^22*m^6*(n-m)^2 := by
  ring

def profileConstant : ℕ := 10^26*2^66*6^27*3^78

theorem spectral_profile_budget {m n B : ℕ} (hm : m≤n) (hn : n≤B) :
    10^26*2^66*6^27*(3^6*n^22*m^6*(n-m)^2)^13 ≤ profileConstant*B^390 := by
  calc
    _ ≤ 10^26*2^66*6^27*(3^6*B^22*B^6*B^2)^13 := by
      gcongr
      · exact hm.trans hn
      · exact (Nat.sub_le _ _).trans hn
    _ = _ := by unfold profileConstant; ring

theorem total_budget (B : ℕ) :
    B*(B-1)*(profileConstant*B^390) ≤ profileConstant*B^392 := by
  calc
    _ ≤ B*B*(profileConstant*B^390) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by ring

theorem lift_sextic {L t u : ℚ} (tn : t≠0) (eq : u^3=(1-t)*(1-L/t)) :
    (2*t-(1+L-u^3))^2=u^6-2*(1+L)*u^3+(1-L)^2 := by
  field_simp [tn] at eq
  linear_combination 4*eq

theorem lift_recover {L t u w : ℚ} (eq : w=2*t-(1+L-u^3)) :
    t=(w+1+L-u^3)/2 := by linarith

open WholeSquareFibreArithmetic (SameRatios AdditiveAtPivot deficit fromAxes fibre_iff)
open WholeSquareRectangleTorus (complement)
open WholeSquareProjectiveUniform (normalized)

def Lift (r : Grid ℚ) := {g : Grid ℚ // g∈normalized ∧ SameRatios g r}
def liftCurve (L : ℚ) := {p : ℚ × ℚ // p.2^2=p.1^6-2*(1+L)*p.1^3+(1-L)^2}

private theorem complement_injective : Function.Injective complement := by
  intro u v e
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  apply inv_injective
  simp only [complement,one_div] at e
  linarith

private theorem lift_data {r : Grid ℚ} (l : deficit r 1 1≠0) (p : Lift r) :
    let t := complement (p.1 1 0)
    t≠0 ∧
      complement (p.1 2 0)=(deficit r 2 1 / deficit r 1 1)*t ∧
      complement (p.1 0 1)=deficit r 1 1/t ∧
      complement (p.1 0 2)=deficit r 1 2/t ∧
      p.1=fromAxes r (fun i => p.1 i 0) (p.1 0) := by
  have pos := p.2.1.1.2.1
  have piv := p.2.1.2
  have ordered : 1 < p.1 1 0 := piv ▸ p.2.1.1.2.2.2.1 0 (by decide : (0:Fin 3)<1)
  have tn : complement (p.1 1 0)≠0 := by
    intro eq
    apply ordered.ne
    apply complement_injective
    simpa [complement] using eq.symm
  have h : AdditiveAtPivot p.1 := fun i j => by simpa [piv] using p.2.1.1.2.2.2.2 i j
  exact ⟨tn,((fibre_iff piv (fun i => (pos i 0).ne') (fun j => (pos 0 j).ne')
    tn rfl l).mp ⟨h,p.2.2⟩).2⟩

def encodeLift {r : Grid ℚ} (l : deficit r 1 1≠0) (p : Lift r) : liftCurve (deficit r 1 1) := by
  let t := complement (p.1 1 0)
  let u := (1/p.1 1 0)*(1/p.1 0 1)
  have data := lift_data l p
  have eq : u^3=(1-t)*(1-deficit r 1 1/t) := by
    rw [←data.2.2.1]
    simp [u,t,complement,mul_pow]
  exact ⟨(u,2*t-(1+deficit r 1 1-u^3)),lift_sextic data.1 eq⟩

private theorem readLift {r : Grid ℚ} (l : deficit r 1 1≠0) (p : Lift r) :
    complement (p.1 1 0)=((encodeLift l p).1.2+1+deficit r 1 1-(encodeLift l p).1.1^3)/2 :=
  lift_recover rfl

theorem encodeLift_injective {r : Grid ℚ} (l : deficit r 1 1≠0) :
    Function.Injective (encodeLift l) := by
  intro p q eq
  have val := congrArg (fun w : liftCurve (deficit r 1 1) =>
    (w.1.2+1+deficit r 1 1-w.1.1^3)/2) eq
  have t := (readLift l p).trans (val.trans (readLift l q).symm)
  have pp := lift_data l p
  have qq := lift_data l q
  have row : (fun i => p.1 i 0)=(fun i => q.1 i 0) := by
    funext i
    fin_cases i
    · exact p.2.1.2.trans q.2.1.2.symm
    · exact complement_injective t
    · apply complement_injective
      change complement (p.1 2 0)=complement (q.1 2 0)
      rw [pp.2.1,qq.2.1,t]
  have col : p.1 0=q.1 0 := by
    funext j
    fin_cases j
    · exact p.2.1.2.trans q.2.1.2.symm
    · apply complement_injective
      change complement (p.1 0 1)=complement (q.1 0 1)
      rw [pp.2.2.1,qq.2.2.1,t]
    · apply complement_injective
      change complement (p.1 0 2)=complement (q.1 0 2)
      rw [pp.2.2.2.1,qq.2.2.2.1,t]
  apply Subtype.ext
  rw [pp.2.2.2.2,qq.2.2.2.2,row,col]

theorem lift_count {r : Grid ℚ} (l : deficit r 1 1≠0) [Finite (liftCurve (deficit r 1 1))] :
    Nat.card (Lift r) ≤ Nat.card (liftCurve (deficit r 1 1)) :=
  Nat.card_le_card_of_injective _ (encodeLift_injective l)

theorem lift_monic {L u w q e : ℚ} (qn : q≠0) (hL : L=e/q^3)
    (eq : w^2=u^6-2*(1+L)*u^3+(1-L)^2) :
    (q^3*w)^2=(q*u)^6-2*(q^3+e)*(q*u)^3+(q^3-e)^2 := by
  rw [mul_pow,eq,hL]
  field_simp [qn]

theorem lift_discriminant {p q e A C : ℚ} (gap : e=q^3-p^3)
    (prod : A*C=(q^3-e)^2) (sum : A+C=2*(q^3+e)) :
    (-27*A^2)*(-27*C^2)*(A-C)^6=2^12*3^6*q^9*e^3*p^12 := by
  have diff : (A-C)^2=16*q^3*e := by
    calc
      _ = (A+C)^2-4*(A*C) := by ring
      _ = _ := by rw [sum,prod]; ring
  calc
    _ = 27^2*(A*C)^2*((A-C)^2)^3 := by ring
    _ = _ := by rw [prod,diff,gap]; ring

theorem lift_reciprocal {u v s : ℚ} (un : u≠0) (eq : v^2=u^6+s*u^3+1) :
    (v/u^3)^2=(1/u)^6+s*(1/u)^3+1 := by
  rw [div_pow,eq]
  field_simp [un]
  ring

theorem class_menu_sextic {R d e A B : ℚ}
    (h₁ : -R=d*A^2) (h₂ : 1+R=e*B^6) :
    (d*A)^2=d-d*e*B^6 := by
  linear_combination -d*h₁-d*h₂

#print axioms marks_injective
#print axioms valid_readings
#print axioms physical_readings
#print axioms model_count
#print axioms spectral_monic
#print axioms odd_chart
#print axioms split_sextic_degree
#print axioms spectral_discriminant
#print axioms spectral_profile_budget
#print axioms total_budget
#print axioms lift_sextic
#print axioms lift_recover
#print axioms encodeLift_injective
#print axioms lift_count
#print axioms lift_monic
#print axioms lift_discriminant
#print axioms lift_reciprocal
#print axioms class_menu_sextic
end OMA.SemiMagicCubes.WholeSquareSpectralCount
