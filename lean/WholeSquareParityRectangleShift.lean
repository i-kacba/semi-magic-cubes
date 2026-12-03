import WholeSquareParityShiftedScores
import WholeSquareScoreFrames
import WholeSquareAnyRectangleProduct
import WholeSquareFourCubeDescent
import WholeSquareMixedCubicBand

/-! A shifted rectangle ratio against either distinct parity frame. -/
namespace OMA.SemiMagicCubes.WholeSquareParityRectangleShift

def cubic (a b e x : ℚ) := x^3+a*x^2+b*x+e
def slope (a b x : ℚ) := 3*x^2+2*a*x+b

theorem divisor_factor {a b e t c : ℚ} (cn : c≠0)
    (root : cubic a b e t=0) (crit : slope a b t=0) (other : cubic a b e (t-c)=0)
    (z : ℚ) : cubic a b e z=(z-t)^2*(z-t+c) := by
  unfold cubic slope at *
  have eq : c^2*(a+3*t-c)=0 := by linear_combination other-root+c*crit
  have ea := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ cn)
  linear_combination root+(z-t)*crit+(z-t)^2*ea

def quad (z : ℚ) := z*(z-1)
def triple (u v w z : ℚ) := (z-u)*(z-v)*(z-w)
def deriv (u v w z : ℚ) := (z-u)*(z-v)+(z-v)*(z-w)+(z-w)*(z-u)

/-- Trace matching and product matching in the chart x ↦ 1+c/(x-t). -/
theorem balanced_pencil {u v w t c : ℚ} (cn : c≠0) (an : quad t≠0)
    (trace : (2*t-1)*triple u v w t=quad t*deriv u v w t)
    (product : quad (t-c)*triple u v w t=triple u v w (t-c)*quad t) (z : ℚ) :
    triple u v w z-(triple u v w t/quad t)*quad z=(z-t)^2*(z-t+c) := by
  let h := triple u v w t/quad t
  have ha : h*quad t=triple u v w t := div_mul_cancel₀ _ an
  have hc : h*(2*t-1)=deriv u v w t := by
    apply mul_right_cancel₀ an
    linear_combination trace+(2*t-1)*ha
  have hp : h*quad (t-c)=triple u v w (t-c) := by
    apply mul_right_cancel₀ an
    linear_combination product+quad (t-c)*ha
  let a := -(u+v+w)-h
  let b := u*v+v*w+w*u+h
  let e := -(u*v*w)
  have ex (x : ℚ) : cubic a b e x=triple u v w x-h*quad x := by
    dsimp [a,b,e,cubic,triple,quad]; ring
  have rt : cubic a b e t=0 := by rw [ex]; exact sub_eq_zero.mpr ha.symm
  have rr : cubic a b e (t-c)=0 := by rw [ex]; exact sub_eq_zero.mpr hp.symm
  have cr : slope a b t=0 := by
    dsimp [slope,a,b]; unfold deriv at hc
    linear_combination -hc
  rw [←show h=triple u v w t/quad t from rfl,←ex]
  exact divisor_factor cn rt cr rr z

theorem jet_identity {R : Type*} [CommRing R] (z t c : R) :
    27*(z-t)^2*(z-t+c)-(3*(z-t)+c)^3= -c^2*(9*(z-t)+c) := by ring

theorem ratio_pole {Q u t c : ℚ} (nz : u-t≠0) (value : Q=1+c/(u-t)) :
    c=(1-Q)*(t-u) := by
  have h : (Q-1)*(u-t)=c := (eq_div_iff nz).mp (by linarith)
  linear_combination -h

theorem integral_pole {u v w t c Q : ℚ} (atZero : triple u v w 0=(0-t)^2*(0-t+c))
    (rat : c=(1-Q)*(t-u)) : t^2*(Q*t+(1-Q)*u)=u*v*w := by
  unfold triple at atZero
  linear_combination atZero+t^2*rat

theorem full_collision {u v w t h : ℚ}
    (eq : ∀ z, triple u v w z-h*quad z=(z-t)^3) (hz : h=0) : u=t ∧ v=t ∧ w=t := by
  have atRoot (z : ℚ) (e : triple u v w z=0) : z=t := by
    have iz := eq z
    rw [e,hz,zero_mul,sub_zero] at iz
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp iz.symm)
  exact ⟨atRoot _ (by simp [triple]),atRoot _ (by simp [triple]),atRoot _ (by simp [triple])⟩

theorem critical_quartic (u v w t : ℚ) :
    quad t*deriv u v w t-(2*t-1)*triple u v w t=
      t^4-2*t^3+(u+v+w-(u*v+v*w+w*u))*t^2+2*u*v*w*t-u*v*w := by
  unfold quad triple deriv; ring

theorem finite_poles (u v w : ℚ) :
    {t : ℚ | quad t*deriv u v w t=(2*t-1)*triple u v w t}.Finite := by
  let X := (Polynomial.X : Polynomial ℚ)
  let f := X^4-2*X^3+Polynomial.C (u+v+w-(u*v+v*w+w*u))*X^2+
    Polynomial.C (2*u*v*w)*X-Polynomial.C (u*v*w)
  have deg : f.natDegree=4 := by dsimp [f,X]; compute_degree!
  have nz : f≠0 := by intro h; simp [h] at deg
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro t ht
  change f.eval t=0
  simpa [f,X] using (critical_quartic u v w t).symm.trans (sub_eq_zero.mpr ht)

theorem finite_frame_ratios (u v w : ℚ) :
    {Q : ℚ | ∃ t c : ℚ, t≠0 ∧ u≠t ∧
      quad t*deriv u v w t=(2*t-1)*triple u v w t ∧
      t^2*(t-c)=u*v*w ∧ Q=1+c/(u-t)}.Finite := by
  apply ((finite_poles u v w).image (fun t => 1+(t-u*v*w/t^2)/(u-t))).subset
  rintro Q ⟨t,c,tn,_,pole,root,rfl⟩
  have eq : u*v*w/t^2=t-c := (div_eq_iff (pow_ne_zero _ tn)).mpr (by linear_combination -root)
  exact ⟨t,pole,by dsimp only; rw [eq]; ring⟩

/-- Secants of the positive cube-root graph lie strictly below its middle reading.
The triangle inequality then excludes even independently rotated abscissae. -/
theorem strict_chord {a b c : ℝ} (ap : 0<a) (ab : a<b) (bc : b<c) :
    (c^3-b^3)*a+(b^3-a^3)*c < (c^3-a^3)*b := by
  have d : 0<(b-a)*(c-b)*(c-a)*(a+b+c) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc)) (sub_pos.mpr (ab.trans bc)))
      (by linarith)
  linarith only [show (c^3-a^3)*b-((c^3-b^3)*a+(b^3-a^3)*c)=
      (b-a)*(c-b)*(c-a)*(a+b+c) by ring,d]

theorem no_phase_chord {a b c : ℝ} {A B C : ℂ} (ap : 0<a) (ab : a<b) (bc : b<c)
    (na : ‖A‖=a) (nb : ‖B‖=b) (nc : ‖C‖=c) :
    ((c^3-a^3 : ℝ) : ℂ)*B≠((c^3-b^3 : ℝ) : ℂ)*A+((b^3-a^3 : ℝ) : ℂ)*C := by
  intro eq
  have mono := Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)
  have le := norm_add_le (((c^3-b^3 : ℝ) : ℂ)*A) (((b^3-a^3 : ℝ) : ℂ)*C)
  rw [←eq] at le
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,na,nb,nc,
    abs_of_pos (sub_pos.mpr (mono (ab.trans bc))),abs_of_pos (sub_pos.mpr (mono bc)),
    abs_of_pos (sub_pos.mpr (mono ab))] at le
  exact (not_le_of_gt (strict_chord ap ab bc)) le

theorem tangent_gap {a b : ℝ} (ap : 0<a) (bp : 0<b) (ne : b≠a) :
    3*a^2*b<2*a^3+b^3 := by
  have d := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (show 0<b+2*a by linarith)
  linarith only [show 2*a^3+b^3-3*a^2*b=(b-a)^2*(b+2*a) by ring,d]

/-- At a double positive score the tangent fixes the line at the singleton. -/
theorem no_phase_tangent {a b : ℝ} {U V : ℂ} (ap : 0<a) (bp : 0<b) (ne : b≠a)
    (hu : ‖U‖=1) (hv : ‖V‖=1) :
    ((3*a^2*b : ℝ) : ℂ)*V≠((2*a^3+b^3 : ℝ) : ℂ)*U := by
  intro eq
  have h := congrArg (fun x : ℂ => ‖x‖) eq
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0<2*a^3+b^3 by positivity),hu,hv,mul_one] at h
  rw [abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (sq_pos_of_pos ap),abs_of_pos bp] at h
  exact (ne_of_lt (tangent_gap ap bp ne)) h

theorem raw_line {F : Type*} [Field F] {s A p b h l m : F}
    (den : s^3-A≠0) (line : h*s/(s^3-A)=l*(p+b/(s^3-A))+m) :
    h*s=(l*p+m)*s^3+(l*b-(l*p+m)*A) := by
  field_simp [den] at line
  linear_combination line

theorem phase_chord_equation {F : Type*} [CommRing F] {a b c ea eb ec h j : F}
    (la : ea*a=h*a^3+j) (lb : eb*b=h*b^3+j) (lc : ec*c=h*c^3+j) :
    (c^3-a^3)*(eb*b)=(c^3-b^3)*(ea*a)+(b^3-a^3)*(ec*c) := by
  linear_combination (c^3-a^3)*lb-(c^3-b^3)*la-(b^3-a^3)*lc

theorem phase_tangent_equation {F : Type*} [CommRing F] {a b ea eb h j : F}
    (la : ea*a=h*a^3+j) (lb : eb*b=h*b^3+j) (diff : ea=3*h*a^2) :
    (3*a^2*b)*eb=(2*a^3+b^3)*ea := by
  linear_combination 3*a^2*(lb-la)+(a^3-b^3)*diff

/-- The extra row specializes to row zero on the fixed rectangle chart. -/
theorem simple_score_collision (A B C x y : ℚ) :
    (A+B)*(A+C)*(x+y-A)-x*(A+C)*(y+B)=(y-A)*(A+C)*(A+B-x) := by ring

theorem separated_scores (A B C x : ℚ) :
    (A+B)*(A+C)*x-A*(A+B+C)*x=B*C*x ∧
    (A+B)*(A+C)*x-A*(A+B)*(x+C)=C*(A+B)*(x-A) ∧
    A*(A+B+C)*x-A*(A+B)*(x+C)=A*C*(x-A-B) := by
  exact ⟨by ring,by ring,by ring⟩

theorem frame_simple_zero {F : Type*} [Field F] {a b c r v h : F}
    (collision : r-b=v*h) :
    ((c-a)*(r-b))/((c-b)*(r-a))=v*((c-a)*h/((c-b)*(r-a))) := by
  rw [collision]; ring

/-- The third excluded shifted class uses the positive abscissa on E_4. -/
theorem no_four_shift {q w : ℚ} (pos : 0<q) : q^3+2≠4*w^3 := by
  intro h
  have wp : 0<w := by
    by_contra! hn
    have := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).monotone hn
    norm_num at this
    nlinarith [pow_pos pos 3]
  have e := WholeSquareParityShiftedScores.cube_mark h
  exact WholeSquareParityCubeSum.no_four_point (X:=4*q*w) (Y:=4*(q^3+1)) (by positivity)
    (by norm_num at e ⊢; linear_combination e)

/-- The selected reading gives a unit coefficient after centering, including
at a collision of all three specialized readings. -/
theorem center_unit {F : Type*} [Field F] {u t c Q h : F}
    (du : u-t≠0) (ordinary : u*(u-1)≠0) (ratio : c=(Q-1)*(u-t))
    (pencil : -h*(u*(u-1))=(u-t)^2*(u-t+c)) :
    h/(u-t)^3= -Q/(u*(u-1)) := by
  apply (div_eq_div_iff (pow_ne_zero _ du) ordinary).mpr
  rw [ratio] at pencil
  linear_combination -pencil

theorem centered_pencil {F : Type*} [Field F] {u v w t h c Q : F}
    (dn : u-t≠0) (ratio : c=(Q-1)*(u-t)) (z : F)
    (pencil : ∀ x : F, (x-u)*(x-v)*(x-w)=(x-t)^2*(x-t+c)+h*x*(x-1)) :
    (z-1)*(z-(v-t)/(u-t))*(z-(w-t)/(u-t))=
      z^2*(z+Q-1)+(h/(u-t)^3)*(t+(u-t)*z)*(t+(u-t)*z-1) := by
  have eq := pencil (t+(u-t)*z)
  rw [ratio] at eq
  field_simp [dn]
  linear_combination eq

/-- The equation on the line modulo the square of the local parameter.
It is monic in the rescaled abscissa even when the ordinate becomes constant. -/
theorem line_mod_square {R : Type*} [CommRing R] {e h b x₁ x₂ x₃ : R}
    (nil : e^2=0) (z : R) (factor : (z-x₁)*(z-x₂)*(z-x₃)=z^2*(z+e)+h*b) :
    27*(z-x₁)*(z-x₂)*(z-x₃)=(3*z+e)^3+27*h*b := by
  have eq := jet_identity z 0 e
  simp only [sub_zero,nil,neg_zero,zero_mul] at eq
  linear_combination 27*factor+eq

/- A private shifted divisor on the full nine-cell cube cover. -/
def privateCells (s : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![5,10,20],![-1+s,4+s,14+s],![30,35,45]]

def privateRatio (i j k l : Fin 3) : ℚ :=
  privateCells 0 i k*privateCells 0 j l/(privateCells 0 i l*privateCells 0 j k)

theorem private_cells_additive (s : ℚ) (i j : Fin 3) :
    privateCells s i j+privateCells s 0 0=privateCells s i 0+privateCells s 0 j := by
  fin_cases i <;> fin_cases j <;> simp [privateCells] <;> ring

theorem private_shift (s : ℚ) :
    privateCells s 0 0*privateCells s 1 1+2*privateCells s 0 1*privateCells s 1 0=25*s := by
  simp [privateCells]; ring

theorem private_units : (∀ i j, privateCells 0 i j≠0) ∧
    (∀ i j k l : Fin 3, i<j → k<l →
      (privateRatio i j k l= -2 ↔ i=0 ∧ j=1 ∧ k=0 ∧ l=1) ∧
       privateRatio i j k l≠ -(1/2 : ℚ)) := by decide +kernel

theorem private_parities :
    let a := privateCells 0
    let even := ![a 0 0*a 1 1*a 2 2,a 0 2*a 1 0*a 2 1,a 0 1*a 1 2*a 2 0]
    let odd := ![a 0 1*a 1 0*a 2 2,a 0 0*a 1 2*a 2 1,a 0 2*a 1 1*a 2 0]
    (∀ i j, i≠j → even i≠even j ∧ odd i≠odd j) ∧ ∀ i j, even i≠odd j := by decide +kernel

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquarePairedRectangleMenus
open WholeSquareAnyRectangleProduct (Chart value rectangle_regular)
open WholeSquareParityMordell (evenK oddK)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)

def onTwist (g : Grid ℤ) (even : Bool) (k : ℚ) : Prop :=
  ∃ z : ℚ, z≠0 ∧ (if even then evenK g else oddK g)=k*z^3

def slice (o : Chart) (even : Bool) (k d : ℚ) (n : ℕ) : Set (Grid ℤ) :=
  {g ∈ candidates | onTwist g even k ∧ ∃ w : ℚ, (value g o)^3+2=d*w^n}

def corner (o : Chart) (g : Grid ℤ) : ℚ×ℚ :=
  (atPivot g o.1 o.2 0 1,atPivot g o.1 o.2 1 0)

/-- Faltings on the rectangle and the two separate geometric steps give
finiteness on the actual primitive grid set with an oriented shift. -/
theorem finite_shifted_grids (F : SmoothSexticFiniteness) (o : Chart) (even : Bool)
    (k d : ℚ) (n : ℕ)
    (ratio : ((fun g => value g o) '' slice o even k d n).Finite)
    (fixedCorner : ∀ p : ℚ×ℚ, {g ∈ candidates | onTwist g even k ∧ corner o g=p}.Finite) :
    (slice o even k d n).Finite := by
  let V := (fun g => value g o) '' slice o even k d n
  let T := V ∪ (fun r : ℚ => r⁻¹) '' V
  have ft : T.Finite := ratio.union (ratio.image _)
  obtain ⟨U,fu,_,edges⟩ := finite_edge_menu (WholeSquareScoreSexticLift.rectangle_finite F) ft
  apply ((fu.prod fu).biUnion fun p _ => fixedCorner p).subset
  intro g hg
  have mem : value g o∈V := ⟨g,hg,rfl⟩
  obtain ⟨positive,ne⟩ := rectangle_regular hg.1 o
  have hit : admissible T (value g o) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨_,⟨Or.inl mem,positive,lt⟩,Or.inl rfl⟩
    · exact ⟨_,⟨Or.inr ⟨_,mem,rfl⟩,inv_pos.mpr positive,inv_lt_one_of_one_lt₀ gt⟩,Or.inr rfl⟩
  obtain ⟨a,b⟩ := edges g hg.1 o.1 o.2 hit
  exact Set.mem_iUnion₂.mpr ⟨corner o g,⟨a,b⟩,hg.1,hg.2.1,rfl⟩

/-- A grid may choose the parity, either orientation of any rectangle,
and either exponent. The finite menu may correlate the two classes. -/
theorem finite_grid_menu (M : Set (ℚ×ℚ)) (finite : M.Finite)
    (one : ∀ p∈M, ∀ o e, ∀ n : Bool, (slice o e p.1 p.2 (if n then 2 else 3)).Finite) :
    {g | ∃ p∈M, ∃ (o : Chart) (e n : Bool), g∈slice o e p.1 p.2 (if n then 2 else 3)}.Finite := by
  apply (finite.biUnion fun p hp => Set.finite_iUnion fun o => Set.finite_iUnion fun e =>
    Set.finite_iUnion fun n => one p hp o e n).subset
  rintro g ⟨p,hp,o,e,n,h⟩
  exact Set.mem_iUnion₂.mpr ⟨p,hp,Set.mem_iUnion.mpr ⟨o,Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨n,h⟩⟩⟩⟩

def shiftForm {R : Type*} [CommRing R] (a b : R) := a^3+2*b^3

theorem band_resultant {R : Type*} [CommRing R] (a b c d : R) :
    shiftForm (a*c) (b*d)-c^3*shiftForm a b+2*b^3*shiftForm c d=6*(b*d)^3 := by
  unfold shiftForm; ring

theorem no_common_band_prime {F : Type*} [Field F] {a b c d : F}
    (six : (6:F)≠0) (bn : b≠0) (dn : d≠0)
    (r : shiftForm a b=0) (s : shiftForm c d=0) : shiftForm (a*c) (b*d)≠0 := by
  intro t
  have eq := band_resultant a b c d
  rw [r,s,t] at eq
  apply mul_ne_zero six (pow_ne_zero 3 (mul_ne_zero bn dn))
  linear_combination -eq

theorem shift_two_digits (a b : ZMod 4) :
    2*b≠0 → 2*a=0 → shiftForm a b=2 := by revert a b; decide

theorem shift_three_digits (a b : ZMod 9) :
    3*b≠0 → 3*shiftForm a b=0 → shiftForm a b≠0 := by revert a b; decide

theorem shift_six_residue (a b : ZMod 27) : a^3+2=6*b^3 → 3*(a-7)=0 := by
  revert a b; decide +kernel

theorem six_band_impossible {a b c x y z : ZMod 27} (prod : c=a*b)
    (r : a^3+2=6*x^3) (s : b^3+2=6*y^3) (t : c^3+2=6*z^3) : False := by
  have ha := shift_six_residue _ _ r
  have hb := shift_six_residue _ _ s
  have hc := shift_six_residue _ _ t
  rw [prod] at hc
  have bad : (126 : ZMod 27)=0 := by linear_combination hc-b*ha-7*hb
  exact (by decide : (126 : ZMod 27)≠0) bad

theorem no_two_shift {q w : ℚ} (qp : 0<q) : q^3+2≠2*w^3 := by
  intro eq
  have zero := ((WholeSquareFourCubeDescent.rat_solutions (x:=w) (y:=-1) (z:=q/2)).mp
    (by linear_combination -eq/2)).1
  linarith

theorem cyclic_digit (d v : ZMod 3) (choice : v=d ∨ v=2*d) : v=0 ↔ d=0 := by
  rcases choice with rfl|rfl
  · rfl
  · exact mul_eq_zero.trans (or_iff_right (by decide))

theorem common_class_normal_form {a b c : ℕ} (aMenu : a=2 ∨ a=3 ∨ a=6)
    (bMenu : b=2 ∨ b=3 ∨ b=6) (cMenu : c=2 ∨ c=3 ∨ c=6)
    (two1 : 2∣a ↔ 2∣b) (two2 : 2∣b ↔ 2∣c)
    (three1 : 3∣a ↔ 3∣b) (three2 : 3∣b ↔ 3∣c)
    (noTwo : a≠2) (noSix : ¬(a=6 ∧ b=6 ∧ c=6)) : a=3 ∧ b=3 ∧ c=3 := by
  rcases aMenu with rfl|rfl|rfl <;> rcases bMenu with rfl|rfl|rfl <;>
    rcases cMenu with rfl|rfl|rfl <;> norm_num at *

/-- A flex transformation preserving the short physical interval fixes
the reading. This works over different positive representatives after rescaling. -/
theorem short_anharmonic {s t : ℚ} (sp : 0<s) (ss : s<1) (tp : 0<t) (ts : t<1)
    (action : t=s ∨ t*s=4 ∨ t= -2-s ∨ (s+2)*t= -4 ∨ (s+2)*t= -2*s ∨ s*t= -2*(s+2)) :
    t=s := by
  rcases action with h|h|h|h|h|h
  · exact h
  · nlinarith [mul_pos (sub_pos.mpr ts) sp]
  · linarith
  · nlinarith [mul_pos sp tp]
  · nlinarith [mul_pos sp tp]
  · nlinarith [mul_pos sp tp]

theorem band_pair_excluded {r s : ℚ} (rp : 0<r) (rs : r<1) (sp : 0<s) (ss : s<1) :
    r*s≠r ∧ r*s≠s := by
  have h := mul_lt_mul_of_pos_left ss rp
  have k := mul_lt_mul_of_pos_right rs sp
  simpa only [mul_one,one_mul] using And.intro h.ne k.ne

theorem grid_band_product (a b c d e f : ℚ) (bn : b≠0) (dn : d≠0) (en : e≠0) (cn : c≠0) :
    (a*e/(b*d))*(b*f/(c*e))=a*f/(c*d) := by
  field_simp [bn,dn,en,cn]

/-- Reduced positive binary shift, with its integer cubic cofactor.
Choosing the positive cubefree representative always supplies such data. -/
structure ShiftRep where
  a : ℕ
  b : ℕ
  d : ℕ
  z : ℕ
  a_pos : 0<a
  b_pos : 0<b
  reduced : a.Coprime b
  eqn : a^3+2*b^3=d*z^3

def ShiftRep.ratio (x : ShiftRep) : ℚ := (x.a:ℚ)/x.b

theorem ShiftRep.read (x : ShiftRep) : x.ratio^3+2=x.d*((x.z:ℚ)/x.b)^3 := by
  have eq : (x.a:ℚ)^3+2*(x.b:ℚ)^3=(x.d:ℚ)*(x.z:ℚ)^3 := by exact_mod_cast x.eqn
  dsimp [ShiftRep.ratio]
  field_simp [show (x.b:ℚ)≠0 by exact_mod_cast x.b_pos.ne']
  linear_combination eq

theorem ShiftRep.no_one_two (x : ShiftRep) : x.d≠1 ∧ x.d≠2 := by
  have pos : 0<x.ratio := div_pos (by exact_mod_cast x.a_pos) (by exact_mod_cast x.b_pos)
  constructor
  · intro h
    apply WholeSquareParityShiftedScores.unit_cube_excluded (w:=(x.z:ℚ)/x.b) pos
    simpa [h] using x.read
  · intro h
    apply no_two_shift (w:=(x.z:ℚ)/x.b) pos
    simpa [h] using x.read

theorem ShiftRep.reduction (x : ShiftRep) (m : ℕ) :
    (x.a:ZMod m)^3+2*(x.b:ZMod m)^3=(x.d:ZMod m)*(x.z:ZMod m)^3 := by
  simpa using congrArg (fun n : ℕ => (n:ZMod m)) x.eqn

theorem ShiftRep.no_common (x : ShiftRep) {p : ℕ} (hp : p.Prime) (a : p∣x.a) (b : p∣x.b) :
    False := hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd a b)

theorem ShiftRep.den_unit (x : ShiftRep) {p : ℕ} (hp : p.Prime) (pd : p∣x.d) : ¬p∣x.b := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  intro b
  have e := x.reduction p
  rw [(ZMod.natCast_eq_zero_iff ..).mpr pd,(ZMod.natCast_eq_zero_iff ..).mpr b] at e
  simp at e
  exact x.no_common hp ((ZMod.natCast_eq_zero_iff ..).mp e) b

theorem ShiftRep.small_powers (x : ShiftRep) : ¬4∣x.d ∧ ¬9∣x.d := by
  constructor
  · intro bad
    have e := x.reduction 4
    rw [(ZMod.natCast_eq_zero_iff ..).mpr bad,zero_mul] at e
    have test : ∀ a b : ZMod 4, a^3+2*b^3=0 → 2*a=0 ∧ 2*b=0 := by decide
    obtain ⟨h,j⟩ := test _ _ e
    have a : 4∣2*x.a := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact h)
    have b : 4∣2*x.b := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact j)
    exact x.no_common Nat.prime_two (by omega) (by omega)
  · intro bad
    have e := x.reduction 9
    rw [(ZMod.natCast_eq_zero_iff ..).mpr bad,zero_mul] at e
    have test : ∀ a b : ZMod 9, a^3+2*b^3=0 → 3*a=0 ∧ 3*b=0 := by decide
    obtain ⟨h,j⟩ := test _ _ e
    have a : 9∣3*x.a := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact h)
    have b : 9∣3*x.b := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact j)
    exact x.no_common Nat.prime_three (by omega) (by omega)

theorem band_prime_support (u v w : ShiftRep) (band : u.a*v.a*w.b=w.a*u.b*v.b)
    {p : ℕ} (hp : p.Prime) (pu : p∣u.d) (pv : p∣v.d) (pw : p∣w.d) : p∣6 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have red (x : ShiftRep) (pd : p∣x.d) :
      ((x.a:ZMod p)/(x.b:ZMod p))^3+2=0 := by
    have e := x.reduction p
    rw [(ZMod.natCast_eq_zero_iff ..).mpr pd,zero_mul] at e
    field_simp [show (x.b:ZMod p)≠0 by simpa [ZMod.natCast_eq_zero_iff] using x.den_unit hp pd]
    linear_combination e
  let U := (u.a:ZMod p)/u.b
  let V := (v.a:ZMod p)/v.b
  let W := (w.a:ZMod p)/w.b
  have hn (x : ShiftRep) (pd : p∣x.d) : (x.b:ZMod p)≠0 := by
    simpa [ZMod.natCast_eq_zero_iff] using x.den_unit hp pd
  have eq : U*V=W := by
    dsimp [U,V,W]
    field_simp [hn u pu,hn v pv,hn w pw]
    simpa [mul_assoc,mul_left_comm,mul_comm] using congrArg (fun n : ℕ => (n:ZMod p)) band
  have r : U^3+2=0 := red u pu
  have s : V^3+2=0 := red v pv
  have t : W^3+2=0 := red w pw
  rw [←eq,mul_pow] at t
  apply (ZMod.natCast_eq_zero_iff ..).mp
  change (6 : ZMod p)=0
  linear_combination t-V^3*r+2*s

theorem divisor_of_six {d : ℕ} (four : ¬4∣d) (nine : ¬9∣d)
    (sp : ∀ p : ℕ, p.Prime → p∣d → p∣6) : d∣6 := by
  let g := d.gcd 6
  have gd : g∣d := Nat.gcd_dvd_left ..
  have mul := Nat.div_mul_cancel gd
  have one : d/g=1 := by
    by_contra ne
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ne
    have pd' : p∣d := mul ▸ dvd_mul_of_dvd_left pd _
    have pg : p∣g := Nat.dvd_gcd pd' (sp p hp pd')
    have p2 : p*p∣d := mul ▸ mul_dvd_mul pd pg
    have split := hp.dvd_mul.mp (show p∣2*3 from sp p hp pd')
    rcases split with h|h
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p; exact four p2
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      subst p; exact nine p2
  rw [one,one_mul] at mul
  exact mul ▸ Nat.gcd_dvd_right d 6

theorem ShiftRep.small_menu (x : ShiftRep) (sp : ∀ p : ℕ, p.Prime → p∣x.d → p∣6) :
    x.d=3 ∨ x.d=6 := by
  have d6 := divisor_of_six x.small_powers.1 x.small_powers.2 sp
  have bound := Nat.le_of_dvd (by decide : 0<6) d6
  have ex := x.no_one_two
  interval_cases h : x.d <;> simp_all

theorem ShiftRep.six_nine (x : ShiftRep) (six : x.d=6) : (x.a:ZMod 9)=7*x.b := by
  have db := x.den_unit Nat.prime_three (six ▸ (by decide : 3∣6))
  have bn : (9:ZMod 27)*x.b≠0 := by
    intro h
    have d : 27∣9*x.b := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact h)
    omega
  have test : ∀ a b z : ZMod 27, 9*b≠0 → a^3+2*b^3=6*z^3 → 3*a=21*b := by decide +kernel
  have eq := test _ _ _ bn (by simpa [six] using x.reduction 27)
  have m : (3*x.a : ℕ) ≡ 21*x.b [MOD 27] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact eq)
  simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (show x.a ≡ 7*x.b [MOD 9] from by
    dsimp [Nat.ModEq] at m ⊢
    omega)

theorem band_cyclic_class (u v w : ShiftRep) (band : u.a*v.a*w.b=w.a*u.b*v.b)
    (support : ∀ p : ℕ, p.Prime → (p∣u.d ↔ p∣v.d) ∧ (p∣v.d ↔ p∣w.d)) :
    u.d=3 ∧ v.d=3 ∧ w.d=3 := by
  have cs (p : ℕ) (hp : p.Prime) (h : p∣u.d) := band_prime_support u v w band hp h
    ((support p hp).1.mp h) ((support p hp).2.mp ((support p hp).1.mp h))
  have mu := u.small_menu cs
  have mv := v.small_menu (fun p hp h => cs p hp ((support p hp).1.mpr h))
  have mw := w.small_menu (fun p hp h => cs p hp ((support p hp).1.mpr ((support p hp).2.mpr h)))
  apply common_class_normal_form (Or.inr mu) (Or.inr mv) (Or.inr mw)
    (support 2 Nat.prime_two).1 (support 2 Nat.prime_two).2
    (support 3 Nat.prime_three).1 (support 3 Nat.prime_three).2 u.no_one_two.2
  rintro ⟨hu,hv,hw⟩
  have e : (u.a:ZMod 9)*v.a*w.b=(w.a:ZMod 9)*u.b*v.b := by
    simpa using congrArg (fun n : ℕ => (n:ZMod 9)) band
  rw [u.six_nine hu,v.six_nine hv,w.six_nine hw] at e
  have non (x : ShiftRep) (h : x.d=6) : ¬3∣x.b := x.den_unit Nat.prime_three (by rw [h]; decide)
  have d : 9∣42*(u.b*v.b*w.b) := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination e)
  have d3 : 3∣u.b*v.b*w.b := by omega
  rcases Nat.prime_three.dvd_mul.mp d3 with h|h
  · rcases Nat.prime_three.dvd_mul.mp h with h|h
    · exact non u hu h
    · exact non v hv h
  · exact non w hw h

theorem band_common_divides_six (u v w : ShiftRep) (band : u.a*v.a*w.b=w.a*u.b*v.b) :
    (u.d.gcd v.d).gcd w.d ∣ 6 := by
  let D := (u.d.gcd v.d).gcd w.d
  have du : D∣u.d := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have dv : D∣v.d := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  have dw : D∣w.d := Nat.gcd_dvd_right ..
  exact divisor_of_six (fun h => u.small_powers.1 (h.trans du))
    (fun h => u.small_powers.2 (h.trans du))
    (fun p hp h => band_prime_support u v w band hp (h.trans du) (h.trans dv) (h.trans dw))

def shiftThree (q : ℚ) : Prop := ∃ w : ℚ, q^3+2=3*w^3

def triplesThree : Set (Fin 3 → ℚ) :=
  {z | (∀ j, 0<z j ∧ z j<1 ∧ shiftThree (z j)) ∧ z 2*z 0=z 1}

def threeOnRowBand (g : Grid ℤ) := ∃ i : Fin 3, ∀ j, shiftThree (WholeSquareMixedCubicBand.ratio g i j)

theorem finite_three_bands (F : SmoothSexticFiniteness) (ml : triplesThree.Finite) :
    {g∈candidates | threeOnRowBand g ∨ threeOnRowBand (WholeSquareMixedCubicBand.transpose g)}.Finite := by
  let V := ⋃ j : Fin 3, (fun z : Fin 3 → ℚ => z j) '' triplesThree
  have fv : V.Finite := Set.finite_iUnion fun j => ml.image (fun z => z j)
  have row : {g∈candidates | threeOnRowBand g}.Finite := by
    apply (WholeSquareTwoRectangleLines.finite_two_distinct (WholeSquareScoreSexticLift.rectangle_finite F)
      (WholeSquareShiftFinitenessBridge.shift_finiteness F) fv).subset
    rintro g ⟨hg,i,h⟩
    have mem : WholeSquareMixedCubicBand.ratio g i∈triplesThree :=
      ⟨fun j => ⟨(WholeSquareMixedCubicBand.ratio_range hg i j).1,
        (WholeSquareMixedCubicBand.ratio_range hg i j).2,h j⟩,WholeSquareMixedCubicBand.ratio_mul hg i⟩
    have hits (j : Fin 3) : rectangleIn V g i j := WholeSquareMixedCubicBand.rectangle_hit hg
      (Set.mem_iUnion.mpr ⟨j,_,mem,rfl⟩)
    exact ⟨hg,(i,0),(i,2),fun eq => (by decide : (0 : Fin 3)≠2) (congrArg Prod.snd eq),hits 0,hits 2⟩
  apply (row.union (row.image WholeSquareMixedCubicBand.transpose)).subset
  rintro g ⟨hg,hit|hit⟩
  · exact Or.inl ⟨hg,hit⟩
  · exact Or.inr ⟨_,⟨⟨AxialSearch.transpose_grid hg.1,fun p hp h => hg.2 p hp (fun i j => h j i)⟩,hit⟩,rfl⟩

def primeRad (d : ℕ) := ∏ p ∈ d.primeFactors, p

theorem primeRad_ne (n : ℕ) : primeRad n≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ h => (Nat.mem_primeFactors.mp h).1.ne_zero)

theorem primeRad_digit (n p : ℕ) (hp : p.Prime) (hn : n≠0) :
    (primeRad n).factorization p=if p∣n then 1 else 0 := by
  unfold primeRad
  rw [Nat.factorization_prod_apply (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero)]
  have away (q : ℕ) (hq : q∈n.primeFactors) (ne : q≠p) : q.factorization p=0 := by
    by_contra nf
    exact ne ((Nat.mem_primeFactors.mp hq).1.eq_of_factorization_pos nf)
  split_ifs with pd
  · have mem := Nat.mem_primeFactors.mpr ⟨hp,pd,hn⟩
    rw [Finset.sum_eq_single_of_mem p mem (fun q hq ne => away q hq ne),hp.factorization_self]
  · exact Finset.sum_eq_zero (fun q hq => away q hq (by rintro rfl; exact pd (Nat.mem_primeFactors.mp hq).2.1))

def bandRad (u v w : ShiftRep) := primeRad u.d*primeRad v.d*primeRad w.d

theorem ShiftRep.d_ne (x : ShiftRep) : x.d≠0 := by
  intro zero
  have eq := x.eqn
  rw [zero,zero_mul] at eq
  have := pow_pos x.a_pos 3
  omega

theorem bandRad_detect (u v w : ShiftRep) (band : u.a*v.a*w.b=w.a*u.b*v.b)
    {p : ℕ} (hp : p.Prime) (good : ¬p∣6) :
    (bandRad u v w).factorization p%3≠0 ↔ p∣u.d ∨ p∣v.d ∨ p∣w.d := by
  have missing := fun a b c => good (band_prime_support u v w band hp a b c)
  simp only [bandRad,Nat.factorization_mul (mul_ne_zero (primeRad_ne _) (primeRad_ne _)) (primeRad_ne _),
    Nat.factorization_mul (primeRad_ne _) (primeRad_ne _),Finsupp.add_apply,
    primeRad_digit u.d p hp u.d_ne,primeRad_digit v.d p hp v.d_ne,primeRad_digit w.d p hp w.d_ne]
  by_cases a : p∣u.d <;> by_cases b : p∣v.d <;> by_cases c : p∣w.d <;> simp_all

/-- A representative of the one symmetric class bounds every individual
positive cubefree representative. -/
theorem one_band_bound {D N : ℕ} (dn : D≠0) (nn : N≠0)
    (free : ∀ p : ℕ, p.Prime → D.factorization p<3)
    (support : ∀ p : ℕ, p.Prime → p∣D → p∣6 ∨ p∣N) : D∣(6*N)^2 := by
  have nz : 6*N≠0 := mul_ne_zero (by decide) nn
  apply (Nat.factorization_le_iff_dvd dn (pow_ne_zero _ nz)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases pd : p∣D
    · have h : p∣6*N := hp.dvd_mul.mpr (support p hp pd)
      have low := hp.factorization_pos_of_dvd nz h
      have high := free p hp
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd pd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

#print axioms primeRad_ne
#print axioms primeRad_digit
#print axioms ShiftRep.d_ne
#print axioms bandRad_detect
#print axioms one_band_bound
#print axioms finite_three_bands
#print axioms divisor_of_six
#print axioms band_common_divides_six
#print axioms ShiftRep.read
#print axioms ShiftRep.no_one_two
#print axioms ShiftRep.reduction
#print axioms ShiftRep.no_common
#print axioms ShiftRep.den_unit
#print axioms ShiftRep.small_powers
#print axioms band_prime_support
#print axioms ShiftRep.small_menu
#print axioms ShiftRep.six_nine
#print axioms band_cyclic_class
#print axioms band_resultant
#print axioms no_common_band_prime
#print axioms shift_two_digits
#print axioms shift_three_digits
#print axioms shift_six_residue
#print axioms six_band_impossible
#print axioms no_two_shift
#print axioms cyclic_digit
#print axioms common_class_normal_form
#print axioms short_anharmonic
#print axioms band_pair_excluded
#print axioms grid_band_product
#print axioms center_unit
#print axioms centered_pencil
#print axioms line_mod_square
#print axioms private_cells_additive
#print axioms private_shift
#print axioms private_units
#print axioms private_parities
#print axioms finite_shifted_grids
#print axioms finite_grid_menu
#print axioms divisor_factor
#print axioms balanced_pencil
#print axioms jet_identity
#print axioms ratio_pole
#print axioms integral_pole
#print axioms full_collision
#print axioms critical_quartic
#print axioms finite_poles
#print axioms finite_frame_ratios
#print axioms strict_chord
#print axioms no_phase_chord
#print axioms tangent_gap
#print axioms no_phase_tangent
#print axioms raw_line
#print axioms phase_chord_equation
#print axioms phase_tangent_equation
#print axioms simple_score_collision
#print axioms separated_scores
#print axioms frame_simple_zero
#print axioms no_four_shift

end OMA.SemiMagicCubes.WholeSquareParityRectangleShift
