import WitnessParabolicResidual

/-! Three-point parabola interpolation with exact residual and sign quotient. -/

namespace OMA.WitnessThreePointParabolas

open OMA.WitnessParabolicResidual (Point quartic quartic_expand derivative quadratic ratioKey signs)
open OMA.WitnessCoupledStepRatios (Key roster allowed lift squareScale)
open OMA.WitnessTwistedCubic (certified certified_spec)
open OMA.WitnessRankTwoGap (cubeNat cubeRat)

def chord (P Q : Point) : ℚ := (Q.2-P.2)/(Q.1-P.1)
def curvature (P Q R : Point) : ℚ := (chord P R-chord P Q)/(R.1-Q.1)
def linear (P Q R : Point) : ℚ := chord P Q-curvature P Q R*(Q.1-P.1)
def parabola (P Q R : Point) (t : ℚ) : ℚ :=
  P.2+linear P Q R*(t-P.1)+curvature P Q R*(t-P.1)^2

def leading (H : ℚ) (P Q R : Point) : ℚ := (curvature P Q R)^2+3*H^2
def cubic (H K : ℚ) (P Q R : Point) : ℚ :=
  2*curvature P Q R*linear P Q R-12*H*(K-H)+12*H^2*P.1
def fourth (H K : ℚ) (P Q R : Point) : ℚ :=
  P.1-cubic H K P Q R/leading H P Q R-(Q.1-P.1)-(R.1-P.1)

theorem leading_positive {H : ℚ} (h : 0 < H) (P Q R : Point) :
    0 < leading H P Q R := by unfold leading; positivity

theorem at_second {P Q R : Point} (h : P.1≠Q.1) : parabola P Q R Q.1=Q.2 := by
  have hn : Q.1-P.1≠0 := sub_ne_zero.mpr h.symm
  unfold parabola linear chord
  field_simp
  ring

theorem at_third {P Q R : Point} (h : P.1≠R.1) (h' : Q.1≠R.1) :
    parabola P Q R R.1=R.2 := by
  have hn : R.1-P.1≠0 := sub_ne_zero.mpr h.symm
  have hd : R.1-Q.1≠0 := sub_ne_zero.mpr h'.symm
  have hm : curvature P Q R*(R.1-Q.1)=chord P R-chord P Q := by
    unfold curvature
    field_simp
  have he : parabola P Q R R.1=P.2+chord P R*(R.1-P.1) := by
    unfold parabola linear
    linear_combination (R.1-P.1)*hm
  rw [he]
  unfold chord
  field_simp
  ring

theorem unique_parabola {P Q R : Point} (h₁ : P.1≠Q.1) (h₂ : P.1≠R.1) (h₃ : Q.1≠R.1)
    {a b c : ℚ} (hp : c=P.2)
    (hq : c+b*(Q.1-P.1)+a*(Q.1-P.1)^2=Q.2)
    (hr : c+b*(R.1-P.1)+a*(R.1-P.1)^2=R.2) :
    a=curvature P Q R ∧ b=linear P Q R ∧ c=P.2 := by
  have sq : b+a*(Q.1-P.1)=chord P Q := by
    unfold chord
    apply (eq_div_iff (sub_ne_zero.mpr h₁.symm)).mpr
    rw [hp] at hq
    linear_combination hq
  have sr : b+a*(R.1-P.1)=chord P R := by
    unfold chord
    apply (eq_div_iff (sub_ne_zero.mpr h₂.symm)).mpr
    rw [hp] at hr
    linear_combination hr
  have ha : a=curvature P Q R := by
    unfold curvature
    apply (eq_div_iff (sub_ne_zero.mpr h₃.symm)).mpr
    linear_combination sr-sq
  exact ⟨ha,by unfold linear; rw [←ha]; linarith only [sq],hp⟩

theorem intersection_factor {H K : ℚ} (hH : 0 < H) {P Q R : Point}
    (hp : P.2^2=quartic H K P.1) (hq : Q.2^2=quartic H K Q.1)
    (hr : R.2^2=quartic H K R.1) (h₁ : P.1≠Q.1) (h₂ : P.1≠R.1) (h₃ : Q.1≠R.1)
    (t : ℚ) :
    parabola P Q R t ^ 2 - quartic H K t =
      (t-P.1)*(t-Q.1)*(t-R.1)*(leading H P Q R*(t-fourth H K P Q R)) := by
  let j := Q.1-P.1
  let k := R.1-P.1
  let a := curvature P Q R
  let b := linear P Q R
  let A := leading H P Q R
  let B := cubic H K P Q R
  let C := b^2+2*P.2*a-quadratic H K P.1
  let E := 2*P.2*b-derivative H K P.1
  have expand (u : ℚ) : parabola P Q R u ^ 2 - quartic H K u =
      (u-P.1)*(A*(u-P.1)^3+B*(u-P.1)^2+C*(u-P.1)+E) := by
    have x := quartic_expand H K P.1 (u-P.1)
    have e : P.1+(u-P.1)=u := by ring
    rw [e,←hp] at x
    rw [x]
    dsimp [parabola,A,B,C,E,a,b,leading,cubic]
    ring
  have hj : A*j^3+B*j^2+C*j+E=0 := by
    have h := expand Q.1
    rw [at_second h₁,hq,sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr h₁.symm)
  have hk : A*k^3+B*k^2+C*k+E=0 := by
    have h := expand R.1
    rw [at_third h₂ h₃,hr,sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr h₂.symm)
  have hC : C = -A*(j^2+j*k+k^2)-B*(j+k) := by
    have hn : j-k≠0 := by
      rw [show j-k=Q.1-R.1 by dsimp [j,k]; ring]
      exact sub_ne_zero.mpr h₃
    apply mul_left_cancel₀ hn
    linear_combination hj-hk
  have hE : E = j*k*(B+A*(j+k)) := by linear_combination hj-j*hC
  have hA : A≠0 := (leading_positive hH P Q R).ne'
  have hroot : A*fourth H K P Q R=A*P.1-B-A*j-A*k := by
    change A*(P.1-B/A-j-k)=A*P.1-B-A*j-A*k
    field_simp
  rw [expand,hC,hE]
  change _ = (t-P.1)*(t-Q.1)*(t-R.1)*(A*(t-fourth H K P Q R))
  have e : A*(t-fourth H K P Q R)=A*(t-P.1)+B+A*j+A*k := by linear_combination -hroot
  rw [e]
  dsimp only [j,k]
  ring

theorem intersection_exact {H K : ℚ} (hH : 0 < H) {P Q R : Point}
    (hp : P.2^2=quartic H K P.1) (hq : Q.2^2=quartic H K Q.1)
    (hr : R.2^2=quartic H K R.1) (h₁ : P.1≠Q.1) (h₂ : P.1≠R.1) (h₃ : Q.1≠R.1) (t : ℚ) :
    parabola P Q R t ^ 2=quartic H K t ↔ t=P.1 ∨ t=Q.1 ∨ t=R.1 ∨ t=fourth H K P Q R := by
  rw [← sub_eq_zero,intersection_factor hH hp hq hr h₁ h₂ h₃]
  simp [mul_eq_zero,sub_eq_zero,(leading_positive hH P Q R).ne',or_assoc]

def negPoint (P : Point) : Point := (P.1,-P.2)

theorem neg_abscissa (H K : ℚ) (P Q R : Point) :
    fourth H K (negPoint P) (negPoint Q) (negPoint R)=fourth H K P Q R := by
  have hc (X Y : Point) : chord (negPoint X) (negPoint Y) = -chord X Y := by
    unfold chord negPoint
    dsimp
    rw [←neg_div]
    congr 1
    ring
  have ha : curvature (negPoint P) (negPoint Q) (negPoint R) = -curvature P Q R := by
    unfold curvature
    rw [hc,hc,←neg_div]
    congr 1
    ring
  have hb : linear (negPoint P) (negPoint Q) (negPoint R) = -linear P Q R := by
    unfold linear
    rw [hc,ha]
    dsimp [negPoint]
    ring
  unfold fourth cubic leading
  rw [ha,hb]
  dsimp [negPoint]
  ring

abbrev Index := Fin 6

def triplesAt (i : Index) : List (Index × Index) :=
  (List.finRange 6).flatMap fun j =>
    ((List.finRange 6).map fun k => (j,k)).filter fun (j,k) => decide (i<j ∧ j<k)

theorem triples_exact {i j k : Index} : (j,k) ∈ triplesAt i ↔ i<j ∧ j<k := by
  simp [triplesAt,List.mem_flatMap,List.mem_filter]

def residuals (H K : ℚ) (P Q R : Point) : List ℚ :=
  (signs Q).flatMap fun q => (signs R).map fun r => fourth H K P q r

def rawAt (H K : ℚ) (P : Index → Point) (i : Index) : List ℚ :=
  (triplesAt i).flatMap fun (j,k) => residuals H K (P i) (P j) (P k)

def raw (H K : ℚ) (P : Index → Point) : List ℚ :=
  (List.finRange 6).flatMap (rawAt H K P)

theorem raw_exact {H K : ℚ} {P : Index → Point} {t : ℚ} :
    t ∈ raw H K P ↔ ∃ i j k : Index, i<j ∧ j<k ∧
      ∃ q ∈ signs (P j), ∃ r ∈ signs (P k), fourth H K (P i) q r=t := by
  simp [raw,rawAt,residuals,List.mem_flatMap,triples_exact, and_assoc]

theorem signs_covered (H K : ℚ) (P : Index → Point) {i j k : Index} (h : i<j ∧ j<k)
    {p q r : Point} (hp : p ∈ signs (P i)) (hq : q ∈ signs (P j)) (hr : r ∈ signs (P k)) :
    fourth H K p q r ∈ raw H K P := by
  have flip (A B : Point) (m : A ∈ signs B) : negPoint A ∈ signs B := by
    simp only [signs,List.mem_cons,List.mem_nil_iff,or_false] at m ⊢
    rcases m with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by simp [negPoint])
  simp only [signs,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | hp
  · exact raw_exact.mpr ⟨i,j,k,h.1,h.2,q,hq,r,hr,rfl⟩
  · have eq := neg_abscissa H K p q r
    have ep : negPoint p = P i := by rw [hp]; simp [negPoint]
    rw [ep] at eq
    exact raw_exact.mpr ⟨i,j,k,h.1,h.2,negPoint q,flip _ _ hq,negPoint r,flip _ _ hr,eq⟩

def abscissae (P : Index → Point) : List ℚ := (List.ofFn P).map Prod.fst

def fresh (H K : ℚ) (P : Index → Point) : List ℚ :=
  ((raw H K P).filter fun r => decide (0 < r) && !(abscissae P).contains r).eraseDups

theorem fresh_exact {H K : ℚ} {P : Index → Point} {t : ℚ} :
    t ∈ fresh H K P ↔ t ∈ raw H K P ∧ 0 < t ∧ t ∉ abscissae P := by
  simp [fresh]

def newKeys (H K : ℕ) (P : Index → Point) : List Key := (fresh H K P).map ratioKey

theorem residual_ratio_allowed {H K : ℕ} {P : Index → Point} (marks : List Key)
    {x y z t : ℚ} (hx : x<y) (eq : (z-y)/(y-x)=t) (hf : t ∈ fresh H K P) :
    allowed (marks ++ newKeys H K P) x y z := by
  have ht := (fresh_exact.mp hf).2.1
  have hn := OMA.WitnessTwoShiftBand.scale_num ht
  have hp : 0 < t.num.natAbs := by
    have hh : 0 < (t.num.natAbs:ℚ) := by rw [hn]; positivity
    exact_mod_cast hh
  have hkey : ratioKey t ∈ newKeys H K P := List.mem_map.mpr ⟨t,hf,rfl⟩
  refine ⟨t.num.natAbs,t.den,List.mem_append_right _ hkey,hp,t.pos,?_⟩
  rw [hn,mul_assoc,← (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp eq]

def rejectScale (v : ℚ) : Bool :=
  certified (v.num.natAbs:ℤ) || certified (v.den:ℤ) || !cubeRat v

theorem not_certified_of_cubeNat {n : ℕ} (h : cubeNat n=true) : certified (n:ℤ)=false := by
  have he : (Nat.nthRoot 3 n)^3=n := beq_iff_eq.mp h
  cases hc : certified (n:ℤ) with
  | false => rfl
  | true =>
    exfalso
    apply certified_spec hc
    refine ⟨(Nat.nthRoot 3 n:ℚ),?_⟩
    exact_mod_cast he.symm

theorem reject_sound {v : ℚ} (h : rejectScale v=true) : cubeRat v=false := by
  cases hc : cubeRat v with
  | false => rfl
  | true =>
    obtain ⟨hn,hd⟩ := Bool.and_eq_true_iff.mp hc
    unfold rejectScale at h
    rw [not_certified_of_cubeNat hn,not_certified_of_cubeNat hd,hc] at h
    simp at h

def scales (H K : ℕ) (S : List Key) : List ℚ := S.filterMap (squareScale H K)

theorem roster_rejected {H K : ℕ} {S : List Key}
    (h : (scales H K S).all rejectScale=true) : roster H K S=[] := by
  cases eq : roster H K S with
  | nil => rfl
  | cons u us =>
    have hm : u ∈ roster H K S := by simp [eq]
    obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp hm
    unfold lift at e
    cases he : squareScale H K s with
    | none => simp [he,Option.bind] at e
    | some v =>
      have hv : v ∈ scales H K S := List.mem_filterMap.mpr ⟨s,hs,he⟩
      have hc := reject_sound (List.all_eq_true.mp h v hv)
      simp [he,Option.bind,hc] at e

end OMA.WitnessThreePointParabolas

#print axioms OMA.WitnessThreePointParabolas.leading_positive
#print axioms OMA.WitnessThreePointParabolas.unique_parabola
#print axioms OMA.WitnessThreePointParabolas.intersection_exact
#print axioms OMA.WitnessThreePointParabolas.neg_abscissa
#print axioms OMA.WitnessThreePointParabolas.raw_exact
#print axioms OMA.WitnessThreePointParabolas.signs_covered
#print axioms OMA.WitnessThreePointParabolas.fresh_exact
#print axioms OMA.WitnessThreePointParabolas.residual_ratio_allowed
#print axioms OMA.WitnessThreePointParabolas.reject_sound
#print axioms OMA.WitnessThreePointParabolas.roster_rejected
