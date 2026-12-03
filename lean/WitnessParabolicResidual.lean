import WitnessCoupledStepRatios
import WitnessTwoShiftBand

/-! One round of tangent parabolas on the fixed-gap discriminant quartic. -/

namespace OMA.WitnessParabolicResidual

open OMA.WitnessCoupledStepRatios (Key allowed delta shapeScale squareScales roster)

abbrev Point := ℚ × ℚ

def quartic (H K r : ℚ) : ℚ :=
  12*H*K*(1+r)*r^2-3*(H*(1+r)^2-K)^2

def derivative (H K r : ℚ) : ℚ :=
  12*H*K*(3*r^2+2*r)-12*H*(1+r)*(H*(1+r)^2-K)

def quadratic (H K r : ℚ) : ℚ :=
  12*H*K*(1+3*r)-3*((2*H*(1+r))^2+2*H*(H*(1+r)^2-K))

theorem quartic_expand (H K x h : ℚ) :
    quartic H K (x+h) = quartic H K x + derivative H K x*h + quadratic H K x*h^2 +
      (12*H*(K-H)-12*H^2*x)*h^3-3*H^2*h^4 := by
  unfold quartic derivative quadratic
  ring

def tangent (H K : ℚ) (P : Point) : ℚ := derivative H K P.1/(2*P.2)

def curvature (H K : ℚ) (P Q : Point) : ℚ :=
  (Q.2-P.2-tangent H K P*(Q.1-P.1))/(Q.1-P.1)^2

def parabola (H K : ℚ) (P Q : Point) (r : ℚ) : ℚ :=
  P.2+tangent H K P*(r-P.1)+curvature H K P Q*(r-P.1)^2

def leading (H K : ℚ) (P Q : Point) : ℚ := (curvature H K P Q)^2+3*H^2

def cubic (H K : ℚ) (P Q : Point) : ℚ :=
  2*tangent H K P*curvature H K P Q-12*H*(K-H)+12*H^2*P.1

def second (H K : ℚ) (P Q : Point) : ℚ :=
  tangent H K P^2+2*P.2*curvature H K P Q-quadratic H K P.1

def fourth (H K : ℚ) (P Q : Point) : ℚ :=
  P.1-cubic H K P Q/leading H K P Q-(Q.1-P.1)

theorem leading_positive {H K : ℚ} (h : 0 < H) (P Q : Point) :
    0 < leading H K P Q := by unfold leading; positivity

theorem parabola_at_first (H K : ℚ) (P Q : Point) : parabola H K P Q P.1=P.2 := by
  simp [parabola]

theorem parabola_at_second {H K : ℚ} {P Q : Point} (h : P.1≠Q.1) :
    parabola H K P Q Q.1=Q.2 := by
  have hn : Q.1-P.1≠0 := sub_ne_zero.mpr h.symm
  unfold parabola curvature
  field_simp [hn]
  ring

theorem same_tangent {H K : ℚ} {P : Point} (h : P.2≠0) :
    2*P.2*tangent H K P=derivative H K P.1 := by
  unfold tangent
  field_simp

theorem unique_interpolant {H K : ℚ} {P Q : Point} (hy : P.2≠0) (hx : P.1≠Q.1)
    {a m c : ℚ} (atP : c=P.2) (slope : 2*P.2*m=derivative H K P.1)
    (atQ : c+m*(Q.1-P.1)+a*(Q.1-P.1)^2=Q.2) :
    a=curvature H K P Q ∧ m=tangent H K P ∧ c=P.2 := by
  have hm := mul_left_cancel₀ (mul_ne_zero (show (2:ℚ)≠0 by decide) hy)
    (slope.trans (same_tangent hy (K := K) (H := H)).symm)
  refine ⟨?_,hm,atP⟩
  unfold curvature
  apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hx.symm))).mpr
  rw [atP,hm] at atQ
  linarith only [atQ]

theorem contact_diff {H K : ℚ} {P Q : Point} (hP : P.2^2=quartic H K P.1)
    (hy : P.2≠0) (r : ℚ) :
    parabola H K P Q r ^ 2 - quartic H K r =
      (r-P.1)^2*(leading H K P Q*(r-P.1)^2+cubic H K P Q*(r-P.1)+second H K P Q) := by
  have h := quartic_expand H K P.1 (r-P.1)
  have hr : P.1+(r-P.1)=r := by ring
  rw [hr,←hP,←same_tangent hy] at h
  rw [h]
  unfold parabola leading cubic second
  ring

theorem intersection_factor {H K : ℚ} (hH : 0 < H) {P Q : Point}
    (hP : P.2^2=quartic H K P.1) (hQ : Q.2^2=quartic H K Q.1)
    (hy : P.2≠0) (hx : P.1≠Q.1) (r : ℚ) :
    parabola H K P Q r ^ 2 - quartic H K r =
      (r-P.1)^2*(r-Q.1)*(leading H K P Q*(r-fourth H K P Q)) := by
  let j := Q.1-P.1
  let A := leading H K P Q
  let B := cubic H K P Q
  let C := second H K P Q
  have jn : j≠0 := sub_ne_zero.mpr hx.symm
  have h := contact_diff hP hy (Q := Q) Q.1
  rw [parabola_at_second hx,hQ,sub_self] at h
  have hc : A*j^2+B*j+C=0 := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ jn)
  have ha : A≠0 := (leading_positive hH P Q).ne'
  have hroot : A*fourth H K P Q=A*P.1-B-A*j := by
    change A*(P.1-B/A-j)=A*P.1-B-A*j
    field_simp
  rw [contact_diff hP hy]
  change (r-P.1)^2*(A*(r-P.1)^2+B*(r-P.1)+C) =
    (r-P.1)^2*(r-Q.1)*(A*(r-fourth H K P Q))
  have er : A*(r-fourth H K P Q)=A*(r-P.1)+B+A*j := by linear_combination -hroot
  rw [er]
  dsimp only [j] at hc ⊢
  linear_combination (r-P.1)^2*hc

theorem intersection_exact {H K : ℚ} (hH : 0 < H) {P Q : Point}
    (hP : P.2^2=quartic H K P.1) (hQ : Q.2^2=quartic H K Q.1)
    (hy : P.2≠0) (hx : P.1≠Q.1) {r : ℚ} :
    parabola H K P Q r ^ 2=quartic H K r ↔
      r=P.1 ∨ r=Q.1 ∨ r=fourth H K P Q := by
  rw [← sub_eq_zero,intersection_factor hH hP hQ hy hx]
  simp [mul_eq_zero,pow_eq_zero_iff,sub_eq_zero,(leading_positive hH P Q).ne',or_assoc]

def signs (P : Point) : List Point := [P,(P.1,-P.2)]
def signedOrder (P Q : Point) : List (Point × Point) :=
  (signs P).flatMap fun a => (signs Q).map fun b => (a,b)
def operations (P Q : Point) : List (Point × Point) :=
  signedOrder P Q ++ signedOrder Q P

theorem operations_exact {P Q a b : Point} :
    (a,b) ∈ operations P Q ↔ (a ∈ signs P ∧ b ∈ signs Q) ∨ (a ∈ signs Q ∧ b ∈ signs P) := by
  simp [operations,signedOrder]

def wellFormed (H K : ℚ) (op : Point × Point) : Prop :=
  op.1.1≠op.2.1 ∧ op.1.2≠0 ∧ op.1.2^2=quartic H K op.1.1 ∧ op.2.2^2=quartic H K op.2.1
instance (H K : ℚ) (op : Point × Point) : Decidable (wellFormed H K op) := by
  unfold wellFormed; infer_instance

def generated (H K : ℚ) (P Q : Point) : List ℚ :=
  ((operations P Q).map (fun op => fourth H K op.1 op.2)).eraseDups

theorem generated_exact {H K : ℚ} {P Q : Point} {r : ℚ} :
    r ∈ generated H K P Q ↔ ∃ a b, (a,b) ∈ operations P Q ∧ fourth H K a b=r := by
  simp [generated]

theorem new_intersection_covered {H K : ℚ} (hH : 0 < H) {P Q a b : Point}
    (op : (a,b) ∈ operations P Q) (form : wellFormed H K (a,b))
    {r : ℚ} (hr : parabola H K a b r ^ 2=quartic H K r) (ha : r≠a.1) (hb : r≠b.1) :
    r ∈ generated H K P Q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := form
  have h := (intersection_exact hH h₃ h₄ h₂ h₁).mp hr
  exact generated_exact.mpr ⟨a,b,op,((h.resolve_left ha).resolve_left hb).symm⟩

def mark (H K : ℕ) (s : Key) : Point :=
  ((s.1:ℚ)/s.2, ((delta H K s).toNat.sqrt:ℚ)/(s.2:ℚ)^2)

def markedOperations (H K : ℕ) (s t : Key) : List (Point × Point) :=
  operations (mark H K s) (mark H K t)

def ratioKey (r : ℚ) : Key := (r.num.natAbs,r.den)

def newKeys (H K : ℕ) (s t : Key) : List Key :=
  ((generated H K (mark H K s) (mark H K t)).filter (fun r => decide (0 < r))).map ratioKey

def extended (H K : ℕ) (s t : Key) : List Key := [s,t] ++ newKeys H K s t

theorem generated_ratio_allowed {H K : ℕ} {s t : Key} {x y z r : ℚ}
    (hx : x < y) (hr : 0 < r) (he : (z-y)/(y-x)=r)
    (hgen : r ∈ generated H K (mark H K s) (mark H K t)) :
    allowed (extended H K s t) x y z := by
  have hn := OMA.WitnessTwoShiftBand.scale_num hr
  have hp : 0 < r.num.natAbs := by
    have h : 0 < (r.num.natAbs:ℚ) := by rw [hn]; positivity
    exact_mod_cast h
  have hkey : ratioKey r ∈ newKeys H K s t :=
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hgen,by simp [hr]⟩,rfl⟩
  refine ⟨r.num.natAbs,r.den,List.mem_append_right _ hkey,hp,r.pos,?_⟩
  rw [hn,mul_assoc,← (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp he]

def normalizedScale (H K : ℕ) (s : Key) : ℚ := (s.2:ℚ)^3*shapeScale H K s

def normalizedScales (H K : ℕ) (S : List Key) : List (Key × ℚ) :=
  (squareScales H K S).map fun (s,t) => (s,(s.2:ℚ)^3*t)

theorem roster_extended (H K : ℕ) (s t : Key) :
    roster H K (extended H K s t) = roster H K [s,t] ++ roster H K (newKeys H K s t) := by
  unfold roster extended
  exact List.filterMap_append

theorem same_scale_same_start {H τ u v : ℚ} (ht : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (h₁ : τ*((u+1)^3-u^3)=H) (h₂ : τ*((v+1)^3-v^3)=H) : u=v := by
  have he := mul_left_cancel₀ ht.ne' (h₁.trans h₂.symm)
  have hf : (u-v)*(3*(u+v)+3)=0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))

end OMA.WitnessParabolicResidual

#print axioms OMA.WitnessParabolicResidual.leading_positive
#print axioms OMA.WitnessParabolicResidual.unique_interpolant
#print axioms OMA.WitnessParabolicResidual.intersection_factor
#print axioms OMA.WitnessParabolicResidual.intersection_exact
#print axioms OMA.WitnessParabolicResidual.operations_exact
#print axioms OMA.WitnessParabolicResidual.generated_exact
#print axioms OMA.WitnessParabolicResidual.new_intersection_covered
#print axioms OMA.WitnessParabolicResidual.generated_ratio_allowed
#print axioms OMA.WitnessParabolicResidual.same_scale_same_start
