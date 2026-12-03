import WholeSquareHeronSingleQuotient
import WholeSquareSumsetAmplification

/-! Linked raw traces and the divisor fibres of a nonzero trace gap. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronLinkedTraces

open WholeSquareUnitaryCubes (I)
open WholeSquareUnitaryScale (ZTable)
open WholeSquareUnitaryScaleLocal (trace corner pair)
open WholeSquareHeronGlobalMenu (Square raw)
open scoped BigOperators

def shared (g : ZTable) (j : I) := g 0 j * g 1 j
def gap (g : ZTable) := shared g 1^3-shared g 2^3
def crossGap (g : ZTable) := g 0 0^3 - g 1 0^3
def firstTrace (g : ZTable) := trace (fun i j => g i j^3) 0 0
def nextTrace (g : ZTable) := trace (fun i j => g i j^3) 0 1

theorem packet_formula {R : Type*} [CommRing R] (A B C : R) :
    let t := A+B-C
    let u := A+C-B
    let D := t^2-4*A*B
    t+u=2*A ∧ t-u=2*(B-C) ∧
      D=(B-C)^2+A^2-2*A*(B+C) ∧
      D-(A-C)^2=B*(B-2*A-2*C) ∧
      D-(A-B)^2=C*(C-2*A-2*B) := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem physical_packet_formula (g : Square) :
    firstTrace g.val+nextTrace g.val=2*shared g.val 0^3 ∧
      firstTrace g.val-nextTrace g.val=2*gap g.val ∧
      raw g.val=gap g.val^2+shared g.val 0^6-
        2*shared g.val 0^3*(shared g.val 1^3+shared g.val 2^3) := by
  obtain ⟨S,h⟩ := g.property.2
  have eq := WholeSquareHeronSexticMenu.common_D (fun i j => g.val i j^3) S h.rows h.cols 0 0
  have ta : firstTrace g.val=shared g.val 0^3+shared g.val 1^3-shared g.val 2^3 := by
    change g.val 0 0^3*g.val 1 0^3+g.val 0 1^3*g.val 1 1^3-g.val 0 2^3*g.val 1 2^3=_
    simp [shared,mul_pow]
  have tb : nextTrace g.val=shared g.val 0^3+shared g.val 2^3-shared g.val 1^3 := by
    change g.val 0 0^3*g.val 1 0^3+g.val 0 2^3*g.val 1 2^3-g.val 0 1^3*g.val 1 1^3=_
    simp [shared,mul_pow]
  have dn : firstTrace g.val^2-raw g.val=4*shared g.val 0^3*shared g.val 1^3 := by
    change firstTrace g.val^2-raw g.val =
      4*(g.val 0 0^3*g.val 1 0^3*(g.val 0 1^3*g.val 1 1^3)) at eq
    simpa [shared,mul_pow,mul_assoc] using eq
  rw [ta,tb]
  refine ⟨by ring,by unfold gap; ring,?_⟩
  rw [ta] at dn
  unfold gap
  linear_combination -dn

/-- A constant packet uses a third of the entire discriminant as
cancellation even in a single mark. -/
theorem constant_packet_gcd (g : Square)
    (e₁ : shared g.val 1=shared g.val 0) (e₂ : shared g.val 2=shared g.val 0) :
    3*(raw g.val).gcd (4*(shared g.val 0*shared g.val 1)^3) = (raw g.val).natAbs := by
  have f := (physical_packet_formula g).2.2
  let a := shared g.val 0
  have d : raw g.val= -3*a^6 := by
    unfold gap at f
    rw [e₁,e₂] at f
    dsimp [a]
    linear_combination f
  rw [d,e₁]
  change 3*(-3*a^6).gcd (4*(a*a)^3)=(-3*a^6).natAbs
  rw [show (a*a)^3=a^6 by ring]
  simp [Int.gcd,Int.natAbs_mul,Int.natAbs_pow,Nat.gcd_mul_right]

/-- The two linked integral norm factors have a rational cube sum after
one conjugation. The product relation uses the third mark of the same line. -/
theorem linked_norms {K : Type*} [Field K] [CharZero K] (A B C z : K)
    (curve : z^2=(A+B-C)^2-4*A*B) :
    let α := (A+B-C+z)/2
    let β := (A+C-B+z)/2
    let βbar := (A+C-B-z)/2
    let γbar := (B+C-A-z)/2
    α+βbar=A ∧ α*β= -A*γbar ∧
      α*βbar-(A+B-C-z)/2*β=(C-B)*z := by
  dsimp
  exact ⟨by ring,by linear_combination curve/4,by ring⟩

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd (3:ℕ))

theorem signed_cube_step {x y u v : ℤ} (xp : 0<x) (yp : 0<y) (up : 0<u) (vp : 0<v)
    (nz : x^3-y^3≠0) (e : x^3-y^3=u^3-v^3)
    (step : (x-y).natAbs=(u-v).natAbs) : x=u ∧ y=v := by
  have increasing {x y u v : ℤ} (yp : 0<y) (vp : 0<v) (xy : y<x) (uv : v<u)
      (e : x^3-y^3=u^3-v^3) (step : (x-y).natAbs=(u-v).natAbs) : x=u ∧ y=v := by
    have d : x-y=u-v := by omega
    have h := (WholeSquareSumsetAmplification.gap_step_injective yp vp (sub_pos.mpr xy)
      (show (y+(x-y))^3-y^3=(v+(x-y))^3-v^3 by
        rwa [show y+(x-y)=x by omega,show v+(x-y)=u by omega])).2
    exact ⟨by omega,h⟩
  by_cases xy : y<x
  · have uv : v<u := cube_mono.lt_iff_lt.mp (by linarith only [e,cube_mono xy])
    exact increasing yp vp xy uv e step
  · have hx : x<y := lt_of_le_of_ne (le_of_not_gt xy) (by intro h; exact nz (by rw [h,sub_self]))
    have hu : u<v := cube_mono.lt_iff_lt.mp (by linarith only [e,cube_mono hx])
    have st : (y-x).natAbs=(v-u).natAbs := by omega
    have q := increasing xp up hx hu (by linarith only [e]) st
    exact ⟨q.2,q.1⟩

theorem step_dvd_gap (x y : ℤ) : (x-y).natAbs ∣ (x^3-y^3).natAbs := by
  apply Int.natAbs_dvd_natAbs.mpr
  exact ⟨x^2+x*y+y^2,by ring⟩

theorem cross_gap_formula (g : Square) :
    crossGap g.val = g.val 1 1^3+g.val 1 2^3-g.val 0 1^3-g.val 0 2^3 := by
  obtain ⟨_,h⟩ := g.property.2
  have e := h.rows 0
  have f := h.rows 1
  simp only [Fin.sum_univ_three] at e f
  unfold crossGap
  linarith only [e,f]

theorem predicted_strip_margins (u v : I → ℤ) (S : ℤ)
    (ru : ∑ j, u j^3=S) (rv : ∑ j, v j^3=S) :
    (∑ j, (S-u j^3-v j^3))=S ∧ ∀ j, u j^3+v j^3+(S-u j^3-v j^3)=S := by
  constructor
  · simp only [Fin.sum_univ_three] at ru rv ⊢
    linarith only [ru,rv]
  · intro j
    ring

theorem cross_gap_ne (g : Square) : crossGap g.val ≠ 0 := by
  obtain ⟨_,h⟩ := g.property.2
  intro z
  have e := cube_mono.injective (sub_eq_zero.mp z)
  have f := (h.distinct e).1
  exact (by decide : (0:I)≠1) f

theorem some_retained_pair_nonconstant (g : Square) :
    ∃ i j : I, i≠j ∧ g.val i 1*g.val j 1≠g.val i 2*g.val j 2 := by
  obtain ⟨_,h⟩ := g.property.2
  by_contra! e
  have ab := e 0 1 (by decide)
  have ac := e 0 2 (by decide)
  have bc := e 1 2 (by decide)
  have unit : g.val 1 2*g.val 2 2≠0 := (mul_pos (h.pos _ _) (h.pos _ _)).ne'
  have ss : g.val 0 1^2=g.val 0 2^2 := by
    apply mul_right_cancel₀ unit
    calc
      _ = (g.val 0 1*g.val 1 1)*(g.val 0 1*g.val 2 1) := by rw [←bc]; ring
      _ = _ := by rw [ab,ac]; ring
  have zero : (g.val 0 1-g.val 0 2)*(g.val 0 1+g.val 0 2)=0 := by linear_combination ss
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (add_pos (h.pos _ _) (h.pos _ _)).ne')
  exact (by decide : (1:I)≠2) (h.distinct eq).2

def p1 (g : Square) := (gap g.val,(shared g.val 1-shared g.val 2).natAbs)
def p2 (g : Square) := (p1 g,(g.val 0 1).natAbs)
def p3 (g : Square) := (p2 g,(g.val 0 2).natAbs)
def p4 (g : Square) := (p3 g,(g.val 0 0-g.val 1 0).natAbs)

private theorem paired_equal {g h : Square} (nz : gap g.val≠0) (e : p1 g=p1 h) :
    shared g.val 1=shared h.val 1 ∧ shared g.val 2=shared h.val 2 := by
  obtain ⟨_,gp⟩ := g.property.2
  obtain ⟨_,hp⟩ := h.property.2
  exact signed_cube_step
    (mul_pos (gp.pos _ _) (gp.pos _ _)) (mul_pos (gp.pos _ _) (gp.pos _ _))
    (mul_pos (hp.pos _ _) (hp.pos _ _)) (mul_pos (hp.pos _ _) (hp.pos _ _)) nz
    (congrArg Prod.fst e) (congrArg Prod.snd e)

private theorem outer_equal {g h : Square} (nz : gap g.val≠0) (e : p3 g=p3 h) :
    g.val 0 1=h.val 0 1 ∧ g.val 0 2=h.val 0 2 ∧
      g.val 1 1=h.val 1 1 ∧ g.val 1 2=h.val 1 2 := by
  obtain ⟨_,gp⟩ := g.property.2
  obtain ⟨_,hp⟩ := h.property.2
  have e₁ : (g.val 0 1).natAbs=(h.val 0 1).natAbs := congrArg (fun x => x.1.2) e
  have e₂ : (g.val 0 2).natAbs=(h.val 0 2).natAbs := congrArg Prod.snd e
  have b₁ : g.val 0 1=h.val 0 1 := by have := gp.pos 0 1; have := hp.pos 0 1; omega
  have b₂ : g.val 0 2=h.val 0 2 := by have := gp.pos 0 2; have := hp.pos 0 2; omega
  obtain ⟨r₁,r₂⟩ := paired_equal nz (congrArg (fun x => x.1.1) e)
  unfold shared at r₁ r₂
  rw [b₁] at r₁
  rw [b₂] at r₂
  exact ⟨b₁,b₂,mul_left_cancel₀ (hp.pos 0 1).ne' r₁,mul_left_cancel₀ (hp.pos 0 2).ne' r₂⟩

theorem gap_code_inj {g h : Square} (nz : gap g.val≠0) (e : p4 g=p4 h) : g=h := by
  obtain ⟨b₁,b₂,c₁,c₂⟩ := outer_equal nz (congrArg Prod.fst e)
  have E : crossGap g.val=crossGap h.val := by rw [cross_gap_formula g,cross_gap_formula h,b₁,b₂,c₁,c₂]
  obtain ⟨S,gp⟩ := g.property.2
  obtain ⟨T,hp⟩ := h.property.2
  obtain ⟨b₀,c₀⟩ := signed_cube_step (gp.pos _ _) (gp.pos _ _) (hp.pos _ _) (hp.pos _ _)
    (cross_gap_ne g) E (congrArg Prod.snd e)
  have S_eq : S=T := by
    have r := gp.rows 0
    have t := hp.rows 0
    simp only [Fin.sum_univ_three] at r t
    rw [b₀,b₁,b₂] at r
    exact r.symm.trans t
  have eg := WholeSquareHeronSexticMenu.chart_from_sums _ S gp.rows gp.cols
  have eh := WholeSquareHeronSexticMenu.chart_from_sums _ T hp.rows hp.cols
  rw [b₀,b₁,c₀,c₁,S_eq] at eg
  apply Subtype.ext
  funext i j
  exact cube_mono.injective (congrFun (congrFun (eg.trans eh.symm) i) j)

private theorem counting_extension {α X : Type*} [DecidableEq X] (S : Finset α)
    (f : α → X) (r n : α → ℕ) (M : ℕ)
    (size : ∀ g∈S, (n g).divisors.card≤M)
    (same : ∀ g∈S, ∀ h∈S, f g=f h → n g=n h)
    (member : ∀ g∈S, r g ∈ (n g).divisors) :
    (S.image (fun g => (f g,r g))).card ≤ (S.image f).card*M := by
  classical
  let fibre (a : X) := ((S.filter fun g => f g=a).image r).image (Prod.mk a)
  have sub : S.image (fun g => (f g,r g)) ⊆ (S.image f).biUnion fibre := by
    intro x h
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_biUnion.mpr ⟨f g,Finset.mem_image.mpr ⟨g,hg,rfl⟩,
      Finset.mem_image.mpr ⟨r g,Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,rfl⟩,rfl⟩,rfl⟩⟩
  have fs : ∀ a∈S.image f,(fibre a).card≤M := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have inc : (S.filter fun g => f g=f x).image r ⊆ (n x).divisors := by
      intro b hb
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hg,eq⟩ := Finset.mem_filter.mp hg
      rw [←same g hg x hx eq]
      exact member g hg
    exact (Finset.card_image_le).trans ((Finset.card_le_card inc).trans (size x hx))
  calc
    _ ≤ ((S.image f).biUnion fibre).card := Finset.card_le_card sub
    _ ≤ ∑ a ∈ S.image f, (fibre a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ S.image f, M := Finset.sum_le_sum fs
    _ = _ := by simp

/-- The entire labelled square costs four divisor choices over a nonzero
signed gap, whenever the indicated ordinary divisor counts are at most M. -/
theorem gap_roster_card (S : Finset Square) (L : Finset ℤ) (M : ℕ)
    (cover : ∀ g∈S, gap g.val∈L) (nz : ∀ g∈S, gap g.val≠0)
    (gapCap : ∀ g∈S, (gap g.val).natAbs.divisors.card≤M)
    (bCap : ∀ g∈S, (shared g.val 1).natAbs.divisors.card≤M)
    (cCap : ∀ g∈S, (shared g.val 2).natAbs.divisors.card≤M)
    (crossCap : ∀ g∈S, (crossGap g.val).natAbs.divisors.card≤M) :
    S.card ≤ L.card*M^4 := by
  classical
  have g₁ : (S.image p1).card ≤ (S.image (fun g => gap g.val)).card*M := by
    apply counting_extension S _ _ (fun g => (gap g.val).natAbs) M gapCap
    · intro g _ h _ e
      exact congrArg Int.natAbs e
    · intro g hg
      exact Nat.mem_divisors.mpr ⟨step_dvd_gap _ _,Int.natAbs_ne_zero.mpr (nz g hg)⟩
  have g₂ : (S.image p2).card ≤ (S.image p1).card*M := by
    apply counting_extension S _ _ (fun g => (shared g.val 1).natAbs) M bCap
    · intro g hg h _ e
      exact congrArg Int.natAbs (paired_equal (nz g hg) e).1
    · intro g _
      obtain ⟨_,h⟩ := g.property.2
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _),
        Int.natAbs_ne_zero.mpr (mul_pos (h.pos _ _) (h.pos _ _)).ne'⟩
  have g₃ : (S.image p3).card ≤ (S.image p2).card*M := by
    apply counting_extension S _ _ (fun g => (shared g.val 2).natAbs) M cCap
    · intro g hg h _ e
      exact congrArg Int.natAbs (paired_equal (nz g hg) (congrArg Prod.fst e)).2
    · intro g _
      obtain ⟨_,h⟩ := g.property.2
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _),
        Int.natAbs_ne_zero.mpr (mul_pos (h.pos _ _) (h.pos _ _)).ne'⟩
  have g₄ : (S.image p4).card ≤ (S.image p3).card*M := by
    apply counting_extension S _ _ (fun g => (crossGap g.val).natAbs) M crossCap
    · intro g hg h _ e
      obtain ⟨b₁,b₂,c₁,c₂⟩ := outer_equal (nz g hg) e
      rw [cross_gap_formula g,cross_gap_formula h,b₁,b₂,c₁,c₂]
    · intro g _
      exact Nat.mem_divisors.mpr ⟨step_dvd_gap _ _,Int.natAbs_ne_zero.mpr (cross_gap_ne g)⟩
  have top : (S.image (fun g => gap g.val)).card ≤ L.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
    exact cover g hg
  rw [←Finset.card_image_of_injOn (fun g hg h _ e => gap_code_inj (nz g hg) e)]
  calc
    _ ≤ _ := g₄
    _ ≤ _ := Nat.mul_le_mul_right _ g₃
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g₂)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g₁))
    _ ≤ (((L.card*M)*M)*M)*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ top)))
    _ = _ := by ring

theorem unit_packet_nonsquare_mod5 :
    ∀ z : ZMod 5, z^2≠(1+1-1)^2-4*1*1 := by decide +kernel

theorem odd_packet_mod4 :
    ∀ A B C : ZMod 4, (A=1 ∨ A=3) → (B=1 ∨ B=3) → (C=1 ∨ C=3) →
      (A+B-C)^2-4*A*B=1 := by decide +kernel

theorem comparable_packet_negative {V A B C : ℝ} (vp : 0≤V)
    (a : V≤A) (b : V≤B) (c : V≤C)
    (ha : A≤4*V/3) (hb : B≤4*V/3) (hc : C≤4*V/3) :
    (A+B-C)^2-4*A*B ≤ -(2/3)*V^2 := by
  have sq (x : ℝ) (low : V≤x) (high : x≤4*V/3) :
      x^2≤(4*V/3)^2 :=
    pow_le_pow_left₀ (vp.trans low) high 2
  have prod (x y : ℝ) (low : V≤x) (low' : V≤y) :
      V^2≤x*y := by
    rw [pow_two]
    exact mul_le_mul low low' vp (vp.trans low)
  nlinarith only [sq A a ha,sq B b hb,sq C c hc,prod A B a b,prod A C a c,
    prod B C b c]

theorem dominant_packet_positive {A B C : ℝ} (c : 0≤C) (big : 4*(A+B)≤C) :
    C^2/2 ≤ (A+B-C)^2-4*A*B := by
  nlinarith only [mul_nonneg c (sub_nonneg.mpr big),sq_nonneg (A-B)]

#print axioms packet_formula
#print axioms physical_packet_formula
#print axioms constant_packet_gcd
#print axioms linked_norms
#print axioms signed_cube_step
#print axioms step_dvd_gap
#print axioms cross_gap_formula
#print axioms predicted_strip_margins
#print axioms cross_gap_ne
#print axioms some_retained_pair_nonconstant
#print axioms gap_code_inj
#print axioms gap_roster_card
#print axioms unit_packet_nonsquare_mod5
#print axioms odd_packet_mod4
#print axioms comparable_packet_negative
#print axioms dominant_packet_positive

end OMA.SemiMagicCubes.WholeSquareHeronLinkedTraces
