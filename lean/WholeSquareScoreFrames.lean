import WholeSquareSpectralOneDirection

/-! Simultaneous projective transformations preserving the trace and product of two triples. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreFrames
open WholeSquareSpectralOneDirection
open Polynomial

def val (S P a x : ℚ) := x^3-S*x^2+a*x-P
def slope (S a x : ℚ) := 3*x^2-2*S*x+a

theorem cubic_eq (A : Triple) (p : ℚ) :
    cubic A p=val (total A) (prod A) (pair A) p := by
  dsimp [cubic,val,total,prod,pair]
  ring

def recFrame (p q t x : ℚ) := q+t/(p-x)

theorem trace_formula (A : Triple) (p q t : ℚ) (ok : ∀ i, p≠A i) :
    total (recFrame p q t ∘ A)*cubic A p =
      3*q*cubic A p+t*slope (total A) (pair A) p := by
  dsimp [total,recFrame,cubic,slope,pair]
  field_simp [sub_ne_zero.mpr (ok 0),sub_ne_zero.mpr (ok 1),sub_ne_zero.mpr (ok 2)]
  ring

theorem product_formula (A : Triple) (p q t : ℚ) (ok : ∀ i, p≠A i) :
    prod (recFrame p q t ∘ A)*cubic A p =
      q^3*cubic A p+q^2*t*slope (total A) (pair A) p+t^2*(q*(3*p-total A)+t) := by
  have term (i : I) : recFrame p q t (A i)*(p-A i)=q*(p-A i)+t := by
    unfold recFrame
    rw [add_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr (ok i))]
  calc
    _ = (recFrame p q t (A 0)*(p-A 0))*(recFrame p q t (A 1)*(p-A 1))*
          (recFrame p q t (A 2)*(p-A 2)) := by dsimp [prod,cubic]; ring
    _ = _ := by rw [term,term,term]; dsimp [cubic,slope,total,pair]; ring

theorem wronskian (S P a b p : ℚ) :
    slope S a p*val S P b p-slope S b p*val S P a p=
      -(a-b)*(2*p^3-S*p^2+P) := by unfold slope val; ring

/-- Both balance equations force the pole and then the translation parameter. -/
theorem finite_pole {A B : Triple} {p q t : ℚ} (ht : t≠0)
    (oa : ∀ i, p≠A i) (ob : ∀ i, p≠B i) (S : total A=total B)
    (P : prod A=prod B) (J : pair A≠pair B) (P0 : prod A≠0)
    (s : total (recFrame p q t ∘ A)=total (recFrame p q t ∘ B))
    (v : prod (recFrame p q t ∘ A)=prod (recFrame p q t ∘ B)) :
    2*p^3-total A*p^2+prod A=0 ∧ q≠0 ∧ t=q*(total A-3*p) := by
  have sa := trace_formula A p q t oa
  have sb := trace_formula B p q t ob
  have va := product_formula A p q t oa
  have vb := product_formula B p q t ob
  rw [←s,←S] at sb
  rw [←v,←S] at vb
  have w : slope (total A) (pair A) p*cubic B p-slope (total A) (pair B) p*cubic A p=0 := by
    apply (mul_left_cancel₀ ht : ∀ {i j : ℚ}, t*i=t*j → i=j)
    linear_combination cubic A p*sb - cubic B p*sa
  have pole : 2*p^3-total A*p^2+prod A=0 := by
    have r := w
    rw [cubic_eq A,cubic_eq B,←S,←P,wronskian] at r
    exact (mul_eq_zero.mp r).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr J))
  have pn : p≠0 := by rintro rfl; simpa using P0 (by simpa using pole)
  have different : cubic B p-cubic A p≠0 := by
    rw [cubic_eq A,cubic_eq B,←S,←P]
    have eq : val (total A) (prod A) (pair B) p-val (total A) (prod A) (pair A) p =
        (pair B-pair A)*p := by unfold val; ring
    rw [eq]
    exact mul_ne_zero (sub_ne_zero.mpr J.symm) pn
  have rel : t^2*(cubic B p-cubic A p)*(q*(3*p-total A)+t)=0 := by
    linear_combination cubic A p*vb-cubic B p*va-q^2*t*w
  have eq := (mul_eq_zero.mp rel).resolve_left (mul_ne_zero (pow_ne_zero _ ht) different)
  exact ⟨pole,fun h => ht (by simpa [h] using eq),by linear_combination eq⟩

theorem affine_translation {A B : Triple} {q h : ℚ} (hn : h≠0) (S : total A=total B)
    (P : prod A=prod B) (J : pair A≠pair B)
    (v : prod (affine q h A)=prod (affine q h B)) : q=0 := by
  have eq : q*(h^2*(pair A-pair B))=0 := by
    dsimp [affine,total,prod,pair] at *
    linear_combination v-q^2*h*S-h^3*P
  exact (mul_eq_zero.mp eq).resolve_right (mul_ne_zero (pow_ne_zero _ hn) (sub_ne_zero.mpr J))

noncomputable def polePoly (S P : ℚ) : ℚ[X] := C 2*X^3-C S*X^2+C P
noncomputable def frames (S P : ℚ) : Finset (Option ℚ) :=
  insert none ((polePoly S P).roots.toFinset.image some)

theorem frames_card (S P : ℚ) : (frames S P).card≤4 := by
  classical
  have degree : (polePoly S P).natDegree ≤ 3 := by unfold polePoly; compute_degree
  have c : ((polePoly S P).roots.toFinset.image some).card≤3 :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans degree))
  exact (Finset.card_insert_le _ _).trans (by omega)

theorem finite_pole_mem {S P p : ℚ} (pole : 2*p^3-S*p^2+P=0) :
    some p∈frames S P := by
  classical
  have deg : (polePoly S P).natDegree=3 := by unfold polePoly; compute_degree!
  have ne : polePoly S P≠0 := by intro h; simp [h] at deg
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image_of_mem
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots ne).mpr
  simpa [Polynomial.IsRoot,polePoly] using pole

def representative (S : ℚ) (pole : Option ℚ) (x : ℚ) :=
  match pole with
  | none => x
  | some p => 1+(S-3*p)/(p-x)

/-- The affine chart and the finite-pole chart of a nonconstant rational Möbius map. -/
def validFrame (A B : Triple) (f : ℚ → ℚ) : Prop :=
  (∃ q h : ℚ, h≠0 ∧ ∀ x, f x=q+h*x) ∨
  ∃ p q t : ℚ, t≠0 ∧ (∀ i, p≠A i) ∧ (∀ i, p≠B i) ∧ f=recFrame p q t

theorem four_frames {A B : Triple} {f : ℚ → ℚ} (S : total A=total B)
    (P : prod A=prod B) (J : pair A≠pair B) (P0 : prod A≠0)
    (wf : validFrame A B f) (s : total (f ∘ A)=total (f ∘ B))
    (v : prod (f ∘ A)=prod (f ∘ B)) :
    ∃ k∈frames (total A) (prod A), ∃ h : ℚ, h≠0 ∧ ∀ x, f x=h*representative (total A) k x := by
  classical
  rcases wf with ⟨q,h,hn,hf⟩|⟨p,q,t,ht,oa,ob,rfl⟩
  · have eq : prod (affine q h A)=prod (affine q h B) := by
      simpa only [prod,affine,Function.comp_apply,hf] using v
    have z := affine_translation hn S P J eq
    exact ⟨none,Finset.mem_insert_self _ _,h,hn,fun x => by simp [hf,z,representative]⟩
  · obtain ⟨pole,qn,rel⟩ := finite_pole ht oa ob S P J P0 s v
    refine ⟨some p,finite_pole_mem pole,q,qn,?_⟩
    intro x
    dsimp [recFrame,representative]
    rw [rel]
    ring

def mobius (a b c d x : ℚ) := (a*x+b)/(c*x+d)

theorem matrix_charts {a b c d : ℚ} (det : a*d-b*c≠0) (A B : Triple)
    (oa : ∀ i, c*A i+d≠0) (ob : ∀ i, c*B i+d≠0) :
    ∃ f, validFrame A B f ∧ mobius a b c d ∘ A=f ∘ A ∧ mobius a b c d ∘ B=f ∘ B := by
  by_cases cn : c=0
  · subst c
    have dn : d≠0 := by simpa using oa 0
    have an : a≠0 := by intro h; simp [h] at det
    refine ⟨mobius a b 0 d,Or.inl ⟨b/d,a/d,div_ne_zero an dn,?_⟩,rfl,rfl⟩
    intro x
    dsimp [mobius]
    field_simp [dn] <;> ring
  · have away {x : ℚ} (h : c*x+d≠0) : -d/c≠x := by
      intro hx
      have eq := (div_eq_iff cn).mp hx
      apply h
      linear_combination -eq
    have eq {x : ℚ} (den : c*x+d≠0) :
        mobius a b c d x=recFrame (-d/c) (a/c) ((a*d-b*c)/c^2) x := by
      dsimp [recFrame,mobius]
      have divterm : ((a*d-b*c)/c^2)/(-d/c-x)= -(a*d-b*c)/(c*(c*x+d)) := by
        apply (div_eq_iff (sub_ne_zero.mpr (away den))).mpr
        field_simp [cn,den] <;> ring
      rw [divterm]
      apply (div_eq_iff den).mpr
      rw [add_mul,← div_div (-(a*d-b*c)) c (c*x+d),div_mul_cancel₀ _ den]
      field_simp [cn]
      ring
    exact ⟨_,Or.inr ⟨-d/c,a/c,(a*d-b*c)/c^2,div_ne_zero det (pow_ne_zero _ cn),
      fun i => away (oa i),fun i => away (ob i),rfl⟩,
      funext (fun i => eq (oa i)),funext (fun i => eq (ob i))⟩

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSpectralDenominator (first finite_small_denominator)
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def E (g : Grid ℤ) := cubes (even g)
def O (g : Grid ℤ) := cubes (odd g)

theorem grid_balance {g : Grid ℤ} (hg : g∈candidates) :
    total (E g)=total (O g) ∧ prod (E g)=prod (O g) ∧
    pair (E g)≠pair (O g) ∧ prod (E g)≠0 := by
  obtain ⟨s,v,d⟩ := physical_equations hg true
  have dj : 0<(SixGaps.gapProduct g:ℚ) := by exact_mod_cast ResidualGapProduct.gapProduct_pos hg.1
  change pair (E g)-pair (O g)=(SixGaps.gapProduct g:ℚ) at d
  obtain ⟨ap,ax,_,xb,_,xc,_,_,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have bp := (ap.trans ax).trans xb
  have cp := (ap.trans ax).trans xc
  refine ⟨s,v,fun eq => ?_,?_⟩
  · rw [eq,sub_self] at d
    exact dj.ne d
  · dsimp [E,prod,cubes,even]
    positivity

/-- Two ordered parity triples in the same projective configuration, with all images finite. -/
def sameOrbit (g k : Grid ℤ) : Prop :=
  ∃ a b c d : ℚ, a*d-b*c≠0 ∧ (∀ i, c*E g i+d≠0) ∧ (∀ i, c*O g i+d≠0) ∧
    E k=mobius a b c d ∘ E g ∧ O k=mobius a b c d ∘ O g

noncomputable def cardMenu (g : Grid ℤ) :=
  (frames (total (E g)) (prod (E g))).image fun i =>
    cardOf (representative (total (E g)) i ∘ E g) (representative (total (E g)) i ∘ O g)

theorem cardMenu_card (g : Grid ℤ) : (cardMenu g).card≤4 :=
  Finset.card_image_le.trans (frames_card _ _)

private theorem scaled_card (A B : Triple) {h : ℚ} (hn : h≠0) :
    cardOf (fun i => h*A i) (fun i => h*B i)=cardOf A B := by
  unfold cardOf pair
  by_cases eq : B 2=B 1
  · simp [eq]
  · have nz := sub_ne_zero.mpr eq
    rw [show h*B 2-h*B 1=h*(B 2-B 1) by ring]
    field_simp [hn,nz]

theorem grid_orbit_card {g k : Grid ℤ} (hg : g∈candidates) (hk : k∈candidates)
    (orb : sameOrbit g k) : first k∈cardMenu g := by
  obtain ⟨a,b,c,d,det,oa,ob,imA,imB⟩ := orb
  obtain ⟨f,wf,ea,eb⟩ := matrix_charts det _ _ oa ob
  rw [ea] at imA
  rw [eb] at imB
  obtain ⟨s,v,j,p⟩ := grid_balance hg
  obtain ⟨ts,tv,_⟩ := grid_balance hk
  rw [imA,imB] at ts tv
  obtain ⟨i,member,h,hn,hf⟩ := four_frames s v j p wf ts tv
  refine Finset.mem_image.mpr ⟨i,member,?_⟩
  rw [grid_card hk]
  change _=cardOf (E k) (O k)
  rw [imA,imB]
  change _=cardOf (fun j => f (E g j)) (fun j => f (O g j))
  simp only [hf]
  exact (scaled_card (representative (total (E g)) i ∘ E g)
    (representative (total (E g)) i ∘ O g) hn).symm

theorem finite_from_orbits (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {seeds : Set (Grid ℤ)} (fs : seeds.Finite) (hs : seeds⊆candidates) :
    {g∈candidates | ∃ k∈seeds, sameOrbit k g}.Finite := by
  let cards := ⋃ k∈seeds, (cardMenu k : Set ℚ)
  have fc : cards.Finite := fs.biUnion (fun k _ => (cardMenu k).finite_toSet)
  obtain ⟨N,hn⟩ := (fc.image (fun r : ℚ => r.den)).bddAbove
  apply (finite_small_denominator G RF SF N).subset
  rintro g ⟨hg,k,km,orb⟩
  have mem : first g∈cards :=
    Set.mem_iUnion₂.mpr ⟨k,km,grid_orbit_card (hs km) hg orb⟩
  exact ⟨hg,(min_le_left _ _).trans (hn ⟨first g,mem,rfl⟩)⟩

/-- After an explicit rescaling, each finite-pole representative preserves the
actual trace and product of every admissible triple with those invariants. -/
theorem preserves_invariants (A : Triple) {p : ℚ} (oa : ∀ i, p≠A i)
    (pole : 2*p^3-total A*p^2+prod A=0) :
    let f := recFrame p p (p*(total A-3*p))
    total (f ∘ A)=total A ∧ prod (f ∘ A)=prod A := by
  dsimp only
  have fn : cubic A p≠0 := mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (oa 0)) (sub_ne_zero.mpr (oa 1))) (sub_ne_zero.mpr (oa 2))
  have crit : p*slope (total A) (pair A) p-cubic A p=0 := by
    rw [cubic_eq]
    dsimp [val,slope]
    linear_combination pole
  constructor
  · apply mul_right_cancel₀ fn
    linear_combination trace_formula A p p (p*(total A-3*p)) oa+(total A-3*p)*crit
  · apply mul_right_cancel₀ fn
    linear_combination product_formula A p p (p*(total A-3*p)) oa+
      p^2*(total A-3*p)*crit-cubic A p*pole

#print axioms preserves_invariants
#print axioms matrix_charts
#print axioms grid_balance
#print axioms cardMenu_card
#print axioms grid_orbit_card
#print axioms finite_from_orbits

#print axioms cubic_eq
#print axioms trace_formula
#print axioms product_formula
#print axioms wronskian
#print axioms finite_pole
#print axioms affine_translation
#print axioms frames_card
#print axioms finite_pole_mem
#print axioms four_frames
end OMA.SemiMagicCubes.WholeSquareScoreFrames

