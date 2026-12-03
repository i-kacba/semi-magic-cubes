import ThreeRationalTranslates
import WholeSquareArrangementCross

/-! Convexity, dilation and corner-difference tests for the full cube sumset. -/
namespace OMA.SemiMagicCubes.WholeSquareSumsetAmplification

open ResearchClaims PrimitiveRoots

abbrev I := Fin 3

def sums (a b : I → ℚ) (i j : I) := a i+b j

/-- The gap immediately above the minimum repeats between two strictly
larger entries of every nondegenerate additive table. -/
theorem first_gap_repeats (a b : I → ℚ) (ha : StrictMono a) (hb : StrictMono b) :
    let d := min (a 1-a 0) (b 1-b 0)
    0 < d ∧
    (∀ i j, sums a b 0 0 ≤ sums a b i j) ∧
    (∀ i j, (i,j) ≠ (0,0) → d ≤ sums a b i j-sums a b 0 0) ∧
    (∃ i j, sums a b i j-sums a b 0 0=d) ∧
    ∃ i j k l, sums a b 0 0 < sums a b i j ∧ sums a b k l-sums a b i j=d := by
  let d := min (a 1-a 0) (b 1-b 0)
  have ap : a 0 < a 1 := ha (by decide)
  have bp : b 0 < b 1 := hb (by decide)
  have alo (i : I) : a 0 ≤ a i := ha.monotone (Fin.zero_le _)
  have blo (j : I) : b 0 ≤ b j := hb.monotone (Fin.zero_le _)
  change 0 < d ∧ _
  refine ⟨lt_min (sub_pos.mpr ap) (sub_pos.mpr bp),?_,?_,?_,?_⟩
  · intro i j
    exact add_le_add (alo i) (blo j)
  · intro i j h
    by_cases hi : i=0
    · subst i
      have j0 : j ≠ 0 := by intro e; exact h (by simp [e])
      have j1 : (1:I) ≤ j := by fin_cases j <;> simp_all
      have E := hb.monotone j1
      have D := min_le_right (a 1-a 0) (b 1-b 0)
      unfold sums
      linarith only [E,D]
    · have h1 : (1:I) ≤ i := by fin_cases i <;> simp_all
      have E := ha.monotone h1
      have D := min_le_left (a 1-a 0) (b 1-b 0)
      unfold sums
      linarith only [E,D,blo j]
  · rcases le_total (a 1-a 0) (b 1-b 0) with h|h
    · refine ⟨1,0,?_⟩
      simp only [sums,min_eq_left h]
      ring
    · refine ⟨0,1,?_⟩
      simp only [sums,min_eq_right h]
      ring
  · rcases le_total (a 1-a 0) (b 1-b 0) with h|h
    · refine ⟨0,1,1,1,by unfold sums; linarith only [bp],?_⟩
      simp only [sums,min_eq_left h]
      ring
    · refine ⟨1,0,1,1,by unfold sums; linarith only [ap],?_⟩
      simp only [sums,min_eq_right h]
      ring

/-- The nine-cell sumset itself can never have strictly increasing gaps,
even when it is a subset of a larger strictly convex sequence. -/
theorem not_convex_sumset (a b : I → ℚ) (ha : StrictMono a) (hb : StrictMono b)
    (e : Fin 9 → ℚ) (he : StrictMono e)
    (cover : Set.range e=Set.range (fun z : I×I => sums a b z.1 z.2)) :
    ¬StrictMono (fun p : Fin 8 => e p.succ-e p.castSucc) := by
  intro hc
  obtain ⟨dp,least,low,⟨i,j,hij⟩,r,s,t,u,hr,ht⟩ := first_gap_repeats a b ha hb
  let d := min (a 1-a 0) (b 1-b 0)
  have hits (i j : I) : ∃ k : Fin 9, e k=sums a b i j :=
    Set.mem_range.mp (cover.symm ▸ Set.mem_range_self (i,j))
  have miss (k : Fin 9) : ∃ i j, sums a b i j=e k := by
    obtain ⟨z,h⟩ := Set.mem_range.mp (cover ▸ Set.mem_range_self k)
    exact ⟨z.1,z.2,h⟩
  obtain ⟨k,hk⟩ := hits 0 0
  obtain ⟨f,g,hfg⟩ := miss 0
  have e0 : e 0=sums a b 0 0 := le_antisymm (hk ▸ he.monotone (Fin.zero_le k))
    (hfg ▸ least f g)
  obtain ⟨i',j',eij⟩ := miss 1
  have ne : (i',j') ≠ (0,0) := by
    intro h
    obtain ⟨hi,hj⟩ := Prod.mk_inj.mp h
    subst i'; subst j'
    exact (he (show (0:Fin 9) < 1 by decide)).ne (e0.trans eij)
  have down : d ≤ e 1-e 0 := by rw [e0,←eij]; exact low _ _ ne
  obtain ⟨k',hk'⟩ := hits i j
  have k0 : k' ≠ 0 := by
    intro h
    have H := hij
    rw [←hk',h] at H
    linarith only [H,e0,dp]
  have k1 : (1:Fin 9) ≤ k' := by
    have v : k'.val ≠ 0 := fun e => k0 (Fin.ext e)
    change 1 ≤ k'.val
    omega
  have up : e 1-e 0 ≤ d := by linarith only [he.monotone k1,hij,hk',e0]
  have e1 := le_antisymm up down
  obtain ⟨p,hp⟩ := hits r s
  obtain ⟨q,hq⟩ := hits t u
  have pq : p < q := he.lt_iff_lt.mp (by linarith only [ht,hp,hq,dp])
  have p0 : (0:Fin 9) < p := he.lt_iff_lt.mp (by rw [e0,hp]; exact hr)
  let k : Fin 8 := ⟨p.val,by have vv := q.isLt; change p.val < q.val at pq; omega⟩
  have kpos : (0:Fin 8) < k := p0
  have ke : k.castSucc=p := Fin.ext rfl
  have kq : k.succ ≤ q := by change p.val+1 ≤ q.val; change p.val < q.val at pq; omega
  have m := hc kpos
  change e 1-e 0 < e k.succ-e k.castSucc at m
  rw [e1,ke] at m
  exact (not_lt_of_ge (show e k.succ-e p ≤ d by
    linarith only [he.monotone kq,ht,hp,hq])) m

/-- Distinct positive dilations change the first gap of the fiber. Its
cardinality is unchanged by the same dilation. -/
theorem fiber_dilation (H K : ℚ) (Hp : 0 < H) {m n : ℚ} (mp : 0 < m) (ne : m ≠ n) :
    m^3*H ≠ n^3*H ∧
    (ThreeRationalTranslates.starts (m^3*H) (m^3*K)).encard =
      (ThreeRationalTranslates.starts H K).encard := by
  refine ⟨?_,ThreeRationalTranslates.cube_scale_encard H K mp⟩
  intro e
  apply ne
  exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    (mul_right_cancel₀ Hp.ne' e)

/-- Uniform positive integer scaling of a table leaves a primitive
representative only at scale one. -/
theorem primitive_scale_one (g : Grid ℤ) (d : ℕ)
    (prim : Primitive (fun i j => (d:ℤ)*g i j)) : d=1 := by
  by_contra e
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd e
  apply prim p hp
  have P : (p:ℤ) ∣ (d:ℤ) := by exact_mod_cast pd
  exact fun _ _ => P.mul_right _

/-- A mixed block assembled from two labelled affine copies is an
affine copy of the original block only at equal scales. -/
theorem affine_block_scales (a b : I → ℚ) (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1)
    {r s u v w : ℚ} (eq : ∀ i j, r*a i+s*b j+v=u*(a i+b j)+w) :
    r=u ∧ s=u := by
  have x : (r-u)*(a 0-a 1)=0 := by linear_combination eq 0 0 - eq 1 0
  have y : (s-u)*(b 0-b 1)=0 := by linear_combination eq 0 0 - eq 0 1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_right (sub_ne_zero.mpr ha)),
    sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_right (sub_ne_zero.mpr hb))⟩

/-- Taking products of known cubes supplies another collection of cubes.
The usual product indexing has a nonzero rectangle defect. -/
theorem tensor_rectangle (a a' b b' c d : ℚ) (ha : a ≠ a') (hb : b ≠ b') :
    (a+c)*(d+b)+(a'+c)*(d+b') ≠ (a+c)*(d+b')+(a'+c)*(d+b) := by
  intro h
  have e : (a-a')*(b-b')=0 := by linear_combination h
  exact (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)) e

/-- Dilation of cube starts against one fixed positive shift has a
finite integer scale range. -/
theorem fixed_shift_cap {x k b y : ℤ} (bp : 0 < b)
    (cube : y^3=(k*x)^3+b) :
    3*(k*x)^2+3*(k*x)+1 ≤ b := by
  have less : k*x < y := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    (by rw [cube]; exact lt_add_of_pos_right _ bp)
  have next : k*x+1 ≤ y := by omega
  have c := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone next
  rw [cube] at c
  linear_combination c

/-- The two whole-row shifts are positive integers and share the same
base triple on all columns. -/
theorem integer_shifts {g : Grid ℤ} (hg : SortedRootGrid g) :
    let h := g 1 0^3-g 0 0^3
    let k := g 2 0^3-g 0 0^3
    0 < h ∧ h < k ∧ ∀ j, g 1 j^3=g 0 j^3+h ∧ g 2 j^3=g 0 j^3+k := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  refine ⟨sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide))),
    sub_lt_sub_right (mono (hg.2.2.2.1 0 (by decide))) _,fun j => ⟨?_,?_⟩⟩
  · linarith only [AxialSearch.rectangle hg 1 0 j 0]
  · linarith only [AxialSearch.rectangle hg 2 0 j 0]

/-- At each root-height cutoff, count the distinct pairs of positive
offsets that occur in a full grid. -/
def threeStartOffsets (N : ℤ) : Set (ℤ × ℤ) :=
  {p | ∃ g : Grid ℤ, SortedRootGrid g ∧ g 2 2 ≤ N ∧
    p=(g 1 0^3-g 0 0^3,g 2 0^3-g 0 0^3)}

/-- A single grid gives a linear lower bound on the number of offset
pairs that have three starts, as the integer root height grows. -/
theorem offsets_linear_growth {g : Grid ℤ} (hg : SortedRootGrid g) (M : ℕ) :
    (M : ℕ∞) ≤ (threeStartOffsets ((M:ℤ)*g 2 2)).encard := by
  let d (i : Fin M) : ℤ := (i.val:ℤ)+1
  let G (i : Fin M) : Grid ℤ := fun r c => d i*g r c
  let h := g 1 0^3-g 0 0^3
  let k := g 2 0^3-g 0 0^3
  let f (i : Fin M) : ℤ × ℤ := ((d i)^3*h,(d i)^3*k)
  have hp : 0 < h := (integer_shifts hg).1
  have inj : Function.Injective f := by
    intro i j e
    have eq := congrArg Prod.fst e
    change (d i)^3*h=(d j)^3*h at eq
    have same := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective
      (mul_right_cancel₀ hp.ne' eq)
    dsimp [d] at same
    apply Fin.ext
    omega
  have inc : Set.range f ⊆ threeStartOffsets ((M:ℤ)*g 2 2) := by
    rintro _ ⟨i,rfl⟩
    have dp : 0 < d i := by dsimp [d]; omega
    refine ⟨G i,(sorted_scale_iff dp).mpr hg,?_,?_⟩
    · have l : d i ≤ (M:ℤ) := by dsimp [d]; have q := i.isLt; omega
      exact mul_le_mul_of_nonneg_right l (hg.2.1 2 2).le
    · apply Prod.ext <;> dsimp [f,G,h,k] <;> ring
  simpa using inj.encard_range.trans (Set.encard_le_encard inc)

/-- Positive rectangle determinants of an additive table factor as a
product of the two axial differences. -/
theorem corner_difference (a b : I → ℚ) (i k j l : I) :
    sums a b k j*sums a b i l-sums a b i j*sums a b k l=(a k-a i)*(b l-b j) := by
  unfold sums
  ring

/-- On an actual cube table each such product of differences is itself a
difference of cubes of products of two roots. -/
theorem cube_corner_difference {g : Grid ℚ} (hg : SortedRootGrid g) (i k j l : I) :
    (g k j*g i l)^3-(g i j*g k l)^3=(g k 0^3-g i 0^3)*(g 0 l^3-g 0 j^3) := by
  let a := fun i : I => g i 0^3
  let b := fun j : I => g 0 j^3-g 0 0^3
  have e (i j : I) : g i j^3=sums a b i j := by
    unfold sums a b
    linarith only [hg.2.2.2.2 i j]
  rw [mul_pow,mul_pow,e k j,e i l,e i j,e k l,corner_difference]
  dsimp [a,b]
  ring

def cornerTerms (u v : ℚ) : I → ℚ := ![u*v,u*(1-v),1-u]

/-- The three normalized corner differences form a positive unit
equation and recover the two normalized axial gaps. -/
theorem corner_unit_equation {u v : ℚ} (up : 0 < u) (u1 : u < 1)
    (vp : 0 < v) (v1 : v < 1) :
    (∀ i, 0 < cornerTerms u v i) ∧ (∑ i,cornerTerms u v i)=1 ∧
    cornerTerms u v 0+cornerTerms u v 1=u ∧
    cornerTerms u v 0/(cornerTerms u v 0+cornerTerms u v 1)=v := by
  have pos : ∀ i, 0 < cornerTerms u v i := by
    intro i
    fin_cases i
    · exact mul_pos up vp
    · exact mul_pos up (sub_pos.mpr v1)
    · exact sub_pos.mpr u1
  have hu : cornerTerms u v 0+cornerTerms u v 1=u := by simp [cornerTerms]; ring
  refine ⟨pos,?_,hu,?_⟩
  · simp [Fin.sum_univ_three,cornerTerms]
    ring
  · rw [hu]
    change u*v/u=v
    rw [mul_comm,mul_div_cancel_right₀ _ up.ne']

theorem corner_terms_dilation {a b c d t : ℚ} (tn : t ≠ 0) :
    cornerTerms ((t*a)/(t*a+t*b)) ((t*c)/(t*c+t*d)) =
      cornerTerms (a/(a+b)) (c/(c+d)) := by
  simp only [←mul_add,mul_div_mul_left _ _ tn]

abbrev Quad (α : Type) := α×α×α×α

def trade {α : Type} (q : Quad α) : Prop :=
  (q.1=q.2.2.1 ∧ q.2.1=q.2.2.2) ∨ (q.1=q.2.2.2 ∧ q.2.1=q.2.2.1)

instance {α : Type} [DecidableEq α] (q : Quad α) : Decidable (trade q) := by
  unfold trade
  infer_instance

def energyEquation {α : Type} (f : α → ℚ) (q : Quad α) : Prop :=
  f q.1+f q.2.1=f q.2.2.1+f q.2.2.2

instance {α : Type} (f : α → ℚ) (q : Quad α) : Decidable (energyEquation f q) := by
  unfold energyEquation
  infer_instance

def energy {α : Type} [Fintype α] (f : α → ℚ) : ℕ :=
  Fintype.card {q : Quad α // energyEquation f q}

private theorem trade_equation {α : Type} (f : α→ℚ) {q : Quad α}
    (h : trade q) : energyEquation f q := by
  unfold trade at h
  unfold energyEquation
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  exact add_comm _ _

private def zipQuad (p q : Quad I) : Quad (I×I) :=
  ((p.1,q.1),(p.2.1,q.2.1),(p.2.2.1,q.2.2.1),(p.2.2.2,q.2.2.2))

private theorem zip_quad_eq (p q r s : Quad I) (h : zipQuad p q=zipQuad r s) : p=r ∧ q=s := by
  rcases p with ⟨p₀,p₁,p₂,p₃⟩
  rcases q with ⟨q₀,q₁,q₂,q₃⟩
  rcases r with ⟨r₀,r₁,r₂,r₃⟩
  rcases s with ⟨s₀,s₁,s₂,s₃⟩
  simp only [zipQuad,Prod.mk.injEq] at h ⊢
  tauto

/-- The two indexed axes supply 15 trivial trades each. Their products
give 225 energy quadruples before any accidental collisions. -/
theorem sumset_energy (a b : I → ℚ) :
    225 ≤ energy (fun p : I×I => sums a b p.1 p.2) := by
  let T := {p : Quad I // trade p}
  have c : Fintype.card T=15 := by decide +kernel
  let F (z : T×T) : {p : Quad (I×I) // energyEquation (fun w : I×I => sums a b w.1 w.2) p} :=
    ⟨zipQuad z.1.val z.2.val,by
      unfold energyEquation sums
      simp only [zipQuad]
      have a' := trade_equation a z.1.property
      have b' := trade_equation b z.2.property
      unfold energyEquation at a' b'
      linarith only [a',b']⟩
  have inj : Function.Injective F := by
    intro p q eq
    obtain ⟨h,k⟩ := zip_quad_eq _ _ _ _ (congrArg Subtype.val eq)
    exact Prod.ext (Subtype.ext h) (Subtype.ext k)
  have := Fintype.card_le_of_injective F inj
  simpa only [Fintype.card_prod,c,energy] using this

/-- Even the full additive energy is unchanged by an affine homothety. -/
theorem energy_dilation {α : Type} [Fintype α] (f : α→ℚ) {r : ℚ} (rn : r ≠ 0) (t : ℚ) :
    energy (fun i => r*f i+t)=energy f := by
  have eq (q : Quad α) :
      energyEquation (fun i => r*f i+t) q ↔ energyEquation f q := by
    unfold energyEquation
    constructor
    · intro h
      apply mul_left_cancel₀ rn
      linear_combination h
    · intro h
      linear_combination r*h
  exact Fintype.card_congr
    {toFun := fun q => ⟨q.val,(eq q.val).mp q.property⟩
     invFun := fun q => ⟨q.val,(eq q.val).mpr q.property⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}

/-- Equality of the two differences from the initial column is exactly
a shared positive or negative shift across all three columns. -/
theorem matched_pair_shift (a b : I → ℤ) :
    (b 1-b 0=a 1-a 0 ∧ b 2-b 0=a 2-a 0) ↔
      ∀ j, b j-a j=b 0-a 0 := by
  constructor
  · rintro ⟨e,f⟩ j
    fin_cases j
    · rfl
    · change b 1-a 1=b 0-a 0
      linarith only [e]
    · change b 2-a 2=b 0-a 0
      linarith only [f]
  · intro h
    exact ⟨by linarith only [h 1],by linarith only [h 2]⟩

/-- At fixed positive cube gap, the ordinary step determines the root
pair. Its divisibility therefore gives a pointwise divisor-count bound. -/
theorem gap_step_injective {a b d : ℤ} (ap : 0 < a) (bp : 0 < b) (dp : 0 < d)
    (e : (a+d)^3-a^3=(b+d)^3-b^3) :
    d ∣ (a+d)^3-a^3 ∧ a=b := by
  have p := mul_pos dp (show 0 < a+b+d by positivity)
  have z : (a-b)*(d*(a+b+d))=0 := by
    have q : (3:ℤ)*((a-b)*(d*(a+b+d)))=3*0 := by linear_combination e
    exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) q
  exact ⟨⟨3*a^2+3*a*d+d^2,by ring⟩,
    sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right p.ne')⟩

/-- Rowwise division by the first cube turns the two remaining columns
into a multiplicative cube configuration with a single shift. Clearing
the first-column roots gives a positive integral shift M³. -/
theorem product_shift {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ M : ℤ, 0 < M ∧ ∃ q : I→ℤ, (∀ i, 0 < q i) ∧ Function.Injective q ∧
      (∀ j, j ≠ 0 → 0 < g 0 j^3-g 0 0^3) ∧
      ∀ i j, (q i)^3*(g 0 j^3-g 0 0^3)+M^3=(q i*g i j)^3 := by
  let M := g 0 0*g 1 0*g 2 0
  let q : I→ℤ := ![g 1 0*g 2 0,g 0 0*g 2 0,g 0 0*g 1 0]
  have p := hg.2.1
  have qp (i : I) : 0 < q i := by
    fin_cases i
    · exact mul_pos (p 1 0) (p 2 0)
    · exact mul_pos (p 0 0) (p 2 0)
    · exact mul_pos (p 0 0) (p 1 0)
  have e (i : I) : M=q i*g i 0 := by
    fin_cases i <;> dsimp [M,q] <;> ring
  refine ⟨M,by dsimp [M]; exact mul_pos (mul_pos (p 0 0) (p 1 0)) (p 2 0),q,qp,?_,?_,?_⟩
  · intro i j h
    have ij : q i*g i 0=q i*g j 0 := by rw [←e i,h,←e j]
    exact (hg.2.2.2.1 0).injective (mul_left_cancel₀ (qp i).ne' ij)
  · intro j hj
    exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
      (hg.2.2.1 0 (lt_of_le_of_ne (Fin.zero_le j) hj.symm)))
  · intro i j
    rw [e i,mul_pow,mul_pow]
    linear_combination -(q i)^3*(hg.2.2.2.2 i j)

#print axioms first_gap_repeats
#print axioms not_convex_sumset
#print axioms fiber_dilation
#print axioms primitive_scale_one
#print axioms affine_block_scales
#print axioms tensor_rectangle
#print axioms fixed_shift_cap
#print axioms integer_shifts
#print axioms offsets_linear_growth
#print axioms corner_difference
#print axioms cube_corner_difference
#print axioms corner_unit_equation
#print axioms corner_terms_dilation
#print axioms sumset_energy
#print axioms energy_dilation
#print axioms matched_pair_shift
#print axioms gap_step_injective
#print axioms product_shift
#print axioms ThreeRationalTranslates.official_iff_three_starts
#print axioms ThreeRationalTranslates.cube_scale_encard
#print axioms ThreeRationalTranslates.starts_mixed_defect
#print axioms WholeSquareArrangementCross.rectangle_nondegenerate
#print axioms PrimitiveRoots.sorted_scale_iff

end OMA.SemiMagicCubes.WholeSquareSumsetAmplification
