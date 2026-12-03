import WholeSquareTwistMenuDescentHesse
import WholeSquareMixedCubicBand
import Mathlib.NumberTheory.FLT.Three

/-! Exact product equations and a finite-support reduction for three
mixed classes prescribed on a transversal. The Kummer and Mordell–Lang
arguments are the written inputs in the companion note. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalThreeClasses

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareProjectiveUniform (normalized ShiftFiniteness tr tr_normalized)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareMixedCubicBand (lo hi mixed verticalGap horizontalGap SplitCover SexticFiniteness ratio rectangle_hit)
open WholeSquareTwistCouplingBounds (raw)
open WholeSquareTwistCouplingEscape (supported rat_cube_of_digits)
open WholeSquareTwistCouplingProducts (support_partition finite_classes)
open WholeSquareTwistMenuDescent (evenP oddP commonRow commonCol H V signed_edge gap_nonzero)

abbrev I := Fin 3

def transversal (b : Bool) (k i : I) := if b then k+i else k-i

theorem all_choices : ∀ σ : Equiv.Perm I, ∃ b : Bool, ∃ k : I,
    ∀ i, σ i = transversal b k i := by decide

def sharedRow (b : Bool) (k j : I) := if b then commonRow k j else commonRow j k
def sharedCol (b : Bool) (k j : I) := if b then commonCol k j else commonCol j k

theorem shared_incidence : ∀ (b : Bool) (k j : I),
    sharedCol b k j = transversal b k (sharedRow b k j) ∧
      sharedCol b k j = transversal (!b) j (sharedRow b k j) ∧
      ∀ i, transversal b k i = transversal (!b) j i → i = sharedRow b k j := by decide

theorem shared_roster : ∀ (b : Bool) (k i : I),
    ∃! j, sharedRow b k j = i := by
  change ∀ (b : Bool) (k i : I), ∃ j, sharedRow b k j = i ∧
    ∀ l, sharedRow b k l = i → l = j
  decide

def score (g : Grid ℚ) (b : Bool) (k : I) := if b then evenP g k else oddP g k

theorem star_defect {g : Grid ℚ} (hg : g ∈ normalized) (b : Bool) (k j : I) :
    score g (!b) j^3-score g b k^3 =
      (if b then 1 else -1)*g (sharedRow b k j) (sharedCol b k j)^3 *
        H g (sharedCol b k j) * V g (sharedRow b k j) := by
  cases b
  · have h := signed_edge hg j k
    dsimp [score,sharedRow,sharedCol,WholeSquareTwistMenuDescent.edge] at h ⊢
    linear_combination -h
  · simpa [score,sharedRow,sharedCol,WholeSquareTwistMenuDescent.edge] using signed_edge hg k j

theorem parity_products {g : Grid ℚ} (hg : g ∈ normalized) (b : Bool) (k : I) :
    score g b k * score g b (k+1) * score g b (k+2) =
      score g (!b) 0 * score g (!b) 1 * score g (!b) 2 ∧
    score g b k^3 + score g b (k+1)^3 + score g b (k+2)^3 =
      score g (!b) 0^3 + score g (!b) 1^3 + score g (!b) 2^3 := by
  have hp := WholeSquareTwistMenuDescentHesse.product_eq g
  have hs := WholeSquareTwistMenuDescentHesse.sums hg
  unfold WholeSquareTwistMenuDescentHesse.T WholeSquareTwistMenuDescentHesse.pr at hp
  unfold WholeSquareTwistMenuDescentHesse.S WholeSquareTwistMenuDescentHesse.sc at hs
  cases b <;> fin_cases k <;> constructor <;> dsimp [score] <;>
    first | linear_combination hp | linear_combination -hp |
      linear_combination hs | linear_combination -hs

/-- The two other scores of the selected parity satisfy Vieta. -/
theorem two_scores {a b c u v : ℚ} (hm : u*v=a*b*c)
    (hs : u^3+v^3=a^3+b^3+c^3-1) :
    (u^3-v^3)^2 = (a^3+b^3+c^3-1)^2-4*(a*b*c)^3 ∧
    u^6-(a^3+b^3+c^3-1)*u^3+(a*b*c)^3=0 := by
  rw [← hs, ← hm]
  constructor <;> ring

/-- The product of defects at either of the other anchors is dependent
on the two equations for the six products. -/
theorem other_anchor_defects {x y z U V : ℚ} (prod : U*V=x*y*z)
    (sum : U+V=x+y+z-1) :
    (U-x)*(U-y)*(U-z)=U*((1-x)*(1-y)*(1-z)) := by
  linear_combination (1-U)* (prod - U*sum)

/-- Project the product cover to the first two marked curves and one
unmarked score. These are the two remaining Kummer radicands. -/
theorem fiber_radicands {x y z U V : ℚ} (prod : U*V=x*y*z)
    (sum : U+V=x+y+z-1) (nz : x*y-U≠0) :
    z=U*(x+y-1-U)/(x*y-U) ∧
      1-z=(U-x)*(U-y)/(x*y-U) := by
  constructor <;> apply (eq_div_iff nz).2 <;>
    first | linear_combination -prod + U*sum | linear_combination prod - U*sum

theorem fiber_branch_values {x y : ℚ} (hx : x≠0) (hy : y≠0)
    (hx1 : x≠1) (hy1 : y≠1) :
    x*y≠0 ∧ x*y≠x ∧ x*y≠y ∧ x*y≠x+y-1 ∧
      x+y-1≠x ∧ x+y-1≠y := by
  refine ⟨mul_ne_zero hx hy,?_,?_,?_,?_,?_⟩
  · intro h; exact (mul_ne_zero hx (sub_ne_zero.mpr hy1)) (by linear_combination h)
  · intro h; exact (mul_ne_zero (sub_ne_zero.mpr hx1) hy) (by linear_combination h)
  · intro h; exact (mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hy1))
      (by linear_combination h)
  · intro h; apply hy1; linarith
  · intro h; apply hx1; linarith

theorem repeat_discriminant (x z : ℚ) :
    (2*x+z-1)^2-4*x^2*z=(z-1)*(z-(2*x-1)^2) := by ring

/-- The same polynomial factorization is used over the function field
of an elliptic coset. -/
theorem repeated_zero {K : Type*} [Field K] {x z : K} (hz : z≠1)
    (D : (2*x+z-1)^2-4*x^2*z=0) : z=(2*x-1)^2 := by
  have f : (2*x+z-1)^2-4*x^2*z=(z-1)*(z-(2*x-1)^2) := by ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (f.symm.trans D)).resolve_left (sub_ne_zero.mpr hz))

theorem maximal_pole_survives {m n o : ℕ} (hm : 0 < m)
    (hn : 2*n ≤ m) (ho : 2*o ≤ m) : 3*n^2+3*o^2 < 3*m^2 := by
  have hn2 := Nat.pow_le_pow_left hn 2
  have ho2 := Nat.pow_le_pow_left ho 2
  rw [mul_pow] at hn2 ho2
  have h := Nat.pow_pos hm (n:=2)
  omega

def axisProduct (gaps : I → ℚ) := ∏ i,gaps i

theorem transversal_product (V H : I → ℚ) (σ : Equiv.Perm I) :
    (∏ i, V i * H (σ i)) = axisProduct V * axisProduct H := by
  rw [Finset.prod_mul_distrib, axisProduct, axisProduct]
  exact congrArg (fun z => (∏ i,V i)*z) (Equiv.prod_comp σ H)

private theorem supported_mul {S : Finset ℕ} {a b : ℚ} (an : a≠0) (bn : b≠0)
    (ha : supported S a) (hb : supported S b) : supported S (a*b) := by
  intro p hp out
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.mul an bn]
  have ha := ha p hp out
  have hb := hb p hp out
  omega

private theorem supported_div {S : Finset ℕ} {a b : ℚ} (an : a≠0) (bn : b≠0)
    (ha : supported S a) (hb : supported S b) : supported S (a/b) := by
  intro p hp out
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.div an bn]
  have ha := ha p hp out
  have hb := hb p hp out
  omega

theorem split_product_support {S : Finset ℕ} {a b : ℚ} (an : a≠0) (bn : b≠0)
    (prod : supported S (a*b)) (quot : supported S (a/b)) :
    supported S a ∧ supported S b := by
  have h (p : ℕ) (hp : p.Prime) (out : p∉S) :
      padicValRat p a%3=0 ∧ padicValRat p b%3=0 := by
    have : Fact p.Prime := ⟨hp⟩
    have hs := prod p hp out
    have ht := quot p hp out
    rw [padicValRat.mul an bn] at hs
    rw [padicValRat.div an bn] at ht
    omega
  exact ⟨fun p hp out => (h p hp out).1,fun p hp out => (h p hp out).2⟩

theorem fractional_support {S : Finset ℕ} {gaps : I → ℚ}
    (pos : ∀ i, 0<gaps i) (sum : gaps 0+gaps 2=gaps 1)
    (h : supported S (axisProduct gaps)) : ∀ i, supported S (gaps i/gaps 1) := by
  let t := gaps 0/gaps 1
  have ex : 1-t=gaps 2/gaps 1 := by
    dsimp [t]
    field_simp [(pos 1).ne']
    linarith
  have nz : 1-t≠0 := by rw [ex]; exact div_ne_zero (pos 2).ne' (pos 1).ne'
  have ep : t*(1-t)=axisProduct gaps/(gaps 1)^3 := by
    unfold t
    rw [ex, axisProduct, Fin.prod_univ_three]
    field_simp [(pos 1).ne']
  have hs : supported S (t*(1-t)) := by
    rw [ep]
    apply supported_div (Finset.prod_ne_zero_iff.mpr fun i _ => (pos i).ne')
      (pow_ne_zero _ (pos 1).ne') h
    intro p hp out
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.pow]
    push_cast
    omega
  obtain ⟨a,b⟩ := support_partition (div_ne_zero (pos 0).ne' (pos 1).ne') nz (by ring) S hs
  intro i
  fin_cases i
  · exact a
  · change supported S (gaps 1/gaps 1)
    rw [div_self (pos 1).ne']
    intro p hp out; simp
  · exact ex ▸ b

theorem all_mixed_support {S : Finset ℕ} {V H : I → ℚ}
    (vp : ∀ i, 0<V i) (hp : ∀ j, 0<H j) (vs : V 0+V 2=V 1) (hs : H 0+H 2=H 1)
    (v : supported S (axisProduct V)) (h : supported S (axisProduct H))
    {i₀ j₀ : I} (mark : supported S (V i₀*H j₀)) :
    ∀ i j, supported S (V i*H j) := by
  have fv := fractional_support vp vs v
  have fh := fractional_support hp hs h
  have rv (i : I) : supported S (V i/V i₀) := by
    have e : V i / V i₀ = (V i/V 1)/(V i₀/V 1) := by field_simp [(vp 1).ne', (vp i₀).ne']
    rw [e]
    exact supported_div (div_ne_zero (vp i).ne' (vp 1).ne')
      (div_ne_zero (vp i₀).ne' (vp 1).ne') (fv i) (fv i₀)
  have rh (j : I) : supported S (H j/H j₀) := by
    have e : H j / H j₀ = (H j/H 1)/(H j₀/H 1) := by field_simp [(hp 1).ne', (hp j₀).ne']
    rw [e]
    exact supported_div (div_ne_zero (hp j).ne' (hp 1).ne')
      (div_ne_zero (hp j₀).ne' (hp 1).ne') (fh j) (fh j₀)
  intro i j
  have e : V i*H j = (V i₀*H j₀)*((V i/V i₀)*(H j/H j₀)) := by
    field_simp [(vp i₀).ne', (hp j₀).ne']
  have a := div_ne_zero (vp i).ne' (vp i₀).ne'
  have b := div_ne_zero (hp j).ne' (hp j₀).ne'
  rw [e]
  exact supported_mul (mul_ne_zero (vp i₀).ne' (hp j₀).ne') (mul_ne_zero a b)
    mark (supported_mul a b (rv i) (rh j))

theorem axis_product_not_cube {gaps : I → ℚ} (pos : ∀ i, 0<gaps i)
    (sum : gaps 0+gaps 2=gaps 1) : ¬ supported ∅ (axisProduct gaps) := by
  intro h
  have f := fractional_support pos sum h
  obtain ⟨x,hx⟩ := rat_cube_of_digits (div_ne_zero (pos 0).ne' (pos 1).ne')
    (fun p pp => by have h := f 0 p pp (by simp); omega)
  obtain ⟨y,hy⟩ := rat_cube_of_digits (div_ne_zero (pos 2).ne' (pos 1).ne')
    (fun p pp => by have h := f 2 p pp (by simp); omega)
  have xn : x≠0 := fun h => (div_ne_zero (pos 0).ne' (pos 1).ne') (by simpa [h] using hx)
  have yn : y≠0 := fun h => (div_ne_zero (pos 2).ne' (pos 1).ne') (by simpa [h] using hy)
  apply fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree x y 1 xn yn one_ne_zero
  rw [← hx, ← hy, ← add_div, sum, div_self (pos 1).ne', one_pow]

theorem normalized_defect {a b c d t : ℚ} (an : a≠0)
    (eq : a^3-b^3=c^3*t) (rep : raw d t) :
    ∃ y : ℚ, 1-(b/a)^3=d*y^3 := by
  obtain ⟨w,_,e⟩ := rep
  refine ⟨c*w/a,?_⟩
  rw [e] at eq
  field_simp [an]
  linear_combination eq

private theorem product_ne {v : I → ℚ} (h : ∀ i, 0<v i) : axisProduct v≠0 := by
  unfold axisProduct
  rw [Fin.prod_univ_three]
  exact mul_ne_zero (mul_ne_zero (h 0).ne' (h 1).ne') (h 2).ne'

theorem transversal_support {S : Finset ℕ} {v h : I → ℚ}
    (vp : ∀ i, 0<v i) (hp : ∀ i, 0<h i) (σ : Equiv.Perm I)
    (marks : ∀ i, supported S (v i*h (σ i))) :
    supported S (axisProduct v*axisProduct h) := by
  rw [←transversal_product v h σ, Fin.prod_univ_three]
  have nz (i : I) := mul_ne_zero (vp i).ne' (hp (σ i)).ne'
  exact supported_mul (mul_ne_zero (nz 0) (nz 1)) (nz 2)
    (supported_mul (nz 0) (nz 1) (marks 0) (marks 1)) (marks 2)

theorem transversal_relative_support {S : Finset ℕ} {v h : I → ℚ}
    (vp : ∀ i, 0<v i) (hp : ∀ i, 0<h i) (vs : v 0+v 2=v 1) (hs : h 0+h 2=h 1)
    (σ : Equiv.Perm I) (marks : ∀ i, supported S (v i*h (σ i)))
    (rel : supported S (axisProduct v/axisProduct h)) :
    ∀ i j, supported S (v i*h j) := by
  obtain ⟨sv,sh⟩ := split_product_support (product_ne vp) (product_ne hp)
    (transversal_support vp hp σ marks) rel
  exact all_mixed_support vp hp vs hs sv sh (marks 0)

theorem empty_support_incompatible {v h : I → ℚ} (vp : ∀ i, 0<v i)
    (hp : ∀ i, 0<h i) (vs : v 0+v 2=v 1)
    (total : supported ∅ (axisProduct v*axisProduct h)) :
    ¬supported ∅ (axisProduct v/axisProduct h) := by
  intro rel
  have sv := (split_product_support (product_ne vp) (product_ne hp) total rel).1
  exact axis_product_not_cube vp vs sv

theorem finite_relative_support (C : SplitCover) (F : SexticFiniteness)
    (RF : FibreFinite) (SF : ShiftFiniteness) (S : Finset ℕ) :
    {g ∈ candidates | (∃ σ : Equiv.Perm I, ∀ i, supported S (mixed g i (σ i))) ∧
      supported S (axisProduct (verticalGap g)/axisProduct (horizontalGap g))}.Finite := by
  obtain ⟨T,ft,menu⟩ := finite_classes S
  let U := (fun x : ℚ => |x|) '' (T ∩ {x : ℚ | x≠0})
  have uf : U.Finite := (ft.inter_of_left _).image _
  have up : ∀ x ∈ U, 0<x := by
    rintro _ ⟨x,⟨_,xn⟩,rfl⟩
    exact abs_pos.mpr xn
  apply (WholeSquareMixedCubicBand.finite_bands C F RF SF uf up).subset
  rintro g ⟨hg,⟨σ,marks⟩,rel⟩
  have ord : ∀ i : I, lo i < hi i := by decide
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have vp (i : I) : 0<verticalGap g i :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.2.1 0 (ord i)))
  have hp (i : I) : 0<horizontalGap g i :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.1 0 (ord i)))
  have vs : verticalGap g 0+verticalGap g 2=verticalGap g 1 := by
    dsimp [verticalGap,lo,hi]
    ring
  have hs : horizontalGap g 0+horizontalGap g 2=horizontalGap g 1 := by
    dsimp [horizontalGap,lo,hi]
    ring
  have all := transversal_relative_support vp hp vs hs σ marks rel
  refine ⟨hg,Or.inl ⟨0,fun j => ?_⟩⟩
  have xp := WholeSquareMixedCubicBand.mixed_pos hg 0 j
  obtain ⟨d,hd,w,wn,e⟩ := menu _ xp.ne' (all 0 j)
  have dn : d≠0 := by intro h; rw [h,zero_mul] at e; exact xp.ne' e
  refine ⟨|d|,⟨d,⟨hd,dn⟩,rfl⟩,|w|,(abs_pos.mpr wn).ne',?_⟩
  calc
    mixed g 0 j = |mixed g 0 j| := (abs_of_pos xp).symm
    _ = |d| * |w|^3 := by
      simpa only [abs_mul,abs_pow] using congrArg (fun x : ℚ => |x|) e

/-- Some anchor ratio separates any given cell from the other product. -/
theorem missing_cell_separated : ∀ (b : Bool) (k i l : I),
    ∃ j : I, ¬ (transversal b k i = l ↔ transversal (!b) j i = l) := by decide

/-- At a pole of a repeated coordinate, the two factors of the
discriminant have incompatible orders for a nonzero constant level. -/
theorem repeated_level_orders {a : ℤ} (ha : a = -3 ∨ a = 0 ∨ a = 3) :
    a - 6 ≠ 0 := by omega

def discriminant (r : I → ℚ) : ℚ :=
  (r 0^3+r 1^3+r 2^3-1)^2-4*(r 0*r 1*r 2)^3

def ellipticRatios (d r : I → ℚ) : Prop :=
  ∀ i, 0<r i ∧ r i≠1 ∧ ∃ y : ℚ, 1-r i^3=d i*y^3

/-- The written divisor argument on Mordell–Lang cosets of the product
of the marked diagonal cubics. -/
def LevelFiniteness : Prop := ∀ (d : I → ℚ) (L : ℚ),
  (∀ i, 0<d i ∧ ¬∃ t : ℚ, d i=t^3) →
    {r | ellipticRatios d r ∧ discriminant r=L}.Finite

/-- Finite marked elliptic ratio data on a transversal already give two
distinct physical rectangle ratios, with either orientation. -/
theorem finite_from_level (G : LevelFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (d : I → ℚ) (hd : ∀ i, 0<d i ∧ ¬∃ t : ℚ, d i=t^3) {levels : Set ℚ}
    (lf : levels.Finite) :
    {g ∈ candidates | ∃ σ : Equiv.Perm I, ∃ r : I → ℚ,
      ellipticRatios d r ∧ discriminant r ∈ levels ∧
      ∀ i, ratio g i (σ i)=r i ∨ ratio g i (σ i)=(r i)⁻¹}.Finite := by
  let curves := ⋃ L ∈ levels, {r | ellipticRatios d r ∧ discriminant r=L}
  have cf : curves.Finite := lf.biUnion fun L _ => G d L hd
  let U := ⋃ i : I, ((fun r : I → ℚ => r i) '' curves) ∪ ((fun r : I → ℚ => (r i)⁻¹) '' curves)
  have uf : U.Finite := Set.finite_iUnion fun i => (cf.image _).union (cf.image _)
  apply (WholeSquareTwoRectangleLines.finite_two_distinct RF SF uf).subset
  rintro g ⟨hg,σ,r,er,hr,orients⟩
  have rc : r ∈ curves := Set.mem_iUnion₂.mpr ⟨_,hr,er,rfl⟩
  have hits (i : I) : ratio g i (σ i) ∈ U := by
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rcases orients i with own|inverse
    · exact Or.inl ⟨r,rc,own.symm⟩
    · exact Or.inr ⟨r,rc,inverse.symm⟩
  exact ⟨hg,(0,σ 0),(1,σ 1),fun e => (by decide : (0:I)≠1) (congrArg Prod.fst e),
    rectangle_hit hg (hits 0),rectangle_hit hg (hits 1)⟩

def anchor (g : Grid ℚ) (b : Bool) (k j : I) := score g (!b) j/score g b k
def remaining (g : Grid ℚ) (b : Bool) (k j : I) := score g b (k+j)/score g b k

private theorem score_pos {g : Grid ℚ} (hg : g ∈ normalized) (b : Bool) (k : I) :
    0 < score g b k := by
  have h (i j : I) := hg.1.2.1 i j
  cases b <;> exact mul_pos (mul_pos (h _ _) (h _ _)) (h _ _)

/-- The marked elliptic points come from the actual root grid and its
three edge classes, with the sign handled in the ordinate. -/
theorem actual_elliptic_ratios {g : Grid ℚ} (hg : g ∈ normalized) (b : Bool) (k : I)
    (d : I → ℚ)
    (marks : ∀ j, raw (d j) (H g (sharedCol b k j)*V g (sharedRow b k j))) :
    ellipticRatios d (anchor g b k) := by
  intro j
  let sign : ℚ := if b then -1 else 1
  let root := sign*g (sharedRow b k j) (sharedCol b k j)
  have sn : sign≠0 := by cases b <;> norm_num [sign]
  have rn := mul_ne_zero sn (hg.1.2.1 (sharedRow b k j) (sharedCol b k j)).ne'
  have h := star_defect hg b k j
  have e : score g b k^3-score g (!b) j^3 =
      root^3*(H g (sharedCol b k j)*V g (sharedRow b k j)) := by
    cases b <;> simp [root,sign] at h ⊢ <;> linear_combination -h
  have t := (score_pos hg b k).ne'
  refine ⟨div_pos (score_pos hg (!b) j) (score_pos hg b k),?_,
    normalized_defect t e (marks j)⟩
  intro h
  have hscore : score g (!b) j = score g b k := by
    simpa [anchor] using (div_eq_iff t).mp h
  rw [hscore,sub_self] at e
  exact (mul_ne_zero (pow_ne_zero _ rn) (mul_ne_zero (gap_nonzero hg _)
    (gap_nonzero (tr_normalized hg) _))) e.symm

theorem actual_two_scores {g : Grid ℚ} (hg : g ∈ normalized) (b : Bool) (k : I) :
    remaining g b k 1 * remaining g b k 2 = anchor g b k 0 * anchor g b k 1 * anchor g b k 2 ∧
    (remaining g b k 1)^3+(remaining g b k 2)^3 =
      (anchor g b k 0)^3+(anchor g b k 1)^3+(anchor g b k 2)^3-1 := by
  obtain ⟨hp,hs⟩ := parity_products hg b k
  have t := (score_pos hg b k).ne'
  constructor <;> unfold remaining anchor <;> field_simp [t]
  · linear_combination hp
  · linear_combination hs

def collisionGaps (q : ℤ) (i : I) : I → ℤ :=
  ![![q,q+1,1],![q-1,q,1],![1,q+1,q]] i

/-- At a fresh prime one may put the private valuations on any chosen
row pair and its matched column pair. -/
theorem collision_gap_data (q : ℤ) (hq : 2 ≤ q) (i : I) :
    collisionGaps q i i=q ∧ collisionGaps q i 0+collisionGaps q i 2=collisionGaps q i 1 ∧
    (∀ j, 0<collisionGaps q i j) ∧
    ∀ j, j≠i → collisionGaps q i j=1 ∨ collisionGaps q i j=q-1 ∨
      collisionGaps q i j=q+1 := by
  fin_cases i
  · refine ⟨rfl,rfl,?_,?_⟩
    · intro j
      fin_cases j
      · change 0<q
        omega
      · change 0<q+1
        omega
      · change 0<(1:ℤ)
        decide
    · intro j hn
      fin_cases j
      · exact (hn rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  · refine ⟨rfl,?_,?_,?_⟩
    · change q-1+1=q
      omega
    · intro j
      fin_cases j
      · change 0<q-1
        omega
      · change 0<q
        omega
      · change 0<(1:ℤ)
        decide
    · intro j hn
      fin_cases j
      · exact Or.inr (Or.inl rfl)
      · exact (hn rfl).elim
      · exact Or.inl rfl
  · refine ⟨rfl,?_,?_,?_⟩
    · change 1+q=q+1
      omega
    · intro j
      fin_cases j
      · change 0<(1:ℤ)
        decide
      · change 0<q+1
        omega
      · change 0<q
        omega
    · intro j hn
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact (hn rfl).elim

/-- The three gaps on an axis have at least two equal valuations. -/
theorem paired_gap_valuations {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (an : a≠0) (bn : b≠0) (sn : a+b≠0) :
    padicValRat p a=padicValRat p b ∨
      padicValRat p a=padicValRat p (a+b) ∨ padicValRat p b=padicValRat p (a+b) := by
  by_cases same : padicValRat p a=padicValRat p b
  · exact Or.inl same
  · right
    rw [padicValRat.add_eq_min sn an bn same]
    rcases le_total (padicValRat p a) (padicValRat p b) with h|h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr (min_eq_right h).symm

/-- An unmarked class outside the marked supports sees the difference of
two row-gap digits. -/
theorem off_mark_digit {v r h : ℤ} (mark : (r+h)%3=0) :
    (v+h)%3=0 ↔ v%3=r%3 := by omega

/-- A nonzero sum of the three gap digits is exactly the singleton
case when two of the gap digits agree. -/
theorem singleton_digit {v r s : ℤ} (same : v%3=r%3) :
    (v+r+s)%3=0 ↔ s%3=r%3 := by omega

#print axioms all_choices
#print axioms shared_incidence
#print axioms shared_roster
#print axioms star_defect
#print axioms parity_products
#print axioms two_scores
#print axioms other_anchor_defects
#print axioms fiber_radicands
#print axioms fiber_branch_values
#print axioms repeat_discriminant
#print axioms repeated_zero
#print axioms maximal_pole_survives
#print axioms transversal_product
#print axioms split_product_support
#print axioms fractional_support
#print axioms all_mixed_support
#print axioms axis_product_not_cube
#print axioms normalized_defect
#print axioms transversal_support
#print axioms transversal_relative_support
#print axioms empty_support_incompatible
#print axioms finite_relative_support
#print axioms missing_cell_separated
#print axioms repeated_level_orders
#print axioms finite_from_level
#print axioms actual_elliptic_ratios
#print axioms actual_two_scores
#print axioms collision_gap_data
#print axioms paired_gap_valuations
#print axioms off_mark_digit
#print axioms singleton_digit

end OMA.SemiMagicCubes.WholeSquareTransversalThreeClasses
