import WholeSquareHeronBoundaryDegree
import WholeSquareHeronPacketIncidence

/-! Simultaneous direction exclusions for the rank-two Heron locus. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronDirectionMatroid

open scoped BigOperators
abbrev I := Fin 3
abbrev Mask := I → I → Bool

private def lineCount (p : I → Bool) : ℕ := (p 0).toNat+(p 1).toNat+(p 2).toNat
private def rowCount (p : Mask) (i : I) := lineCount (p i)
private def colCount (p : Mask) (j : I) := lineCount (fun i => p i j)
private def size (p : Mask) := rowCount p 0+rowCount p 1+rowCount p 2

/-- A direction class has no full line and no absent centre with all
four arms in the class. -/
def Admissible (p : Mask) : Prop :=
  (∀ i, rowCount p i ≤ 2) ∧ (∀ j, colCount p j ≤ 2) ∧
  (∀ i j, rowCount p i=2 → colCount p j=2 → p i j=true)

/-- All 512 symbolic masks are covered. A class of size five is the
union of a 2-by-2 block and its opposite slot. -/
theorem large_class_complete : ∀ p : Mask, Admissible p → size p≤5 ∧
    (size p=5 → ∃ r c : I, ∀ i j,
      p i j=decide ((i=r ∧ j=c) ∨ (i≠r ∧ j≠c))) := by
  unfold Admissible
  decide +kernel

/-- At least three directions are required. The finite check only
uses the two-color incidence masks. -/
theorem no_two_colors : ∀ p : Mask, Admissible p → ¬Admissible (fun i j => !(p i j)) := by
  unfold Admissible
  decide +kernel

private def hasCount (p : Mask) (n : ℕ) : Prop :=
  (∃ i, rowCount p i=n) ∨ (∃ j, colCount p j=n)

/-- Once a one-pole line and a three-pole line cannot coexist, the
only footprints are partial matchings and the all-origin tuple. -/
theorem reduced_footprints_complete : ∀ p : Mask,
    ¬hasCount p 2 → (hasCount p 1 → ¬hasCount p 3) →
    ((∀ i, rowCount p i≤1) ∧ (∀ j, colCount p j≤1)) ∨
    (∀ i j, p i j=true) := by
  unfold hasCount
  decide +kernel

/-- If each line must meet a partial matching, every line meets it once. -/
theorem full_matching_complete {p : Mask} (row : ∀ i, rowCount p i≤1)
    (col : ∀ j, colCount p j≤1) (nonempty : ¬hasCount p 0) :
    (∀ i, rowCount p i=1) ∧ (∀ j, colCount p j=1) := by
  constructor
  · intro i
    have hn : rowCount p i≠0 := fun h => nonempty (Or.inl ⟨i,h⟩)
    have hi := row i
    omega
  · intro j
    have hn : colCount p j≠0 := fun h => nonempty (Or.inr ⟨j,h⟩)
    have hj := col j
    omega

/-- Two primitive 3n-torsion readings isolate the three flex exponents
for the largest remaining multiplier n. -/
theorem flex_exponents_balanced {a b c : ℤ} (plus : -a+b=0) (minus : a-c=0) :
    a=b ∧ b=c := by omega

/-- Taking net exponent mass removes an even number of terms. -/
theorem net_mass_loss (a b : ℕ) : ((a:ℤ)-(b:ℤ)).natAbs+2*min a b=a+b := by
  by_cases h : b≤a
  · rw [←Int.ofNat_sub h, Int.natAbs_natCast, min_eq_right h]
    omega
  · have h' : a≤b := by omega
    rw [←Int.natAbs_neg,neg_sub,←Int.ofNat_sub h', Int.natAbs_natCast, min_eq_left h']
    omega

/-- A balanced signed flex distribution cannot use at most four
terms of even net mass unless all exponents cancel. -/
theorem short_balanced_relation {S : Type*} [Fintype S] (net : S → I → ℤ)
    (balanced : ∀ n j, net n j=net n 0)
    (bound : (∑ n, ∑ j, (net n j).natAbs)≤4)
    (parity : (∑ n, ∑ j, (net n j).natAbs)%2=0) : ∀ n j, net n j=0 := by
  have mass : (∑ n, ∑ j, (net n j).natAbs)=3*∑ n, (net n 0).natAbs := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp [balanced]
  rw [mass] at bound parity
  have zero : (∑ n, (net n 0).natAbs)=0 := by omega
  intro n j
  have le : (net n 0).natAbs≤∑ n, (net n 0).natAbs :=
    Finset.single_le_sum (fun n _ => Nat.zero_le ((net n 0).natAbs)) (Finset.mem_univ n)
  rw [balanced n j]
  exact Int.natAbs_eq_zero.mp (by omega)

/-- At each multiplier the common exponent is counted three times.
An odd signed total therefore has odd total flex-norm exponent. -/
theorem balanced_sign_parity {S : Type*} [Fintype S] (net : S → I → ℤ)
    (balanced : ∀ n j, net n j=net n 0) :
    (∑ n, ∑ j, net n j)%2=(∑ n,net n 0)%2 := by
  have eq : (∑ n,∑ j,net n j)=3*(∑ n,net n 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp [balanced]
  rw [eq]
  omega

/-- Each doubling relation has three exclusive nonzero 2-torsion
slots, and its constant is minus one. Five signed factors can therefore
give a constant-one relation only if all coefficients vanish. -/
theorem short_two_torsion_relation {S : Type*} [Fintype S] (c : S → ℤ)
    (mass : 3*(∑ i, (c i).natAbs)≤5) (sign : (∑ i,c i)%2=0) : ∀ i, c i=0 := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := h
  have one : (c i).natAbs=1 := by
    have le : (c i).natAbs≤∑ j,(c j).natAbs :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c j).natAbs)) (Finset.mem_univ i)
    omega
  have only : ∀ j ∈ (Finset.univ : Finset S), j≠i → c j=0 := by
    intro j _ hj
    have le : (∑ k ∈ ({i,j} : Finset S), (c k).natAbs)≤∑ k,(c k).natAbs :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using Ne.symm hj),Finset.sum_singleton] at le
    exact Int.natAbs_eq_zero.mp (by omega)
  have total : (∑ j,c j)=c i := Finset.sum_eq_single i only (by simp)
  rw [total] at sign
  omega

/-- The full-size class of five would force an odd product identity
in one direction, by multiplying two rows and dividing by one column. -/
theorem opposite_block_product {G : Type*} [CommGroup G] (p : I → I → G)
    (row1 : p 1 0*p 1 1*p 1 2=1) (row2 : p 2 0*p 2 1*p 2 2=1)
    (col0 : p 0 0*p 1 0*p 2 0=1) : p 0 0=p 1 1*p 1 2*p 2 1*p 2 2 := by
  apply mul_right_cancel (b:=p 1 0*p 2 0)
  calc
    p 0 0*(p 1 0*p 2 0) = 1 := by rw [←mul_assoc,col0]
    _ = _ := by
      rw [show (p 1 1*p 1 2*p 2 1*p 2 2)*(p 1 0*p 2 0)=
        (p 1 0*p 1 1*p 1 2)*(p 2 0*p 2 1*p 2 2) by ac_rfl,row1,row2,mul_one]

/-- The two alternating triples of a six-cycle are indexed so the
non-neighbor across the cycle has the same index. -/
theorem six_cycle_labels : ∀ a b : I → I,
    (∀ i j, i ≠ j → a i ≠ a j) →
    (∀ i j, i ≠ j → a i ≠ b j) → ∀ i, b i = a i := by
  decide +kernel

/-- At a pole-free flex packet only the minority can be weak. -/
theorem flex_minority_orders {m b u v w : ℕ} (hm : 0 < m) (hb : m < b)
    (hu : u=m ∨ u=b) (hv : v=m ∨ v=b) (hw : w=m ∨ w=b) (h : u+v=w) :
    u=m ∧ v=m ∧ w=b ∧ b=2*m := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hw with rfl | rfl <;> omega

/-- A one-pole flex line has transverse order 4m. This is inconsistent
with the minority order on any pole-free line on the same germ. -/
theorem flex_mixed_orders {m b : ℕ} (hm : 0 < m) (pole : b-m=3*m)
    (finite : b=2*m) : False := by omega

section Local

variable {F : Type*} [Field F]

/-- At a one-pole line its transverse form and pole form cannot both
kill the nonzero initial tangent. -/
theorem one_pole_is_strong {a b c d s t : F} (nz : s≠0 ∨ t≠0)
    (det : a*d-b*c≠0) (transverse : c*s+d*t=0) : a*s+b*t≠0 := by
  intro pole
  exact det (WholeSquareHeronRankTwoMatching.dependent_tangent_forms nz pole transverse)

/-- In a three-pole line an Eisenstein tangent must have a weak slot. -/
theorem eisenstein_weak {a b c : CyclotomicField 3 ℚ} (h : a^3+b^3+c^3=0) :
    a=0 ∨ b=0 ∨ c=0 := by
  by_contra! all
  exact WholeSquareEisensteinFermatThree.eisenstein_cube_sum_ne_zero a b c all.1 all.2.1 all.2.2 h

/-- The order b+2m from a strong pair cannot cancel the order 3b of a
weak Cayley logarithm when both weak forms have order b. -/
theorem weak_pole_cayley_order {m b : ℕ} (hm : m<b) : b+2*m<3*b := by omega

/-- The exact multiplicative version of the packet trace identity. -/
theorem cayley_packet (a b c s : F) :
    (a+s)*(b+s)*(c+s)-(a-s)*(b-s)*(c-s)=2*s*(a*b+a*c+b*c+s^2) := by ring

/-- Leading term after comparing two odd finite logarithm pairs with
the same sum at an inversion-fixed mark. -/
theorem odd_pair_cubic (u v s : F) :
    u^3+(s-u)^3-v^3-(s-v)^3=3*s*(u-v)*(u+v-s) := by ring

/-- The divided difference of the two pole terms at a flex. -/
theorem flex_ratio_difference {u v s : F} (hu : u≠0) (hv : v≠0) :
    s/u-s/v=s*(v-u)/(u*v) := by
  field_simp

/-- A binary product at a pole-free flex reading splits into three
terms of respective orders 2m, 3m, 4m when the weak order is 2m. -/
theorem binary_product (a b c d x w : F) :
    (a*x+b*w)*(c*x+d*w)=a*c*x^2+(a*d+b*c)*x*w+b*d*w^2 := by ring

/-- Two equal elementary symmetric functions recover the unordered pair. -/
theorem pair_from_sum_product {a b c d : F} (hs : a+b=c+d) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have zero : (a-c)*(a-d)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp zero with h | h
  · left
    have h' := sub_eq_zero.mp h
    exact ⟨h', by linear_combination hs-h'⟩
  · right
    have h' := sub_eq_zero.mp h
    exact ⟨h', by linear_combination hs-h'⟩

/-- The ninth-order jet evaluates to three times the cube of the
triple product on the cubic tangent locus. -/
theorem ninth_on_tangent (a b c : F) (h : a^3+b^3+c^3=0) :
    a^9+b^9+c^9=3*(a*b*c)^3 := by
  linear_combination (a^6+b^6+c^6-a^3*b^3-a^3*c^3-b^3*c^3)*h

/-- The common change of tangent in the ninth-order jet can be
eliminated between any two of the six packets. -/
theorem ninth_jet_eliminate {a b u p q k : F} (kn : k≠0)
    (first : a*u+k*p=0) (second : b*u+k*q=0) : b*p=a*q := by
  have h : k*(b*p-a*q)=0 := by linear_combination b*first-a*second
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left kn)

end Local

/-- The first correction of X at the origin and the ratio of the first
two nonzero Cayley-log coefficients on y²=x³+16. -/
theorem cayley_series_ratio {a b c : ℚ} (curve : -16*a=12*a+64)
    (leading : 3*b= -24) (next : 9*c=24*a) :
    a= -16/7 ∧ b≠0 ∧ c/b=16/21 := by
  have aa : a= -16/7 := by linarith
  have bn : b≠0 := by linarith
  exact ⟨aa,bn,(div_eq_iff bn).mpr (by linarith)⟩

/-- Coefficients through order six from the invariant derivatives at
the positive flex, and the first regular correction of its Cayley factor. -/
theorem flex_series_correction {x₁ x₄ y₃ y₆ c : ℚ} (dx₀ : x₁=8)
    (dy₂ : 3*y₃=3*x₁^2) (dx₃ : 4*x₄=2*y₃)
    (dy₅ : 6*y₆=6*x₁*x₄) (ratio : 8*(y₃*c+y₆)=y₃^2) : c=4 := by
  subst x₁
  have h₃ : y₃=64 := by linarith
  subst y₃
  have h₄ : x₄=32 := by linarith
  subst x₄
  have h₆ : y₆=256 := by linarith
  subst y₆
  linarith

/-- The origin jet gives at most three simple Heron zeros over which
the entire order-six group fixes a branch. If the rest of the Heron
divisor is divisible by six, the degree forces this set to be empty. -/
theorem no_unit_contacts {n d k : ℕ} (budget : n≤3) (degree : n+6*k=12*d) : n=0 := by
  omega

/-- An unramified quotient of a genus-at-least-two curve by a positive
finite group has genus at least two. The equality is Riemann–Hurwitz. -/
theorem free_quotient_genus {g b h : ℤ} (hg : 2≤g) (hh : 0<h)
    (rh : 2*g-2=h*(2*b-2)) : 2≤b := by
  by_contra! hb
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh) (show 2*b-2≤0 by omega)
  omega

#print axioms large_class_complete
#print axioms no_two_colors
#print axioms reduced_footprints_complete
#print axioms full_matching_complete
#print axioms flex_exponents_balanced
#print axioms net_mass_loss
#print axioms short_balanced_relation
#print axioms balanced_sign_parity
#print axioms short_two_torsion_relation
#print axioms opposite_block_product
#print axioms six_cycle_labels
#print axioms flex_minority_orders
#print axioms flex_mixed_orders
#print axioms one_pole_is_strong
#print axioms eisenstein_weak
#print axioms weak_pole_cayley_order
#print axioms cayley_packet
#print axioms odd_pair_cubic
#print axioms flex_ratio_difference
#print axioms binary_product
#print axioms pair_from_sum_product
#print axioms ninth_on_tangent
#print axioms ninth_jet_eliminate
#print axioms cayley_series_ratio
#print axioms flex_series_correction
#print axioms no_unit_contacts
#print axioms free_quotient_genus
end OMA.SemiMagicCubes.WholeSquareHeronDirectionMatroid
