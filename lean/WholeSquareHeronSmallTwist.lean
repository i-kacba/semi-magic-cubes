import WholeSquareHeronTwoPackets
import ExclusiveDiagonalHeightArith

/-! Rank-free height transfer from four normalized Heron ordinates. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronSmallTwist

open WholeSquareUnitaryCubes (I Table third)
open WholeSquareUnitaryScale (inverseValue rowProd colProd tableProd joint reducedX rationalRoots)
open WholeSquareHeronFixedTwist (Model rowPacket row_packet_allowed col_packet_allowed)
open WholeSquareHeronTwoPackets (completeOrdinate packet_ordinate_completion)
open ExclusiveDiagonalHeight (H H_frac one_le_H)
open scoped BigOperators

def coefficient (d : ℤ) : ℕ := 1+16*d.natAbs

private theorem height_pow (q : ℚ) (k : ℕ) : H (q^k)=H q^k := by
  simp only [H,Rat.num_pow,Rat.den_pow,Int.natAbs_pow]
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_left h k)]
  · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_left h k)]

theorem completion_height (d : ℤ) {a b : ℚ} (nz : a+b≠0) (hd : d≠0) :
    H (completeOrdinate (d:ℚ) a b) ≤ coefficient d*H a*H b := by
  let n : ℤ := -16*d*a.den*b.den-a.num*b.num
  let q : ℤ := a.num*b.den+b.num*a.den
  have da : (a.den:ℚ)≠0 := by exact_mod_cast a.den_ne_zero
  have db : (b.den:ℚ)≠0 := by exact_mod_cast b.den_ne_zero
  have qeq : (q:ℚ)=(a+b)*a.den*b.den := by
    push_cast [q]
    rw [← Rat.mul_den_eq_num a,← Rat.mul_den_eq_num b]
    ring
  have qn : q≠0 := by
    have h : (q:ℚ)≠0 := qeq ▸ mul_ne_zero (mul_ne_zero nz da) db
    exact_mod_cast h
  have repr : completeOrdinate (d:ℚ) a b=(n:ℚ)/(q:ℚ) := by
    unfold completeOrdinate
    apply (div_eq_div_iff nz (by exact_mod_cast qn)).mpr
    rw [qeq]
    push_cast [n]
    rw [← Rat.mul_den_eq_num a,← Rat.mul_den_eq_num b]
    ring
  rw [repr]
  refine (H_frac n q qn).trans (max_le ?_ ?_)
  · have t := Int.natAbs_sub_le (-16*d*a.den*b.den) (a.num*b.num)
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at t
    norm_num at t
    have h₁ : a.den*b.den ≤ H a*H b :=
      Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)
    have h₂ : a.num.natAbs*b.num.natAbs ≤ H a*H b :=
      Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
    calc
      n.natAbs ≤ 16*d.natAbs*a.den*b.den+a.num.natAbs*b.num.natAbs := by
        simpa [n,neg_mul] using t
      _ ≤ 16*d.natAbs*(H a*H b)+H a*H b :=
        Nat.add_le_add (by simpa [mul_assoc] using Nat.mul_le_mul_left (16*d.natAbs) h₁) h₂
      _ = _ := by unfold coefficient; ring
  · have t := Int.natAbs_add_le (a.num*b.den) (b.num*a.den)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at t
    have h₁ : a.num.natAbs*b.den ≤ H a*H b :=
      Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    have h₂ : b.num.natAbs*a.den ≤ H a*H b := by
      rw [mul_comm]
      exact Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _)
    have hc : 2≤coefficient d := by
      unfold coefficient
      have := Int.natAbs_pos.mpr hd
      omega
    have hb := Nat.mul_le_mul_right (H a*H b) hc
    dsimp [q]
    nlinarith only [t,h₁,h₂,hb]

theorem abscissa_height (d : ℤ) {x y : ℚ} (eq : y^2=x^3+16*(d:ℚ)) :
    H x^3 ≤ coefficient d*H y^2 := by
  rw [← height_pow]
  let n : ℤ := y.num^2-16*d*y.den^2
  let q : ℤ := (y.den:ℤ)^2
  have repr : x^3=(n:ℚ)/(q:ℚ) := by
    calc
      x^3 = y^2-16*(d:ℚ) := by linear_combination -eq
      _ = _ := by
        conv_lhs => rw [← Rat.num_div_den y]
        push_cast [n,q]
        have h : (y.den:ℚ)≠0 := by exact_mod_cast y.den_ne_zero
        field_simp
  rw [repr]
  refine (H_frac n q (by dsimp [q]; positivity)).trans (max_le ?_ ?_)
  · have t := Int.natAbs_sub_le (y.num^2) (16*d*y.den^2)
    simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at t
    norm_num at t
    have h₁ : y.num.natAbs^2 ≤ H y^2 := Nat.pow_le_pow_left (le_max_left _ _) 2
    have h₂ : y.den^2 ≤ H y^2 := Nat.pow_le_pow_left (le_max_right _ _) 2
    calc
      n.natAbs ≤ y.num.natAbs^2+16*d.natAbs*y.den^2 := t
      _ ≤ H y^2+16*d.natAbs*H y^2 :=
        Nat.add_le_add h₁ (Nat.mul_le_mul_left (16*d.natAbs) h₂)
      _ = _ := by unfold coefficient; ring
  · simp only [q,Int.natAbs_pow,Int.natAbs_natCast]
    have h : y.den^2 ≤ H y^2 := Nat.pow_le_pow_left (le_max_right _ _) 2
    have hc : 1≤coefficient d := by unfold coefficient; omega
    exact h.trans (by simpa using Nat.mul_le_mul_right (H y^2) hc)

theorem ordinate_product (d : ℤ) (hd : d≠0) (m : Model (d:ℚ)) (M : ℕ)
    (h₀₀ : H (rowPacket m 0 0).2≤M) (h₀₁ : H (rowPacket m 0 1).2≤M)
    (h₁₀ : H (rowPacket m 1 0).2≤M) (h₁₁ : H (rowPacket m 1 1).2≤M) :
    (∏ i : I, ∏ j : I, H (rowPacket m i j).2) ≤ (coefficient d)^7*M^16 := by
  let C := coefficient d
  have row (i : I) := packet_ordinate_completion (row_packet_allowed m i)
    (show (0:I)≠1 by decide) (show (0:I)≠2 by decide) (show (1:I)≠2 by decide)
  have col (j : I) := packet_ordinate_completion (col_packet_allowed m j)
    (show (0:I)≠1 by decide) (show (0:I)≠2 by decide) (show (1:I)≠2 by decide)
  have h₀₂ : H (rowPacket m 0 2).2≤C*M^2 := by
    rw [(row 0).2]
    exact (completion_height d (row 0).1 hd).trans
      (by rw [pow_two,← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h₀₀) h₀₁)
  have h₁₂ : H (rowPacket m 1 2).2≤C*M^2 := by
    rw [(row 1).2]
    exact (completion_height d (row 1).1 hd).trans
      (by rw [pow_two,← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁₀) h₁₁)
  have colBound (j : I) (A B : ℕ) (hA : H (rowPacket m 0 j).2≤A)
      (hB : H (rowPacket m 1 j).2≤B) :
      H (rowPacket m 2 j).2≤C*A*B := by
    have h := col j
    change (rowPacket m 0 j).2+(rowPacket m 1 j).2≠0 ∧
      (rowPacket m 2 j).2=completeOrdinate (d:ℚ) (rowPacket m 0 j).2 (rowPacket m 1 j).2 at h
    rw [h.2]
    exact (completion_height d h.1 hd).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hB)
  have h₂₀ : H (rowPacket m 2 0).2≤C*M^2 := by simpa [pow_two,mul_assoc] using colBound 0 M M h₀₀ h₁₀
  have h₂₁ : H (rowPacket m 2 1).2≤C*M^2 := by simpa [pow_two,mul_assoc] using colBound 1 M M h₀₁ h₁₁
  have h₂₂ := colBound 2 (C*M^2) (C*M^2) h₀₂ h₁₂
  simp only [Fin.prod_univ_three]
  calc
    _ ≤ (M*M*(C*M^2))*(M*M*(C*M^2))*((C*M^2)*(C*M^2)*(C*(C*M^2)*(C*M^2))) := by gcongr
    _ = _ := by dsimp [C]; ring

def clearDen (a b : I → I → ℕ) : ℕ := 4 * ∏ i, ∏ j, (a i j)*(b i j)
def chosen (a b : I → I → ℕ) (r c : I) : ℕ :=
  ∏ i, ∏ j, if (i=r ∧ j=c) ∨ (i≠r ∧ j≠c) then a i j else b i j

/-- Every factor of the inverse has exponent ±1 after cancelling the row
and column products. Clearing with all nine numerators and denominators
leaves the square of a product with just one factor at each position. -/
theorem inverse_clear (a b : I → I → ℕ) (ha : ∀ i j, 0<a i j)
    (hb : ∀ i j, 0<b i j) (r c : I) :
    (clearDen a b : ℚ) * inverseValue (fun i j => (a i j:ℚ)/(b i j:ℚ)) r c =
      (chosen a b r c : ℚ)^2 := by
  have na (i j : I) : (a i j:ℚ)≠0 := by exact_mod_cast (ha i j).ne'
  have nb (i j : I) : (b i j:ℚ)≠0 := by exact_mod_cast (hb i j).ne'
  fin_cases r <;> fin_cases c <;>
    simp [clearDen,chosen,inverseValue,tableProd,rowProd,colProd,Fin.prod_univ_three] <;>
    field_simp [na,nb]

theorem inverse_height {d : ℚ} (m : Model d) (r c : I) :
    (m.roots r c).natAbs^2 ≤ (∏ i : I, ∏ j : I, H (rowPacket m i j).1) ∧
    m.scale ≤ 2*(∏ i : I, ∏ j : I, H (rowPacket m i j).1) := by
  let x : Table := fun i j => (rowPacket m i j).1
  let a := fun i j => (x i j).num.natAbs
  let b := fun i j => (x i j).den
  let P := ∏ i, ∏ j, H (x i j)
  let L := clearDen a b
  have xp (i j : I) : 0<x i j := ((row_packet_allowed m i).1 j).1
  have ap (i j : I) : 0<a i j := Int.natAbs_pos.mpr (Rat.num_pos.mpr (xp i j)).ne'
  have bp (i j : I) : 0<b i j := (x i j).den_pos
  have xrep : (fun i j => (a i j:ℚ)/(b i j:ℚ)) = x := by
    funext i j
    have h : (a i j:ℤ)=(x i j).num := Int.natAbs_of_nonneg (Rat.num_pos.mpr (xp i j)).le
    rw [← Int.cast_natCast, h]
    exact Rat.num_div_den _
  have eq (i j : I) : (L:ℚ)*inverseValue x i j=(chosen a b i j:ℚ)^2 := by
    rw [← xrep]
    exact inverse_clear a b ap bp i j
  have Lp : 0<L := by
    unfold L clearDen
    exact Nat.mul_pos (by decide)
      (Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => Nat.mul_pos (ap i j) (bp i j))))
  have Ln : (L:ℚ)≠0 := by exact_mod_cast Lp.ne'
  have ud : m.scale^2 ∣ L := by
    rw [← WholeSquareUnitaryScale.inverse_joint m.roots m.primitive
      (fun i j => (m.positive i j).ne') m.scale_pos]
    change joint (inverseValue x) ∣ L
    apply Finset.lcm_dvd
    rintro ⟨i,j⟩ _
    have h : inverseValue x i j=(((chosen a b i j:ℕ)^2:ℕ):ℤ)/(L:ℤ) := by
      push_cast
      exact (eq_div_iff Ln).mpr (by rw [mul_comm,eq])
    rw [h,← Rat.divInt_eq_div]
    exact Int.ofNat_dvd_left.mp (by simpa using Rat.den_dvd ((chosen a b i j:ℕ)^2 : ℤ) (L:ℤ))
  have uL := Nat.le_of_dvd Lp ud
  have pick (i j : I) : chosen a b i j ≤ P := by
    unfold chosen P
    apply Finset.prod_le_prod'
    intro r _
    apply Finset.prod_le_prod'
    intro c _
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have LP : L ≤ 4*P^2 := by
    dsimp [L,clearDen,P]
    apply Nat.mul_le_mul_left
    simp only [pow_two,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i _
    apply Finset.prod_le_prod'
    intro j _
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  constructor
  · let i := third r
    let j := third c
    have flip (k : I) : third (third k)=k := by fin_cases k <;> decide
    have un : (m.scale:ℚ)≠0 := by exact_mod_cast m.scale_pos.ne'
    have g : inverseValue x i j=((m.roots r c:ℤ):ℚ)^4/(m.scale:ℚ)^2 := by
      change inverseValue (reducedX (rationalRoots m.roots) m.scale) i j=_
      rw [WholeSquareUnitaryScale.inverse_physical _ (fun i j => by
        unfold rationalRoots
        exact_mod_cast (m.positive i j).ne') un]
      simp [i,j,flip,rationalRoots]
    have gn : 0 ≤ inverseValue x i j := by rw [g]; positivity
    have root_cast : ((m.roots r c).natAbs:ℚ)=((m.roots r c:ℤ):ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (m.positive r c).le]
    have k : ((m.roots r c).natAbs:ℚ)^4 ≤ (P:ℚ)^2 := calc
      _ = (m.scale:ℚ)^2 * inverseValue x i j := by
        rw [root_cast,g]
        field_simp
      _ ≤ (L:ℚ) * inverseValue x i j :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast uL) gn
      _ = (chosen a b i j:ℚ)^2 := eq i j
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast pick i j) 2
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul]
    exact_mod_cast k
  · apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow]
    exact uL.trans LP

set_option maxHeartbeats 800000 in
theorem small_twist_transfer (d : ℤ) (hd : d≠0) (m : Model (d:ℚ)) (M : ℕ)
    (h₀₀ : H (rowPacket m 0 0).2≤M) (h₀₁ : H (rowPacket m 0 1).2≤M)
    (h₁₀ : H (rowPacket m 1 0).2≤M) (h₁₁ : H (rowPacket m 1 1).2≤M)
    (r c : I) :
    (m.roots r c).natAbs^6 ≤ (coefficient d)^23*M^32 ∧
      m.scale^3 ≤ 8*(coefficient d)^23*M^32 := by
  let P := ∏ i : I, ∏ j : I, H (rowPacket m i j).1
  let Y := ∏ i : I, ∏ j : I, H (rowPacket m i j).2
  have pq : P^3≤(coefficient d)^9*Y^2 := by
    have hp : ∀ i j : I, H (rowPacket m i j).1^3≤coefficient d*H (rowPacket m i j).2^2 :=
      fun i j => abscissa_height d ((row_packet_allowed m i).1 j).2
    dsimp [P,Y]
    simp only [Fin.prod_univ_three, mul_pow]
    calc
      _ ≤ ((coefficient d*H (rowPacket m 0 0).2^2)*(coefficient d*H (rowPacket m 0 1).2^2)*
        (coefficient d*H (rowPacket m 0 2).2^2)) *
        ((coefficient d*H (rowPacket m 1 0).2^2)*(coefficient d*H (rowPacket m 1 1).2^2)*
        (coefficient d*H (rowPacket m 1 2).2^2)) *
        ((coefficient d*H (rowPacket m 2 0).2^2)*(coefficient d*H (rowPacket m 2 1).2^2)*
        (coefficient d*H (rowPacket m 2 2).2^2)) := by gcongr <;> apply hp
      _ = _ := by ring
  have pM : P^3≤(coefficient d)^23*M^32 := calc
    _ ≤ _ := pq
    _ ≤ (coefficient d)^9*((coefficient d)^7*M^16)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ordinate_product d hd m M h₀₀ h₀₁ h₁₀ h₁₁) 2)
    _ = _ := by ring
  obtain ⟨hr,hu⟩ := inverse_height m r c
  constructor
  · have h := Nat.pow_le_pow_left hr 3
    rw [← pow_mul] at h
    exact h.trans pM
  · have h : m.scale^3≤8*P^3 := by
      simpa only [mul_pow,show (2:ℕ)^3=8 by decide] using Nat.pow_le_pow_left hu 3
    exact h.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left 8 pM)

/-- The square-coordinate map from the Fermat cubic to the infinity sextic. -/
theorem fermat_boundary {F : Type*} [CommRing F] {a b c : F}
    (h : a^3+b^3+c^3=0) :
    ((a^2)^3+(b^2)^3-(c^2)^3)^2-4*(a^2)^3*(b^2)^3=0 := by
  have hc : c^3= -(a^3+b^3) := by linear_combination h
  calc
    _ = ((a^3)^2+(b^3)^2-(c^3)^2)^2-4*(a^3)^2*(b^3)^2 := by ring
    _ = 0 := by rw [hc]; ring

theorem zero_product_fibre {b c u : ℤ} (h : b^3-c^3=7*u^3) :
    (b^3-c^3)^2=49*u^6 := by rw [h]; ring

theorem difference_cube_point :
    (2:ℚ)^3-1^3=7 ∧ (756:ℚ)^2=84^3-432*49 ∧ (84:ℚ)^3≠4*432*49 := by
  norm_num

#print axioms completion_height
#print axioms abscissa_height
#print axioms ordinate_product
#print axioms inverse_clear
#print axioms inverse_height
#print axioms small_twist_transfer
#print axioms fermat_boundary
#print axioms zero_product_fibre
#print axioms difference_cube_point

end OMA.SemiMagicCubes.WholeSquareHeronSmallTwist
