import WholeSquareHeronSmallTwist

/-! Reconstruction and denominator-height transfer for four labelled Heron marks. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronFourPositions

open WholeSquareUnitaryCubes (I)
open WholeSquareHeronFixedTwist (Model rowPacket row_packet_allowed col_packet_allowed)
open WholeSquareHeronTwoPackets (packet_ordinate_completion)
open WholeSquareHeronSmallTwist (coefficient completion_height inverse_height abscissa_height)
open ExclusiveDiagonalHeight (H)

abbrev Mask := Fin 512
abbrev Weights := I → I → ℕ
def bit (m : Mask) (i j : I) := m.val.testBit (3*i.val+j.val)
def start (m : Mask) : Weights := fun i j => if bit m i j then 1 else 32

/-- Cache the nine entries at every round of the finite certificate. -/
def table (w : Weights) : Weights :=
  ![![w 0 0,w 0 1,w 0 2],![w 1 0,w 1 1,w 1 2],![w 2 0,w 2 1,w 2 2]]

theorem table_eq (w : Weights) : table w = w := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

def step (w : Weights) : Weights := table fun i j =>
  min (w i j) (min (w i (j+1) + w i (j+2)) (w (i+1) j + w (i+2) j))

def costs (m : Mask) := step (step (step (start m)))
def total (w : Weights) := ∑ i, ∑ j, w i j
def size (m : Mask) := total fun i j => if bit m i j then 1 else 0
def usable (m : Mask) : Bool := decide (total (costs m) < 32)

/-- Costs of a physical completion are multiplicative after scaling every height by C. -/
private theorem sound_step (d : ℤ) (hd : d≠0) (m : Model (d:ℚ)) (N : ℕ)
    (w : Weights) (bounds : ∀ i j, w i j < 32 →
      coefficient d * H (rowPacket m i j).2 ≤ N^(w i j)) :
    ∀ i j, step w i j < 32 → coefficient d * H (rowPacket m i j).2 ≤ N^(step w i j) := by
  have line {p : WholeSquareHeronFixedTwist.Packet} (allowed : WholeSquareHeronFixedTwist.Allowed (d:ℚ) p)
      (j : I) (s t : ℕ) (u : coefficient d*H (p (j+1)).2 ≤ N^s)
      (v : coefficient d*H (p (j+2)).2 ≤ N^t) :
      coefficient d*H (p j).2 ≤ N^(s+t) := by
    have ne (k : I) : k+1 ≠ k+2 ∧ k+1 ≠ k ∧ k+2 ≠ k := by decide +revert
    have l := packet_ordinate_completion allowed (ne j).1 (ne j).2.1 (ne j).2.2
    rw [l.2,pow_add]
    calc
      _ ≤ coefficient d*(coefficient d*H (p (j+1)).2*H (p (j+2)).2) :=
        Nat.mul_le_mul_left _ (completion_height d l.1 hd)
      _ = (coefficient d*H (p (j+1)).2)*(coefficient d*H (p (j+2)).2) := by ring
      _ ≤ _ := Nat.mul_le_mul u v
  intro i j
  simp only [step,table_eq]
  rcases le_total (w i j) (min (w i (j+1)+w i (j+2)) (w (i+1) j+w (i+2) j)) with h|h
  · rw [min_eq_left h]
    exact bounds i j
  rw [min_eq_right h]
  rcases le_total (w i (j+1)+w i (j+2)) (w (i+1) j+w (i+2) j) with l|l
  · rw [min_eq_left l]
    intro lt
    exact line (row_packet_allowed m i) j _ _ (bounds _ _ (by omega)) (bounds _ _ (by omega))
  · rw [min_eq_right l]
    intro lt
    exact line (col_packet_allowed m j) i _ _ (bounds _ _ (by omega)) (bounds _ _ (by omega))

theorem costs_sound (d : ℤ) (hd : d≠0) (m : Model (d:ℚ)) (s : Mask) (M : ℕ)
    (known : ∀ i j, bit s i j = true → H (rowPacket m i j).2 ≤ M) :
    ∀ i j, costs s i j < 32 →
      coefficient d*H (rowPacket m i j).2 ≤ (coefficient d*M)^(costs s i j) := by
  apply sound_step d hd m
  apply sound_step d hd m
  apply sound_step d hd m
  intro i j
  by_cases b : bit s i j = true
  · simp only [start,b,if_true,pow_one]
    exact fun _ => Nat.mul_le_mul_left _ (known _ _ b)
  · simp [start,b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Exhaust all binary masks of the nine positions, including all 126 four-subsets. -/
theorem mask_census :
    ((List.finRange 512).filter (fun s => decide (size s=4))).length=126 ∧
    ((List.finRange 512).filter (fun s => decide (size s=4 ∧ total (costs s)=16))).length=45 ∧
    ((List.finRange 512).filter (fun s => decide (size s=4 ∧ total (costs s)=18))).length=36 ∧
    (∀ s : Mask, size s=4 → usable s=true → total (costs s)=16 ∨ total (costs s)=18) := by
  decide +kernel

/-- An admissible set of four positions bounds every root, for any Mordell–Weil rank.
The cost exponent is 32 or 36. -/
theorem four_position_height (d : ℤ) (hd : d≠0) (m : Model (d:ℚ)) (s : Mask) (M : ℕ)
    (ok : usable s=true) (known : ∀ i j, bit s i j=true → H (rowPacket m i j).2≤M)
    (r c : I) :
    (coefficient d)^9*(m.roots r c).natAbs^6 ≤ (coefficient d*M)^(2*total (costs s)) := by
  let C := coefficient d
  let x (i j : I) := H (rowPacket m i j).1
  let y (i j : I) := H (rowPacket m i j).2
  have tot : total (costs s)<32 := of_decide_eq_true ok
  have budget (i j : I) : costs s i j<32 :=
    lt_of_le_of_lt ((Finset.single_le_sum (f:=costs s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun a => ∑ b, costs s a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) tot
  have cb (i j : I) : C*x i j^3≤(C*M)^(2*costs s i j) := calc
    _ ≤ C*(C*y i j^2) := Nat.mul_le_mul_left _ (abscissa_height d ((row_packet_allowed m i).1 j).2)
    _ = (C*y i j)^2 := by ring
    _ ≤ ((C*M)^costs s i j)^2 := Nat.pow_le_pow_left (costs_sound d hd m s M known i j (budget i j)) 2
    _ = _ := by rw [←pow_mul,Nat.mul_comm (costs s i j) 2]
  have prod := Finset.prod_le_prod' (s:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    Finset.prod_le_prod' (s:=Finset.univ) (fun j (_ : j∈Finset.univ) => cb i j))
  have small := Nat.pow_le_pow_left (inverse_height m r c).1 3
  change ((m.roots r c).natAbs^2)^3 ≤ (∏ i, ∏ j, x i j)^3 at small
  rw [← pow_mul] at small
  apply (Nat.mul_le_mul_left (C^9) small).trans
  change C^9*(∏ i, ∏ j, x i j)^3 ≤ (C*M)^(2*total (costs s))
  calc
    _ = ∏ i, ∏ j, C*x i j^3 := by simp only [Fin.prod_univ_three]; ring
    _ ≤ _ := prod
    _ = _ := by simp only [total,Fin.sum_univ_three,Fin.prod_univ_three,Nat.mul_add,pow_add]

/-- Four edges of a rectangle, or six edges complementary to a permutation.
These are exactly the shapes of simple cycles in the row-column incidence graph. -/
def hasCycle (high : I → I → Bool) : Bool :=
  decide (∃ r c : I, ∀ i j : I, i ≠ r → j ≠ c → high i j = true) ||
  decide (∃ k : I, (∀ i j : I, j ≠ k+i → high i j = true) ∨
                    (∀ i j : I, j ≠ k-i → high i j = true))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cycle_free_cost : ∀ s : Mask,
    hasCycle (fun i j => !(bit s i j)) = false → total (costs s) ≤ 18 := by
  decide +kernel

private def word (a b c d e f g h k : Bool) : Mask :=
  ⟨(a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat +
    32*f.toNat + 64*g.toNat + 128*h.toNat + 256*k.toNat) % 512, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem word_bit : ∀ a b c d e f g h k : Bool, ∀ i j : I,
    bit (word a b c d e f g h k) i j = ![![a,b,c],![d,e,f],![g,h,k]] i j := by
  decide +kernel

private def encode (a : I → I → Bool) :=
  word (a 0 0) (a 0 1) (a 0 2) (a 1 0) (a 1 1) (a 1 2) (a 2 0) (a 2 1) (a 2 2)

private theorem encode_bit (a : I → I → Bool) (i j : I) : bit (encode a) i j = a i j := by
  rw [encode,word_bit]
  fin_cases i <;> fin_cases j <;> rfl

theorem exists_mask (a : I → I → Bool) : ∃ s : Mask, ∀ i j, bit s i j = a i j :=
  ⟨encode a,encode_bit a⟩

/-- Above the prescribed root height, either a rectangle or a full six-cycle has
all its ordinates of multiplicative height strictly greater than M. -/
theorem large_ordinate_cycle (d : ℤ) (hd : d≠0) (m : Model (d:ℚ)) (M : ℕ) (hm : 0<M)
    (r c : I) (large : (coefficient d)^27*M^36 < (m.roots r c).natAbs^6) :
    hasCycle (fun i j => decide (M < H (rowPacket m i j).2)) = true := by
  let low : I → I → Bool := fun i j => decide (H (rowPacket m i j).2 ≤ M)
  let s := encode low
  have em (i j : I) : bit s i j = low i j := encode_bit low i j
  have comp : (fun i j => !(bit s i j)) = (fun i j => decide (M < H (rowPacket m i j).2)) := by
    funext i j
    rw [em]
    by_cases h : H (rowPacket m i j).2 ≤ M
    · simp [low,h,not_lt.mpr h]
    · simp [low,h,lt_of_not_ge h]
  cases h : hasCycle (fun i j => !(bit s i j)) with
  | true => rwa [comp] at h
  | false =>
    have bound := cycle_free_cost s h
    have ok : usable s=true := decide_eq_true (by omega : total (costs s)<32)
    have estimate := four_position_height d hd m s M ok (fun i j hi =>
      of_decide_eq_true (by simpa only [em,low] using hi)) r c
    let C := coefficient d
    have cp : 0<C := by dsimp [C,coefficient]; omega
    have hb : 0<C*M := Nat.mul_pos cp hm
    have upper : C^9*(m.roots r c).natAbs^6 ≤ C^9*(C^27*M^36) := calc
      _ ≤ (C*M)^(2*total (costs s)) := estimate
      _ ≤ (C*M)^36 := Nat.pow_le_pow_right hb (by omega)
      _ = _ := by ring
    exact False.elim ((not_lt_of_ge upper) (Nat.mul_lt_mul_of_pos_left large (pow_pos cp 9)))


#print axioms table_eq
#print axioms costs_sound
#print axioms mask_census
#print axioms four_position_height
#print axioms cycle_free_cost
#print axioms exists_mask
#print axioms large_ordinate_cycle
end OMA.SemiMagicCubes.WholeSquareHeronFourPositions
