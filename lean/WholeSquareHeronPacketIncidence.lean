import WholeSquareHeronTwoPackets
import WholeSquareRarityEulerDensity

/-! The two-axis incidence of the six Heron packets. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPacketIncidence

open scoped BigOperators
open WholeSquareUnitaryCubes
open WholeSquareUnitaryScale (rationalRoots)
open WholeSquareHeronFixedTwist (Model Packet rowPacket colPacket)
open WholeSquareHeronTwoPackets (initialBlock marksFromBlock marks_from_block
  two_packets_injective)
open WholeSquareHeronGlobalMenu (decode decode_packets)

def trace {K : Type*} [CommRing K] (x y z : K) := x*y+x*z+y*z

theorem third_ordinate {K : Type*} [Field K] {B x y z : K}
    (h : trace x y z = -B) (nz : x+y ≠ 0) : z = -(B+x*y)/(x+y) := by
  apply (eq_div_iff nz).mpr
  unfold trace at h
  linear_combination h

theorem two_shared_entries {K : Type*} [Field K] {B x y z z' : K}
    (h : trace x y z = -B) (h' : trace x y z' = -B) (nz : x+y ≠ 0) : z = z' :=
  (third_ordinate h nz).trans (third_ordinate h' nz).symm

/-- Additive cell indices of the omitted original row and column. -/
def addRow (r c : I) : I :=
  (![![1,0,2],![0,2,1],![2,1,0]] : I → I → I) r c

def addCol (r c : I) : I :=
  (![![0,1,2],![2,0,1],![1,2,0]] : I → I → I) r c

private def originalRow (i j : I) : I :=
  (![![0,2,1],![2,1,0],![1,0,2]] : I → I → I) i j

private def addValue (V : Table) (i j : I) : ℚ :=
  V (originalRow i j) (addCol i j)

private def P (V : Table) (i : I) := addValue V i 0
private def Q (V : Table) (j : I) := addValue V 0 0-addValue V 0 j

private def e2 (f : I → ℚ) : ℚ := f 0*f 1+f 0*f 2+f 1*f 2

private def pencilRow (V : Table) (S : ℚ) (i : I) :=
  4*(2*S*P V i-(e2 (P V)-e2 (Q V)))

private def pencilCol (V : Table) (S : ℚ) (j : I) :=
  4*(2*S*Q V j-(e2 (P V)-e2 (Q V)))

/-- The signed Heron pencil identity in the exact packet indices. -/
theorem signed_packet_bridge (V : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, V i j = S) (cols : ∀ j, ∑ i, V i j = S) (r c : I) :
    let Y := pencilRow V S (addRow r c)
    let T := pencilCol V S (addCol r c)
    (4*traceTerm V r c)*(Y-T) = -16*disc V-Y*T := by
  rw [chart_of_sums V S rows cols]
  fin_cases r <;> fin_cases c <;>
    simp [pencilRow,pencilCol,P,Q,e2,addValue,originalRow,addRow,addCol,
      traceTerm,disc,heron,pairProduct,first,second,third,chart] <;> ring

theorem off_axis_alignment :
    ∀ r c r' c' : I, r ≠ r' → c ≠ c' →
      addRow r c = addRow r' c' ∨ addCol r c = addCol r' c' := by
  decide +kernel

theorem pencil_slice_distinct {B w y t t' : ℚ}
    (h : w*(y-t) = B-y*t) (h' : w*(y-t') = B-y*t')
    (curve : w^2 ≠ B) : t = t' := by
  have prod : (t-t')*(y-w)=0 := by linear_combination h-h'
  rcases mul_eq_zero.mp prod with a | b
  · exact sub_eq_zero.mp a
  · have eq := sub_eq_zero.mp b
    rw [eq] at h
    exact (curve (by linear_combination h)).elim

theorem pencil_slice_distinct' {B w y y' t : ℚ}
    (h : w*(y-t) = B-y*t) (h' : w*(y'-t) = B-y'*t)
    (curve : w^2 ≠ B) : y = y' := by
  have prod : (y-y')*(w+t)=0 := by linear_combination h-h'
  rcases mul_eq_zero.mp prod with a | b
  · exact sub_eq_zero.mp a
  · have eq : w = -t := by linear_combination b
    rw [eq] at h
    exact (curve (by rw [eq]; linear_combination h)).elim

private theorem p_injective (V : Table)
    (inj : Function.Injective (fun ij : I × I => V ij.1 ij.2)) :
    Function.Injective (P V) := by
  intro i j h
  obtain ⟨eq,_⟩ := Prod.ext_iff.mp
    (inj (a₁ := (originalRow i 0,addCol i 0)) (a₂ := (originalRow j 0,addCol j 0)) h)
  fin_cases i <;> fin_cases j <;> simp [originalRow] at eq ⊢

private theorem q_injective (V : Table)
    (inj : Function.Injective (fun ij : I × I => V ij.1 ij.2)) :
    Function.Injective (Q V) := by
  intro i j h
  have h' : addValue V 0 i = addValue V 0 j := by unfold Q at h; linarith
  obtain ⟨_,eq⟩ := Prod.ext_iff.mp
    (inj (a₁ := (originalRow 0 i,addCol 0 i)) (a₂ := (originalRow 0 j,addCol 0 j)) h')
  fin_cases i <;> fin_cases j <;> simp [addCol] at eq ⊢

/-- Across different row-pair packets and different column-pair packets,
actual ordinates cannot repeat. -/
theorem physical_off_axis_distinct (V : Table) (S : ℚ) (sp : 0 < S)
    (pos : ∀ i j, 0 < V i j)
    (rows : ∀ i, ∑ j, V i j = S) (cols : ∀ j, ∑ i, V i j = S)
    (inj : Function.Injective (fun ij : I × I => V ij.1 ij.2))
    {r c r' c' : I} (rr : r ≠ r') (cc : c ≠ c') :
    traceTerm V r c ≠ traceTerm V r' c' := by
  intro eq
  have rect : 0 < rectangle V r c := by
    unfold rectangle pairProduct
    exact mul_pos (mul_pos (pos _ _) (pos _ _)) (mul_pos (pos _ _) (pos _ _))
  have curve : (4*traceTerm V r c)^2 ≠ -16*disc V := by
    intro z
    have e := common_discriminant V S rows cols r c
    nlinarith only [rect,z,e]
  have py : Function.Injective (pencilRow V S) := by
    intro i j h
    apply p_injective V inj
    have h' : 8*S*(P V i-P V j)=0 := by unfold pencilRow at h; linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
  have qt : Function.Injective (pencilCol V S) := by
    intro i j h
    apply q_injective V inj
    have h' : 8*S*(Q V i-Q V j)=0 := by unfold pencilCol at h; linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
  have unsupported : ¬ (addRow r c = addRow r' c' ∧ addCol r c = addCol r' c') := by
    have h : ∀ a b x y : I, a≠x → b≠y →
      ¬ (addRow a b = addRow x y ∧ addCol a b = addCol x y) := by decide +kernel
    exact h r c r' c' rr cc
  have a := signed_packet_bridge V S rows cols r c
  have b := signed_packet_bridge V S rows cols r' c'
  dsimp only at a b
  rw [← eq] at b
  rcases off_axis_alignment r c r' c' rr cc with h | h
  · rw [← h] at b
    exact unsupported ⟨h,qt (pencil_slice_distinct a b curve)⟩
  · rw [← h] at b
    exact unsupported ⟨py (pencil_slice_distinct' a b curve),h⟩

theorem cross_intersection {K : Type*} {V : I → I → K}
    (off : ∀ r c r' c', r ≠ r' → c ≠ c' → V r c ≠ V r' c')
    {r c k l : I} (shared : V r k = V l c) : V r k = V r c := by
  by_cases hk : k=c
  · simp [hk]
  · have hl : r=l := by
      by_contra n
      exact off r k l c n hk shared
    simpa [← hl] using shared

/-- Extra copies of the crossing ordinate cannot occur in both packets. -/
theorem cross_no_double_overlap {K : Type*} {V : I → I → K}
    (off : ∀ r c r' c', r ≠ r' → c ≠ c' → V r c ≠ V r' c')
    {r c k l : I} (hk : k ≠ c) (hl : l ≠ r)
    (row_repeat : V r k = V r c) (col_repeat : V l c = V r c) : False :=
  off r k l c (Ne.symm hl) hk (row_repeat.trans col_repeat.symm)

/-- An ordinate class meeting two slots on a row is supported on that row. -/
theorem row_support_of_repeat {K : Type*} {V : I → I → K}
    (off : ∀ r c r' c', r ≠ r' → c ≠ c' → V r c ≠ V r' c')
    {r c k l j : I} (hk : c ≠ k) (repeated : V r c = V r k)
    (shared : V l j = V r c) : l = r := by
  by_contra hl
  by_cases hj : j = c
  · exact off l j r k hl (hj ▸ hk) (shared.trans repeated)
  · exact off l j r c hl hj shared

private theorem reduced_off_axis {d : ℚ} (m : Model d)
    (distinct : Function.Injective (fun ij : I × I => cubes (rationalRoots m.roots) ij.1 ij.2))
    {r c s t : I} (hr : r ≠ s) (hc : c ≠ t) : (rowPacket m r c).2 ≠ (rowPacket m s t).2 := by
  let V := cubes (rationalRoots m.roots)
  obtain ⟨S, rows, cols⟩ := m.common
  have vp (i j : I) : 0 < V i j := by
    change 0 < (rationalRoots m.roots i j)^3
    have h : 0 < rationalRoots m.roots i j := by
      unfold rationalRoots
      exact_mod_cast m.positive i j
    positivity
  have sp : 0 < S := by
    rw [← rows 0, Fin.sum_univ_three]
    exact add_pos (add_pos (vp 0 0) (vp 0 1)) (vp 0 2)
  have scale_pos : 0 < (m.scale : ℚ) := by exact_mod_cast m.scale_pos
  intro h
  change 4 * traceTerm V r c / (m.scale : ℚ)^3 =
    4 * traceTerm V s t / (m.scale : ℚ)^3 at h
  exact physical_off_axis_distinct V S sp vp rows cols distinct hr hc (by
    field_simp [scale_pos.ne'] at h
    linarith)

/-- The unordered ordinate packet, including its multiplicities. -/
def bag (p : Packet) : Multiset ℚ := List.ofFn (fun c => (p c).2)

def sixBags (A : I → Packet) : I ⊕ I → Multiset ℚ
  | .inl r => bag (A r)
  | .inr c => bag (fun r => A r c)

/-- Reconstruct the array from the first two ordered row packets. -/
def fromPair (d : ℚ) (p q : Packet) : I → Packet :=
  marksFromBlock d ![![(p 0).2, (p 1).2], ![(q 0).2, (q 1).2]]

theorem from_pair_model {d : ℚ} (m : Model d) :
    fromPair d (rowPacket m 0) (rowPacket m 1) = rowPacket m := by
  have block : (![![(rowPacket m 0 0).2, (rowPacket m 0 1).2],
    ![(rowPacket m 1 0).2, (rowPacket m 1 1).2]] : Fin 2 → Fin 2 → ℚ) = initialBlock m := by
    funext r c
    fin_cases r <;> fin_cases c <;> rfl
  unfold fromPair
  rw [block, marks_from_block m]

def PairConditions (F : Finset Packet) (A : I → Packet) : Prop :=
  (∀ r, A r ∈ F) ∧ (∀ c, (fun r => A r c) ∈ F) ∧
  Function.Injective (sixBags A) ∧
  (∀ r c s t, r ≠ s → c ≠ t → (A r c).2 ≠ (A s t).2)

instance (F : Finset Packet) (A : I → Packet) : Decidable (PairConditions F A) := by
  unfold PairConditions Function.Injective
  infer_instance

/-- A finite catalogue filter using all six occupied packet vertices and the
necessary off-axis incidence. The labels of the two supplied rows are fixed. -/
def compatiblePairs (d : ℚ) (F : Finset Packet) : Finset (Packet × Packet) := by
  let valid (pq : Packet × Packet) : Prop :=
    let A := fromPair d pq.1 pq.2
    A 0 = pq.1 ∧ A 1 = pq.2 ∧ PairConditions F A
  letI : DecidablePred valid := fun _ => by unfold valid; infer_instance
  exact F.offDiag.filter valid

abbrev DistinctModel (d : ℚ) := {m : Model d //
  Function.Injective (fun ij : I × I => cubes (rationalRoots m.roots) ij.1 ij.2)}

theorem model_pair_mem {d : ℚ} (F : Finset Packet) (m : DistinctModel d)
    (row_cover : ∀ r, rowPacket m.val r ∈ F)
    (col_cover : ∀ c, colPacket m.val c ∈ F)
    (shapes : Function.Injective (sixBags (rowPacket m.val))) :
    (rowPacket m.val 0,rowPacket m.val 1) ∈ compatiblePairs d F := by
  have ne : rowPacket m.val 0 ≠ rowPacket m.val 1 := by
    intro h
    have eq := shapes (a₁ := Sum.inl 0) (a₂ := Sum.inl 1) (congrArg bag h)
    cases eq
  have source : (rowPacket m.val 0,rowPacket m.val 1) ∈ F.offDiag :=
    Finset.mem_offDiag.mpr ⟨row_cover 0, row_cover 1, ne⟩
  unfold compatiblePairs
  refine Finset.mem_filter.mpr ⟨source, ?_⟩
  dsimp only
  rw [from_pair_model m.val]
  exact ⟨rfl, rfl, row_cover, col_cover, shapes, fun _ _ _ _ => reduced_off_axis m.val m.property⟩

/-- Only catalogue pairs that extend to the full prescribed incidence can
support a labelled primitive grid with distinct roots and packet shapes. -/
theorem compatible_catalogue (d : ℚ) (F : Finset Packet)
    (row_cover : ∀ (m : DistinctModel d) r, rowPacket m.val r ∈ F)
    (col_cover : ∀ (m : DistinctModel d) c, colPacket m.val c ∈ F)
    (shapes : ∀ m : DistinctModel d, Function.Injective (sixBags (rowPacket m.val))) :
    Finite (DistinctModel d) ∧ Nat.card (DistinctModel d) ≤ (compatiblePairs d F).card := by
  let encode (m : DistinctModel d) : ↥(compatiblePairs d F) :=
    ⟨(rowPacket m.val 0,rowPacket m.val 1),model_pair_mem F m (row_cover m) (col_cover m) (shapes m)⟩
  have inj : Function.Injective encode := fun _ _ e => Subtype.val_injective
    (two_packets_injective d (show (0 : I) ≠ 1 by decide) (congrArg Subtype.val e))
  exact ⟨Finite.of_injective encode inj,
    (Nat.card_le_card_of_injective encode inj).trans_eq (Nat.card_eq_finsetCard _)⟩

theorem compatible_le_off_diagonal (d : ℚ) (F : Finset Packet) :
    (compatiblePairs d F).card ≤ F.card * (F.card - 1) := by
  unfold compatiblePairs
  calc
    _ ≤ F.offDiag.card := Finset.card_filter_le _ _
    _ = _ := by rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

private def pairHeight (d : ℚ) (pq : Packet × Packet) : ℕ :=
  (Finset.univ : Finset (I × I)).sup (fun ij => (decode (fromPair d pq.1 pq.2) ij.1 ij.2).natAbs)

def compatibleHeight (d : ℚ) (F : Finset Packet) : ℕ :=
  (compatiblePairs d F).sup (pairHeight d)

/-- A supplied covering catalogue gives an explicit root-height bound from
just the retained compatibility pairs. -/
theorem compatible_height {d : ℚ} (F : Finset Packet) (m : DistinctModel d)
    (row_cover : ∀ r, rowPacket m.val r ∈ F)
    (col_cover : ∀ c, colPacket m.val c ∈ F)
    (shapes : Function.Injective (sixBags (rowPacket m.val))) (i j : I) :
    (m.val.roots i j).natAbs ≤ compatibleHeight d F := by
  let pq := (rowPacket m.val 0,rowPacket m.val 1)
  have decoded : decode (fromPair d pq.1 pq.2) = m.val.roots :=
    (congrArg decode (from_pair_model m.val)).trans (decode_packets m.val)
  let cellHeight (ij : I × I) := (decode (fromPair d pq.1 pq.2) ij.1 ij.2).natAbs
  have cellBound : cellHeight (i,j) ≤ (Finset.univ : Finset (I × I)).sup cellHeight :=
    Finset.le_sup (f := cellHeight) (Finset.mem_univ (i,j))
  have pairBound : pairHeight d pq ≤ compatibleHeight d F :=
    Finset.le_sup (f := pairHeight d) (model_pair_mem F m row_cover col_cover shapes)
  have bound : cellHeight (i,j) ≤ compatibleHeight d F := cellBound.trans pairBound
  change (decode (fromPair d pq.1 pq.2) i j).natAbs ≤ _ at bound
  rwa [decoded] at bound

/-- At positive twist a physical packet has exactly one negative ordinate. -/
theorem one_negative_ordinate {B : ℚ} (bp : 0 < B) (a : I → ℚ)
    (eq : trace (a 0) (a 1) (a 2) = -B)
    (pos : ∀ i j, i ≠ j → 0 < a i + a j) : ∃! i, a i < 0 := by
  have atLeast : ∃ i, a i < 0 := by
    by_contra! h
    unfold trace at eq
    linarith only [bp, eq, mul_nonneg (h 0) (h 1), mul_nonneg (h 0) (h 2),
      mul_nonneg (h 1) (h 2)]
  obtain ⟨i, hi⟩ := atLeast
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra ne
  linarith only [hi, hj, pos j i ne]

/-- The negative edges of the six packets form a perfect matching. -/
theorem negative_matching {B : ℚ} (bp : 0 < B) (A : I → I → ℚ)
    (rows : ∀ i, trace (A i 0) (A i 1) (A i 2) = -B)
    (cols : ∀ j, trace (A 0 j) (A 1 j) (A 2 j) = -B)
    (row_pos : ∀ i j k, j ≠ k → 0 < A i j + A i k)
    (col_pos : ∀ j i k, i ≠ k → 0 < A i j + A k j) :
    ∃ σ : Equiv.Perm I, ∀ i j, A i j < 0 ↔ j = σ i := by
  classical
  have R i := one_negative_ordinate bp (A i) (rows i) (row_pos i)
  have C j := one_negative_ordinate bp (fun i => A i j) (cols j) (col_pos j)
  let f i := (R i).choose
  have sign i : A i (f i) < 0 := (R i).choose_spec.1
  have inj : Function.Injective f := by
    intro i k e
    have h := (C (f i)).choose_spec.2
    exact (h i (sign i)).trans (h k (e ▸ sign k)).symm
  let σ := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  exact ⟨σ, fun i j => ⟨(R i).choose_spec.2 j, fun e => e.symm ▸ sign i⟩⟩

/-- At the line crossing opposite a double mark, that mark cannot be
strictly below both other entries when the two lines have equal trace. -/
theorem double_not_below_both {B a b c e : ℚ} (p : 0 < b+a)
    (ac : a < c) (ae : a < e) (h : trace a a b = -B) (h' : trace b c e = -B) : False := by
  have p' : 0 < b+c := by linarith
  have lt := (mul_lt_mul_of_pos_right (show b+a < b+c by linarith) p).trans
    (mul_lt_mul_of_pos_left (show b+a < b+e by linarith) p')
  unfold trace at h h'
  nlinarith only [lt,h,h']

/-- The four-double pattern leads to a forbidden cycle of the
decreasing third-entry function on repeated positive ordinates. -/
theorem no_four_double_cycle {a b c d B : ℚ} (a0 : 0 < a) (b0 : 0 < b)
    (c0 : 0 < c) (d0 : 0 < d) (ac : a ≠ c)
    (ab : trace a a b = -B) (bc : trace b b c = -B)
    (cd : trace c c d = -B) (da : trace d d a = -B) : False := by
  have down {x y u v : ℚ} (x0 : 0 < x) (v0 : 0 < v)
      (xy : x < y) (hu : trace x x u = -B) (hv : trace y y v = -B) : v < u := by
    have n : x^2 < y^2 := pow_lt_pow_left₀ xy x0.le (by decide : (2:ℕ)≠0)
    by_contra! contra
    have m := (mul_le_mul_of_nonneg_left contra x0.le).trans
      (mul_le_mul_of_nonneg_right xy.le v0.le)
    unfold trace at hu hv
    nlinarith only [n,m,hu,hv]
  rcases lt_or_gt_of_ne ac with h | h
  · have db := down a0 d0 h ab cd
    exact (not_lt_of_ge h.le) (down d0 c0 db da bc)
  · have bd := down c0 b0 h cd ab
    exact (not_lt_of_ge h.le) (down b0 a0 bd bc da)

theorem full_repeat_twist {a b c d : ℚ} (a0 : 0 < a)
    (same : a^3+b^3-c^3=a^3+c^3-b^3 ∧ a^3+b^3-c^3=b^3+c^3-a^3)
    (disc : d=(a^3+b^3-c^3)^2-4*a^3*b^3) :
    ∃ t : ℚ, 0 < t ∧ d=(-3)*t^6 := by
  have e : b^3=a^3 := by linarith only [same.1,same.2]
  have f : c^3=a^3 := by linarith only [same.1,same.2]
  refine ⟨a,a0,?_⟩
  rw [disc,e,f]
  ring

theorem triple_row_no_other_vertical_double {B a x : ℚ}
    (a0 : 0 < a) (pair : 0 < a+x)
    (first : trace a a a = -B) (second : trace a x x = -B) :
    x = a := by
  have f : (x-a)*(x+3*a)=0 := by unfold trace at first second; linear_combination second-first
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (by linarith))

private def unrotate (V : Table) (r c : I) : ℚ :=
  V (addRow (third r) (third c)) (addCol (third r) (third c))

private def realControl (n : ℚ) : Table :=
  unrotate (fun i j => (i.val:ℚ)+1+(j.val:ℚ)*n)

private def coefficients (r c : I) : ℚ × ℚ × ℚ :=
  (![![(-2,0,-1),(2,2,-1),(2,4,-1)],![(-2,0,5),(2,4,5),(2,8,5)],
      ![(-2,0,7),(2,6,7),(2,12,7)]] : I → I → ℚ × ℚ × ℚ)
    (addRow r c) (addCol r c)

theorem real_control_polynomials (n : ℚ) (r c : I) :
    traceTerm (realControl n) r c =
      (coefficients r c).1*n^2+(coefficients r c).2.1*n+(coefficients r c).2.2 := by
  fin_cases r <;> fin_cases c <;>
    simp [realControl,unrotate,coefficients,addRow,addCol,
      traceTerm,pairProduct,first,second,third] <;> ring

theorem different_control_polynomials :
    Function.Injective (fun rc : I × I => coefficients rc.1 rc.2) := by
  decide +kernel

theorem real_control_discriminant (n : ℚ) :
    -disc (realControl n) = 4*n^4-44*n^2-72*n-23 := by
  simp [disc,heron,realControl,unrotate,addRow,addCol,pairProduct,first,second,third]
  ring

/-- Leading coefficients on the already certified Euler branch. Checking
this one homogeneous vector separates the nine ordinate polynomials. -/
theorem euler_leading_ordinates_injective :
    Function.Injective (fun rc : I × I =>
      traceTerm (unrotate (WholeSquareRarityEulerDensity.values 1 0)) rc.1 rc.2) := by
  decide +kernel

theorem euler_leading_discriminant :
    disc (unrotate (WholeSquareRarityEulerDensity.values 1 0)) ≠ 0 := by
  decide +kernel

#print axioms third_ordinate
#print axioms two_shared_entries
#print axioms signed_packet_bridge
#print axioms off_axis_alignment
#print axioms physical_off_axis_distinct
#print axioms cross_intersection
#print axioms cross_no_double_overlap
#print axioms row_support_of_repeat
#print axioms reduced_off_axis
#print axioms from_pair_model
#print axioms model_pair_mem
#print axioms compatible_catalogue
#print axioms compatible_le_off_diagonal
#print axioms compatible_height
#print axioms one_negative_ordinate
#print axioms negative_matching
#print axioms double_not_below_both
#print axioms no_four_double_cycle
#print axioms full_repeat_twist
#print axioms triple_row_no_other_vertical_double
#print axioms real_control_polynomials
#print axioms different_control_polynomials
#print axioms real_control_discriminant
#print axioms euler_leading_ordinates_injective
#print axioms euler_leading_discriminant

end OMA.SemiMagicCubes.WholeSquareHeronPacketIncidence
