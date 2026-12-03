import WholeSquareUnitaryMordellLedger

/-! Six distinct unordered positive projective Heron packets. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronSixShapes

open WholeSquareUnitaryCubes
open WholeSquareUnitaryMordellLedger (transpose disc_transpose)

abbrev Index := Sum I I
abbrev Shape := Finset (I → ℚ)

def packet (m : Table) : Index → I → ℚ
  | .inl r => pairProduct m r
  | .inr c => pairProduct (transpose m) c

def signedHeron (p : I → ℚ) : ℚ :=
  2 * (∑ j, (p j)^6) - (∑ j, (p j)^3)^2

theorem signedHeron_formula (p : I → ℚ) :
    signedHeron p = -heron ((p 0)^3) ((p 1)^3) ((p 2)^3) := by
  simp [signedHeron, heron, Fin.sum_univ_three]
  ring

theorem signedHeron_perm (p : I → ℚ) (σ : Equiv.Perm I) :
    signedHeron (p ∘ σ) = signedHeron p := by
  simp only [signedHeron, Function.comp_apply,
    Equiv.sum_comp σ (fun j => (p j)^6), Equiv.sum_comp σ (fun j => (p j)^3)]

theorem signedHeron_scale (p : I → ℚ) (t : ℚ) :
    signedHeron (fun j => t * p j) = t^6 * signedHeron p := by
  simp [signedHeron, Fin.sum_univ_three]
  ring

private theorem product_cubes (v : Table) (r j : I) :
    pairProduct (cubes v) r j = (pairProduct v r j)^3 := by
  unfold pairProduct cubes
  ring

theorem packet_discriminant (v : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S)
    (a : Index) : signedHeron (packet v a) = -disc (cubes v) := by
  have row (m : Table) (hr : ∀ i, ∑ j, cubes m i j = S)
      (hc : ∀ j, ∑ i, cubes m i j = S) (r : I) :
      signedHeron (pairProduct m r) = -disc (cubes m) := by
    rw [signedHeron_formula, ← product_cubes, ← product_cubes, ← product_cubes]
    have h := common_discriminant (cubes m) S hr hc r 0
    change (pairProduct (cubes m) r 0 + pairProduct (cubes m) r 1 -
      pairProduct (cubes m) r 2)^2 + disc (cubes m) =
      4 * (pairProduct (cubes m) r 0 * pairProduct (cubes m) r 1) at h
    unfold heron
    linear_combination h
  cases a with
  | inl r => exact row v rows cols r
  | inr c =>
    change signedHeron (pairProduct (transpose v) c) = _
    rw [row (transpose v) cols rows c]
    exact congrArg Neg.neg (disc_transpose (cubes v) S rows cols)

private theorem perm_cases (σ : Equiv.Perm I) : (∃ i, σ i = i) ∨
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) := by
  decide +revert

private theorem shared_row (m : Table) (S : ℚ) (a b c : I)
    (hab : a ≠ b) (hbc : b ≠ c) (nz : ∀ i j, m i j ≠ 0)
    (distinct : Function.Injective (fun ij : I × I => m ij.1 ij.2))
    (row : ∑ j, m a j = S) (cols : ∀ j, m a j + m b j + m c j = S)
    (σ : Equiv.Perm I) (match' : ∀ j, m a j * m b j = m a (σ j) * m c (σ j)) :
    False := by
  rcases perm_cases σ with ⟨i, hi⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · have h := match' i
    rw [hi] at h
    have e : (b,i) = (c,i) := distinct (mul_left_cancel₀ (nz a i) h)
    exact hbc (congrArg Prod.fst e)
  · have e₀ := match' 0
    have e₁ := match' 1
    have e₂ := match' 2
    rw [h0] at e₀
    rw [h1] at e₁
    rw [h2] at e₂
    rw [Fin.sum_univ_three] at row
    have he : m a 0 * m b 0 = m a 0 * m a 1 := by
      linear_combination (e₀ - e₁ + e₂ + m a 0 * (cols 0-row) +
        m a 1 * (cols 1-row) - m a 2 * (cols 2-row))/2
    have e : (b,(0 : I)) = (a,1) := distinct (mul_left_cancel₀ (nz a 0) he)
    exact hab (congrArg Prod.fst e).symm
  · have e₀ := match' 0
    have e₁ := match' 1
    have e₂ := match' 2
    rw [h0] at e₀
    rw [h1] at e₁
    rw [h2] at e₂
    rw [Fin.sum_univ_three] at row
    have he : m a 0 * m b 0 = m a 0 * m a 2 := by
      linear_combination (e₀ + e₁ - e₂ + m a 0 * (cols 0-row) -
        m a 1 * (cols 1-row) + m a 2 * (cols 2-row))/2
    have e : (b,(0 : I)) = (a,2) := distinct (mul_left_cancel₀ (nz a 0) he)
    exact hab (congrArg Prod.fst e).symm

theorem row_no_match (m : Table) (S : ℚ) (nz : ∀ i j, m i j ≠ 0)
    (distinct : Function.Injective (fun ij : I × I => m ij.1 ij.2))
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (r s : I) (ne : r ≠ s) (σ : Equiv.Perm I)
    (match' : ∀ j, pairProduct m r j = pairProduct m s (σ j)) : False := by
  have shared (a b c : I) (hab : a ≠ b) (hbc : b ≠ c)
      (hp : ∀ j, m a j + m b j + m c j = S)
      (hm : ∀ j, m a j * m b j = m a (σ j) * m c (σ j)) : False :=
    shared_row m S a b c hab hbc nz distinct (rows a) hp σ hm
  fin_cases r <;> fin_cases s
  · exact ne rfl
  · apply shared 0 1 2 (by decide) (by decide)
    · simpa only [Fin.sum_univ_three] using cols
    · simpa [pairProduct, first, second] using match'
  · apply shared 1 0 2 (by decide) (by decide)
    · simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using cols
    · simpa [pairProduct, first, second, mul_comm] using match'
  · apply shared 0 2 1 (by decide) (by decide)
    · simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using cols
    · simpa [pairProduct, first, second] using match'
  · exact ne rfl
  · apply shared 2 0 1 (by decide) (by decide)
    · simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using cols
    · simpa [pairProduct, first, second, mul_comm] using match'
  · apply shared 1 2 0 (by decide) (by decide)
    · simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using cols
    · simpa [pairProduct, first, second, mul_comm] using match'
  · apply shared 2 1 0 (by decide) (by decide)
    · simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using cols
    · simpa [pairProduct, first, second, mul_comm] using match'
  · exact ne rfl

private theorem line_split (x : I → ℚ) (k : I) :
    (∑ j, x j) = x (first k) + x (second k) + x (third k) ∧
      (∏ j, x j) = x (first k) * x (second k) * x (third k) := by
  fin_cases k <;> simp [Fin.sum_univ_three, Fin.prod_univ_three, first, second, third] <;>
    constructor <;> ring

private theorem complement_product (m : Table) (r : I) :
    (∏ j, pairProduct m r j) * (∏ j, m (third r) j) = ∏ i, ∏ j, m i j := by
  simp only [pairProduct, Finset.prod_mul_distrib]
  exact (line_split (fun i => ∏ j, m i j) r).2.symm

theorem mixed_no_match (m : Table) (S : ℚ) (nz : ∀ i j, m i j ≠ 0)
    (distinct : Function.Injective (fun ij : I × I => m ij.1 ij.2))
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (r c : I) (σ : Equiv.Perm I)
    (match' : ∀ j, pairProduct m r j = pairProduct (transpose m) c (σ j)) : False := by
  have prod : (∏ j, pairProduct m r j) = ∏ j, pairProduct (transpose m) c j :=
    calc
      _ = ∏ j, pairProduct (transpose m) c (σ j) :=
        Finset.prod_congr rfl (fun j _ => match' j)
      _ = _ := Equiv.prod_comp σ _
  have e := complement_product m r
  have f := complement_product (transpose m) c
  rw [prod] at e
  have comm : (∏ i, ∏ j, transpose m i j) = ∏ i, ∏ j, m i j := by
    unfold transpose
    rw [Finset.prod_comm]
  have lineprod : (∏ j, m (third r) j) = ∏ i, m i (third c) := by
    apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun j _ =>
      mul_ne_zero (nz j _) (nz j _)))
    exact e.trans (comm.symm.trans f.symm)
  let a := m (third r) (first c)
  let b := m (third r) (second c)
  let u := m (first r) (third c)
  let v := m (second r) (third c)
  have rp := line_split (m (third r)) c
  have cp := line_split (fun i => m i (third c)) r
  have hs : a + b = u + v := add_right_cancel
    (rp.1.symm.trans ((rows _).trans ((cols _).symm.trans cp.1)))
  have hp : a * b = u * v := mul_right_cancel₀ (nz _ _)
    (rp.2.symm.trans (lineprod.trans cp.2))
  have hz : (a-u)*(a-v)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp hz with h | h
  · have e : (third r, first c) = (first r, third c) := distinct (sub_eq_zero.mp h)
    exact (show first c ≠ third c by fin_cases c <;> decide) (congrArg Prod.snd e)
  · have e : (third r, first c) = (second r, third c) := distinct (sub_eq_zero.mp h)
    exact (show first c ≠ third c by fin_cases c <;> decide) (congrArg Prod.snd e)

private theorem transpose_distinct (m : Table)
    (distinct : Function.Injective (fun ij : I × I => m ij.1 ij.2)) :
    Function.Injective (fun ij : I × I => transpose m ij.1 ij.2) := by
  intro u v e
  exact (Equiv.prodComm I I).injective (distinct e)

theorem packet_no_match (m : Table) (S : ℚ) (nz : ∀ i j, m i j ≠ 0)
    (distinct : Function.Injective (fun ij : I × I => m ij.1 ij.2))
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (a b : Index) (σ : Equiv.Perm I)
    (match' : ∀ j, packet m a j = packet m b (σ j)) : a = b := by
  cases a with
  | inl r =>
    cases b with
    | inl s =>
      by_cases rs : r = s
      · rw [rs]
      · exact (row_no_match m S nz distinct rows cols r s rs σ match').elim
    | inr c => exact (mixed_no_match m S nz distinct rows cols r c σ match').elim
  | inr c =>
    cases b with
    | inl r =>
      apply (mixed_no_match m S nz distinct rows cols r c σ.symm _).elim
      intro j
      simpa only [Equiv.apply_symm_apply, packet] using (match' (σ.symm j)).symm
    | inr s =>
      by_cases cs : c = s
      · rw [cs]
      · exact (row_no_match (transpose m) S (fun i j => nz j i)
          (transpose_distinct m distinct) cols rows c s cs σ match').elim

noncomputable def shape (p : I → ℚ) : Shape := by
  classical
  exact Finset.univ.image (fun σ : Equiv.Perm I => fun j => p (σ j) / ∑ k, p k)

private theorem positive_sum (p : I → ℚ) (pos : ∀ j, 0 < p j) : 0 < ∑ j, p j := by
  rw [Fin.sum_univ_three]
  exact add_pos (add_pos (pos _) (pos _)) (pos _)

theorem shape_match (p q : I → ℚ) (posp : ∀ j, 0 < p j) (posq : ∀ j, 0 < q j)
    (e : shape p = shape q) : ∃ t : ℚ, 0 < t ∧ ∃ σ : Equiv.Perm I,
      ∀ j, p j = t * q (σ j) := by
  classical
  have h : (fun j => p j / ∑ k, p k) ∈ shape p :=
    Finset.mem_image.mpr ⟨Equiv.refl _, Finset.mem_univ _, rfl⟩
  rw [e] at h
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp h
  have hp := positive_sum p posp
  have hq := positive_sum q posq
  refine ⟨(∑ k, p k) / ∑ k, q k, div_pos hp hq, σ, ?_⟩
  intro j
  have hj : q (σ j) / (∑ k, q k) = p j / (∑ k, p k) := congrFun hσ j
  have hx := (div_eq_div_iff hq.ne' hp.ne').mp hj
  rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
  simpa only [mul_comm (q (σ j))] using hx.symm

theorem shape_scale (p : I → ℚ) (t : ℚ) (nz : t ≠ 0) :
    shape (fun j => t * p j) = shape p := by
  classical
  unfold shape
  congr 1
  funext σ j
  rw [← Finset.mul_sum, mul_div_mul_left _ _ nz]

theorem shape_perm (p : I → ℚ) (σ : Equiv.Perm I) : shape (p ∘ σ) = shape p := by
  classical
  unfold shape
  apply Finset.ext
  intro f
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Equiv.sum_comp σ p]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.trans σ, by simpa only [Equiv.trans_apply] using hτ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.trans σ.symm, by simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using hτ⟩

theorem shape_eq_iff (p q : I → ℚ) (posp : ∀ j, 0 < p j) (posq : ∀ j, 0 < q j) :
    shape p = shape q ↔ ∃ t : ℚ, 0 < t ∧ ∃ σ : Equiv.Perm I, ∀ j, p j = t * q (σ j) := by
  refine ⟨shape_match p q posp posq, ?_⟩
  rintro ⟨t, ht, σ, h⟩
  rw [show p = (fun j => t * (q ∘ σ) j) from funext h, shape_scale _ _ ht.ne', shape_perm]

private theorem packet_pos (v : Table) (pos : ∀ i j, 0 < v i j)
    (a : Index) (j : I) : 0 < packet v a j := by
  cases a <;> exact mul_pos (pos _ _) (pos _ _)

theorem shape_injective (v : Table) (S : ℚ) (pos : ∀ i j, 0 < v i j)
    (distinct : Function.Injective (fun ij : I × I => v ij.1 ij.2))
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S) :
    Function.Injective (fun a => shape (packet v a)) := by
  intro a b eq
  obtain ⟨t, ht, σ, hm⟩ := shape_match _ _ (packet_pos v pos a) (packet_pos v pos b) eq
  have hfun : packet v a = fun j => t * (packet v b ∘ σ) j := funext hm
  have hd := congrArg signedHeron hfun
  rw [signedHeron_scale, signedHeron_perm, packet_discriminant v S rows cols a,
    packet_discriminant v S rows cols b] at hd
  have d0 := disc_ne_zero v (fun i j => (pos i j).ne')
  have ht6 : t^6 = 1 := mul_right_cancel₀ (neg_ne_zero.mpr d0)
    (by simpa only [one_mul] using hd.symm)
  have ht1 : t = 1 := by
    have hf : (t-1)*(t^5+t^4+t^3+t^2+t+1)=0 := by linear_combination ht6
    have hn : 0 < t^5+t^4+t^3+t^2+t+1 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn.ne')
  have match' (j : I) : packet v a j = packet v b (σ j) := by simpa [ht1] using hm j
  have cube_packet (k : Index) (j : I) : packet (cubes v) k j = (packet v k j)^3 := by
    cases k with
    | inl r => exact product_cubes v r j
    | inr c => exact product_cubes (transpose v) c j
  have distinct_cubes : Function.Injective (fun ij : I × I => cubes v ij.1 ij.2) := by
    intro i j e
    apply distinct
    change (v i.1 i.2)^3 = (v j.1 j.2)^3 at e
    have f : (v i.1 i.2-v j.1 j.2) *
        ((v i.1 i.2)^2 + v i.1 i.2*v j.1 j.2 + (v j.1 j.2)^2) = 0 := by
      linear_combination e
    have p : 0 < (v i.1 i.2)^2 + v i.1 i.2*v j.1 j.2 + (v j.1 j.2)^2 :=
      add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (pos _ _) (pos _ _)))
        (sq_nonneg _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right p.ne')
  apply packet_no_match (cubes v) S (fun i j => pow_ne_zero 3 (pos i j).ne')
    distinct_cubes rows cols a b σ
  intro j
  rw [cube_packet, cube_packet, match' j]

theorem packet_shapes_card (v : Table) (S : ℚ) (pos : ∀ i j, 0 < v i j)
    (distinct : Function.Injective (fun ij : I × I => v ij.1 ij.2))
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S) :
    (Finset.univ.map ⟨fun a => shape (packet v a), shape_injective v S pos distinct rows cols⟩).card =
      6 := by
  rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]

theorem class_menu_ge_six (v : Table) (S d t : ℚ) (ht : 0 < t)
    (pos : ∀ i j, 0 < v i j)
    (distinct : Function.Injective (fun ij : I × I => v ij.1 ij.2))
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S)
    (twist : -disc (cubes v) = d*t^6) (menu : Finset Shape)
    (cover : ∀ p : I → ℚ, (∀ j, 0 < p j) → signedHeron p = d → shape p ∈ menu) :
    6 ≤ menu.card := by
  let encode (a : Index) : ↥menu := ⟨shape (packet v a), by
    let p : I → ℚ := fun j => t⁻¹ * packet v a j
    have hd : signedHeron p = d := by
      change signedHeron (fun j => t⁻¹ * packet v a j) = d
      rw [signedHeron_scale, packet_discriminant v S rows cols a, twist]
      field_simp [ht.ne']
    have h := cover p (fun j => mul_pos (inv_pos.mpr ht) (packet_pos v pos a j)) hd
    rwa [show shape p = shape (packet v a) from shape_scale _ _ (inv_ne_zero ht.ne')] at h⟩
  have he : Function.Injective encode := fun a b e =>
    shape_injective v S pos distinct rows cols (congrArg Subtype.val e)
  have h := Nat.card_le_card_of_injective encode he
  simpa only [Nat.card_sum, Nat.card_fin, Nat.card_eq_finsetCard] using h

#print axioms packet_discriminant
#print axioms row_no_match
#print axioms mixed_no_match
#print axioms packet_no_match
#print axioms shape_eq_iff
#print axioms shape_injective
#print axioms packet_shapes_card
#print axioms class_menu_ge_six

end OMA.SemiMagicCubes.WholeSquareHeronSixShapes
