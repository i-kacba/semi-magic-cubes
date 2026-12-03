import RowLabelDenominatorsHeight

/-! Counting positive starts whose row has a label with its reduced denominator
in a prescribed collection of cubes. Prime factors outside that label are arbitrary. -/

namespace OMA.SemiMagicCubes.RowFractionalLabels

open RowLabelDenominators RowThreeSplitFiniteness

/-- At least one of the four reduced label denominators is q³ for some q in S. -/
def starts (H K : ℕ) (S : Finset ℕ) : Set ℚ :=
  {s | ∃ r : Row, r.H = H ∧ r.K = K ∧ s = ((r.a:ℚ)/r.w)^3 ∧ ∃ i, r.rootDen i ∈ S}

private def numerators (m d : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (1 + m*d)).filter (fun n => d.Coprime n)

private theorem num_card (m d : ℕ) : (numerators m d).card ≤ m*d.totient := by
  induction m with
  | zero => simp [numerators]
  | succ m ih =>
    let k := 1 + m*d
    have split : Finset.Ico 1 (k+d) = Finset.Ico 1 k ∪ Finset.Ico k (k+d) :=
      (Finset.Ico_union_Ico_eq_Ico (by dsimp [k]; omega) (by omega)).symm
    simp only [numerators, Nat.succ_mul, ← Nat.add_assoc] at ih ⊢
    rw [split, Finset.filter_union]
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add ih (Nat.filter_coprime_Ico_eq_totient d k).le

/-- For fixed gaps, each positive reduced numerator indexes at most one start
for a given label form and denominator. -/
theorem finite_starts (H K : ℕ) (S : Finset ℕ) :
    (starts H K S).Finite ∧ (starts H K S).ncard ≤ 24*K * ∑ q ∈ S, (q^3).totient := by
  classical
  let pick (i : Fin 4) (q n : ℕ) :=
    if h : ∃ s, onLine H K ((n:ℚ)/q^3) i s then h.choose else 0
  let candidates (q : ℕ) : Finset ℚ :=
    ((Finset.univ : Finset (Fin 4)) ×ˢ numerators (6*K) (q^3)).image
      (fun j => pick j.1 q j.2)
  have size (q : ℕ) : (candidates q).card ≤ 24*K*(q^3).totient := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ 4*((6*K)*(q^3).totient) := Nat.mul_le_mul_left 4 (num_card (6*K) (q^3))
      _ = _ := by ring
  have sub : starts H K S ⊆ (S.biUnion candidates : Finset ℚ) := by
    rintro s ⟨r,hH,hK,rfl,i,mem⟩
    let q := r.rootDen i
    let x := r.label i
    let n := x.num.natAbs
    have xp : 0 < x := r.label_pos i
    have np : 0 < n := Int.natAbs_pos.mpr (Rat.num_pos.mpr xp).ne'
    have den : x.den = q^3 := r.label_den i
    have num : (n:ℚ) = x*q^3 := by
      have j := Int.natAbs_of_nonneg (Rat.num_pos.mpr xp).le
      simpa only [← Nat.cast_pow, ← den] using
        (Int.cast_natCast n : ((n:ℤ):ℚ)=(n:ℚ)).symm.trans
          ((congrArg (fun z : ℤ => (z:ℚ)) j).trans x.mul_den_eq_num.symm)
    have qp : (q:ℚ) ≠ 0 := by exact_mod_cast (r.rootDen_pos i).ne'
    have val : (n:ℚ)/q^3 = x := (div_eq_iff (pow_ne_zero _ qp)).mpr num
    have lim : x ≤ 6*(K:ℚ) := hK ▸ r.label_le i
    have bd : n ≤ 6*K*q^3 := by
      exact_mod_cast num.le.trans (mul_le_mul_of_nonneg_right lim (by positivity))
    have cop : (q^3).Coprime n := den ▸ x.reduced.symm
    have nm : n ∈ numerators (6*K) (q^3) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨np, by omega⟩, cop⟩
    have line : onLine H K x i (((r.a:ℚ)/r.w)^3) := by
      rw [← hH, ← hK]
      refine normalize (a:=(r.a:ℚ)) (b:=r.b) (c:=r.c) (w:=r.w)
        (by exact_mod_cast r.ha) (by exact_mod_cast r.ab) (by exact_mod_cast r.bc)
        (by exact_mod_cast r.hb) (by exact_mod_cast r.hc) ?_ (r.label_line i)
      field_simp [show (r.w:ℚ)≠0 by exact_mod_cast r.hw.ne']
    apply Finset.mem_biUnion.mpr
    refine ⟨q,mem,Finset.mem_image.mpr ⟨(i,n),Finset.mem_product.mpr ⟨Finset.mem_univ _,nm⟩,?_⟩⟩
    change pick i q n=_
    have ex : ∃ t, onLine H K ((n:ℚ)/q^3) i t := ⟨_,val ▸ line⟩
    simp only [pick,dif_pos ex]
    have hp : 0 < H := hH ▸ r.gaps.1
    exact unique_start (by exact_mod_cast hp) (val ▸ xp) ex.choose_spec (val ▸ line)
  have fin := (S.biUnion candidates).finite_toSet
  refine ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans ?_⟩
  rw [Set.ncard_coe_finset, Finset.mul_sum]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun q _ => size q))

/-- Possible exclusive parts below B. -/
def partsBelow (B : ℕ) : Finset ℕ :=
  (Finset.range B).filter (fun q => q ≠ 0 ∧ ∀ p ∈ q.primeFactors, p%3=1)

/-- Positive starts of primitive rows with root denominator below B⁴. -/
def heightStarts (H K B : ℕ) : Set ℚ :=
  {s | ∃ r : Row, r.H = H ∧ r.K = K ∧ s = ((r.a:ℚ)/r.w)^3 ∧ r.w < B^4}

theorem finite_height_starts (H K B : ℕ) :
    (heightStarts H K B).Finite ∧ (heightStarts H K B).ncard ≤
      24*K * ∑ q ∈ partsBelow B, (q^3).totient := by
  have sub : heightStarts H K B ⊆ starts H K (partsBelow B) := by
    rintro s ⟨r,hH,hK,rfl,bound⟩
    have least : ∃ i, r.rootDen i < B := by
      by_contra! no
      have prod := Finset.prod_le_prod' (s := (Finset.univ : Finset (Fin 4)))
        (f := fun _ => B) (g := r.rootDen) (fun i _ => no i)
      have low : B^4 ≤ r.w := (by simpa using prod : B^4 ≤ ∏ i, r.rootDen i).trans
        (Nat.le_of_dvd r.hw r.product_dvd)
      omega
    obtain ⟨i,hi⟩ := least
    refine ⟨r,hH,hK,rfl,i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi,(r.rootDen_pos i).ne',?_⟩⟩
    intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ((r.prime_dvd_rootDen_iff prime i).mp dvd).2.1
  obtain ⟨fin,card⟩ := finite_starts H K (partsBelow B)
  exact ⟨fin.subset sub,(Set.ncard_le_ncard sub fin).trans card⟩

#print axioms finite_height_starts
#print axioms finite_starts

end OMA.SemiMagicCubes.RowFractionalLabels
