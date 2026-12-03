import WholeSquareOneLineGridHeight

/-! Bound the split part of the selected content using the primitive
outer cube gaps in the two independently shifted rows. -/
namespace OMA.SemiMagicCubes.WholeSquareOneLineHeight

open ResearchClaims WholeSquareSingleLineHeight WholeSquareRunge

def normalizedGap {g : Grid ℤ} (L : Line g) (j : Fin 3) : ℤ := (L.a j)^3-(L.a 0)^3

def gapContent {g : Grid ℤ} (L : Line g) : ℕ := Int.gcd (normalizedGap L 1) (normalizedGap L 2)

private theorem scale_den_cube {q : ℚ} {A B : ℤ}
    (scale : (A:ℚ)*q^3=(B:ℚ)) : (q.den:ℤ)^3 ∣ A := by
  have eq : A*q.num^3 = B*(q.den:ℤ)^3 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num q,mul_pow,←mul_assoc,scale]
  have cp : IsCoprime (q.den:ℤ) q.num := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using q.reduced.symm
  have dvd : (q.den:ℤ)^3 ∣ A*q.num^3 := ⟨B,by rw [eq,mul_comm]⟩
  exact (cp.pow_left.pow_right).dvd_of_dvd_mul_right dvd

private theorem scaled_root {g : Grid ℤ} (L M : Line g) (j : Fin 3) :
    root g L.d M.r j = ((M.d:ℚ)/(L.d:ℚ))*(M.a j:ℤ) := by
  unfold root
  rw [M.eq]
  push_cast
  ring

/-- Each parallel width cubed divides its own normalized cube gap.
No restriction on prime support is needed for either row. -/
theorem width_cube_dvd_gap {g : Grid ℤ} (hg : SortedRootGrid g) (L M : Line g) (j : Fin 3) :
    (width g L.d M.r:ℤ)^3 ∣ normalizedGap M j := by
  let q : ℚ := (M.d:ℚ)/(L.d:ℚ)
  have link : (normalizedGap M j:ℚ)*q^3=(normalizedGap L j:ℚ) := by
    have e := cubed_gap hg L M.r j
    rw [scaled_root L M,scaled_root L M] at e
    unfold normalizedGap
    push_cast at e ⊢
    dsimp [q]
    linear_combination e
  have repr : root g L.d M.r 0 = ((q.num*M.a 0:ℤ):ℚ)/(q.den:ℚ) := by
    rw [scaled_root L M 0]
    change q*(M.a 0:ℤ)=((q.num*M.a 0:ℤ):ℚ)/(q.den:ℚ)
    calc
      _ = ((q.num:ℚ)/(q.den:ℚ))*(M.a 0:ℤ) := by rw [q.num_div_den]
      _ = _ := by push_cast; ring
  have div : width g L.d M.r ∣ q.den := by
    have d : (width g L.d M.r:ℤ) ∣ (q.den:ℤ) := by
      unfold width
      rw [repr]
      simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd (q.num*M.a 0) (q.den:ℤ)
    exact_mod_cast d
  exact (pow_dvd_pow_of_dvd (by exact_mod_cast div) 3).trans (scale_den_cube link)

private theorem row_pos {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) (j : Fin 3) :
    0 < L.a j := by
  have p := hg.2.1 L.r j
  rw [L.eq] at p
  exact pos_of_mul_pos_right p L.pos.le

private theorem normalized_gap_pos {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    0 < normalizedGap L 2 := by
  have p := hg.2.2.1 L.r (by decide : (0:Fin 3)<2)
  rw [L.eq,L.eq] at p
  have m := (mul_lt_mul_iff_right₀ L.pos).mp p
  exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) m)

theorem width_lt_normalized_height {g : Grid ℤ} (hg : SortedRootGrid g) (L M : Line g) :
    (width g L.d M.r:ℤ) < M.a 2 := by
  have l := Int.le_of_dvd (normalized_gap_pos hg M) (width_cube_dvd_gap hg L M 2)
  have h : normalizedGap M 2 < (M.a 2)^3 := sub_lt_self _ (pow_pos (row_pos hg M 0) 3)
  exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp (l.trans_lt h)

private theorem gap_content_pos {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    0 < gapContent L := by
  unfold gapContent
  exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (normalized_gap_pos hg L).ne')

private theorem width_cube_dvd_content {g : Grid ℤ} (hg : SortedRootGrid g) (L M : Line g) :
    (width g L.d M.r)^3 ∣ gapContent M := by
  have v (j : Fin 3) : (width g L.d M.r)^3 ∣ (normalizedGap M j).natAbs :=
    Int.ofNat_dvd_left.mp (by simpa only [Int.natCast_pow] using width_cube_dvd_gap hg L M j)
  exact Nat.dvd_gcd (v 1) (v 2)

/-- The marked content cubed divides the lcm of the two independently
normalized gap contents. This retains both gaps of each translated row. -/
theorem content_cube_dvd_gap_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L M N : Line g) (hm : M.r=leftCol L.r) (hn : N.r=rightCol L.r) :
    L.d.toNat^3 ∣ Nat.lcm (gapContent M) (gapContent N) := by
  have eq : L.d.toNat=Nat.lcm (width g L.d M.r) (width g L.d N.r) := by
    apply Int.ofNat_inj.mp
    calc (L.d.toNat:ℤ) = L.d := Int.toNat_of_nonneg L.pos.le
         _ = (Nat.lcm (width g L.d (leftCol L.r)) (width g L.d (rightCol L.r)):ℤ) := scale_eq_lcm hg L prim
         _ = _ := by rw [hm,hn]
  rw [eq,←Nat.pow_lcm_pow]
  exact Nat.lcm_dvd ((width_cube_dvd_content hg L M).trans (Nat.dvd_lcm_left _ _))
    ((width_cube_dvd_content hg L N).trans (Nat.dvd_lcm_right _ _))

/-- The selected primitive height and the lcm of the two other normalized
gap contents give an effective bound without using split phases at all. -/
theorem height_of_other_gap_contents {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L M N : Line g) (hm : M.r=leftCol L.r) (hn : N.r=rightCol L.r) :
    (g 2 2)^2 < (L.a 2)^3*(Nat.lcm (gapContent M) (gapContent N):ℤ) := by
  let A := Nat.lcm (gapContent M) (gapContent N)
  have ap : 0 < A := Nat.lcm_pos (gap_content_pos hg M) (gap_content_pos hg N)
  have v := Nat.le_of_dvd ap (content_cube_dvd_gap_lcm hg prim L M N hm hn)
  have cp : L.d^3 ≤ (A:ℤ) := by
    have cc : (L.d.toNat:ℤ)^3 ≤ (A:ℤ) := by exact_mod_cast v
    rwa [Int.toNat_of_nonneg L.pos.le] at cc
  have w : (width g L.d 2:ℤ) ≤ L.d := by
    have d : (width g L.d 2:ℤ) ∣ L.d := by
      unfold width root
      rw [←Rat.divInt_eq_div]
      exact Rat.den_dvd _ _
    exact Int.le_of_dvd L.pos d
  have w' : L.d^2*(width g L.d 2:ℤ) ≤ (A:ℤ) := by
    have e := mul_le_mul_of_nonneg_left w (sq_nonneg L.d)
    exact e.trans (show L.d^2*L.d ≤ (A:ℤ) by simpa only [←pow_succ] using cp)
  have gcap : normalizedGap L 2 ≤ (L.a 2)^3 :=
    (sub_lt_self _ (pow_pos (row_pos hg L 0) 3)).le
  have e := mul_le_mul gcap w' (by positivity) (pow_nonneg (row_pos hg L 2).le _)
  have h := height_from_widths hg L
  change _ < normalizedGap L 2*L.d^2*(width g L.d 2:ℤ) at h
  exact h.trans_le (by simpa only [mul_assoc] using e)

theorem content_lt_height_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L M N : Line g) (hm : M.r=leftCol L.r) (hn : N.r=rightCol L.r) :
    L.d < M.a 2*N.a 2 := by
  let w := width g L.d M.r
  let v := width g L.d N.r
  have eq : L.d=(Nat.lcm w v:ℤ) := by
    dsimp [w,v]
    rw [hm,hn]
    exact scale_eq_lcm hg L prim
  have wp : 0 < (w:ℤ) := by dsimp [w,width]; exact_mod_cast (root g L.d M.r 0).den_pos
  have vp : 0 < (v:ℤ) := by dsimp [v,width]; exact_mod_cast (root g L.d N.r 0).den_pos
  have l : (Nat.lcm w v:ℤ) ≤ (w:ℤ)*(v:ℤ) := by
    exact_mod_cast Nat.le_of_dvd (by exact_mod_cast (mul_pos wp vp) : 0 < w*v) (Nat.lcm_dvd_mul w v)
  rw [eq]
  exact l.trans_lt (mul_lt_mul'' (width_lt_normalized_height hg L M)
    (width_lt_normalized_height hg L N) wp.le vp.le)

/-- This bounds the entire split part without a bound on the number of
its primes. The two remaining inputs are the normalized heights of the
other two parallel lines. -/
theorem split_lt_height_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L M N : Line g) (hm : M.r=leftCol L.r) (hn : N.r=rightCol L.r) :
    (splitPart L.d.toNat:ℤ) < M.a 2*N.a 2 := by
  have c := Int.toNat_of_nonneg L.pos.le
  have dp : 0<L.d.toNat := by zify; rw [c]; exact L.pos
  have d : (splitPart L.d.toNat:ℤ) ∣ L.d := by
    calc (splitPart L.d.toNat:ℤ) ∣ (L.d.toNat:ℤ) := by exact_mod_cast split_dvd dp
         _ = L.d := c
  exact (Int.le_of_dvd L.pos d).trans_lt (content_lt_height_product hg prim L M N hm hn)

/-- If all three primitive heights on one axis are available, no
arithmetic split hypothesis is needed to reconstruct a numerical range. -/
theorem height_lt_three_line_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L M N : Line g) (far : L.r=2) (hm : M.r=leftCol L.r) (hn : N.r=rightCol L.r) :
    g 2 2 < L.a 2*M.a 2*N.a 2 := by
  have h := mul_lt_mul_of_pos_right (content_lt_height_product hg prim L M N hm hn) (row_pos hg L 2)
  have r : g 2 2 = L.d*L.a 2 := by simpa only [far] using L.eq 2
  rw [r]
  calc _ < (M.a 2*N.a 2)*L.a 2 := h
       _ = _ := by ring

#print axioms width_cube_dvd_gap
#print axioms width_lt_normalized_height
#print axioms content_cube_dvd_gap_lcm
#print axioms height_of_other_gap_contents
#print axioms content_lt_height_product
#print axioms split_lt_height_product
#print axioms height_lt_three_line_product

end OMA.SemiMagicCubes.WholeSquareOneLineHeight
