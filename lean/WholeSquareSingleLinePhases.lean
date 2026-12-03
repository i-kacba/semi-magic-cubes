import WholeSquareSingleLineHeight

/-! Runge bounds for two parallel translates of one integral line. -/
namespace OMA.SemiMagicCubes.WholeSquareSingleLineHeight
open ResearchClaims PrimitiveRoots WholeSquareRunge

variable {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)

def RowPhaseMissing (g : Grid ℤ) (d : ℤ) (i : I) : Prop :=
  PhaseMissing (root g d i 0).num (root g d i 1).num
    (root g d i 2).num (width g d i)

include hg

theorem phase_row_bounds (i : I) (missing : RowPhaseMissing g L.d i) :
    (width g L.d i : ℤ) ≤ 27*(L.a 2^3-L.a 0^3)^3 ∧
    (root g L.d i 2).num ≤ 27*L.a 2*(L.a 2^3-L.a 0^3)^3 := by
  obtain ⟨t,hx,hy,hz,hd,_,hB⟩ := chart hg L i
  have cop (j : I) : IsCoprime (root g L.d i j).num (width g L.d i : ℤ) := by
    rw [←same_width hg L i j]
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using (root g L.d i j).reduced
  have xu : IsCoprime t.x t.d := by rw [hx,hd]; exact cop 0
  have yu : IsCoprime t.y t.d := by rw [hy,hd]; exact cop 1
  have miss : PhaseMissing t.x t.y t.z t.d := by rw [hx,hy,hz,hd]; exact missing
  have h := hg.2.1 L.r 0
  rw [L.eq] at h
  have a0 := pos_of_mul_pos_right h L.pos.le
  have cap : t.B≤L.a 2^3 := by rw [hB]; linarith only [pow_pos a0 3]
  simpa only [hd,hz,hB] using one_branch_height t (phase_divisors t xu yu miss) xu cap

theorem height_of_line_bounds (prim : Primitive g) {W : ℤ} (wp : 0<W)
    (bounded : ∀ i, i≠L.r → (width g L.d i : ℤ) ≤ W ∧
      (root g L.d i 2).num ≤ L.a 2*W) :
    g 2 2 ≤ L.a 2*W^2 := by
  let l := leftCol L.r
  let r := rightCol L.r
  let w (i : I) : ℤ := width g L.d i
  have idx (i : I) : leftCol i≠i ∧ rightCol i≠i ∧
      ((2:I)=i ∨ (2:I)=leftCol i ∨ (2:I)=rightCol i) := by fin_cases i <;> decide
  obtain ⟨hl,hr,cases⟩ := idx L.r
  have hb := bounded l hl
  have hc := bounded r hr
  have hp := hg.2.1 L.r 2
  rw [L.eq] at hp
  have xp := pos_of_mul_pos_right hp L.pos.le
  have dl : L.d ≤ w l * w r := by
    rw [scale_eq_lcm hg L prim]
    dsimp only [w]
    exact_mod_cast Nat.le_of_dvd
      (Nat.mul_pos (root g L.d l 0).den_pos (root g L.d r 0).den_pos)
      (Nat.lcm_dvd_mul (width g L.d l) (width g L.d r))
  have step (i : I) (h : L.d≤w i*W) (n : (root g L.d i 2).num ≤ L.a 2*W) :
      g i 2 ≤ L.a 2*W^2 := by
    have pos : 0<w i := by dsimp only [w]; exact_mod_cast (root g L.d i 0).den_pos
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [show g i 2*w i = L.d*(root g L.d i 2).num from raw_step hg L i 2]
    calc
      L.d*(root g L.d i 2).num ≤ L.d*(L.a 2*W) := mul_le_mul_of_nonneg_left n L.pos.le
      _ ≤ (w i*W)*(L.a 2*W) := mul_le_mul_of_nonneg_right h (mul_nonneg xp.le wp.le)
      _ = _ := by ring
  rcases cases with eq | eq | eq
  · rw [congrArg (fun i => g i 2) eq,L.eq]
    have b := mul_le_mul hb.1 hc.1 (Int.natCast_nonneg _) wp.le
    calc
      L.d * L.a 2 ≤ (W*W)*L.a 2 := mul_le_mul_of_nonneg_right (dl.trans b) xp.le
      _ = _ := by ring
  · rw [congrArg (fun i => g i 2) eq]
    exact step l (dl.trans (mul_le_mul_of_nonneg_left hc.1 (Int.natCast_nonneg _))) hb.2
  · rw [congrArg (fun i => g i 2) eq]
    apply step r _ hc.2
    calc
      L.d ≤ w l*w r := dl
      _ ≤ W*w r := mul_le_mul_of_nonneg_right hb.1 (Int.natCast_nonneg _)
      _ = _ := mul_comm _ _

theorem phase_missing_height (prim : Primitive g)
    (missing : ∀ i, i≠L.r → RowPhaseMissing g L.d i) :
    g 2 2 ≤ 729*(L.a 2)^19 := by
  have hp := hg.2.1 L.r 0
  have hm := hg.2.2.1 L.r (by decide : (0:I)<2)
  rw [L.eq] at hp
  rw [L.eq,L.eq] at hm
  have ap := pos_of_mul_pos_right hp L.pos.le
  have am := (mul_lt_mul_iff_right₀ L.pos).mp hm
  have xp := ap.trans am
  let B := L.a 2^3-L.a 0^3
  have bp : 0<B := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) am)
  have bx : B≤L.a 2^3 := by dsimp [B]; linarith only [pow_pos ap 3]
  have b3 := pow_le_pow_left₀ bp.le bx 3
  have bound := height_of_line_bounds hg L prim (W:=27*B^3) (by positivity) (by
    intro i hi
    obtain ⟨hw,hn⟩ := phase_row_bounds hg L i (missing i hi)
    exact ⟨hw,by dsimp [B]; linarith only [hn]⟩)
  calc
    g 2 2 ≤ L.a 2*(27*B^3)^2 := bound
    _ ≤ L.a 2*(27*(L.a 2^3)^3)^2 := by gcongr
    _ = _ := by ring

#print axioms phase_row_bounds
#print axioms height_of_line_bounds
#print axioms phase_missing_height
end OMA.SemiMagicCubes.WholeSquareSingleLineHeight
