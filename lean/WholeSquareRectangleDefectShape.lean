import WholeSquareMixedCubicBand
import RationalGapDenominator

/-! Two rectangle defects of a primitive additive grid in common integral coordinates. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleDefectShape

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi mixed ratio)

private abbrev I := Fin 3
abbrev Box := Fin 3 × Fin 3

def rowGap (g : Grid ℤ) (i : I) := g (hi i) 0 ^ 3 - g (lo i) 0 ^ 3
def colGap (g : Grid ℤ) (j : I) := g 0 (hi j) ^ 3 - g 0 (lo j) ^ 3

/-- The positive gcd of the three row gaps and the three column gaps. -/
def gapGcd (g : Grid ℤ) : ℤ :=
  Nat.gcd (Finset.univ.gcd fun i => (rowGap g i).natAbs)
    (Finset.univ.gcd fun j => (colGap g j).natAbs)

def upperRight (e : Box) : Box := (lo e.1, hi e.2)
def lowerLeft (e : Box) : Box := (hi e.1, lo e.2)

private def cube (g : Grid ℤ) (c : Box) := g c.1 c.2 ^ 3

structure Shape (g : Grid ℤ) (e f : Box) where
  G : ℤ
  M : ℤ
  r : ℤ
  s : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  x : ℤ
  G_pos : 0 < G
  M_pos : 0 < M
  M_two : 2 ≤ M
  G_eq : G = gapGcd g
  width : G*M = g 2 2 ^ 3 - g 0 0 ^ 3
  coprime : IsCoprime (g 2 2 ^ 3) G
  r_bounds : 1 ≤ r ∧ r ≤ M^2
  s_bounds : 1 ≤ s ∧ s ≤ M^2
  u_bounds : 0 ≤ u ∧ u ≤ M
  v_bounds : 0 ≤ v ∧ v ≤ M
  w_bounds : 0 ≤ w ∧ w ≤ M
  x_bounds : 0 ≤ x ∧ x ≤ M
  r_mixed : (G : ℚ)^2 * r = mixed g e.1 e.2
  s_mixed : (G : ℚ)^2 * s = mixed g f.1 f.2
  u_cube : g 2 2 ^ 3 - G*u = g (upperRight e).1 (upperRight e).2 ^ 3
  v_cube : g 2 2 ^ 3 - G*v = g (lowerLeft e).1 (lowerLeft e).2 ^ 3
  w_cube : g 2 2 ^ 3 - G*w = g (upperRight f).1 (upperRight f).2 ^ 3
  x_cube : g 2 2 ^ 3 - G*x = g (lowerLeft f).1 (lowerLeft f).2 ^ 3
  distinct : ¬ ((u=w ∧ v=x) ∨ (u=x ∧ v=w))
  cross (a b : ℤ) (ha : 0<a) (hb : 0<b)
      (h : (b:ℚ)*(1-(ratio g e.1 e.2)^3) = (a:ℚ)*(1-(ratio g f.1 f.2)^3)) :
    b*r*(g 2 2 ^ 3-G*w)*(g 2 2 ^ 3-G*x) =
      a*s*(g 2 2 ^ 3-G*u)*(g 2 2 ^ 3-G*v)

private theorem ordered (i : I) : lo i < hi i := by fin_cases i <;> decide

private theorem gcd_row (g : Grid ℤ) (i : I) : gapGcd g ∣ rowGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd, Int.natAbs_natCast]
  exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private theorem gcd_col (g : Grid ℤ) (i : I) : gapGcd g ∣ colGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd, Int.natAbs_natCast]
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private theorem row_offset (g : Grid ℤ) (i : I) : gapGcd g ∣ g i 0 ^ 3-g 0 0 ^ 3 := by
  fin_cases i
  · change gapGcd g ∣ g 0 0 ^ 3-g 0 0 ^ 3
    rw [sub_self]
    exact dvd_zero _
  · exact gcd_row g 2
  · exact gcd_row g 1

private theorem col_offset (g : Grid ℤ) (i : I) : gapGcd g ∣ g 0 i ^ 3-g 0 0 ^ 3 := by
  fin_cases i
  · change gapGcd g ∣ g 0 0 ^ 3-g 0 0 ^ 3
    rw [sub_self]
    exact dvd_zero _
  · exact gcd_col g 2
  · exact gcd_col g 1

private theorem cube_offset {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    gapGcd g ∣ g i j ^ 3-g 0 0 ^ 3 := by
  rw [show g i j ^ 3-g 0 0 ^ 3 =
      (g i 0 ^ 3-g 0 0 ^ 3)+(g 0 j ^ 3-g 0 0 ^ 3) by linarith only [hg.2.2.2.2 i j]]
  exact dvd_add (row_offset g i) (col_offset g j)

private theorem row_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) : 0<rowGap g i :=
  sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.2.1 0 (ordered i)))

private theorem col_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) : 0<colGap g i :=
  sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.1 0 (ordered i)))

private theorem gcd_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<gapGcd g := by
  have n : gapGcd g≠0 := by
    intro z
    have d := gcd_row g 0
    rw [z,zero_dvd_iff] at d
    exact (row_pos hg 0).ne' d
  exact lt_of_le_of_ne (by unfold gapGcd; positivity) n.symm

private theorem root_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g 0 0 ≤ g i j ∧ g i j ≤ g 2 2 :=
  ⟨((hg.2.2.2.1 0).monotone (by omega)).trans ((hg.2.2.1 i).monotone (by omega)),
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))⟩

private theorem gap_le_width {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    rowGap g i ≤ g 2 2 ^ 3-g 0 0 ^ 3 ∧ colGap g i ≤ g 2 2 ^ 3-g 0 0 ^ 3 := by
  let powMono : Monotone (fun z : ℤ => z^3) := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  exact ⟨sub_le_sub (powMono (root_bounds hg (hi i) 0).2) (powMono (root_bounds hg (lo i) 0).1),
    sub_le_sub (powMono (root_bounds hg 0 (hi i)).2) (powMono (root_bounds hg 0 (lo i)).1)⟩

private theorem coprime_gcd {g : Grid ℤ} (hg : g ∈ candidates) :
    IsCoprime (g 2 2 ^ 3) (gapGcd g) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp z d
  have root := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow z
  exact hg.2 p hp (PrimitiveRoots.common_prime_of_gap_content hg.1 hp
    (fun i => d.trans (row_offset g i)) (fun j => d.trans (col_offset g j)) root)

private theorem box_pair_distinct {e f : Box} (ne : e≠f) :
    ¬ ((upperRight e=upperRight f ∧ lowerLeft e=lowerLeft f) ∨
      (upperRight e=lowerLeft f ∧ lowerLeft e=upperRight f)) := by
  rintro (⟨a,b⟩|⟨a,b⟩)
  · have inject : Function.Injective (fun i => (lo i,hi i)) := by decide
    have h₁ : lo e.1 = lo f.1 := congrArg (fun p : Box => p.1) a
    have h₂ : hi e.1 = hi f.1 := congrArg (fun p : Box => p.1) b
    have h₃ : lo e.2 = lo f.2 := congrArg (fun p : Box => p.2) b
    have h₄ : hi e.2 = hi f.2 := congrArg (fun p : Box => p.2) a
    exact ne (Prod.ext (inject (Prod.ext h₁ h₂)) (inject (Prod.ext h₃ h₄)))
  · have h := ordered e.1
    have k := ordered f.1
    have x : lo e.1 = hi f.1 := congrArg Prod.fst a
    have y : hi e.1 = lo f.1 := congrArg Prod.fst b
    rw [x,y] at h
    exact lt_asymm h k

private theorem mixed_defect {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    (1-(ratio g e.1 e.2)^3) *
      ((cube g (upperRight e):ℤ):ℚ) * ((cube g (lowerLeft e):ℤ):ℚ) = mixed g e.1 e.2 := by
  let i := lo e.1
  let k := hi e.1
  let j := lo e.2
  let l := hi e.2
  have cr (i k j l : I) : (g i j : ℚ)^3 + (g k l : ℚ)^3 = (g i l : ℚ)^3 + (g k j : ℚ)^3 := by
    exact_mod_cast (show g i j ^ 3 + g k l ^ 3 = g i l ^ 3 + g k j ^ 3 by
      linarith only [AxialSearch.rectangle hg i k j l])
  have det := WholeSquareCanonicalFibres.rectangle_det (add_comm _ _ |>.trans
    ((cr i k j l).trans (add_comm _ _)))
  have he : (g i l : ℚ)^3 - (g i j : ℚ)^3 = WholeSquareMixedCubicBand.horizontalGap g e.2 := by
    unfold WholeSquareMixedCubicBand.horizontalGap
    change _ = (g 0 l : ℚ)^3-(g 0 j : ℚ)^3
    linarith only [cr i 0 j l]
  have ve : (g k j : ℚ)^3 - (g i j : ℚ)^3 = WholeSquareMixedCubicBand.verticalGap g e.1 := by
    unfold WholeSquareMixedCubicBand.verticalGap
    change _ = (g k 0 : ℚ)^3-(g i 0 : ℚ)^3
    linarith only [cr i k j 0]
  have bn : (g i l : ℚ)≠0 := by exact_mod_cast (hg.2.1 i l).ne'
  have cn : (g k j : ℚ)≠0 := by exact_mod_cast (hg.2.1 k j).ne'
  change (1-(((g i j : ℚ)*g k l)/((g i l : ℚ)*g k j))^3) *
    ((g i l ^ 3 : ℤ):ℚ) * ((g k j ^ 3 : ℤ):ℚ) = mixed g e.1 e.2
  push_cast
  calc
    _ = ((g i l : ℚ)*g k j)^3 - ((g i j : ℚ)*g k l)^3 := by
      field_simp [bn,cn]
    _ = mixed g e.1 e.2 := by
      rw [det,he,ve]
      exact mul_comm _ _

/-- Exact normal form from any two distinct rectangles of a primitive grid. -/
theorem shape {g : Grid ℤ} (hg : g ∈ candidates) {e f : Box} (hef : e≠f) :
    Nonempty (Shape g e f) := by
  let G := gapGcd g
  let Z := g 2 2 ^ 3
  let m := g 0 0 ^ 3
  let M := (Z-m)/G
  let R (i : I) := rowGap g i / G
  let S (i : I) := colGap g i / G
  let d (c : Box) := (Z-cube g c)/G
  have gp : 0<G := gcd_pos hg.1
  have gm : G*M=Z-m := Int.mul_ediv_cancel' (cube_offset hg.1 2 2)
  have gr (i : I) : G*R i=rowGap g i := Int.mul_ediv_cancel' (gcd_row g i)
  have gs (i : I) : G*S i=colGap g i := Int.mul_ediv_cancel' (gcd_col g i)
  have gd (c : Box) : G*d c=Z-cube g c := by
    apply Int.mul_ediv_cancel'
    have h := dvd_sub (cube_offset hg.1 2 2) (cube_offset hg.1 c.1 c.2)
    change G ∣ (Z-m)-(cube g c-m) at h
    rwa [sub_sub_sub_cancel_right] at h
  have rpos (i : I) : 0<R i := pos_of_mul_pos_right (gr i ▸ row_pos hg.1 i) gp.le
  have spos (i : I) : 0<S i := pos_of_mul_pos_right (gs i ▸ col_pos hg.1 i) gp.le
  have rle (i : I) : R i ≤ M := (mul_le_mul_iff_right₀ gp).mp
    (by rw [gr,gm]; exact (gap_le_width hg.1 i).1)
  have sle (i : I) : S i ≤ M := (mul_le_mul_iff_right₀ gp).mp
    (by rw [gs,gm]; exact (gap_le_width hg.1 i).2)
  have gm2 : 2≤M := by
    have sum : G*(R 1+S 1)=G*M := by
      rw [mul_add,gr,gs,gm]
      dsimp [rowGap,colGap,hi,lo,Z,m]
      linear_combination -(hg.1.2.2.2.2 2 2)
    have eq := mul_left_cancel₀ gp.ne' sum
    have rh := rpos 1
    have sh := spos 1
    omega
  have prod (i j : I) : 1≤R i*S j ∧ R i*S j≤M^2 := by
    have p := mul_pos (rpos i) (spos j)
    exact ⟨by omega, by rw [pow_two]; exact mul_le_mul (rle i) (sle j) (spos j).le (by omega)⟩
  have d_bounds (c : Box) : 0≤d c ∧ d c≤M := by
    have mono : Monotone (fun z : ℤ => z^3) := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
    have b := root_bounds hg.1 c.1 c.2
    exact ⟨(mul_nonneg_iff_of_pos_left gp).mp (by rw [gd]; exact sub_nonneg.mpr (mono b.2)),
      (mul_le_mul_iff_right₀ gp).mp (by rw [gd,gm]; exact sub_le_sub_left (mono b.1) _)⟩
  have deq (c : Box) : Z-G*d c=cube g c := by rw [gd]; ring
  have dinj : Function.Injective d := by
    intro c c' h
    have eq : cube g c=cube g c' := by rw [← deq c, ← deq c', h]
    apply Prod.ext
    · exact (hg.1.1 ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective eq)).1
    · exact (hg.1.1 ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective eq)).2
  have mprod (j : Box) : (G:ℚ)^2*((R j.1*S j.2:ℤ):ℚ)=mixed g j.1 j.2 := by
    have he : G^2*(R j.1*S j.2)=rowGap g j.1*colGap g j.2 := by
      rw [← gr j.1, ← gs j.2]
      ring
    have re := congrArg (fun z : ℤ => (z:ℚ)) he
    push_cast [rowGap,colGap] at re
    rw [Int.cast_mul]
    exact re
  refine ⟨{
    G := G, M := M, r := R e.1*S e.2, s := R f.1*S f.2,
    u := d (upperRight e), v := d (lowerLeft e), w := d (upperRight f), x := d (lowerLeft f),
    G_pos := gp, M_pos := by omega, M_two := gm2, G_eq := rfl, width := gm,
    coprime := coprime_gcd hg,
    r_bounds := prod e.1 e.2, s_bounds := prod f.1 f.2,
    u_bounds := d_bounds _, v_bounds := d_bounds _, w_bounds := d_bounds _, x_bounds := d_bounds _,
    r_mixed := mprod e, s_mixed := mprod f,
    u_cube := deq _, v_cube := deq _, w_cube := deq _, x_cube := deq _,
    distinct := ?_, cross := ?_ }⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact box_pair_distinct hef (Or.inl ⟨dinj a,dinj b⟩)
    · exact box_pair_distinct hef (Or.inr ⟨dinj a,dinj b⟩)
  · intro a b _ _ eq
    rw [deq, deq, deq, deq]
    have gn : (G:ℚ)≠0 := by exact_mod_cast gp.ne'
    apply Int.cast_injective (α:=ℚ)
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 2 gn)
    have de := mixed_defect hg.1 e
    have df := mixed_defect hg.1 f
    rw [← mprod e] at de
    rw [← mprod f] at df
    push_cast at de df
    linear_combination
      ((cube g (upperRight e):ℤ):ℚ)*((cube g (lowerLeft e):ℤ):ℚ)*
        ((cube g (upperRight f):ℤ):ℚ)*((cube g (lowerLeft f):ℤ):ℚ)*eq
      - (b:ℚ)*((cube g (upperRight f):ℤ):ℚ)*((cube g (lowerLeft f):ℤ):ℚ)*de
      + (a:ℚ)*((cube g (upperRight e):ℤ):ℚ)*((cube g (lowerLeft e):ℤ):ℚ)*df

theorem Shape.cross_equal {g : Grid ℤ} {e f : Box} (t : Shape g e f)
    (h : ratio g e.1 e.2=ratio g f.1 f.2) :
    t.r*(g 2 2 ^ 3-t.G*t.w)*(g 2 2 ^ 3-t.G*t.x) =
      t.s*(g 2 2 ^ 3-t.G*t.u)*(g 2 2 ^ 3-t.G*t.v) := by
  simpa only [one_mul] using t.cross 1 1 (by decide) (by decide) (by rw [h])

#print axioms shape
#print axioms Shape.cross_equal

end OMA.SemiMagicCubes.WholeSquareRectangleDefectShape
