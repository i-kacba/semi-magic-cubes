import WholeSquareConnectedDenominators
import WholeSquareRungeRatio
import OneGapSiegel
import RowTwoSplitBound

/-! Reconstruction after dividing by a common divisor of a single row.
The two other reduced denominators can have different prime supports. -/
namespace OMA.SemiMagicCubes.WholeSquareSingleLineHeight

open ResearchClaims PrimitiveRoots WholeSquareConnectedDenominators WholeSquareRunge

def root (g : Grid ℤ) (d : ℤ) (i j : I) : ℚ := (g i j : ℚ)/d
def width (g : Grid ℤ) (d : ℤ) (i : I) : ℕ := (root g d i 0).den

structure Line (g : Grid ℤ) where
  r : I
  d : ℤ
  a : I → ℤ
  pos : 0 < d
  eq : ∀ j, g r j = d*a j

variable {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)

theorem normalized_at (j : I) : root g L.d L.r j = L.a j := by
  dsimp [root]; rw [L.eq]; push_cast
  field_simp [show (L.d:ℚ)≠0 by exact_mod_cast L.pos.ne']

include hg

theorem cubed_gap (i j : I) :
    (root g L.d i j)^3-(root g L.d i 0)^3 = ((L.a j)^3-(L.a 0)^3 : ℤ) := by
  have h := AxialSearch.rectangle hg i L.r j 0
  rw [L.eq,L.eq] at h
  have hq := congrArg (fun z : ℤ => (z:ℚ)) h
  dsimp [root]; push_cast at hq ⊢
  field_simp [show (L.d:ℚ)≠0 by exact_mod_cast L.pos.ne']
  linear_combination hq

theorem same_width (i j : I) : (root g L.d i j).den = width g L.d i :=
  (OneGapSiegel.common_den (cubed_gap hg L i j)).1

omit hg in
private theorem covers (r i : I) : i=r ∨ i=leftCol r ∨ i=rightCol r := by
  fin_cases r <;> fin_cases i <;> decide

theorem scale_eq_lcm (prim : Primitive g) :
    L.d = (Nat.lcm (width g L.d (leftCol L.r)) (width g L.d (rightCol L.r)) : ℕ) := by
  let w := width g L.d
  let E := cross L.r 0
  have h := connected_lcm_at hg prim L.pos (cross_connects L.r 0)
  have part (i : I) : w i ∣ E.lcm (denAt g L.d) :=
    Finset.dvd_lcm (f:=denAt g L.d) (b:=(i,0)) (by simp [E,cross])
  have all : E.lcm (denAt g L.d) ∣ Nat.lcm (w (leftCol L.r)) (w (rightCol L.r)) := by
    apply Finset.lcm_dvd; rintro ⟨i,j⟩ _
    change (root g L.d i j).den ∣ _
    rcases covers L.r i with h | h | h <;> subst i
    · simp [normalized_at L]
    · rw [same_width hg L]; exact Nat.dvd_lcm_left _ _
    · rw [same_width hg L]; exact Nat.dvd_lcm_right _ _
  have e := Nat.dvd_antisymm all (Nat.lcm_dvd (part _) (part _))
  exact h.symm.trans (by exact_mod_cast e)

theorem chart (i : I) : ∃ t : Data,
    t.x=(root g L.d i 0).num ∧ t.y=(root g L.d i 1).num ∧ t.z=(root g L.d i 2).num ∧
    t.d=width g L.d i ∧ t.A=L.a 1^3-L.a 0^3 ∧ t.B=L.a 2^3-L.a 0^3 := by
  let f := root g L.d i
  have dp : 0<(width g L.d i : ℤ) := by exact_mod_cast (f 0).den_pos
  have dq : 0<(L.d:ℚ) := by exact_mod_cast L.pos
  have pos : 0<(f 0).num := Rat.num_pos.mpr (div_pos (by exact_mod_cast hg.2.1 i 0) dq)
  have mono {j k : I} (h : j<k) : (f j).num<(f k).num := by
    have e (s : I) := Rat.mul_den_eq_num (f s)
    have hq : (f j).num < ((f k).num:ℚ) := by
      rw [←e,←e,show (f j).den=width g L.d i from same_width hg L i j,
        show (f k).den=width g L.d i from same_width hg L i k]
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.1 i h) dq)
        (by exact_mod_cast dp)
    exact_mod_cast hq
  let c : Column := ⟨_,_,_,_,_,_,pos,mono (by decide : (0:I)<1),mono (by decide : (1:I)<2),dp,
    (OneGapSiegel.common_den (cubed_gap hg L i 1)).2,(OneGapSiegel.common_den (cubed_gap hg L i 2)).2⟩
  obtain ⟨t,ht⟩ := data_exists c
  exact ⟨t,congrArg Column.x ht,congrArg Column.y ht,congrArg Column.z ht,
    congrArg Column.d ht,congrArg Column.A ht,congrArg Column.B ht⟩

private theorem sizes_of_line : 0<L.a 0 ∧ L.a 0<L.a 2 := by
  have p := hg.2.1 L.r 0; rw [L.eq] at p
  have m := hg.2.2.1 L.r (by decide : (0:I)<2); rw [L.eq,L.eq] at m
  exact ⟨pos_of_mul_pos_right p L.pos.le,(mul_lt_mul_iff_right₀ L.pos).mp m⟩

theorem raw_step (i j : I) :
    g i j*(width g L.d i : ℤ) = L.d*(root g L.d i j).num := by
  have e := Rat.mul_den_eq_num (root g L.d i j)
  rw [same_width hg L] at e
  apply Int.cast_injective (α:=ℚ); push_cast
  rw [←e]; dsimp [root]
  field_simp [show (L.d:ℚ)≠0 by exact_mod_cast L.pos.ne']

/-- All-grid reconstruction using the actual denominator of the last row. -/
theorem height_from_widths :
    (g 2 2)^2 < (L.a 2^3-L.a 0^3)*L.d^2*width g L.d 2 := by
  obtain ⟨t,hx,_,hz,hd,_,hB⟩ := chart hg L 2
  have xp := t.xp; have zp := t.xy.trans t.yz
  have step : 1≤t.z-t.x := by omega
  have zpos := xp.trans zp
  have k := mul_le_mul_of_nonneg_right step (sq_nonneg t.z)
  have cross := mul_pos (sub_pos.mpr zp) (mul_pos xp (add_pos zpos xp))
  have b := t.b
  have z2 : t.z^2 < t.B*t.d^3 := by nlinarith only [k,cross,b]
  have link := raw_step hg L 2 2
  rw [←hd,←hz] at link
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos t.dp)).mp
  rw [←hB,←hd]
  have h := mul_lt_mul_of_pos_left z2 (sq_pos_of_pos L.pos)
  linear_combination (norm := (ring_nf; omega)) h + congrArg (fun v : ℤ => v^2) link

/-- Each parallel line may have its own two split primes, with arbitrary
exponents and arbitrary additional nonsplit primes. -/
def TwoSplit (w : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%3=1 ∧ q%3=1 ∧
  p≠q ∧ ∀ s : ℕ, s.Prime → s∣w → s%3=1 → s=p ∨ s=q

theorem two_split_width (i : I) (few : TwoSplit (width g L.d i)) :
    (width g L.d i : ℤ) ≤ 6*(L.a 2)^2 := by
  obtain ⟨t,hx,_,_,hd,_,hB⟩ := chart hg L i
  obtain ⟨p,q,hp,hq,sp,sq,pq,supp⟩ := few
  have Bp := (sizes t).1.trans (sizes t).2.1
  have az := sizes_of_line hg L
  have xp := az.1.trans az.2
  have v (s : ℤ) (hs : 0 < s) : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs.le
  let w := width g L.d i
  have xx := v t.x t.xp
  have yy := v t.y (t.xp.trans t.xy)
  have zz := v t.z (t.xp.trans (t.xy.trans t.yz))
  have aa := v t.A (sizes t).1
  have bb := v t.B Bp
  have vv := v (L.a 2) xp
  have cp : t.x.toNat.Coprime w := by
    have r := (root g L.d i 0).reduced
    rw [←hx] at r
    have vnat : t.x.natAbs = t.x.toNat := by omega
    rw [vnat] at r
    exact r
  have eqA : t.y.toNat^3=t.x.toNat^3+t.A.toNat*w^3 := by
    zify; rw [yy,xx,aa,←hd]; linarith only [t.a]
  have eqB : t.z.toNat^3=t.x.toNat^3+t.B.toNat*w^3 := by
    zify; rw [zz,xx,bb,←hd]; linarith only [t.b]
  have cap : t.B.toNat≤(L.a 2).toNat^3 := by
    zify; rw [bb,vv,hB]; linarith only [pow_pos az.1 3]
  have lt1 : t.x.toNat<t.y.toNat := by zify; rw [xx,yy]; exact t.xy
  have lt2 : t.y.toNat<t.z.toNat := by zify; rw [yy,zz]; exact t.yz
  have h := (RowTwoSplitBound.supported_bound (root g L.d i 0).den_pos hp hq sp sq pq supp
    cp lt1 lt2 eqA eqB cap).1
  have h' : (w:ℤ) ≤ 6*((L.a 2).toNat:ℤ)^2 := by exact_mod_cast h
  rwa [vv] at h'

/-- A numerical range from the normalized height of one three-root line,
when each remaining reduced row denominator has at most two split primes. -/
theorem two_split_height (prim : Primitive g)
    (few : ∀ i, i≠L.r → TwoSplit (width g L.d i)) :
    (g 2 2)^2 < 6^5*(L.a 2)^13 := by
  let W := 6*(L.a 2)^2
  have az := sizes_of_line hg L
  have xp := az.1.trans az.2
  have Wp : 0 < W := by dsimp [W]; positivity
  have wh (i : I) : (width g L.d i : ℤ) ≤ W := by
    by_cases h : i=L.r
    · subst i; simp [width,normalized_at L]; omega
    · exact two_split_width hg L i (few i h)
  have dl : L.d ≤ W^2 := by
    have l := Nat.le_of_dvd
      (Nat.mul_pos (root g L.d (leftCol L.r) 0).den_pos (root g L.d (rightCol L.r) 0).den_pos)
      (Nat.lcm_dvd_mul (width g L.d (leftCol L.r)) (width g L.d (rightCol L.r)))
    rw [scale_eq_lcm hg L prim]
    have l' : (Nat.lcm (width g L.d (leftCol L.r)) (width g L.d (rightCol L.r)) : ℤ) ≤
        (width g L.d (leftCol L.r):ℤ)*(width g L.d (rightCol L.r):ℤ) := by exact_mod_cast l
    have m := mul_le_mul (wh (leftCol L.r)) (wh (rightCol L.r)) (Int.natCast_nonneg _) Wp.le
    exact l'.trans (by simpa only [pow_two] using m)
  have A : 0 ≤ L.a 2^3-L.a 0^3 := sub_nonneg.mpr
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone az.2.le)
  have hi := height_from_widths hg L
  have prod := mul_le_mul (pow_le_pow_left₀ L.pos.le dl 2) (wh 2) (by positivity)
    (pow_nonneg (sq_nonneg W) 2)
  have budget := mul_le_mul (show L.a 2^3-L.a 0^3 ≤ L.a 2^3 by linarith only [pow_pos az.1 3])
    prod (by positivity) (pow_nonneg xp.le 3)
  dsimp [W] at budget
  linear_combination (norm := (ring_nf; omega)) hi+budget

#print axioms two_split_height
#print axioms two_split_width
#print axioms cubed_gap
#print axioms same_width
#print axioms scale_eq_lcm
#print axioms chart
#print axioms height_from_widths
#print axioms raw_step
#print axioms normalized_at

end OMA.SemiMagicCubes.WholeSquareSingleLineHeight
