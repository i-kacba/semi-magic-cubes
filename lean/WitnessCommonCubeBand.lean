import WitnessTwoShiftBandControl

/-! Join the two third-column difference curves at their middle cube. -/

namespace OMA.WitnessCommonCubeBand

open OMA.WitnessTwoShiftBand (IsRepresentation reps reps_exact scale_num picked)
open OMA.WitnessRankTwoGap (cubeNat value)
open OMA.WitnessTransposedSecants (Rows Aligned gap offset square total six_sums)

def D0 : ℕ := 4387^3-1158^3
def D1 : ℕ := 22774^3-4387^3
def scale (m : ℕ) : ℕ := 386*m

def rows : Rows := ⟨3,picked.2,59,22,picked.1,60⟩

theorem rows_checked :
    Aligned rows ∧ gap rows=(D0:ℚ)/386^3 ∧ offset rows=((D0+D1:ℕ):ℚ)/386^3 := by
  decide +kernel

def firstPairs (m : ℕ) : List (ℕ × ℕ) := reps (D0*m^3)
def nextCube (m b : ℕ) : ℕ := b^3+D1*m^3
def joined (m : ℕ) : List (ℕ × ℕ) :=
  (firstPairs m).filter (fun p => cubeNat (nextCube m p.2))

theorem join_exact {m a b : ℕ} :
    (a,b) ∈ joined m ↔ IsRepresentation (D0*m^3) a b ∧ ∃ c : ℕ, nextCube m b=c^3 := by
  simp only [joined,firstPairs,List.mem_filter,reps_exact,cubeNat,beq_iff_eq]
  constructor
  · intro h
    exact ⟨h.1,Nat.nthRoot 3 (nextCube m b),h.2.symm⟩
  · rintro ⟨h,c,hc⟩
    exact ⟨h,by rw [hc,Nat.nthRoot_pow (by decide : 3≠0)]⟩

theorem scale_to_nat {q : ℚ} {s : ℕ} (hq : 0<q) (hs : 0<s) (hd : q.den∣s) :
    ∃ a : ℕ, 0<a ∧ (a:ℚ)=(s:ℚ)*q := by
  obtain ⟨k,hk⟩ := hd
  have he : ((q.num.natAbs*k : ℕ):ℚ)=(s:ℚ)*q := by
    push_cast
    rw [scale_num hq,hk,Nat.cast_mul]
    ring
  have hpos : 0<((q.num.natAbs*k : ℕ):ℚ) := by rw [he]; positivity
  exact ⟨q.num.natAbs*k,by exact_mod_cast hpos,he⟩

theorem scaled_gap {m D a b : ℕ} {x y : ℚ} (ha : (a:ℚ)=(scale m:ℚ)*x)
    (hb : (b:ℚ)=(scale m:ℚ)*y) (h : x^3+(D:ℚ)/386^3=y^3) :
    a^3+D*m^3=b^3 := by
  have he : ((a^3+D*m^3:ℕ):ℚ)=((b^3:ℕ):ℚ) := by
    push_cast
    rw [ha,hb]
    unfold scale
    push_cast
    linear_combination ((386:ℚ)*(m:ℚ))^3*h
  exact_mod_cast he

theorem rational_match {m : ℕ} {x y z : ℚ} (hm : 0 < m)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (dx : x.den ∣ scale m) (dy : y.den ∣ scale m) (dz : z.den ∣ scale m)
    (hxy : x^3+(D0:ℚ)/386^3=y^3) (hyz : y^3+(D1:ℚ)/386^3=z^3) :
    ∃ a b : ℕ, (a,b)∈joined m ∧ (a:ℚ)=(scale m:ℚ)*x := by
  have hs : 0 < scale m := by unfold scale; positivity
  obtain ⟨a,ha,ha'⟩ := scale_to_nat hx hs dx
  obtain ⟨b,_,hb'⟩ := scale_to_nat hy hs dy
  obtain ⟨c,_,hc'⟩ := scale_to_nat hz hs dz
  have h₀ := scaled_gap ha' hb' hxy
  have h₁ := scaled_gap hb' hc' hyz
  have hD : 0 < D0*m^3 := Nat.mul_pos (by decide) (Nat.pow_pos hm)
  have hlt : a^3 < b^3 := by omega
  have hab := (Nat.pow_left_strictMono (n := 3) (by decide)).lt_iff_lt.mp hlt
  exact ⟨a,b,join_exact.mpr ⟨⟨ha,hab,h₀⟩,c,h₁⟩,ha'⟩

theorem forced_sums {x y : ℚ} (h : x^3+(D0:ℚ)/386^3=y^3) :
    (∀ i, ∑ j, square rows (y,x) i j=total rows (y,x)) ∧
      (∀ j, ∑ i, square rows (y,x) i j=total rows (y,x)) := by
  apply six_sums rows_checked.1
  rw [rows_checked.2.1]
  simp [value]
  linarith only [h]

def marked (m : ℕ) : List (ℕ × ℕ) := [(8492*m,8859*m),(1158*m,4387*m)]

theorem repeats_of_joined_marked {m : ℕ} (hm : 0 < m) (hs : joined m=marked m)
    {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (dx : x.den ∣ scale m) (dy : y.den ∣ scale m) (dz : z.den ∣ scale m)
    (hxy : x^3+(D0:ℚ)/386^3=y^3) (hyz : y^3+(D1:ℚ)/386^3=z^3) :
    x=3 ∨ x=22 := by
  obtain ⟨a,b,ha,he⟩ := rational_match hm hx hy hz dx dy dz hxy hyz
  simp only [hs,marked,List.mem_cons,List.mem_nil_iff,Prod.mk.injEq,or_false] at ha
  have hn : (scale m:ℚ)≠0 := by unfold scale; positivity
  rcases ha with ⟨ha,_⟩ | ⟨ha,_⟩
  · right
    apply mul_left_cancel₀ hn
    rw [← he,ha]
    unfold scale
    push_cast
    ring
  · left
    apply mul_left_cancel₀ hn
    rw [← he,ha]
    unfold scale
    push_cast
    ring

end OMA.WitnessCommonCubeBand

#print axioms OMA.WitnessCommonCubeBand.rows_checked
#print axioms OMA.WitnessCommonCubeBand.join_exact
#print axioms OMA.WitnessCommonCubeBand.scale_to_nat
#print axioms OMA.WitnessCommonCubeBand.scaled_gap
#print axioms OMA.WitnessCommonCubeBand.rational_match
#print axioms OMA.WitnessCommonCubeBand.forced_sums
#print axioms OMA.WitnessCommonCubeBand.repeats_of_joined_marked
