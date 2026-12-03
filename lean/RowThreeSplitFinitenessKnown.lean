import RowThreeSplitFiniteness
import RowThreeSplitMasks

/-! At the two known label values for each line, positive ordered uniqueness
identifies the corresponding base at scale 133. -/

namespace OMA.SemiMagicCubes.RowThreeSplitFiniteness

private def smallLabel (i : Fin 4) := (RowThreeSplitMasks.known i)[0]!
private def largeLabel (i : Fin 4) := (RowThreeSplitMasks.known i)[1]!

private theorem small_row (i : Fin 4) :
    onLine 152551 8727992 (smallLabel i) i (1520875/27) := by
  refine ⟨115/63,504/63,by norm_num,by norm_num,by norm_num [D,N],?_,by norm_num [D]⟩
  fin_cases i <;> norm_num [smallLabel,RowThreeSplitMasks.known,normalForm]

private theorem large_row (i : Fin 4) :
    onLine 152551 8727992 (largeLabel i) i 13824 := by
  refine ⟨24/31,182/31,by norm_num,by norm_num,by norm_num [D,N],?_,by norm_num [D]⟩
  fin_cases i <;> norm_num [largeLabel,RowThreeSplitMasks.known,normalForm]

/-- At scale 133 all eight known line-label pairs specify their positive starting
cube values uniquely. The smaller label is the (115,178,619)/3 row in each pair. -/
theorem known_start {i : Fin 4} {n : ℕ} {s : ℚ} (hn : n∈RowThreeSplitMasks.known i)
    (hs : onLine 152551 8727992 n i s) : s=13824 ∨ s=1520875/27 := by
  have cases : n=smallLabel i ∨ n=largeLabel i := by
    fin_cases i <;> simpa [smallLabel,largeLabel,RowThreeSplitMasks.known] using hn
  rcases cases with rfl | rfl
  · right
    apply unique_start (by norm_num) _ hs (small_row i)
    fin_cases i <;> norm_num [smallLabel,RowThreeSplitMasks.known]
  · left
    apply unique_start (by norm_num) _ hs (large_row i)
    fin_cases i <;> norm_num [largeLabel,RowThreeSplitMasks.known]

/-- Any primitive-coordinate presentation from ThirdRowDenominator.compatible_iff
and any known label satisfying the integer line law force one of the two known
bases. The assertion needs only positivity and the displayed equations. -/
theorem base_of_known {T : ℚ} {w a b c n : ℕ} {i : Fin 4} (ht : 0<T) (hw : 0<w)
    (ha : T.num.natAbs=a^3) (hd : T.den=133*w^3)
    (hb : b^3=a^3+152551*w^3) (hc : c^3=a^3+8727992*w^3)
    (hn : n∈RowThreeSplitMasks.known i)
    (line : n*RowThreeSplitLines.form a b c i+3*152551*(c-a)=3*8727992*(b-a)) :
    T=13824/133 ∨ T=1520875/3591 := by
  have pos : 0<T.num := Rat.num_pos.mpr ht
  have npos : 0<T.num.natAbs := Int.natAbs_pos.mpr pos.ne'
  have ap : 0<a := by
    by_contra! no
    have az : a=0 := by omega
    rw [ha,az] at npos
    norm_num at npos
  have wp : 0<w^3 := pow_pos hw _
  have ab : a<b := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have bc : b<c := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have j := Int.natAbs_of_nonneg pos.le
  have nr : (T.num:ℚ)=(T.num.natAbs:ℚ) := (congrArg (fun z : ℤ => (z:ℚ)) j).symm.trans (Int.cast_natCast _)
  have e := T.mul_den_eq_num
  rw [nr,hd,ha] at e
  push_cast at e
  have sw : (133*T)*(w:ℚ)^3=(a:ℚ)^3 := by linear_combination e
  have st : onLine 152551 8727992 n i (133*T) :=
    normalize (by exact_mod_cast ap) (by exact_mod_cast ab) (by exact_mod_cast bc)
      (by exact_mod_cast hb) (by exact_mod_cast hc) sw (cast_line i ab.le bc.le line)
  rcases known_start hn st with e | e
  · left; linarith only [e]
  · right; linarith only [e]

#print axioms known_start
#print axioms base_of_known

end OMA.SemiMagicCubes.RowThreeSplitFiniteness
