import Scale133GenusTwo8192Extra

/-! A consequence for primitive integer numerators independent of the global elliptic group. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

namespace Place

variable {p : ℕ} [Fact p.Prime] {D : Place p}

def noZeroStarts (D : Place p) :=
  D.starts 0=false ∧ D.starts (-152551)=false ∧ D.starts (-8727992)=false

private theorem field_common_factor (v : D.Valid) (empty : D.noZeroStarts)
    {a b c w : ZMod p} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (abc : a*b*c=0) : a=0 ∧ b=0 ∧ c=0 ∧ w=0 := by
  have someZero : a=0 ∨ b=0 ∨ c=0 := by simpa [mul_eq_zero,or_assoc] using abc
  by_cases hw : w=0
  · have eb : b^3=a^3 := by simpa [hw] using bg
    have ec : c^3=a^3 := by simpa [hw] using cg
    have hb : b=0 ↔ a=0 := by simpa using Iff.of_eq (congrArg (fun x : ZMod p => x=0) eb)
    have hc : c=0 ↔ a=0 := by simpa using Iff.of_eq (congrArg (fun x : ZMod p => x=0) ec)
    tauto
  let s := (a/w)^3
  have eb : (b/w)^3=s+152551 := by dsimp [s]; rw [div_pow,div_pow]; field_simp [hw]; linear_combination bg
  have ec : (c/w)^3=s+8727992 := by dsimp [s]; rw [div_pow,div_pow]; field_simp [hw]; linear_combination cg
  have cube (y : ZMod p) : D.hit (y^3)=true := by
    simpa only [Place.cubeTest,ZMod.natCast_zmod_val] using every_spec v.cubes y.val_lt
  have ok : D.starts s=true := by simp only [Place.starts,←eb,←ec,cube,Bool.and_self,s]
  obtain ⟨z,x,y⟩ := empty
  rcases someZero with ha|hb|hc
  · have e : s=0 := by simp [s,ha]
    simp [e,z] at ok
  · have e : s+152551=0 := by rw [←eb]; simp [hb]
    simp [eq_neg_of_add_eq_zero_left e,x] at ok
  · have e : s+8727992=0 := by rw [←ec]; simp [hc]
    simp [eq_neg_of_add_eq_zero_left e,y] at ok

theorem common_factor (v : D.Valid) (empty : D.noZeroStarts) {a b c w : ℕ}
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3) (h : p∣a*b*c) :
    p∣a ∧ p∣b ∧ p∣c ∧ p∣w := by
  have e : (a:ZMod p)*b*c=0 := by simpa only [←Nat.cast_mul,ZMod.natCast_eq_zero_iff] using h
  have f := field_common_factor v empty
    (by simpa using congrArg (fun n : ℕ => (n:ZMod p)) bg)
    (by simpa using congrArg (fun n : ℕ => (n:ZMod p)) cg) e
  simpa only [ZMod.natCast_eq_zero_iff] using f

end Place

theorem numerator_common_factor {p a b c w : ℕ} (hp : p∈[16927,49297,1999,4789,7393])
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3) (h : p∣a*b*c) :
    p∣a ∧ p∣b ∧ p∣c ∧ p∣w := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact Place.common_factor valid16927 (by unfold Place.noZeroStarts; decide +kernel) bg cg h
  · exact Place.common_factor valid49297 (by unfold Place.noZeroStarts; decide +kernel) bg cg h
  · exact Place.common_factor valid1999 (by unfold Place.noZeroStarts; decide +kernel) bg cg h
  · exact Place.common_factor valid4789 (by unfold Place.noZeroStarts; decide +kernel) bg cg h
  · exact Place.common_factor valid7393 (by unfold Place.noZeroStarts; decide +kernel) bg cg h

/-- The numerator product of a reduced scale-133 row is coprime to all five
new sieve primes, regardless of the rank or any reduction-map hypothesis. -/
theorem primitive_numerators {a b c w : ℕ} (red : a.Coprime w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3) :
    gainedPrimes.Coprime (a*b*c) := by
  have term {p : ℕ} (hp : p.Prime) (mem : p∈[16927,49297,1999,4789,7393]) : p.Coprime (a*b*c) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨x,_,_,y⟩ := numerator_common_factor mem bg cg h
    have d := Nat.dvd_gcd x y
    rw [red.gcd_eq_one] at d
    exact hp.not_dvd_one d
  exact ((((term (p:=16927) (by norm_num) (by decide)).mul_left
    (term (p:=49297) (by norm_num) (by decide))).mul_left
    (term (p:=1999) (by norm_num) (by decide))).mul_left
    (term (p:=4789) (by norm_num) (by decide))).mul_left
    (term (p:=7393) (by norm_num) (by decide))

/-- Apply the primitive-numerator exclusion directly to the given rational shape. -/
theorem compatible_numerators {T : ℚ} (row : ThirdRowDenominator.Compatible T) :
    ∃ a b c w : ℕ, 0<w ∧ T.num.natAbs=a^3 ∧ T.den=133*w^3 ∧
      b^3=a^3+152551*w^3 ∧ c^3=a^3+8727992*w^3 ∧ gainedPrimes.Coprime (a*b*c) := by
  obtain ⟨_,a,b,c,w,hw,ha,hd,bg,cg⟩ := ThirdRowDenominator.compatible_iff.mp row
  have da : a∣T.num.natAbs := ⟨a^2,by rw [ha]; ring⟩
  have dw : w∣T.den := ⟨133*w^2,by rw [hd]; ring⟩
  exact ⟨a,b,c,w,hw,ha,hd,bg,cg,primitive_numerators (Nat.Coprime.of_dvd da dw T.reduced) bg cg⟩

#print axioms compatible_numerators

#print axioms numerator_common_factor
#print axioms primitive_numerators

end OMA.SemiMagicCubes.Scale133Local.High
