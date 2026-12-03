import FourthLabelRatio

/-! Character restrictions at the primes of the three difference denominators. -/

namespace OMA.SemiMagicCubes.DifferencePrimeCharacters

open RowLabelDenominators Row.Differences ExclusiveDiagonalSieve

/-- At each split prime of one primitive step the other two coefficients have
the same cubic character and are units. No fixed row gaps are assumed. -/
theorem step_characters (r : Row) (s : r.Differences) {p : ℕ} (hp : p.Prime) (hs : p%3=1) :
    (p ∣ s.q → ¬p ∣ s.twist 1 ∧ cubeEq p (s.twist 1) (s.twist 2) = true) ∧
    (p ∣ s.t → ¬p ∣ s.twist 0 ∧ cubeEq p (s.twist 0) (s.twist 2) = true) ∧
    (p ∣ s.v → ¬p ∣ s.twist 0 ∧ cubeEq p (s.twist 0) (s.twist 1) = true) := by
  have he : 3*((p-1)/3)=p-1 := by omega
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have ev : Even ((p-1)/3) := by exact ⟨(p-1)/6,by omega⟩
  have qv : s.q.Coprime s.v := Nat.coprime_self_add_right.mpr s.cop
  have tv : s.t.Coprime s.v := Nat.coprime_add_self_right.mpr s.cop.symm
  have eq0 : s.q=s.twist 0*r.rootDen 0^3 := s.step_eq_twist 0
  have eq1 : s.t=s.twist 1*r.rootDen 1^3 := s.step_eq_twist 1
  have eq2 : s.v=s.twist 2*r.rootDen 2^3 := s.step_eq_twist 2
  have ez : (s.q:ZMod p)+(s.t:ZMod p)=(s.v:ZMod p) := by simp [v]
  constructor
  · intro h
    have hu := not_dvd_of_coprime hp s.cop h
    have hv := not_dvd_of_coprime hp qv h
    rw [eq1] at hu
    refine ⟨fun d => hu (dvd_mul_of_dvd_left d _),cube_ratio hp he ev hu (eq2 ▸ hv) ?_⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_add] at ez
    rw [←eq1,←eq2,ez]
  constructor
  · intro h
    have hu := not_dvd_of_coprime hp s.cop.symm h
    have hv := not_dvd_of_coprime hp tv h
    rw [eq0] at hu
    refine ⟨fun d => hu (dvd_mul_of_dvd_left d _),cube_ratio hp he ev hu (eq2 ▸ hv) ?_⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,add_zero] at ez
    rw [←eq0,←eq2,ez]
  · intro h
    have hu := not_dvd_of_coprime hp qv.symm h
    have hv := not_dvd_of_coprime hp tv.symm h
    rw [eq0] at hu
    refine ⟨fun d => hu (dvd_mul_of_dvd_left d _),cube_ratio hp he ev hu (eq1 ▸ hv) ?_⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,add_eq_zero_iff_eq_neg] at ez
    rw [←eq0,←eq1,ez,neg_sq]

def passes (p : ℕ) (abc : ℕ × ℕ × ℕ) (i : Fin 4) : Bool :=
  let (a,b,c) := abc
  ![b%p != 0 && cubeEq p b c, a%p != 0 && cubeEq p a c, a%p != 0 && cubeEq p a b,
    (FourthLabelRatio.roots p).any (fun n => FourthLabelRatio.charactersMatch p n a b c)] i

/-- The same coefficient triple passes the appropriate test at every prime of
every exclusive denominator, including the sum form. -/
theorem denominator_test (r : Row) (s : r.Differences) {p : ℕ} (hp : p.Prime)
    (i : Fin 4) (hd : p ∣ r.rootDen i) : passes p (s.twist 0,s.twist 1,s.twist 2) i = true := by
  obtain ⟨hq,ht,hv⟩ := step_characters r s hp (((r.prime_dvd_rootDen_iff hp i).mp hd).2.1)
  have st (j : Fin 3) (h : p ∣ r.rootDen j.castSucc) : p ∣ s.step j := by
    rw [s.step_eq_twist]
    exact dvd_mul_of_dvd_right (dvd_pow h (by decide : (3:ℕ)≠0)) _
  have ok {a b : ℕ} (u : ¬p ∣ a) (cc : cubeEq p a b=true) :
      (a%p != 0 && cubeEq p a b) = true := by
    simp [cc,show a%p≠0 from fun z => u (Nat.dvd_of_mod_eq_zero z)]
  fin_cases i
  · exact (hq (st 0 hd)).elim ok
  · exact (ht (st 1 hd)).elim ok
  · exact (hv (st 2 hd)).elim ok
  · obtain ⟨x,hx,good⟩ := FourthLabelRatio.root_test r s hp hd
    exact List.any_eq_true.mpr ⟨x,hx,good⟩

/-- If a split prime in the common denominator is absent from all four
exclusive factors, both primitive differences contain its full cubed power. -/
theorem unmarked_power (r : Row) (s : r.Differences) {p : ℕ} (hp : p.Prime)
    (pw : p ∣ r.w) (split : p%3=1) (unmarked : ∀ i, ¬p ∣ r.rootDen i) :
    (p^r.w.factorization p)^3 ∣ s.h := by
  have blocked (i : Fin 4) (mark : r.Pattern p i) : False :=
    unmarked i ((r.prime_dvd_rootDen_iff hp i).mpr
      ⟨pw,split,(r.only_iff_pattern hp pw split i).mpr mark⟩)
  have pair : p∣r.L 0 ∧ p∣r.L 1 := by
    by_cases a : p∣r.L 0
    · by_cases b : p∣r.L 1
      · exact ⟨a,b⟩
      · exact (blocked 0 ⟨a,b⟩).elim
    · by_cases b : p∣r.L 1
      · exact (blocked 1 ⟨b,a⟩).elim
      · by_cases c : p∣r.L 2
        · exact (blocked 2 ⟨c,a⟩).elim
        · exact (blocked 3 ⟨a,b,c⟩).elim
  have a := r.lift_form hp pw split pair.1
  have b := r.lift_form hp pw split pair.2
  change _ ∣ r.b-r.a at a
  change _ ∣ r.c-r.b at b
  rw [s.b_eq,Nat.add_sub_cancel_left] at a
  rw [s.c_eq,Nat.add_sub_cancel_left] at b
  simpa only [Nat.gcd_mul_right,s.cop.gcd_eq_one,one_mul] using Nat.dvd_gcd a b

/-- A prime failing all four character tests must contribute its full cubed
power to the common factor h of the consecutive differences. -/
theorem failed_tests_power (r : Row) (s : r.Differences) {p : ℕ} (hp : p.Prime)
    (pw : p ∣ r.w) (split : p%3=1)
    (fail : ∀ i, passes p (s.twist 0,s.twist 1,s.twist 2) i = false) :
    (p^r.w.factorization p)^3 ∣ s.h := by
  apply unmarked_power r s hp pw split
  intro i h
  have ok := denominator_test r s hp i h
  simp [fail i] at ok

#print axioms step_characters
#print axioms denominator_test
#print axioms unmarked_power
#print axioms failed_tests_power

end OMA.SemiMagicCubes.DifferencePrimeCharacters
