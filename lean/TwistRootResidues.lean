import FiveTwistDenominators

/-! Equality of the three root residues recovers the scale-133 twist. -/
namespace OMA.SemiMagicCubes.TwistRootResidues

open RowLabelDenominators FiveTwistDenominators

/-- Pair order is (a,b), (b,c), (a,c). -/
def equalPairs (p : ℕ) (r : Row) : Bool × Bool × Bool :=
  (decide (r.a ≡ r.b [MOD p]), decide (r.b ≡ r.c [MOD p]), decide (r.a ≡ r.c [MOD p]))

def dividesPairs (p e : ℕ) (t : ℕ × ℕ × ℕ) : Bool × Bool × Bool :=
  (decide (p ∣ e*t.1), decide (p ∣ e*t.2.1), decide (p ∣ e*t.2.2))

theorem units_at_gap_prime (r : Row) {p : ℕ} (hp : p.Prime)
    (ph : p ∣ r.H) (pk : p ∣ r.K) (h3 : ¬p^3 ∣ r.H) :
    ¬p ∣ r.a ∧ ¬p ∣ r.b ∧ ¬p ∣ r.c := by
  let : Fact p.Prime := ⟨hp⟩
  have cube {y g : ℕ} (eq : y^3 = r.a^3+g*r.w^3) (hd : p∣g) :
      p ∣ y ↔ p ∣ r.a := by
    have e := congrArg (fun n : ℕ => (n : ZMod p)) eq
    push_cast at e
    rw [(ZMod.natCast_eq_zero_iff ..).mpr hd,zero_mul,add_zero] at e
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      rw [h,zero_pow (by decide : 3 ≠ 0)] at e
      exact eq_zero_of_pow_eq_zero e.symm
    · intro h
      rw [h,zero_pow (by decide : 3 ≠ 0)] at e
      exact eq_zero_of_pow_eq_zero e
  have b := cube r.hb ph
  have c := cube r.hc pk
  have a : ¬p∣r.a := by
    intro ha
    have w : ¬p∣r.w := fun hw => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,ha,hw⟩) r.cop
    exact h3 (ExclusiveDiagonalSignature.cube_dvd hp r.hb w ha (b.mpr ha))
  exact ⟨a, fun h => a (b.mp h), fun h => a (c.mp h)⟩

/-- At a prime other than three dividing both gaps, with p³ ∤ H, the
root collisions are read directly from the multiplier and the three twists. -/
theorem equalPairs_eq (r : Row) {p e : ℕ} (hp : p.Prime) (p3 : ¬p ∣ 3)
    (ph : p ∣ r.H) (pk : p ∣ r.K) (h3 : ¬p^3 ∣ r.H)
    (he : 3*r.differences.h = e*(r.w/∏ i : Fin 4,r.rootDen i)^3) :
    equalPairs p r = dividesPairs p e (twist r) := by
  let : Fact p.Prime := ⟨hp⟩
  have units := units_at_gap_prime r hp ph pk h3
  have cell (i : Fin 3) {x y g d : ℕ} (dy : y=x+r.differences.step i*r.differences.h)
      (hx : ¬p∣x) (pg : p∣g)
      (ne : 3*g*d^3=e*r.differences.twist i*ResidualRowNorms.norm x y) :
      (x ≡ y [MOD p]) ↔ p ∣ e*r.differences.twist i := by
    constructor
    · intro hxy
      have pn : p ∣ e*r.differences.twist i*ResidualRowNorms.norm x y := by
        rw [←ne]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pg 3) _
      apply (hp.dvd_mul.mp pn).resolve_right
      intro div
      have z := (ZMod.natCast_eq_zero_iff ..).mpr div
      unfold ResidualRowNorms.norm at z
      push_cast at z
      rw [←(ZMod.natCast_eq_natCast_iff x y p).mpr hxy] at z
      have z' : (3:ZMod p)*(x:ZMod p)^2=0 := by linear_combination z
      exact (mul_ne_zero (show (3:ZMod p) ≠ 0 from fun h => p3 ((ZMod.natCast_eq_zero_iff 3 p).mp h))
        (pow_ne_zero 2 (fun h => hx ((ZMod.natCast_eq_zero_iff x p).mp h)))) z'
    · intro et
      have d : p ∣ r.differences.step i*r.differences.h := by
        rcases hp.dvd_mul.mp et with pe|pt
        · have mul : p ∣ 3*r.differences.h := he ▸ dvd_mul_of_dvd_left pe _
          exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp mul).resolve_left p3) _
        · rw [r.differences.step_eq_twist]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pt _) _
      rw [dy]
      simpa only [Nat.add_zero] using ((Nat.modEq_zero_iff_dvd.mpr d).add_left x).symm
  obtain ⟨f,m,z⟩ := ResidualRowNorms.norm_equations r r.differences he
  have ab := cell 0 r.differences.b_eq units.1 ph f
  have bc := cell 1 r.differences.c_eq units.2.1 (Nat.dvd_sub pk ph) m
  have ac := cell 2 r.differences.c_eq_a units.1 pk z
  simp only [equalPairs, dividesPairs, ab, bc, ac]

abbrev Profile := (ℕ × ℕ × ℕ) × (Bool × Bool × Bool) × (Bool × Bool × Bool)

def profiles : List Profile :=
  [((1,7,8),(true,true,true),(false,false,false)),
   ((31,151,182),(false,false,true),(false,false,false)),
   ((37,1,38),(false,false,false),(false,false,true)),
   ((4921,1,8),(true,false,false),(true,false,false)),
   ((1147,64477,65624),(true,true,true),(true,true,true))]

theorem row_profile (r : Row) (hH : r.H=152551) (hK : r.K=8727992) :
    (twist r, equalPairs 7 r, equalPairs 19 r) ∈ profiles := by
  obtain ⟨e,_,he,hm⟩ := row_choices r hH hK [] (by simp)
  have f (p : ℕ) (hp : p.Prime) (p3 : ¬p∣3) (h : p∣152551) (k : p∣8727992)
      (n : ¬p^3∣152551) := equalPairs_eq r hp p3 (hH ▸ h) (hK ▸ k) (hH ▸ n) he
  rw [f 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      f 19 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have check : (choices true [] ++ choices false []).all (fun t =>
    profiles.contains (t.2,dividesPairs 7 t.1 t.2,dividesPairs 19 t.1 t.2)) = true := by decide +kernel
  apply List.contains_iff_mem.mp
  apply List.all_eq_true.mp check (e, twist r)
  apply List.mem_append.mpr
  cases h : decide (3 ∣ r.w) <;> simp only [h] at hm
  · exact Or.inr hm
  · exact Or.inl hm

/-- The two equality profiles identify one twist without the denominator or
the root numerators as extra input. -/
def identify (s t : Bool × Bool × Bool) : Option (ℕ × ℕ × ℕ) :=
  (profiles.find? fun row => row.2 == (s,t)).map Prod.fst

theorem recover_twist (r : Row) (hH : r.H=152551) (hK : r.K=8727992) :
    identify (equalPairs 7 r) (equalPairs 19 r) = some (twist r) := by
  have table : profiles.all (fun s => identify s.2.1 s.2.2 == some s.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp table _ (row_profile r hH hK))

/-- When 3 divides the primitive denominator, the first numerator modulo 7
alone distinguishes the two remaining twists. -/
theorem first_residue (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (hw : 3 ∣ r.w) :
    (twist r = (1,7,8) ∧ (r.a%7 = 3 ∨ r.a%7 = 4)) ∨
    (twist r = (1147,64477,65624) ∧ (r.a%7 = 1 ∨ r.a%7 = 6)) := by
  obtain ⟨e,_,he,hm⟩ := row_choices r hH hK [] (by simp)
  have f := (ResidualRowNorms.norm_equations r r.differences he).1
  let d := (∏ i : Fin 4,r.rootDen i)/r.rootDen 0
  change 3*r.H*d^3=e*r.differences.twist 0*ResidualRowNorms.norm r.a r.b at f
  have ab := congrArg (fun n : ℕ => (n : ZMod 7)) r.differences.b_eq
  push_cast at ab
  rw [(ZMod.natCast_eq_zero_iff ..).mpr (seven_dvd_content r hH hK hw),mul_zero,add_zero] at ab
  have na := (units_at_gap_prime r (p:=7) (by decide)
    (by rw [hH]; decide) (by rw [hK]; decide) (by rw [hH]; decide)).1
  have nz : (r.a : ZMod 7) ≠ 0 := fun h => na ((ZMod.natCast_eq_zero_iff ..).mp h)
  have scaled {v t : ℕ} (ev : e = 7*v) (ta : r.differences.twist 0 = t) :
      3*21793*(d : ZMod 7)^3 = (v : ZMod 7)*t*(3*(r.a : ZMod 7)^2) := by
    rw [hH,ev,ta] at f
    have fn : 3*21793*d^3 = v*t*ResidualRowNorms.norm r.a r.b := by nlinarith only [f]
    have cast := congrArg (fun n : ℕ => (n : ZMod 7)) fn
    push_cast [ResidualRowNorms.norm] at cast
    rw [ab] at cast
    linear_combination cast
  simp only [hw,decide_true,no_prime_table.1,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with u|u
  · have et : e = 7 := congrArg Prod.fst u
    have cl : twist r = (1,7,8) := congrArg Prod.snd u
    have f7 := scaled (v:=1) (t:=1) et (congrArg Prod.fst cl)
    have check : ∀ a d : ZMod 7, a≠0 →
        3*21793*d^3 = (1:ZMod 7)*1*(3*a^2) → a=3 ∨ a=4 := by decide +kernel
    refine Or.inl ⟨cl,?_⟩
    rcases check _ _ nz f7 with h|h
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff' r.a 3 7).mp h)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff' r.a 4 7).mp h)
  · have et : e = 133 := congrArg Prod.fst u
    have cl : twist r = (1147,64477,65624) := congrArg Prod.snd u
    have f7 := scaled (v:=19) (t:=1147) et (congrArg Prod.fst cl)
    have check : ∀ a d : ZMod 7, a≠0 →
        3*21793*d^3 = (19:ZMod 7)*1147*(3*a^2) → a=1 ∨ a=6 := by decide +kernel
    refine Or.inr ⟨cl,?_⟩
    rcases check _ _ nz f7 with h|h
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff' r.a 1 7).mp h)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff' r.a 6 7).mp h)


#print axioms units_at_gap_prime
#print axioms equalPairs_eq
#print axioms row_profile
#print axioms recover_twist
#print axioms first_residue
end OMA.SemiMagicCubes.TwistRootResidues
