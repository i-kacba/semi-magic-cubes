import FourthLabelCubic

/-! The two consecutive root differences at a prime of the fourth denominator. -/

namespace OMA.SemiMagicCubes.FourthLabelRatio

open RowLabelDenominators Row.Differences ExclusiveDiagonalSieve ExclusiveDiagonalSignature

def roots (p : ℕ) := (List.range p).filter (fun x => (x*x+x+1)%p == 0)

def charactersMatch (p x a b c : ℕ) :=
  b%p != 0 && cubeEq p a (b*x) && cubeEq p c (b*(1+x))

private theorem char_eq {p : ℕ} [Fact p.Prime] (exp : 3*((p-1)/3) = p-1)
    {a b k i j : ℕ} (hi : (i : ZMod p) ≠ 0) (hj : (j : ZMod p) ≠ 0)
    (h : (a : ZMod p)*i^3 = ((b*k : ℕ) : ZMod p)*j^3) :
    cubeEq p a (b*k) = true := by
  have eq := congrArg (fun z : ZMod p => z^((p-1)/3)) h
  simp only [mul_pow, ←pow_mul, exp, ZMod.pow_card_sub_one_eq_one hi,
    ZMod.pow_card_sub_one_eq_one hj, mul_one] at eq
  simp only [cubeEq, beq_iff_eq, ← Nat.pow_mod]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast at eq ⊢; exact eq)

/-- The residue q/t must be a root of X²+X+1. Its value and 1+q/t give both
necessary comparisons between cubic characters of the three twists. -/
theorem root_test (r : Row) (s : r.Differences) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ r.rootDen 3) : ∃ x ∈ roots p, charactersMatch p x (s.twist 0) (s.twist 1) (s.twist 2) = true := by
  let : Fact p.Prime := ⟨hp⟩
  have split := ((r.prime_dvd_rootDen_iff hp 3).mp hd).2.1
  have exp : 3*((p-1)/3)=p-1 := by omega
  have nz (i : Fin 4) (hne : i ≠ 3) : (r.rootDen i : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,(ZMod.natCast_eq_zero_iff _ _).mp h,hd⟩) (r.rootDen_coprime hne)
  have ht : (s.t : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,(ZMod.natCast_eq_zero_iff _ _).mp h,hd⟩) (FourthLabelCubic.t_coprime r s)
  have nn := (ZMod.natCast_eq_zero_iff s.norm p).mpr
    ((hd.trans (dvd_pow_self _ (by decide : 3 ≠ 0))).trans s.fourth_cube_dvd_norm)
  change ((s.q^2+s.q*s.t+s.t^2:ℕ):ZMod p)=0 at nn
  push_cast at nn
  let x := (s.q : ZMod p)/s.t
  have xt : x*(s.t:ZMod p)=s.q := div_mul_cancel₀ _ ht
  have root : x*x+x+1=0 := by
    dsimp [x]
    field_simp [ht]
    linear_combination nn
  have mem : x.val ∈ roots p := by
    rw [roots,List.mem_filter]
    refine ⟨List.mem_range.mpr x.val_lt, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd ?_)⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa using root
  have e0 : (s.q : ZMod p) = (s.twist 0 : ZMod p)*(r.rootDen 0 : ZMod p)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (s.step_eq_twist 0)
  have e1 : (s.t : ZMod p) = (s.twist 1 : ZMod p)*(r.rootDen 1 : ZMod p)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (s.step_eq_twist 1)
  have e2 : (s.v : ZMod p) = (s.twist 2 : ZMod p)*(r.rootDen 2 : ZMod p)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (s.step_eq_twist 2)
  have hb : (s.twist 1)%p ≠ 0 := by
    intro z
    have zero := (ZMod.natCast_eq_zero_iff (s.twist 1) p).mpr (Nat.dvd_of_mod_eq_zero z)
    exact ht (by rw [e1,zero,zero_mul])
  refine ⟨x.val, mem, ?_⟩
  simp only [charactersMatch, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨hb, char_eq exp (nz 0 (by decide)) (nz 1 (by decide)) ?_⟩,
    char_eq exp (nz 2 (by decide)) (nz 1 (by decide)) ?_⟩
  · push_cast
    rw [ZMod.natCast_zmod_val, ←e0, ←xt, e1]
    ring
  · push_cast
    rw [ZMod.natCast_zmod_val, ←e2]
    change ((s.q+s.t:ℕ):ZMod p) = _
    push_cast
    rw [←xt, e1]
    ring

def rejects (p : ℕ) :=
  let rs := roots p
  seven.all fun (a,b,c) => !(rs.any fun x => charactersMatch p x a b c)

def forbidden : List ℕ := [13,31,37,43,61,79,103,151,199,271,277,283,349,409,
  463,523,547,571,577,607,613,631,691,733,823,853,859,967]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem table : (List.range 1001).filter (fun p => FourthLabelCubic.eligible p && rejects p) = forbidden := by
  decide +kernel

/-- Among split primes at most 1000, precisely those listed fail both
character comparisons for every choice of class and root. -/
theorem table_iff {p : ℕ} (hp : p.Prime) (hs : p%3=1) (bound : p≤1000) :
    p ∈ forbidden ↔ rejects p=true := by
  rw [←table,List.mem_filter]
  simp only [FourthLabelCubic.prime_eligible hp hs, Bool.true_and, List.mem_range,
    show p<1001 by omega, true_and]

theorem excluded (r : Row) (hH : r.H=152551) (hK : r.K=8727992) {p : ℕ} (mem : p ∈ forbidden) :
    ¬p ∣ r.rootDen 3 := by
  have prime : ∀ l ∈ forbidden, l.Prime := by decide +kernel
  have bound : ∀ l ∈ forbidden, l≤1000 := by decide +kernel
  have hp := prime p mem
  intro hd
  have bad := (table_iff hp (((r.prime_dvd_rootDen_iff hp 3).mp hd).2.1) (bound p mem)).mp mem
  obtain ⟨x,hx,good⟩ := root_test r r.differences hp hd
  have fail := List.all_eq_true.mp bad _ (ExclusiveDiagonalSignatureRow.row_seven r hH hK)
  change (!(roots p).any (fun n => charactersMatch p n _ _ _)) = true at fail
  have ok : (roots p).any (fun n => charactersMatch p n (r.differences.twist 0)
      (r.differences.twist 1) (r.differences.twist 2)) = true := List.any_eq_true.mpr ⟨x,hx,good⟩
  simp [ok] at fail

#print axioms root_test
#print axioms table
#print axioms table_iff
#print axioms excluded

end OMA.SemiMagicCubes.FourthLabelRatio
