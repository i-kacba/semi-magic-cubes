import Scale133GenusTwoLocal571
import Scale133GenusTwoLocal1213
import Scale133GenusTwoLocal1321
import Scale133GenusTwoLocal1741

/-! The kernel-covered H₁ sieve at four split primes. The original integer equations
are enough for the single-prime conclusions. Global coefficients enter through LocalRep. -/

namespace OMA.SemiMagicCubes.Scale133Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Three (i j : ℕ) := (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)

instance (i j : ℕ) : Decidable (Three i j) := by unfold Three; infer_instance

private def check32 (r : ℕ) : Bool :=
  let i := r/64
  let j := r%64
  !(sieve571.allowed i j && sieve1213.allowed i j) || decide (Three (i%32) (j%32))

private def check64 (r : ℕ) : Bool :=
  let i := r/64
  let j := r%64
  !(sieve571.allowed i j && sieve1321.allowed i j && sieve1741.allowed i j) || decide (Three i j)

private theorem checked32 : every check32 4096=true := by decide +kernel
private theorem checked64 : every check64 4096=true := by decide +kernel

/-- Two local masks suffice already modulo 32. Each single mask permits an odd/odd pair. -/
theorem two_prime_classes {i j : ℕ} (hi : i<64) (hj : j<64)
    (a : sieve571.allowed i j=true) (b : sieve1213.allowed i j=true) : Three (i%32) (j%32) := by
  have h := every_spec checked32 (i:=64*i+j) (by omega)
  simpa only [check32,show (64*i+j)/64=i by omega,show (64*i+j)%64=j by omega,
    a,b,Bool.and_self,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

theorem single_masks_allow_odd :
    sieve571.allowed 1 31=true ∧ sieve1213.allowed 1 21=true ∧
    sieve1321.allowed 1 25=true ∧ sieve1741.allowed 1 41=true := by decide +kernel

/-- Three local masks suffice modulo 64. -/
theorem three_prime_classes {i j : ℕ} (hi : i<64) (hj : j<64)
    (a : sieve571.allowed i j=true) (b : sieve1321.allowed i j=true)
    (c : sieve1741.allowed i j=true) : Three i j := by
  have h := every_spec checked64 (i:=64*i+j) (by omega)
  simpa only [check64,show (64*i+j)/64=i by omega,show (64*i+j)%64=j by omega,
    a,b,c,Bool.and_self,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

/-- The excluded local elliptic coset is disjoint from every integral row. -/
theorem never_sum_at571 {a b c w : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) : ¬sieve571.RepRow a b c w 1 1 := by
  intro h
  have x := Sieve.allowed_of_row valid571 bg cg h
  exact (by decide +kernel : sieve571.allowed 1 1≠true) x

/-- At 1321 both elliptic characters vanish precisely at a zero root denominator. -/
theorem zero_character_iff {a b c w : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) :
    sieve1321.pair (rowMark (a:ZMod 1321) b c w)=0 ↔ 1321∣w := by
  constructor
  · intro h
    apply (Sieve.infinity_iff (p:=1321) a b c w).mp
    exact (Sieve.locked valid1321 a b c w bg cg).1 (by decide) h
  · intro h
    rw [(Sieve.infinity_iff (p:=1321) a b c w).mpr h]
    decide +kernel

/-- For a row integral at 1321, all three cube roots are units there. -/
theorem affine_units1321 {a b c w : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (nw : ¬1321∣w) : ¬1321∣a ∧ ¬1321∣b ∧ ¬1321∣c := by
  have hw : (w:ZMod 1321)≠0 := fun e => nw ((ZMod.natCast_eq_zero_iff w 1321).mp e)
  obtain ⟨hb,hc,h⟩ := Sieve.normalized_cells valid1321 (a:ZMod 1321) b c w
    (by simpa using congrArg (fun n : ℕ => (n : ZMod 1321)) bg)
    (by simpa using congrArg (fun n : ℕ => (n : ZMod 1321)) cg) hw
  have bad : sieve1321.cells 0=false ∧ sieve1321.cells (-152551)=false ∧
      sieve1321.cells (-8727992)=false := by decide +kernel
  simp only [←ZMod.natCast_eq_zero_iff]
  refine ⟨?_,?_,?_⟩
  · intro ea; rw [ea] at h; simp [bad.1] at h
  · intro eb
    rw [eb,zero_div,zero_pow (by decide : 3≠0)] at hb
    have e : ((a:ZMod 1321)/w)^3= -152551 := by linear_combination -hb
    rw [e,bad.2.1] at h; contradiction
  · intro ec
    rw [ec,zero_div,zero_pow (by decide : 3≠0)] at hc
    have e : ((a:ZMod 1321)/w)^3= -8727992 := by linear_combination -hc
    rw [e,bad.2.2] at h; contradiction

/-- Input separated from the finite checks. The same two residue coefficients specialize
at all three primes and both degree-one embeddings at each prime. -/
def CommonRep (a b c w i j : ℕ) := sieve571.RepRow a b c w i j ∧
    sieve1321.RepRow a b c w i j ∧ sieve1741.RepRow a b c w i j

theorem row_classes64 {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (hi : i<64) (hj : j<64) (r : CommonRep a b c w i j) :
    Three i j := three_prime_classes hi hj (Sieve.allowed_of_row valid571 bg cg r.1)
      (Sieve.allowed_of_row valid1321 bg cg r.2.1) (Sieve.allowed_of_row valid1741 bg cg r.2.2)

private theorem combine_primes {x y : ℕ} (a : x ≡ y [MOD 571]) (b : x ≡ y [MOD 1321])
    (c : x ≡ y [MOD 1741]) : x ≡ y [MOD 1313220631] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (m:=571*1321) (n:=1741) (by decide +kernel)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 571 1321)).mp ⟨a,b⟩,c⟩

theorem localA_product {a b c w : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (r : CommonRep a b c w 1 0) :
    103*a*b ≡ 660*c*w [MOD 1313220631] :=
  combine_primes (Sieve.branchA valid571 bg cg r.1 (by decide) (by decide))
    (Sieve.branchA valid1321 bg cg r.2.1 (by decide) (by decide))
    (Sieve.branchA valid1741 bg cg r.2.2 (by decide) (by decide))

theorem localB_product {a b c w : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (r : CommonRep a b c w 0 1) :
    1857*a*b ≡ 20470*c*w [MOD 1313220631] :=
  combine_primes (Sieve.branchB valid571 bg cg r.1 (by decide) (by decide))
    (Sieve.branchB valid1321 bg cg r.2.1 (by decide) (by decide))
    (Sieve.branchB valid1741 bg cg r.2.2 (by decide) (by decide))

/-- Every arithmetic row with a common global representation satisfies one of the
three concrete congruences. 1313220631 = 571 × 1321 × 1741. -/
theorem row_branch_congruences {a b c w : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3)
    (global : ∃ i j : Fin 64, CommonRep a b c w i j) :
    1321∣w ∨ 103*a*b ≡ 660*c*w [MOD 1313220631] ∨
      1857*a*b ≡ 20470*c*w [MOD 1313220631] := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,r⟩ := global
  change CommonRep a b c w i j at r
  rcases row_classes64 bg cg hi hj r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (Sieve.branchO valid1321 bg cg r.2.1 (by decide))
  · exact Or.inr (Or.inl (localA_product bg cg r))
  · exact Or.inr (Or.inr (localB_product bg cg r))

#print axioms two_prime_classes
#print axioms single_masks_allow_odd
#print axioms three_prime_classes
#print axioms never_sum_at571
#print axioms zero_character_iff
#print axioms affine_units1321
#print axioms row_classes64
#print axioms row_branch_congruences

end OMA.SemiMagicCubes.Scale133Local
