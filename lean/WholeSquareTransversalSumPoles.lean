import WholeSquareTransversalSumIncidence

/-! Exact denominator exponent in the product of the nine tripled-point
separations at an odd prime dividing only one cell. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum

def four (v : Cell) : Fin 4 → Cell :=
  ![left (true,v),right (true,v),left (false,v),right (false,v)]

def diff (z : Cell → ℕ) (v : Cell) : ℚ :=
  edgeX (fun t => (z t:ℚ)) (true,v)-edgeX (fun t => (z t:ℚ)) (false,v)

def raw (a : Fin 4 → ℕ) := (a 0*a 1*a 2*a 3)^2
def N {K : Type*} [CommRing K] (a b : K) := a^6+a^3*b^3+b^6
def top {K : Type*} [CommRing K] (a : Fin 4 → K) :=
  4*(N (a 0) (a 1)*(a 2*a 3)^2-N (a 2) (a 3)*(a 0*a 1)^2)

private theorem fraction {z : Cell → ℕ} (pos : ∀ t, 0<z t) (v : Cell) :
    diff z v=((top (K:=ℤ) (fun i => (z (four v i):ℤ)) : ℤ):ℚ)/(raw (z ∘ four v):ℚ) := by
  let a (i) : ℚ := z (four v i)
  have non (i) : a i≠0 := by
    change (z (four v i):ℚ)≠0
    exact_mod_cast (pos (four v i)).ne'
  change tripX (a 0) (a 1)-tripX (a 2) (a 3)=_
  unfold top raw N
  push_cast
  change _=4*((a 0^6+a 0^3*a 1^3+a 1^6)*(a 2*a 3)^2-
    (a 2^6+a 2^3*a 3^3+a 3^6)*(a 0*a 1)^2)/(a 0*a 1*a 2*a 3)^2
  unfold tripX kernelValue
  field_simp [non]
  ring

private theorem numerator_unit {p : ℕ} [pr : Fact p.Prime] (odd : p≠2) (a : Fin 4 → ℕ)
    (some : p∣raw a) (unique : ∀ i j, p∣a i → p∣a j → i=j) :
    ¬ (p:ℤ) ∣ top (fun i => (a i:ℤ)) := by
  have inv4 : (4 : ZMod p)≠0 := by
    have e : ¬p∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_two).mp h)
    have t : (2 : ZMod p)≠0 := by simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr e
    rw [show (4:ZMod p)=2*2 by norm_num]; exact mul_ne_zero t t
  have h := pr.out.dvd_of_dvd_pow (n:=2) some
  change p∣a 0*a 1*a 2*a 3 at h
  simp only [pr.out.dvd_mul] at h
  have nzero {i j : Fin 4} (ij : i≠j) (pi : p∣a i) : (a j:ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun pj => ij (unique i j pi pj))
  intro ht
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ht
  unfold top N at zero
  push_cast at zero
  rcases h with ((hit|hit)|hit)|hit
  · have u := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    simp [u,inv4,nzero (by decide : (0:Fin 4)≠1) hit,nzero (by decide : (0:Fin 4)≠2) hit,
      nzero (by decide : (0:Fin 4)≠3) hit] at zero
  · have u := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    simp [u,inv4,nzero (by decide : (1:Fin 4)≠0) hit,nzero (by decide : (1:Fin 4)≠2) hit,
      nzero (by decide : (1:Fin 4)≠3) hit] at zero
  · have u := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    simp [u,inv4,nzero (by decide : (2:Fin 4)≠0) hit,nzero (by decide : (2:Fin 4)≠1) hit,
      nzero (by decide : (2:Fin 4)≠3) hit] at zero
  · have u := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    simp [u,inv4,nzero (by decide : (3:Fin 4)≠0) hit,nzero (by decide : (3:Fin 4)≠1) hit,
      nzero (by decide : (3:Fin 4)≠2) hit] at zero

private theorem denom {n : ℤ} {d p : ℕ} (dn : d≠0) (h : ¬p∣d ∨ ¬(p:ℤ)∣n) :
    (((n:ℚ)/d).den).factorization p=d.factorization p := by
  rw [←Int.cast_natCast d,←Rat.divInt_eq_div,Rat.den_divInt]
  simp only [Int.natCast_eq_zero,dn,if_false,Int.natAbs_natCast,Int.gcd]
  rw [Nat.gcd_comm d n.natAbs,Nat.factorization_div (Nat.gcd_dvd_right _ _),Finsupp.tsub_apply]
  have no : ¬p∣Nat.gcd n.natAbs d := by
    intro pd
    rcases h with hd|hn
    · exact hd (pd.trans (Nat.gcd_dvd_right _ _))
    · exact hn (Int.ofNat_dvd_left.mpr (pd.trans (Nat.gcd_dvd_left _ _)))
  rw [Nat.factorization_eq_zero_of_not_dvd no,Nat.sub_zero]

theorem local_pole {z : Cell → ℕ} (pos : ∀ t, 0<z t) {p : ℕ} [pr : Fact p.Prime] (odd : p≠2)
    (unique : ∀ i j, p∣z i → p∣z j → i=j) (v : Cell) :
    (diff z v).den.factorization p=(raw (z ∘ four v)).factorization p := by
  rw [fraction pos]
  have nz : raw (z ∘ four v)≠0 := by
    unfold raw; simp only [Function.comp_apply]; exact pow_ne_zero _
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pos _).ne' (pos _).ne') (pos _).ne') (pos _).ne')
  apply denom (n:=top (K:=ℤ) (fun i => (z (four v i):ℤ))) nz
  by_cases hit : p∣raw (z ∘ four v)
  · apply Or.inr
    apply numerator_unit odd (z ∘ four v) hit
    have inject : ∀ w : Cell, Function.Injective (four w) := by unfold Function.Injective; decide
    exact fun i j h k => inject v (unique _ _ h k)
  · exact Or.inl hit

private theorem raw_prod (z : Cell → ℕ) :
    (∏ v, raw (z ∘ four v))=(∏ v, z v)^8 := by
  have bi : ∀ i : Fin 4, Function.Bijective (fun w : Cell => four w i) := by
    unfold Function.Bijective Function.Surjective Function.Injective; decide
  have shift (i : Fin 4) : (∏ v, z (four v i))=∏ v, z v := by
    have e := (Equiv.ofBijective _ (bi i)).prod_comp z
    simpa only [Equiv.coe_ofBijective] using e
  simp only [raw,Function.comp_apply,Finset.prod_pow,Finset.prod_mul_distrib,shift]
  ring

/-- Private prime factors are measured by the denominator of four distinct
same-section differences, each to twice their original exponent. -/
theorem nine_poles {z : Cell → ℕ} (pos : ∀ t, 0<z t) {p : ℕ} [pr : Fact p.Prime] (odd : p≠2)
    {t : Cell} (privateTo : ∀ j, p∣z j → j=t) :
    (∏ v, (diff z v).den).factorization p=8*(z t).factorization p := by
  have localEq := local_pole pos odd (fun i j pi pj => (privateTo i pi).trans (privateTo j pj).symm)
  have raw0 (v) : raw (z ∘ four v)≠0 := by
    unfold raw; simp only [Function.comp_apply]; exact pow_ne_zero _
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pos _).ne' (pos _).ne') (pos _).ne') (pos _).ne')
  rw [Nat.factorization_prod_apply (fun v _ => (diff z v).den_nz)]
  simp_rw [localEq]
  rw [←Nat.factorization_prod_apply (fun v _ => raw0 v),raw_prod,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_prod_apply (fun v _ => (pos v).ne')]
  rw [Finset.sum_eq_single t]
  · intro j _ ne; exact Nat.factorization_eq_zero_of_not_dvd (fun h => ne (privateTo j h))
  · simp

theorem private_prime_odd {z : Cell → ℕ} {S p : ℕ} (common : Common (fun v => z v^3) S)
    {t : Cell} (at_t : p∣z t) (priv : ∀ j, p∣z j → j=t) : p≠2 := by
  rintro rfl
  have pat : ∀ v, ((z v:ZMod 2)^3)=(if v=t then 0 else 1) := by
    intro v
    by_cases h : v=t
    · subst v; simp [(ZMod.natCast_eq_zero_iff _ _).mpr at_t]
    · have u : (z v:ZMod 2)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun d => h (priv v d))
      have one : ∀ x : ZMod 2, x≠0 → x^3=1 := by decide
      simpa [h] using one _ u
  have parity (f : Fin 3 → ℕ) (h : ∑ i, f i^3=S) :
      ∑ i, ((f i:ZMod 2)^3)=(S:ZMod 2) := by
    simpa using congrArg (fun n : ℕ => (n:ZMod 2)) h
  have impossible : ∀ u : Cell, ∀ T : ZMod 2,
      ¬ Common (fun v => if v=u then (0:ZMod 2) else 1) T := by unfold Common; decide
  apply impossible t (S:ZMod 2)
  constructor
  · intro i; simpa only [←pat] using parity (fun j => z (i,j)) (common.1 i)
  · intro j; simpa only [←pat] using parity (fun i => z (i,j)) (common.2 j)

/-- Simultaneous eighth-power divisibility for any collection of private primes,
with their full exponents in the original roots. -/
theorem private_product {z : Cell → ℕ} (pos : ∀ t, 0<z t) {S : ℕ} (common : Common (fun v => z v^3) S)
    (P : Finset ℕ) (t : ℕ → Cell)
    (privateAt : ∀ p∈P, p.Prime ∧ p∣z (t p) ∧ ∀ j, p∣z j → j=t p) :
    (∏ p∈P, p^((z (t p)).factorization p))^8 ∣ ∏ v, (diff z v).den := by
  let d := ∏ v, (diff z v).den
  have eq (p) (hp : p∈P) : d.factorization p=8*(z (t p)).factorization p := by
    obtain ⟨pr,at_t,priv⟩ := privateAt p hp
    let _ : Fact p.Prime := ⟨pr⟩
    exact nine_poles pos (private_prime_odd common at_t priv) priv
  have part : (∏ p∈P, p^((z (t p)).factorization p))^8=∏ p∈P, p^(d.factorization p) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp; rw [eq p hp,←pow_mul,Nat.mul_comm]
  have sub : P⊆d.primeFactors := by
    intro p hp
    obtain ⟨pr,hit,-⟩ := privateAt p hp
    have non : d.factorization p≠0 := by
      rw [eq p hp]; exact mul_ne_zero (by decide) (pr.factorization_pos_of_dvd (pos _).ne' hit).ne'
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos non,
      Finset.prod_ne_zero_iff.mpr (fun v _ => (diff z v).den_nz)⟩
  rw [part]
  have hz : d≠0 := Finset.prod_ne_zero_iff.mpr (fun v _ => (diff z v).den_nz)
  calc (∏ p∈P, p^(d.factorization p)) ∣ ∏ p∈d.primeFactors, p^(d.factorization p) :=
         Finset.prod_dvd_prod_of_subset P d.primeFactors _ sub
       _ = d := (Nat.prod_primeFactors_pow_factorization hz).symm

#print axioms private_product
#print axioms private_prime_odd
#print axioms local_pole
#print axioms nine_poles

end OMA.SemiMagicCubes.WholeSquareTransversalSum
