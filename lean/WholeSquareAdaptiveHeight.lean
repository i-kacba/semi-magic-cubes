import WholeSquareTransverseCofactor

/-! Exact retention and height requirements for a denominator shared by two carriers. -/
namespace OMA.SemiMagicCubes.WholeSquareAdaptiveHeight

open ResearchClaims WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorAspect

private theorem num_div_gcd (n d : ℕ) (hd : 0 < d) :
    (((n : ℚ)/d).num).natAbs = n / Nat.gcd n d := by
  let f : ℚ := (n : ℚ)/d
  obtain ⟨k,hn,he⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (n : ℤ)
    (d := (d : ℤ)) (by exact_mod_cast hd.ne')
  change (n : ℤ) = k*f.num at hn
  change (d : ℤ) = k*(f.den : ℤ) at he
  have hn' : n = k.natAbs*f.num.natAbs := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hn
  have he' : d = k.natAbs*f.den := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs he
  have kp : 0 < k.natAbs := by
    by_contra! h
    have hzero : k.natAbs = 0 := by omega
    rw [hzero,zero_mul] at he'
    omega
  have gcd : Nat.gcd n d = k.natAbs := by
    rw [hn',he',Nat.gcd_mul_left,f.reduced.gcd_eq_one,mul_one]
  change f.num.natAbs = n / Nat.gcd n d
  calc
    f.num.natAbs = (k.natAbs*f.num.natAbs)/k.natAbs := (Nat.mul_div_cancel_left _ kp).symm
    _ = _ := by rw [← hn', gcd]

/-- The numerator after reducing the rational lcm over the proposed denominator. -/
def reducedCarrier (u v d : ℕ) : ℕ :=
  Nat.lcm u v / Nat.gcd (Nat.lcm u v) d

private theorem quotient_pos {n d : ℕ} (hn : 0 < n) :
    0 < n / Nat.gcd n d :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

private theorem quotient_exponent {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) (p : ℕ) :
    (n / Nat.gcd n d).factorization p = n.factorization p - d.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_gcd hn hd]
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

theorem retained_exponent {u v d : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0) (p : ℕ) :
    (reducedCarrier u v d).factorization p =
      max (u.factorization p) (v.factorization p) - d.factorization p := by
  rw [reducedCarrier, quotient_exponent (Nat.lcm_ne_zero hu hv) hd, Nat.factorization_lcm hu hv]
  rfl

/-- Reducing the two fractions separately before taking the lcm gives the
same numerator as imposing the common denominator once. -/
theorem lcm_reduced_numerators {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    Nat.lcm (((u : ℚ)/d).num.natAbs) (((v : ℚ)/d).num.natAbs) = reducedCarrier u v d := by
  rw [num_div_gcd u d hd, num_div_gcd v d hd]
  have lp : 0 < Nat.lcm u v := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hu.ne' hv.ne')
  apply Nat.eq_of_factorization_eq
    (Nat.lcm_ne_zero (quotient_pos hu).ne' (quotient_pos hv).ne') (quotient_pos lp).ne'
  intro p
  change (Nat.lcm (u / u.gcd d) (v / v.gcd d)).factorization p =
    (reducedCarrier u v d).factorization p
  rw [Nat.factorization_lcm (quotient_pos hu).ne' (quotient_pos hv).ne',
    retained_exponent hu.ne' hv.ne' hd.ne']
  simp only [Finsupp.sup_apply, quotient_exponent hu.ne' hd.ne', quotient_exponent hv.ne' hd.ne']
  omega

/-- Only the part of the denominator which genuinely cancels is charged.
The product condition preserves every required prime power at once. -/
theorem retains_iff {q u v d : ℕ} (hu : 0 < u) (hv : 0 < v) :
    q ∣ reducedCarrier u v d ↔
      q * Nat.gcd (Nat.lcm u v) d ∣ Nat.lcm u v := by
  let L := Nat.lcm u v
  let G := Nat.gcd L d
  have gp : 0 < G := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hu.ne' hv.ne'))
  have factor : reducedCarrier u v d * G = L := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  change q ∣ reducedCarrier u v d ↔ q*G ∣ L
  constructor
  · intro h
    exact factor ▸ Nat.mul_dvd_mul h (dvd_refl G)
  · intro h
    exact (Nat.mul_dvd_mul_iff_right gp).mp (factor.symm ▸ h)

/-- The largest divisor of the proposed denominator compatible with
retention is its gcd with the surplus of the raw carrier over the target. -/
theorem admissible_denominator_iff {q L d c : ℕ} (hq : 0 < q) (covers : q ∣ L) :
    c ∣ Nat.gcd d (L/q) ↔ c ∣ d ∧ c*q ∣ L := by
  have f : (L/q)*q = L := Nat.div_mul_cancel covers
  constructor
  · intro h
    exact ⟨h.trans (Nat.gcd_dvd_left _ _),
      f ▸ Nat.mul_dvd_mul (h.trans (Nat.gcd_dvd_right _ _)) (dvd_refl q)⟩
  · rintro ⟨hd,h⟩
    exact Nat.dvd_gcd hd ((Nat.mul_dvd_mul_iff_right hq).mp (f.symm ▸ h))

/-- Recombining all denominator choices by lcm charges exactly their common
gcd to the same pair of starting carriers. -/
theorem menu_lcm {ι : Type*} (I : Finset ι) (d : ι → ℕ) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    I.lcm (fun i => reducedCarrier u v (d i)) = reducedCarrier u v (I.gcd d) := by
  classical
  let L := Nat.lcm u v
  have lp : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hu.ne' hv.ne')
  induction I using Finset.induction_on with
  | empty =>
    change 1 = L / L.gcd 0
    rw [Nat.gcd_zero_right, Nat.div_self lp]
  | insert j I hj ih =>
    rw [Finset.lcm_insert, ih, Finset.gcd_insert]
    change Nat.lcm (L / L.gcd (d j)) (L / L.gcd (I.gcd d)) =
      L / L.gcd ((d j).gcd (I.gcd d))
    rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)]
    congr 1
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
          ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))

/-- Primitivity makes the denominator gcd one when all nine cell pivots
are available. Recombining the resulting numerators restores the raw lcm. -/
theorem primitive_pivot_menu {g : Grid ℤ} (prim : PrimitiveRoots.Primitive g)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).lcm
      (fun ij => reducedCarrier u v ((g ij.1 ij.2).natAbs^k))) = Nat.lcm u v := by
  let I : Finset (Fin 3 × Fin 3) := Finset.univ
  let d (ij : Fin 3 × Fin 3) : ℕ := (g ij.1 ij.2).natAbs^k
  have one : I.gcd d = 1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    apply prim p hp
    intro i j
    have h : p ∣ (g i j).natAbs^k := pd.trans (Finset.gcd_dvd (Finset.mem_univ (i,j)))
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hp.dvd_of_dvd_pow h)
  change I.lcm (fun ij => reducedCarrier u v (d ij)) = Nat.lcm u v
  rw [menu_lcm I d hu hv, one]
  simp [reducedCarrier]

/-- A retained common quotient of order $Z^{7/2}$ meets the height threshold.
The size hypothesis is written before division, with only the cancelled part
of the proposed denominator on the right. -/
theorem cutoff {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    {u v d C : ℕ} (hu : 0 < u) (hv : 0 < v)
    (kept : (afterInert g S).natAbs * Nat.gcd (Nat.lcm u v) d ∣ Nat.lcm u v)
    (size : (Nat.lcm u v)^2 ≤ C * (Nat.gcd (Nat.lcm u v) d)^2 * (g 2 2).natAbs^7) :
    g 2 2 < 2048^2 * (C : ℤ)^9 := by
  let L := Nat.lcm u v
  let G := Nat.gcd L d
  let P := reducedCarrier u v d
  let Q := afterInert g S
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 2 2
  have qp : 0 < Q := by
    have lower := (pow_pos zp 88).trans (height_lower_after_inert hg prim hs)
    exact (Odd.strictMono_pow (R := ℤ) (by decide : Odd 27)).lt_iff_lt.mp (by simpa using lower)
  have lp : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hu.ne' hv.ne')
  have gp : 0 < G := Nat.gcd_pos_of_pos_left _ lp
  have pp : 0 < P := quotient_pos lp
  have pq : Q.natAbs ≤ P := Nat.le_of_dvd pp ((retains_iff hu hv).mpr kept)
  have factor : P*G = L := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have mup : P^2 * G^2 ≤ (C*Z.natAbs^7)*G^2 := by
    calc
      _ = L^2 := by rw [← mul_pow, factor]
      _ ≤ C*G^2*Z.natAbs^7 := size
      _ = _ := by ring
  have cap : Q.natAbs^2 ≤ C*Z.natAbs^7 :=
    (pow_le_pow_left' pq 2).trans (Nat.le_of_mul_le_mul_right mup (pow_pos gp 2))
  have up : (Q.natAbs : ℤ)^2 ≤ (C:ℤ)*(Z.natAbs : ℤ)^7 := by exact_mod_cast cap
  rw [Int.natAbs_of_nonneg qp.le, Int.natAbs_of_nonneg zp.le] at up
  exact WholeSquareTransverseCofactor.cutoff_of_seven_halves hg prim hs up

#print axioms retained_exponent
#print axioms lcm_reduced_numerators
#print axioms retains_iff
#print axioms admissible_denominator_iff
#print axioms menu_lcm
#print axioms primitive_pivot_menu
#print axioms cutoff

end OMA.SemiMagicCubes.WholeSquareAdaptiveHeight
