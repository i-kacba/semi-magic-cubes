import WholeSquareCoupledDigitJet
import SixGapSharpness

/-! Coupled determinant and mixed-minor residues at complete unit collisions. -/
namespace OMA.SemiMagicCubes.WholeSquareCoupledDigit

open Matrix CompatibleGap ResearchClaims WholeSquareMixedMinor WholeSquareInertDetExact

private lemma minor_congr {N : ℕ} {x y : Grid ℤ} {t : ℤ}
    (h : ∀ i j, (N:ℤ) ∣ t*x i j - y i j) :
    (N:ℤ) ∣ t^2 * minor x - minor y := by
  let f := Int.castRingHom (ZMod N)
  have eq : (fun i j => f (t*x i j)) = fun i j => f (y i j) := by
    funext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mpr (h i j)).symm
  have map_minor (u : Grid ℤ) : f (minor u) = minor (fun i j => f (u i j)) := by
    simp [minor,m]
  have scale : minor (fun i j => t*x i j) = t^2 * minor x := by
    simp only [minor,m]; ring
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
  rw [←scale,Int.cast_sub]
  exact sub_eq_zero.mpr ((map_minor _).trans ((congrArg minor eq).trans (map_minor _).symm))

private lemma unit_power {M x : ℤ} (h : M ∣ x-1) (k : ℕ) : M ∣ x^k-1 := by
  have e := pow_sub_pow_dd₁ k 1 x
  rw [one_pow] at e
  rw [e]; exact dvd_mul_of_dvd_left h _

private lemma descale {p n k j u : ℕ} {r t X Δ q c d : ℤ} (hp : p.Prime)
    (ht : ¬ (p:ℤ) ∣ t) (htr : (p:ℤ)^k ∣ d*((t*r)^j-1)) (hju : u+j=18)
    (hn : (p:ℤ)^n ∣ Δ) (hq : (p:ℤ)^k ∣ c*q-d)
    (approx : (p:ℤ)^(n+k) ∣ t^u*X - t^18*Δ*q) :
    (p:ℤ)^(n+k) ∣ c*r^j*X - d*Δ := by
  have next {z : ℤ} (hz : (p:ℤ)^k ∣ z) : (p:ℤ)^(n+k) ∣ Δ*z := by
    rw [pow_add]; exact mul_dvd_mul hn hz
  have weighted : (p:ℤ)^(n+k) ∣ t^u*(c*X - d*t^j*Δ) := by
    have split : t^18 = t^u * t^j := by rw [←pow_add,hju]
    rw [show t^u*(c*X-d*t^j*Δ) = c*(t^u*X-t^18*Δ*q) + t^18*(Δ*(c*q-d)) by rw [split]; ring]
    exact dvd_add (dvd_mul_of_dvd_right approx _) (dvd_mul_of_dvd_right (next hq) _)
  have cop := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ht).pow_left (m:=n+k)
  have plain := (cop.pow_right (n:=u)).dvd_of_dvd_mul_left weighted
  rw [show c*r^j*X-d*Δ = r^j*(c*X-d*t^j*Δ) + Δ*(d*((t*r)^j-1)) by rw [mul_pow]; ring]
  exact dvd_add (dvd_mul_of_dvd_right plain _) (next htr)

private theorem collision_model {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {r : ℤ} (hr : ¬ (p:ℤ) ∣ r)
    {k : ℕ} (hk : 0 < k) (same : ∀ i j, (p:ℤ)^k ∣ g i j-r)
    (N : ℕ) :
    ∃ (t : ℤ) (A B : Fin 3 → ℤ) (e : ℕ) (L : ℤ),
      ¬ (p:ℤ) ∣ t ∧ (p:ℤ)^k ∣ t*r-1 ∧ 3*(e:ℤ) = 1+2*L ∧ (p:ℤ)^N ∣ L ∧
      (∀ i, (p:ℤ)^k ∣ A i) ∧ (∀ j, (p:ℤ)^k ∣ B j) ∧
      (p:ℤ)^N ∣ t^3*(Matrix.of g).det-t^18*SixGaps.gapProduct g*(jet A B e).det ∧
      (p:ℤ)^N ∣ t^2*minor g-t^18*SixGaps.gapProduct g*cofactor (jet A B e) := by
  let Δ := SixGaps.gapProduct g
  have pp := Nat.prime_iff_prime_int.mp hp
  have pk : (p:ℤ) ∣ (p:ℤ)^k := dvd_pow_self _ hk.ne'
  obtain ⟨s,t,hst⟩ := (pp.coprime_iff_not_dvd.mpr hr).pow_left (m:=k)
  have ht : (p:ℤ)^k ∣ t*r-1 := ⟨-s,by linarith⟩
  have htunit : ¬ (p:ℤ) ∣ t := by
    intro h
    apply pp.not_dvd_one
    simpa using dvd_sub (Dvd.dvd.mul_right h r) (pk.trans ht)
  have un (i j : Fin 3) : (p:ℤ)^k ∣ t*g i j-1 := by
    rw [show t*g i j-1 = t*(g i j-r)+(t*r-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right (same i j) _) ht
  let A (i : Fin 3) := t^3 * g i 0^3 - 1
  let B (j : Fin 3) := t^3 * (g 0 j^3-g 0 0^3)
  have zeroA (i : Fin 3) : (p:ℤ)^k ∣ A i := by
    simpa [A,mul_pow] using unit_power (un i 0) 3
  have zeroB (j : Fin 3) : (p:ℤ)^k ∣ B j := by
    rw [show B j = ((t*g 0 j)^3-1)-((t*g 0 0)^3-1) by dsimp [B]; ring]
    exact dvd_sub (unit_power (un 0 j) 3) (unit_power (un 0 0) 3)
  have coord (i j : Fin 3) : (t*g i j)^3 = 1+A i+B j := by
    dsimp [A,B]; linear_combination t^3*hg.2.2.2.2 i j
  have hmod : (2*p^N)%3 ≠ 0 := by
    have r0 := pow_mod_three hp hp3 N
    rcases (by omega : p^N%3=1 ∨ p^N%3=2) with h | h <;> rw [Nat.mul_mod,h] <;> decide
  obtain ⟨e,w,he⟩ := exists_inv_three hmod
  have inv : 3*e = 1+p^((N+1)-1)*(2*w) := by rw [he]; simp only [Nat.add_sub_cancel]; ring
  let L : ℤ := (p:ℤ)^N*w
  have he' : 3*(e:ℤ) = 1+2*L := by
    dsimp [L]; exact_mod_cast (show 3*e=1+2*(p^N*w) by rw [he]; ring)
  have cells (i j : Fin 3) : (p:ℤ)^N ∣ t*g i j-(1+A i+B j)^e := by
    have d := one_add_cube_root (p:=p) (N:=N+1) (t:=1) (x:=t*g i j) (c:=1+A i+B j)
      (by omega) inv (by simpa using pk.trans (un i j))
      (by rw [coord,sub_self]; exact dvd_zero _)
    exact (pow_dvd_pow _ (Nat.le_succ N)).trans (by simpa using d)
  have hdet := det_congr (n:=p^N) (X:=Matrix.of g)
    (Y:=Matrix.of fun i j => (1+A i+B j)^e) (c:=t) (d:=1)
    (fun i j => by simpa using cells i j)
  have hminor := minor_congr (N:=p^N) (x:=g) (y:=fun i j => (1+A i+B j)^e) (t:=t)
    (fun i j => by simpa using cells i j)
  have scale : vdm A*vdm B = t^18*Δ := by
    simp only [A,B,vdm,Δ,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
      indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp only [Nat.cast_pow,one_pow,one_mul,power_factor,scale] at hdet
  simp only [Nat.cast_pow,power_minor,scale] at hminor
  exact ⟨t,A,B,e,L,htunit,ht,he',dvd_mul_right _ _,zeroA,zeroB,hdet,hminor⟩

private lemma couple {p N : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {r D K Δ : ℤ}
    (hr : ¬ (p:ℤ) ∣ r) (d : (p:ℤ)^N ∣ 5*(27*r^15*D-Δ))
    (m : (p:ℤ)^N ∣ 243*r^16*K-5*Δ) : (p:ℤ)^N ∣ 5*D-9*r*K := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have nt : ¬ (p:ℤ) ∣ 3 := by
    intro h
    have dp : p ∣ 3 := by exact_mod_cast h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp dp)
  have cop : IsCoprime ((p:ℤ)^N) (27*r^15) := by
    rw [show (27:ℤ)=3^3 by decide]
    exact ((pp.coprime_iff_not_dvd.mpr nt).pow_right.mul_right
      (pp.coprime_iff_not_dvd.mpr hr).pow_right).pow_left
  apply cop.dvd_of_dvd_mul_left
  rw [show 27*r^15*(5*D-9*r*K) = 5*(27*r^15*D-Δ) - (243*r^16*K-5*Δ) by ring]
  exact dvd_sub d m

/-- A common unit root class modulo p^k lifts both normalized residues and
their linear relation through k places beyond any known p^n dividing Δ. -/
theorem common_residue_powers {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {r : ℤ} (hr : ¬ (p:ℤ) ∣ r)
    {k : ℕ} (hk : 0 < k) (same : ∀ i j, (p:ℤ)^k ∣ g i j-r)
    (n : ℕ) (hn : (p:ℤ)^n ∣ SixGaps.gapProduct g) :
    (p:ℤ)^(n+k) ∣ 27*r^15*(Matrix.of g).det - SixGaps.gapProduct g ∧
    (p:ℤ)^(n+k) ∣ 243*r^16*minor g - 5*SixGaps.gapProduct g ∧
    (p:ℤ)^(n+k) ∣ 5*(Matrix.of g).det - 9*r*minor g := by
  let Δ := SixGaps.gapProduct g
  let D := (Matrix.of g).det
  let K := minor g
  obtain ⟨t,A,B,e,L,htunit,ht,hE,hL,za,zb,hdet,hminor⟩ :=
    collision_model hg hp hp3 hr hk same (n+k)
  obtain ⟨qD,qK⟩ := jet_residues (p^k) A B e hE
    (by simpa only [Nat.cast_pow] using (pow_dvd_pow (p:ℤ) (by omega : k ≤ n+k)).trans hL)
    (by simpa only [Nat.cast_pow] using za) (by simpa only [Nat.cast_pow] using zb)
  simp only [Nat.cast_pow] at qD qK
  have d : (p:ℤ)^(n+k) ∣ 27*r^15*D - Δ := by
    simpa only [one_mul] using descale (j:=15) (u:=3) (r:=r) hp htunit
      (dvd_mul_of_dvd_right (unit_power ht 15) 1) (by decide) hn qD hdet
  have m : (p:ℤ)^(n+k) ∣ 243*r^16*K - 5*Δ :=
    descale (j:=16) (u:=2) (r:=r) hp htunit
      (dvd_mul_of_dvd_right (unit_power ht 16) 5) (by decide) hn qK hminor
  refine ⟨d,m,?_⟩
  exact couple hp hp3 hr (dvd_mul_of_dvd_right d _) m

/-- The first coupled digit at the exact valuation of the six-gap product. -/
theorem valuation_digit {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {r : ℤ} (hr : ¬ (p:ℤ) ∣ r)
    (same : ∀ i j, (p:ℤ) ∣ g i j-r) :
    let n := padicValInt p (SixGaps.gapProduct g)
    (p:ℤ)^(n+1) ∣ 243*r^16*minor g - 5*SixGaps.gapProduct g ∧
    (p:ℤ)^(n+1) ∣ 5*(Matrix.of g).det - 9*r*minor g :=
  (common_residue_powers hg hp.out hp3 hr (k:=1) (by decide)
    (by simpa only [pow_one] using same) _ (padicValInt_dvd _)).2

/-- In a common unit class modulo 5 the minor gains a second known digit,
even when the nine roots have different classes modulo 25. -/
theorem five_second_digit {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : ℤ} (hr : ¬ (5:ℤ) ∣ r) (same : ∀ i j, (5:ℤ) ∣ g i j-r)
    (n : ℕ) (hn : (5:ℤ)^n ∣ SixGaps.gapProduct g) :
    (5:ℤ)^(n+2) ∣ 243*r^16*minor g - 5*SixGaps.gapProduct g := by
  obtain ⟨t,A,B,e,L,hu,ht,hE,hL,za,zb,_,hm⟩ :=
    collision_model hg (p:=5) (by decide) (by decide) hr (k:=1) (by decide)
      (by simpa only [Nat.cast_ofNat,pow_one] using same) (n+2)
  norm_num only [Nat.cast_ofNat,pow_one] at hu ht hL za zb hm
  have q := five_jet_residue A B e hE ((pow_dvd_pow (5:ℤ) (by omega : 2 ≤ n+2)).trans hL) za zb
  apply descale (p:=5) (n:=n) (k:=2) (u:=2) (j:=16) (r:=r) (by decide) hu _ (by decide) hn q hm
  exact mul_dvd_mul (dvd_refl (5:ℤ)) (unit_power ht 16)

/-- The extra five-adic digit of the mixed minor also lifts the relation
between the determinants by one further power of five. -/
theorem five_coupled_second_digit {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : ℤ} (hr : ¬ (5:ℤ) ∣ r) (same : ∀ i j, (5:ℤ) ∣ g i j-r)
    (n : ℕ) (hn : (5:ℤ)^n ∣ SixGaps.gapProduct g) :
    (5:ℤ)^(n+2) ∣ 5*(Matrix.of g).det - 9*r*minor g := by
  have d := common_residue_congruence (p:=5) hg (by decide) (by decide) hr same n hn
  apply couple (p:=5) (N:=n+2) (by decide) (by decide) hr _ (five_second_digit hg hr same n hn)
  rw [pow_succ',Nat.cast_ofNat]
  exact mul_dvd_mul (dvd_refl (5:ℤ)) d

private lemma valuation_transfer {p : ℕ} [Fact p.Prime] {a b c : ℤ} {N : ℕ} (hb : b ≠ 0)
    (hc : ¬ (p:ℤ) ∣ c) (h : (p:ℤ)^N ∣ c*a-b) (hv : padicValInt p b < N) :
    padicValInt p a = padicValInt p b := by
  let v := padicValInt p b
  have cp := (Nat.prime_iff_prime_int.mp ‹Fact p.Prime›.out).coprime_iff_not_dvd.mpr hc
  apply SixGapSharpness.padicValInt_eq
  · apply (cp.pow_left (m:=v)).dvd_of_dvd_mul_left
    simpa using dvd_add ((pow_dvd_pow (p:ℤ) hv.le).trans h) (padicValInt_dvd b)
  · intro ha
    have d : (p:ℤ)^(v+1) ∣ b := by
      rw [show b=c*a-(c*a-b) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right ha _) ((pow_dvd_pow _ hv).trans h)
    have bad := ((padicValInt_dvd_iff (p:=p) _ _).mp d).resolve_left hb
    exact (Nat.not_succ_le_self v) bad

/-- At every unramified complete unit collision the mixed minor has the
exact gap-product valuation plus v_p(5), including the dyadic case. -/
theorem minor_exact {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {r : ℤ} (hr : ¬ (p:ℤ) ∣ r)
    (same : ∀ i j, (p:ℤ) ∣ g i j-r) :
    padicValInt p (minor g) = padicValInt p (SixGaps.gapProduct g) + (if p=5 then 1 else 0) := by
  let Δ := SixGaps.gapProduct g
  let n := padicValInt p Δ
  have nz : Δ ≠ 0 := (ResidualGapProduct.gapProduct_pos hg).ne'
  have prime_ne {l : ℕ} (hl : l.Prime) (hne : p ≠ l) : ¬ (p:ℤ) ∣ (l:ℤ) := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hl).mp (by exact_mod_cast h))
  have pp := Nat.prime_iff_prime_int.mp hp.out
  have unit : ¬ (p:ℤ) ∣ 243*r^16 := by
    rw [show (243:ℤ)=3^5 by decide]
    exact fun h => (pp.dvd_mul.mp h).elim
      (fun h => prime_ne Nat.prime_three hp3 (pp.dvd_of_dvd_pow h)) (fun h => hr (pp.dvd_of_dvd_pow h))
  have v5 : padicValInt p (5*Δ) = n + (if p=5 then 1 else 0) := by
    rw [padicValInt.mul (by decide : (5:ℤ) ≠ 0) nz]
    by_cases h : p=5
    · subst p; rw [if_pos rfl,show padicValInt 5 5 = 1 by decide +kernel]; omega
    · have h5 : ¬ (p:ℤ) ∣ (5:ℤ) := prime_ne (by decide : Nat.Prime 5) h
      rw [if_neg h,padicValInt.eq_zero_of_not_dvd h5]
      omega
  change padicValInt p (minor g) = n + _
  rw [←v5]
  by_cases h : p=5
  · subst p
    have con := five_second_digit hg hr same n (padicValInt_dvd _)
    apply valuation_transfer (mul_ne_zero (by decide) nz) unit con
    rw [v5,if_pos rfl]; omega
  · have con := (valuation_digit hg hp3 hr same).1
    apply valuation_transfer (mul_ne_zero (by decide) nz) unit con
    rw [v5,if_neg h]
    exact Nat.lt_succ_self n

/-- On a primitive sorted grid divisibility of all six axial gaps by five
is sufficient for the exact extra factor of five in the mixed minor. -/
theorem five_complete {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (gaps : ∀ s, (5:ℤ) ∣ SixGaps.gap g s ∧ (5:ℤ) ∣ SixGaps.gap (SixGaps.transpose g) s) :
    padicValInt 5 (minor g) = padicValInt 5 (SixGaps.gapProduct g) + 1 := by
  have ar (i : Fin 3) : (5:ℤ) ∣ g i 0^3 - g 0 0^3 := by
    fin_cases i
    · simp
    · exact (gaps 0).1
    · exact (gaps 1).1
  have ac (j : Fin 3) : (5:ℤ) ∣ g 0 j^3 - g 0 0^3 := by
    fin_cases j
    · simp
    · exact (gaps 0).2
    · exact (gaps 1).2
  have u := PrimitiveRoots.primitive_units_of_gap_content hg prim (p:=5) (by decide) ar ac 0 0
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply minor_exact hg (by decide : 5 ≠ 3) u
  intro i j
  apply RationalGapDenominator.root_congr (q:=5) (by decide) (by decide) u
  rw [show g i j^3-g 0 0^3 = (g i 0^3-g 0 0^3)+(g 0 j^3-g 0 0^3) by
    linarith only [hg.2.2.2.2 i j]]
  exact dvd_add (ar i) (ac j)

#print axioms five_coupled_second_digit
#print axioms five_second_digit
#print axioms minor_exact
#print axioms five_complete

#print axioms common_residue_powers
#print axioms valuation_digit

end OMA.SemiMagicCubes.WholeSquareCoupledDigit
