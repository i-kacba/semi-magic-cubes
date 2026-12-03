import WholeSquareThreeMixed
import WholeSquareUniformGap

/-! Full inert-prime credit when every nonunit is alone in its row and column. -/
namespace OMA.SemiMagicCubes.WholeSquareIsolatedNonunits

open ResearchClaims Polynomial CompatibleGap WholeSquareMixedMinor

def Isolated (p : ℕ) (g : Grid ℤ) : Prop :=
  (∀ i k j, (p : ℤ) ∣ g i j → (p : ℤ) ∣ g k j → i=k) ∧
  (∀ i j l, (p : ℤ) ∣ g i j → (p : ℤ) ∣ g i l → j=l)

private theorem inverse_exponent {p n : ℕ} (hp : p.Prime) (hi : p % 3=2) (hn : 0<n) :
    ∃ E k : ℕ, 3*E=1+Nat.totient (p^n)*k := by
  apply exists_inv_three
  rw [Nat.totient_prime_pow hp (by omega)]
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h3) with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · have := hp.two_le
    omega

private theorem inverse_cube {p n E k : ℕ} (hp : p.Prime)
    (inverse : 3*E=1+Nat.totient (p^n)*k) (x : ℤ) (hu : ¬ (p : ℤ) ∣ x) :
    (p : ℤ)^n ∣ x-(x^3)^E := by
  have pp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a,b,hab⟩ := (((Prime.coprime_iff_not_dvd pp).mpr hu).pow_left (m := n)).symm
  have zero : ((p : ℤ)^n : ZMod (p^n)) = 0 := by
    exact_mod_cast ZMod.natCast_self (p^n)
  have unit : IsUnit (x : ZMod (p^n)) := by
    refine IsUnit.of_mul_eq_one (a : ZMod (p^n)) ?_
    have e := congrArg (Int.cast : ℤ → ZMod (p^n)) hab
    push_cast at e zero
    rw [zero,mul_zero,add_zero,mul_comm] at e
    exact e
  obtain ⟨u,eu⟩ := unit
  have e : (u : ZMod (p^n))^Nat.totient (p^n)=1 := by
    rw [← Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  have cube : (x : ZMod (p^n))=((x : ZMod (p^n))^3)^E := by
    rw [← eu,← pow_mul,inverse,pow_add,pow_one,pow_mul,e,one_pow,mul_one]
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-(x^3)^E) (p^n)).mp (by
    push_cast
    exact sub_eq_zero.mpr cube)
  exact_mod_cast d

private noncomputable abbrev Bi := Polynomial (Polynomial ℤ)
private noncomputable abbrev ev (x y : ℤ) : Bi →+* ℤ :=
  (evalRingHom y).comp (evalRingHom (C x))

/-- The unnormalized indicator vanishes at every other axis index. -/
private noncomputable def selector (a : Fin 3 → ℤ) (i : Fin 3) : Polynomial ℤ :=
  ∏ k ∈ Finset.univ.erase i, (X-C (a k))

private theorem selector_eval (a : Fin 3 → ℤ) (i : Fin 3) (z : ℤ) :
    (selector a i).eval z = ∏ k ∈ Finset.univ.erase i, (z-a k) := by
  simp [selector,eval_prod]

private theorem selector_zero (a : Fin 3 → ℤ) {i k : Fin 3} (ne : k ≠ i) :
    (selector a i).eval (a k)=0 := by
  rw [selector_eval]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩) (sub_self _)

private theorem selector_unit {p : ℕ} [Fact p.Prime] (a : Fin 3 → ℤ) (i : Fin 3)
    (h : ∀ k ≠ i, ¬ (p : ℤ) ∣ a i-a k) : ¬ (p : ℤ) ∣ (selector a i).eval (a i) := by
  rw [selector_eval, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a i-a k) p).not.mpr (h k (Finset.mem_erase.mp hk).1)

private theorem ev_row (P : Polynomial ℤ) (x y : ℤ) :
    ev x y (P.map (C : ℤ →+* Polynomial ℤ)) = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [Polynomial.map_add,map_add,eval_add,hp,hq]
  | monomial n c => simp [ev,eval_monomial]

private theorem ev_col (P : Polynomial ℤ) (x y : ℤ) : ev x y (C P)=P.eval y := by
  simp [ev]

private theorem ev_base (n : ℕ) (x y : ℤ) : ev x y ((X+C X : Bi)^n)=(x+y)^n := by
  simp [ev]

/-- At each precision, the inverse-cubing polynomial can be corrected
independently at all isolated nonunits. -/
theorem root_interpolation {p : ℕ} (hp : p.Prime) (hi : p % 3=2)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (isol : Isolated p g) (n : ℕ) :
    ∃ P : Polynomial (Polynomial ℤ), ∀ i j, (p : ℤ)^(n+1) ∣
      g i j-(P.eval (C (g i 0^3))).eval (g 0 j^3-g 0 0^3) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3-g 0 0^3
  have pp := Nat.prime_iff_prime_int.mp hp
  have coords (i j : Fin 3) : A i+B j=g i j^3 := by
    dsimp [A,B]
    linarith only [hg i j]
  obtain ⟨E,k,hE⟩ := inverse_exponent hp hi (show 0<n+1 by omega)
  have coefficient (i j : Fin 3) :
      ∃ c : ℤ, (p : ℤ)^(n+1) ∣ g i j-(A i+B j)^E-
        c*((selector A i).eval (A i)*(selector B j).eval (B j)) := by
    by_cases bad : (p : ℤ) ∣ g i j
    · have hrow (r : Fin 3) (ne : r ≠ i) : ¬ (p : ℤ) ∣ A i-A r := by
        intro dv
        have eq : A i-A r=g i j^3-g r j^3 := by linarith only [coords i j,coords r j]
        rw [eq] at dv
        have other := pp.dvd_of_dvd_pow (show (p : ℤ) ∣ g r j^3 by
          simpa using dvd_sub (dvd_pow bad (by decide : 3 ≠ 0)) dv)
        exact ne (isol.1 i r j bad other).symm
      have hcol (s : Fin 3) (ne : s ≠ j) : ¬ (p : ℤ) ∣ B j-B s := by
        intro dv
        have eq : B j-B s=g i j^3-g i s^3 := by linarith only [coords i j,coords i s]
        rw [eq] at dv
        have other := pp.dvd_of_dvd_pow (show (p : ℤ) ∣ g i s^3 by
          simpa using dvd_sub (dvd_pow bad (by decide : 3 ≠ 0)) dv)
        exact ne (isol.2 i j s bad other).symm
      let den := (selector A i).eval (A i)*(selector B j).eval (B j)
      have hd : ¬ (p : ℤ) ∣ den := fun h =>
        (pp.dvd_or_dvd h).elim (selector_unit A i hrow) (selector_unit B j hcol)
      obtain ⟨r,s,e⟩ := ((pp.coprime_iff_not_dvd.mpr hd).pow_left (m := n+1))
      let err := g i j-(A i+B j)^E
      refine ⟨err*s,err*r,?_⟩
      change err-(err*s)*den=(p : ℤ)^(n+1)*(err*r)
      linear_combination -err*e
    · exact ⟨0, by simpa only [zero_mul,sub_zero,coords] using inverse_cube hp hE (g i j) bad⟩
  choose c hc using coefficient
  let patch (t : Fin 3 × Fin 3) : Bi :=
    C (C (c t.1 t.2))*(selector A t.1).map C*C (selector B t.2)
  let P : Bi := (X+C X)^E + ∑ t : Fin 3 × Fin 3, patch t
  refine ⟨P,fun i j => ?_⟩
  change (p : ℤ)^(n+1) ∣ g i j-ev (A i) (B j) P
  have patch_eval (t : Fin 3 × Fin 3) :
      ev (A i) (B j) (patch t) =
        c t.1 t.2 * (selector A t.1).eval (A i) * (selector B t.2).eval (B j) := by
    simp only [patch,map_mul,ev_col,eval_C,ev_row]
  have sum : (∑ t : Fin 3 × Fin 3, ev (A i) (B j) (patch t)) = ev (A i) (B j) (patch (i,j)) := by
    apply Finset.sum_eq_single (i,j)
    · intro t _ ne
      rw [patch_eval]
      by_cases row : i = t.1
      · have col : j ≠ t.2 := fun e => ne (Prod.ext row.symm e.symm)
        rw [selector_zero B col,mul_zero]
      · rw [selector_zero A row,mul_zero,zero_mul]
    · simp
  change (p : ℤ)^(n+1) ∣ g i j-ev (A i) (B j) ((X+C X : Bi)^E + ∑ t, patch t)
  rw [map_add,ev_base,map_sum,sum,patch_eval]
  simp only [mul_assoc]
  simpa only [sub_sub] using hc i j

private theorem vandermondes (g : Grid ℤ) :
    vdm (fun i => g i 0^3) * vdm (fun j => g 0 j^3-g 0 0^3)=SixGaps.gapProduct g := by
  simp only [vdm,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
    indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ring

/-- All of the inert prime power in the six-gap product divides both determinants. -/
theorem credit {p : ℕ} (hp : p.Prime) (hi : p % 3=2)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (isol : Isolated p g) :
    (p : ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ minor g ∧
    (p : ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det := by
  let n := padicValInt p (SixGaps.gapProduct g)
  let a (i : Fin 3) := g i 0^3
  let b (j : Fin 3) := g 0 j^3-g 0 0^3
  obtain ⟨P,hP⟩ := root_interpolation hp hi hg isol n
  let F : Grid ℤ := fun i j => (P.eval (C (a i))).eval (b j)
  have congruent (i j : Fin 3) : ((p^n : ℕ) : ℤ) ∣ g i j-F i j := by
    push_cast
    exact (pow_dvd_pow (p : ℤ) (Nat.le_succ n)).trans (hP i j)
  have base : (p : ℤ)^n ∣ vdm a * vdm b := by
    change (p : ℤ)^n ∣ vdm (fun i => g i 0^3) * vdm (fun j => g 0 j^3-g 0 0^3)
    rw [vandermondes]
    exact padicValInt_dvd _
  have K : (p : ℤ)^n ∣ minor F := base.trans (WholeSquareThreeMixed.polynomial_minor P a b)
  have D : (p : ℤ)^n ∣ (Matrix.of F).det := base.trans (ThreeGapDeterminant.polynomial_det P a b)
  have kdiff : (p : ℤ)^n ∣ minor g-minor F := by
    exact_mod_cast (WholeSquareThreeMixed.minor_congr (N := p^n) congruent)
  have ddiff : (p : ℤ)^n ∣ (Matrix.of g).det-(Matrix.of F).det := by
    have d := det_congr (n := p^n) (X := Matrix.of g) (Y := Matrix.of F) (c := 1) (d := 1)
      (fun i j => by simpa only [Matrix.of_apply,one_mul] using congruent i j)
    push_cast at d
    simpa only [one_pow,one_mul] using d
  exact ⟨by simpa only [sub_add_cancel] using dvd_add kdiff K,
    by simpa only [sub_add_cancel] using dvd_add ddiff D⟩

theorem valuation_credit {p : ℕ} (hp : p.Prime) (hi : p % 3=2)
    {g : Grid ℤ} (hg : SortedRootGrid g) (isol : Isolated p g) :
    padicValInt p (SixGaps.gapProduct g) ≤ padicValInt p (minor g) ∧
    padicValInt p (SixGaps.gapProduct g) ≤ padicValInt p (Matrix.of g).det := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,d⟩ := credit hp hi hg.2.2.2.2 isol
  exact ⟨((padicValInt_dvd_iff _ _).mp m).resolve_left (minor_pos_int hg).ne',
    ((padicValInt_dvd_iff _ _).mp d).resolve_left (RootDeterminant.det_pos_int hg).ne'⟩

private theorem no_residual_dvd {p : ℕ} [Fact p.Prime] {N c R : ℤ}
    (hn : N ≠ 0) (fac : N=c*R) (full : (p : ℤ)^padicValInt p N ∣ c) :
    ¬ (p : ℤ) ∣ R := by
  intro pd
  have out : (p : ℤ)^(padicValInt p N+1) ∣ N := by
    rw [pow_succ]
    simpa only [← fac] using mul_dvd_mul full pd
  have impossible := ((padicValInt_dvd_iff _ _).mp out).resolve_left hn
  omega

/-- The prime is absent from both gap-product numerators reduced against their determinants. -/
theorem residual_not_dvd {p : ℕ} (hp : p.Prime) (hi : p % 3=2)
    {g : Grid ℤ} (hg : SortedRootGrid g) (isol : Isolated p g) :
    (¬ (p : ℤ) ∣ WholeSquareMixedVandermonde.residual g) ∧
    (¬ (p : ℤ) ∣ WholeSquareUniformGap.reducedNumerator g) := by
  let : Fact p.Prime := ⟨hp⟩
  let Δ := SixGaps.gapProduct g
  have nz : Δ ≠ 0 := (ResidualGapProduct.gapProduct_pos hg).ne'
  obtain ⟨m,d⟩ := credit hp hi hg.2.2.2.2 isol
  refine ⟨no_residual_dvd nz (WholeSquareMixedVandermonde.residual_factor g)
    (Int.dvd_coe_gcd (padicValInt_dvd Δ) m), ?_⟩
  let c : ℤ := Int.gcd ((Matrix.of g).det) Δ
  have cd : c ∣ Δ := Int.gcd_dvd_right _ _
  have fac : Δ=c*WholeSquareUniformGap.reducedNumerator g := by
    change Δ=c*(Δ/c)
    rw [mul_comm,Int.ediv_mul_cancel cd]
  exact no_residual_dvd nz fac (Int.dvd_coe_gcd d (padicValInt_dvd Δ))

/-- A contributing inert prime must have two nonunits sharing an axis. -/
theorem residual_support {p : ℕ} (hp : p.Prime) (hi : p % 3=2)
    {g : Grid ℤ} (hg : SortedRootGrid g)
    (divides : (p : ℤ) ∣ WholeSquareMixedVandermonde.residual g ∨
      (p : ℤ) ∣ WholeSquareUniformGap.reducedNumerator g) :
    (∃ i k j, i ≠ k ∧ (p : ℤ) ∣ g i j ∧ (p : ℤ) ∣ g k j) ∨
    (∃ i j l, j ≠ l ∧ (p : ℤ) ∣ g i j ∧ (p : ℤ) ∣ g i l) := by
  classical
  by_contra noPair
  have iso : Isolated p g := by
    constructor
    · intro i k j a b
      by_contra ne
      exact noPair (Or.inl ⟨i,k,j,ne,a,b⟩)
    · intro i j l a b
      by_contra ne
      exact noPair (Or.inr ⟨i,j,l,ne,a,b⟩)
  obtain ⟨nk,nd⟩ := residual_not_dvd hp hi hg iso
  exact divides.elim nk nd

#print axioms root_interpolation
#print axioms credit
#print axioms valuation_credit
#print axioms residual_not_dvd
#print axioms residual_support

end OMA.SemiMagicCubes.WholeSquareIsolatedNonunits
