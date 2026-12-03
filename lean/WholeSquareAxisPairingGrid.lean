import WholeSquareAxisPairing
import WholeSquareMixedCubicBlockFour

/-! From prime-digit concentration to the four-class finiteness input. -/
namespace OMA.SemiMagicCubes.WholeSquareAxisPairingGrid

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareAxisPairing
open WholeSquareMixedCubicMarks (I represented)
open WholeSquareMixedCubicBlockFour (OrdinateCosetPairing finite_four_mixed_classes)
open WholeSquareMixedCubicBlockFourRatios (Four card)
open WholeSquareMixedCubicBlockRatios (mixed)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def digit (p n : ℕ) : ZMod 3 := n.factorization p

theorem digit_mul (p : ℕ) {a b : ℕ} (a0 : a≠0) (b0 : b≠0) :
    digit p (a*b)=digit p a+digit p b := by
  simp [digit,Nat.factorization_mul a0 b0,Finsupp.add_apply]

def triple (a b : ℕ) : I → ℕ := ![a,b,a+b]

/-- Every primitive gap triple has at most one nonzero prime digit. -/
theorem primitive_sparse {p a b : ℕ} (hp : p.Prime) (cop : a.Coprime b) :
    Sparse (fun i => digit p (triple a b i)) := by
  have hit {n : ℕ} (h : digit p n≠0) : p∣n := by
    by_contra nope
    exact h (by simp [digit,Nat.factorization_eq_zero_of_not_dvd nope])
  have forbid (pa : p∣a) (pb : p∣b) : False := by
    have h := Nat.dvd_gcd pa pb
    rw [cop.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have ac (pa : p∣a) (pc : p∣a+b) : False := forbid pa ((Nat.dvd_add_right pa).mp pc)
  have bc (pb : p∣b) (pc : p∣a+b) : False :=
    forbid ((Nat.dvd_add_right pb).mp (by rwa [Nat.add_comm])) pb
  intro i j hi hj
  have a := hit hi
  have b := hit hj
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (forbid a b)
    | exact False.elim (forbid b a)
    | exact False.elim (ac a b)
    | exact False.elim (ac b a)
    | exact False.elim (bc a b)
    | exact False.elim (bc b a)

def menu (S : Finset ℕ) : Set ℚ :=
  Set.range fun es : (↑S : Type) → Fin 3 => ((∏ p, p.val^(es p).val : ℕ) : ℚ)

private theorem menu_pos {S : Finset ℕ} (ps : ∀ p ∈ S, p.Prime) :
    ∀ x ∈ menu S, 0<x := by
  rintro x ⟨es,rfl⟩
  have pos : 0 < (∏ p : (↑S : Type), p.val^(es p).val : ℕ) :=
    Finset.prod_pos fun p _ => pow_pos (ps p.val p.property).pos _
  change (0:ℚ)<((∏ p : (↑S : Type), p.val^(es p).val : ℕ) : ℚ)
  exact_mod_cast pos

/-- The prime support of a positive integer modulo cubes gives a uniform
menu with at most three choices of exponent at each allowed prime. -/
theorem menu_rep (S : Finset ℕ) {n : ℕ} (np : 0<n)
    (h : ∀ p, p.Prime → p∉S → digit p n=0) :
    ∃ d ∈ menu S, ∃ z : ℚ, 0<z ∧ (n:ℚ)=d*z^3 := by
  let f := n.factorization.mapRange (· % 3) (by decide)
  let g := n.factorization.mapRange (· / 3) (by decide)
  let a := f.prod (· ^ ·)
  let b := g.prod (· ^ ·)
  have pf : ∀ p∈f.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have pg : ∀ p∈g.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have ap : 0<a := Finset.prod_pos fun p hp => pow_pos (pf p hp).pos _
  have bp : 0<b := Finset.prod_pos fun p hp => pow_pos (pg p hp).pos _
  have supp : f.support⊆S := by
    intro p hp
    by_contra outside
    have eq := (ZMod.natCast_eq_zero_iff (n.factorization p) 3).mp (h p (pf p hp) outside)
    exact Finsupp.mem_support_iff.mp hp (by simpa [f] using Nat.mod_eq_zero_of_dvd eq)
  have am : (a:ℚ) ∈ menu S := by
    refine ⟨fun p => ⟨n.factorization p % 3,Nat.mod_lt _ (by decide)⟩,?_⟩
    have asupp : a=∏ p∈S, p^(n.factorization p % 3) := by
      unfold a
      rw [Finsupp.prod_of_support_subset _ supp _ (fun p _ => pow_zero p)]
      simp [f]
    change ((∏ p : (↑S : Type), p.val^(n.factorization p.val % 3) : ℕ) : ℚ) = (a:ℚ)
    rw [asupp]
    exact congrArg (fun t : ℕ => (t:ℚ)) (Finset.prod_attach S fun p => p^(n.factorization p % 3))
  have prod : n=a*b^3 := by
    apply Nat.eq_of_factorization_eq np.ne' (mul_ne_zero ap.ne' (pow_ne_zero _ bp.ne'))
    intro p
    rw [Nat.factorization_mul ap.ne' (pow_ne_zero _ bp.ne'),Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply, Nat.prod_pow_factorization_eq_self pf, Nat.prod_pow_factorization_eq_self pg]
    simpa [f,g] using (Nat.mod_add_div (n.factorization p) 3).symm
  exact ⟨a,am,b,by exact_mod_cast bp,by exact_mod_cast prod⟩

/-- Every actual mixed label has some nonzero digit. A cube label
would contradict exponent-three Fermat on its complementary rectangle. -/
theorem physical_nonzero_digit {g : Grid ℤ} (hg : g∈candidates) (i j : I)
    {n : ℕ} (np : 0<n) (val : mixed g (i,j)=(n:ℚ)) :
    ∃ p : ℕ, p.Prime ∧ digit p n≠0 := by
  by_contra! h
  obtain ⟨d,hd,z,zp,e⟩ := menu_rep ∅ np fun p pp _ => h p pp
  have one : d=1 := by
    rcases hd with ⟨es,rfl⟩
    simp
  obtain ⟨w,wp,eq⟩ := WholeSquareMixedCubicBlockRatios.mixed_defect hg.1 (i,j) zp (val.trans e)
  have rp := (WholeSquareMixedCubicBlockRatios.ratio_interval hg.1 (i,j)).1
  have dp : 0<d := by rw [one]; exact one_pos
  exact WholeSquareMixedCubicBlockRatios.noncube_of_defect rp dp wp eq
    ⟨1,by simpa using one⟩

private theorem card_off : ∀ (i j : I) (p : Four),
    (card i j p).1≠i ∧ (card i j p).2≠j := by decide

/-- A fixed support for the combined content digit and the four
non-pivot gap digits gives finiteness, with the product class unrestricted.
The scale and all six primitive factors may vary with the grid. -/
theorem finite_concentrated (geom : OrdinateCosetPairing) (curves : FibreFinite)
    (shift : ShiftFiniteness) (S : Finset ℕ) (ps : ∀ p∈S,p.Prime) :
    {g ∈ candidates | ∃ (a : ℕ) (v h : I → ℕ), 0<a ∧
      (∀ k, 0<v k ∧ 0<h k) ∧ (∀ i j, mixed g (i,j)=(a*v i*h j:ℕ)) ∧
      ∃ i j, ∀ p : ℕ, p.Prime → p∉S →
        digit p a=0 ∧ (∀ k : I, k≠i → digit p (v k)=0) ∧
        (∀ l : I, l≠j → digit p (h l)=0)}.Finite := by
  apply (finite_four_mixed_classes geom curves shift
    (Set.finite_range _) (menu_pos ps)).subset
  rintro g ⟨hg,a,v,h,ap,vh,e,i,j,out⟩
  have m (q : Four) : ∃ d ∈ menu S, ∃ z : ℚ, 0<z ∧ mixed g (card i j q)=d*z^3 := by
    let c := card i j q
    have vp := (vh c.1).1
    have hp := (vh c.2).2
    change ∃ d ∈ menu S, ∃ z : ℚ, 0<z ∧ mixed g (c.1,c.2)=d*z^3
    rw [e]
    apply menu_rep S (mul_pos (mul_pos ap vp) hp)
    intro p pr outside
    obtain ⟨za,zv,zh⟩ := out p pr outside
    rw [digit_mul p (mul_ne_zero ap.ne' vp.ne') hp.ne',digit_mul p ap.ne' vp.ne',
      za,zv _ (card_off i j q).1,zh _ (card_off i j q).2,zero_add,zero_add]
  choose d dm z zp eq using m
  exact ⟨hg,i,j,d,dm,fun p => ⟨z p,zp p,eq p⟩⟩

#print axioms digit_mul
#print axioms primitive_sparse
#print axioms menu_rep
#print axioms physical_nonzero_digit
#print axioms finite_concentrated

end OMA.SemiMagicCubes.WholeSquareAxisPairingGrid
