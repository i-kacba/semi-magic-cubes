import WholeSquarePrimitiveTransversalCharts
import WholeSquarePolarThue
import WholeSquareProjectiveSupportFiniteness
import WholeSquareSexticBranchRank

/-! Common residual content and an effective fixed-support interface for all permutations. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticProjectiveCredit
open ResearchClaims WholeSquarePhysicalScale WholeSquarePolarThue WholeSquareRunge
open WholeSquareAdaptiveLineRadical (rowLine)
open WholeSquareSingleLineHeight WholeSquareTwoShiftEffectivity
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareResidualMatching (residual common)
open WholeSquareProjectiveCellFactors (cells)
open WholeSquareProjectiveTransversalFiniteness (projectiveCoordinate)
open WholeSquareProjectiveSupportFiniteness (Supported)
abbrev I := Fin 3

def gap (g : Grid ℤ) (i j k : I) := (rowRoot g i k:ℤ)^3-(rowRoot g i j:ℤ)^3

def budget (g : Grid ℤ) (i : I) := Finset.univ.lcm fun jk : I × I =>
  if jk.1=jk.2 then 1 else (gap g i jk.1 jk.2).natAbs

theorem budget_ne {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) : budget g i≠0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro jk _
  split_ifs with h
  · decide
  · intro z
    apply h
    have e := Int.natAbs_eq_zero.mp z
    exact (row_mono hg i).injective ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective
      (sub_eq_zero.mp e).symm)

theorem cross_num {g : Grid ℤ} (hg : SortedRootGrid g) (pr : PrimitiveRoots.Primitive g)
    (i r j : I) : (crossGcd g r j:ℤ) ∣ numerator hg i r j := by
  obtain ⟨s,_,_,_,_,f⟩ := row_fraction hg i r
  rw [f,(cell_reconstruction hg pr r j).2.1,Nat.cast_mul]
  exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)

theorem numerator_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (i r j : I) :
    (numerator hg i r j).natAbs.Coprime (denominator hg i r) := by
  have co := (root g (rowLine hg i).d r j).reduced
  rwa [same_width hg (rowLine hg i)] at co

theorem numerator_pair_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i r j k : I) {q : ℕ}
    (hj : (q:ℤ)∣numerator hg i r j) (hk : (q:ℤ)∣numerator hg i r k) :
    q^3 ∣ (gap g i j k).natAbs := by
  have cd := (numerator_coprime hg i r j).coprime_dvd_left
    (show q∣(numerator hg i r j).natAbs by simpa using Int.natAbs_dvd_natAbs.mpr hj)
  have cop : IsCoprime (q:ℤ) (denominator hg i r:ℤ) := cd.isCoprime
  have pay := dvd_sub (pow_dvd_pow_of_dvd hk 3) (pow_dvd_pow_of_dvd hj 3)
  rw [numerator_gap hg i r j k] at pay
  have cast : (q:ℤ)^3∣gap g i j k := ((cop.pow_left (m:=3)).pow_right).dvd_of_dvd_mul_right pay
  simpa using Int.natAbs_dvd_natAbs.mpr cast

/-- Two crossing multiples on a row pay a cube of their entire gcd on any marked row. -/
theorem row_pair_gap {g : Grid ℤ} (hg : SortedRootGrid g) (pr : PrimitiveRoots.Primitive g)
    (i r j k : I) {q : ℕ} (hj : q∣crossGcd g r j) (hk : q∣crossGcd g r k) :
    q^3 ∣ (gap g i j k).natAbs := numerator_pair_gap hg i r j k
  ((Int.natCast_dvd_natCast.mpr hj).trans (cross_num hg pr i r j))
  ((Int.natCast_dvd_natCast.mpr hk).trans (cross_num hg pr i r k))

/-- No rank hypothesis. The gcd here divides the residual transversal products. -/
theorem common_cube {g : Grid ℤ} (hg : g∈candidates) (i : I) :
    (common (residual g))^3∣budget g i := by
  let M := common (residual g)
  have mp : 0<M := WholeSquareResidualMatching.common_pos
    (WholeSquareResidualMatching.residual_pos hg.1 hg.2)
  have bp := budget_ne hg.1 i
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ mp.ne') bp).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · let n := M.factorization p
    by_cases hn : 0<n
    · have d : p^n∣M := (hp.pow_dvd_iff_le_factorization mp.ne').mpr le_rfl
      obtain ⟨a,b,h⟩ := (WholeSquareResidualMatching.prime_power_iff hp hn
        (WholeSquareResidualMatching.residual_rows hg.1 hp)
        (WholeSquareResidualMatching.residual_cols hg.1 hp)).mp d
      have others : ∀ i : Fin 3, ∃ r s : Fin 3, r≠i ∧ s≠i ∧ r≠s := by decide
      obtain ⟨r,_,ra,_,_⟩ := others a
      obtain ⟨j,k,jb,kb,jk⟩ := others b
      have block := (WholeSquareResidualMatching.chart_dvd_iff _ a b _).mp h
      have term : (gap g i j k).natAbs ∣ budget g i := by
        simpa [budget,jk] using Finset.dvd_lcm (f:=fun a : I × I =>
          if a.1=a.2 then 1 else (gap g i a.1 a.2).natAbs) (Finset.mem_univ (j,k))
      have pay := (row_pair_gap hg.1 hg.2 i r j k (block r j ra jb) (block r k ra kb)).trans term
      rw [←pow_mul] at pay
      have z := (hp.pow_dvd_iff_le_factorization bp).mp pay
      change 3*n≤_
      omega
    · change 3*n≤_
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The same residual content pays simultaneously in every primitive row
and every primitive column. -/
theorem common_cube_both {g : Grid ℤ} (hg : g∈candidates) :
    (common (residual g))^3 ∣ (Finset.univ.gcd (budget g)).gcd
      (Finset.univ.gcd (budget (fun i j => g j i))) := by
  let t : Grid ℤ := fun i j => g j i
  have ht : t∈candidates :=
    ⟨AxialSearch.transpose_grid hg.1,fun p hp h => hg.2 p hp (fun i j => h j i)⟩
  have swap (i j : I) : residual t i j=residual g j i := Nat.gcd_comm _ _
  have div : common (residual g)∣common (residual t) := by
    apply Finset.dvd_gcd
    intro σ _
    change _∣∏ i, residual t i (σ i)
    simp only [swap]
    have perm := Equiv.prod_comp σ (fun j => residual g j (σ.symm j))
    simp only [Equiv.symm_apply_apply] at perm
    rw [perm]
    exact Finset.gcd_dvd (Finset.mem_univ σ.symm)
  exact Nat.dvd_gcd (Finset.dvd_gcd fun i _ => common_cube hg i)
    (Finset.dvd_gcd fun j _ => (pow_dvd_pow_of_dvd div 3).trans (common_cube ht j))

theorem selected_support {g : Grid ℤ} (hg : g∈candidates) (i r : I) (σ : Equiv.Perm I)
    {S : Finset ℕ} (sk : Supported S (projectiveCoordinate g σ)) {p : ℕ}
    (hp : p.Prime) (pd : p∣crossGcd g r (σ r)) : p ∈ S ∨ p∣budget g i := by
  let M := WholeSquareProjectiveCellFactors.common g
  have pair : M∣cells g σ := Finset.gcd_dvd (Finset.mem_univ σ)
  have cell : p∣cells g σ := pd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
  have d : p∣cells g σ/M*M := (Nat.div_mul_cancel pair).symm ▸ cell
  rcases hp.dvd_mul.mp d with hk|hm
  · left
    apply sk p hp
    rw [WholeSquareProjectiveCellFactors.coordinate hg]
    exact Int.natCast_dvd_natCast.mpr hk
  · right
    exact ((dvd_pow_self M (by decide : (3:ℕ)≠0)).trans (common_cube hg i)) |> hm.trans

/-- The diagonal cubic in S-integers has a polynomial map to a Mordell equation. -/
theorem mordell_transform {F : Type*} [Field F] {z w D : F} (e : z^3-D*w^3=1) :
    (4*D*(z^3+D*w^3))^2 = (4*D*z*w)^3+16*D^2 := by
  linear_combination 16*D^2*(z^3-D*w^3+1)*e

/-- The reduced ordinate accounts for the complete cube of the surviving numerator. -/
theorem ordinate_den {m w D : ℤ} {y : ℚ} (co : IsCoprime m w)
    (e : (y-4*(D:ℚ))*(m:ℚ)^3=8*(D:ℚ)^2*(w:ℚ)^3) :
    m^3∣8*D^2*(y.den:ℤ) := by
  have z : ((y.num:ℤ)-4*D*(y.den:ℤ))*m^3=(8*D^2*(y.den:ℤ))*w^3 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination (y.den:ℚ)*e
  have pay : m^3∣(8*D^2*(y.den:ℤ))*w^3 := ⟨y.num-4*D*(y.den:ℤ),by rw [←z,mul_comm]⟩
  exact ((co.pow_left (m:=3)).pow_right).dvd_of_dvd_mul_right pay


def enlarged (S : Finset ℕ) (g : Grid ℤ) (i : I) :=
  S ∪ ((budget g i).primeFactors ∪ Finset.univ.biUnion (fun j => (rowRoot g i j).primeFactors))

/-- Height input for a nonsingular S-integral Mordell equation. -/
def MordellHeightBound (S : Finset ℕ) (D : ℤ) (H : ℕ) : Prop :=
  ∀ x y : ℚ, Supported S (x.den:ℤ) → Supported S (y.den:ℤ) →
    y^2=x^3+16*(D:ℚ)^2 → y.num.natAbs≤H ∧ y.den≤H

private theorem supports_rat {m : ℤ} {S : Finset ℕ} (sup : Supported S m)
    (a : ℤ) (n : ℕ) : Supported S ((Rat.divInt a (m^n)).den:ℤ) := by
  intro p hp pd
  exact sup p hp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    (pd.trans (Rat.den_dvd a (m^n))))

theorem width_of_mordell {m u w D : ℤ} {S : Finset ℕ} {H : ℕ} (mp : 0 < m)
    (wn : w≠0) (dn : D≠0) (co : IsCoprime m w) (sup : Supported S m)
    (eq : u^3-D*w^3=m^3) (solver : MordellHeightBound S D H) :
    w.natAbs^3≤(1+4*D.natAbs)*H := by
  let x := Rat.divInt (4*D*u*w) (m^2)
  let y := Rat.divInt (4*D*(u^3+D*w^3)) (m^3)
  have m0 : (m:ℚ)≠0 := by exact_mod_cast mp.ne'
  have e : (u:ℚ)^3-(D:ℚ)*(w:ℚ)^3=(m:ℚ)^3 := by exact_mod_cast eq
  have E : y^2=x^3+16*(D:ℚ)^2 := by
    simp only [x,y,Rat.divInt_eq_div,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat]
    field_simp [m0]
    linear_combination 16*((u:ℚ)^3-(D:ℚ)*(w:ℚ)^3+(m:ℚ)^3)*e
  have sy := solver x y (supports_rat sup _ _) (supports_rat sup _ _) E
  have de : (y-4*(D:ℚ))*(m:ℚ)^3=8*(D:ℚ)^2*(w:ℚ)^3 := by
    simp only [y,Rat.divInt_eq_div,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat]
    field_simp [m0]
    linear_combination 4*e
  have clear : (y.num-4*D*(y.den:ℤ))*m^3=(8*D^2*(y.den:ℤ))*w^3 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination (y.den:ℚ)*de
  have nz : y.num-4*D*(y.den:ℤ)≠0 := by
    intro z
    rw [z,zero_mul] at clear
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ dn))
      (by exact_mod_cast y.den_ne_zero)) (pow_ne_zero _ wn)) clear.symm
  have dvd : w^3∣(y.num-4*D*(y.den:ℤ))*m^3 := clear.symm ▸ dvd_mul_left _ _
  have dw := Int.natAbs_dvd_natAbs.mpr
    (((co.symm.pow_left (m:=3)).pow_right).dvd_of_dvd_mul_right dvd)
  rw [Int.natAbs_pow] at dw
  calc
    _ ≤ (y.num-4*D*(y.den:ℤ)).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dw
    _ ≤ y.num.natAbs+4*D.natAbs*y.den := by
      simpa [sub_eq_add_neg,Int.natAbs_mul] using Int.natAbs_add_le y.num (-(4*D*(y.den:ℤ)))
    _ ≤ H+4*D.natAbs*H := Nat.add_le_add sy.1 (Nat.mul_le_mul_left _ sy.2)
    _ = _ := by ring

theorem numerator_support {g : Grid ℤ} (hg : g∈candidates) (i r j : I)
    {S : Finset ℕ} (sc : ∀ p : ℕ, p.Prime → p∣crossGcd g r j → p∈S ∨ p∣budget g i) :
    Supported (enlarged S g i) (numerator hg.1 i r j) := by
  obtain ⟨s,_,_,_,_,fac⟩ := row_fraction hg.1 i r
  have mult (l : I) : (s:ℤ)∣numerator hg.1 i r l := ⟨_,fac l⟩
  have cube := numerator_pair_gap hg.1 i r 0 2 (mult 0) (mult 2)
  have pay : (gap g i 0 2).natAbs ∣ budget g i := by
    simpa [budget] using Finset.dvd_lcm (f:=fun a : I × I =>
      if a.1=a.2 then 1 else (gap g i a.1 a.2).natAbs) (Finset.mem_univ ((0:I),(2:I)))
  have factor : numerator hg.1 i r j=((s*(colScale g j*crossGcd g r j):ℕ):ℤ) := by
    rw [fac j,(cell_reconstruction hg.1 hg.2 r j).2.1]
    push_cast
    rfl
  intro p hp pd
  have inB (d : p∣budget g i) : p∈enlarged S g i :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,d,budget_ne hg.1 i⟩))
  rw [factor] at pd
  rcases hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp pd) with ps|pc
  · exact inB (ps.trans ((dvd_pow_self _ (by decide : (3:ℕ)≠0)).trans (cube.trans pay)))
  rcases hp.dvd_mul.mp pc with pe|pk
  · have rd : p∣rowRoot g i j := by
      rw [(cell_reconstruction hg.1 hg.2 i j).2.1]
      exact pe.trans (dvd_mul_right ..)
    have nz : rowRoot g i j≠0 := by exact_mod_cast (row_pos hg.1 i j).ne'
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,Nat.mem_primeFactors.mpr ⟨hp,rd,nz⟩⟩))
  rcases sc p hp pk with a|b
  · exact Finset.mem_union_left _ a
  · exact inB b

/-- One supported selection in each translated row suffices. The two
columns may coincide, and only the stated Mordell input is needed. -/
theorem height_of_supported_cells {g : Grid ℤ} (hg : g∈candidates) (i : I)
    {S : Finset ℕ} {X H : ℕ} (hx : rowHeight g i≤X)
    (selected : ∀ r, r≠i → ∃ j, ∀ p : ℕ, p.Prime → p∣crossGcd g r j → p∈S ∨ p∣budget g i)
    (mb : ∀ j k, j≠k → MordellHeightBound (enlarged S g i) (gap g i j k) H) :
    g 2 2 < (X:ℤ)^2*(((1+4*X^3)*H:ℕ):ℤ) := by
  have both (r : I) (ri : r≠i) : (denominator hg.1 i r)^3≤(1+4*X^3)*H := by
    obtain ⟨j,sel⟩ := selected r ri
    obtain ⟨k,jk⟩ : ∃ k : I, j≠k := (exists_ne j).imp fun _ h => h.symm
    let m := numerator hg.1 i r j
    let w : ℤ := denominator hg.1 i r
    have mp : 0 < m := Rat.num_pos.mpr (div_pos (by exact_mod_cast hg.1.2.1 r j)
      (by exact_mod_cast (rowLine hg.1 i).pos))
    have co : IsCoprime m w := by
      have z := (numerator_coprime hg.1 i r j).isCoprime
      simpa [m,w,Int.natAbs_of_nonneg mp.le] using z
    have dn : gap g i j k≠0 := fun e => jk ((row_mono hg.1 i).injective
      ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective (sub_eq_zero.mp e)).symm)
    have eq : (numerator hg.1 i r k)^3-gap g i j k*w^3=m^3 := by
      unfold gap
      linear_combination numerator_gap hg.1 i r j k
    have wn : w≠0 := by
      change ((root g (rowLine hg.1 i).d r 0).den:ℤ)≠0
      exact_mod_cast (root g (rowLine hg.1 i).d r 0).den_ne_zero
    have cap := width_of_mordell mp wn dn co (numerator_support hg i r j sel) eq (mb j k jk)
    simp only [w,Int.natAbs_natCast] at cap
    have gb : (gap g i j k).natAbs ≤ X^3 := by
      have rb (l : I) : (rowRoot g i l:ℤ)≤(X:ℤ) := ((row_mono hg.1 i).monotone
        (by decide +revert : l≤2)).trans (by exact_mod_cast hx)
      have lo (l : I) : 0≤(rowRoot g i l:ℤ)^3 := pow_nonneg (row_pos hg.1 i l).le _
      have hi (l : I) : (rowRoot g i l:ℤ)^3≤(X:ℤ)^3 :=
        pow_le_pow_left₀ (row_pos hg.1 i l).le (rb l) _
      have ak := lo k
      have aj := lo j
      have bk := hi k
      have bj := hi j
      change ((rowRoot g i k:ℤ)^3-(rowRoot g i j:ℤ)^3).natAbs≤X^3
      have upper : (X:ℤ)^3 = ((X^3:ℕ):ℤ) := by norm_cast
      omega
    exact cap.trans (by gcongr)
  apply height_of_two_start_denominators hg.1 hg.2 (rowLine hg.1 i) (Int.ofNat_le.mpr hx)
  · rw [start,Rat.den_pow]
    exact both (leftCol i) (by fin_cases i <;> decide)
  · rw [start,Rat.den_pow]
    exact both (rightCol i) (by fin_cases i <;> decide)

/-- Every projective coordinate is permitted, including the identity. -/
theorem height_of_projective_support {g : Grid ℤ} (hg : g∈candidates) (i : I)
    (σ : Equiv.Perm I) {S : Finset ℕ} {X H : ℕ} (hx : rowHeight g i≤X)
    (sk : Supported S (projectiveCoordinate g σ))
    (mb : ∀ j k, j≠k → MordellHeightBound (enlarged S g i) (gap g i j k) H) :
    g 2 2 < (X:ℤ)^2*(((1+4*X^3)*H:ℕ):ℤ) :=
  height_of_supported_cells hg i hx (fun r _ => ⟨σ r,fun _ => selected_support hg i r σ sk⟩) mb

private theorem compress {s P R X A B e n b d k m : ℕ}
    (count : (A*s)^s≤A*P^e) (prod : P≤R*X^k) :
    (A*s)^(n*s)*P^b*(B*X^d)^m ≤ A^n*B^m*R^(e*n+b)*X^(k*(e*n+b)+d*m) := by
  calc
    _ = ((A*s)^s)^n*P^b*(B*X^d)^m := by rw [←pow_mul,Nat.mul_comm s n]
    _ ≤ (A*P^e)^n*P^b*(B*X^d)^m := by gcongr
    _ = A^n*B^m*P^(e*n+b)*X^(d*m) := by
      simp only [mul_pow,←pow_mul,pow_add]
      ac_rfl
    _ ≤ A^n*B^m*(R*X^k)^(e*n+b)*X^(d*m) := by gcongr
    _ = _ := by
      rw [mul_pow R,←pow_mul,pow_add X]
      simp only [mul_assoc]

/-- Compress the BEG exponent to a polynomial in the primitive line height
and the radical of a single projective coordinate. -/
theorem beg_exponent_bound {s P R X : ℕ} (count : (12*s)^s≤12*P^6) (prod : P≤R*X^12) :
    (12*s)^(17172*s)*P^540*(16*X^6)^4050 ≤
      12^17172*16^4050*R^103572*X^1267164 := by
  have eq := compress (B:=16) (n:=17172) (b:=540) (d:=6) (m:=4050) count prod
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at eq
  exact eq

#print axioms beg_exponent_bound
#print axioms width_of_mordell
#print axioms height_of_supported_cells
#print axioms numerator_support
#print axioms height_of_projective_support

#print axioms cross_num
#print axioms row_pair_gap
#print axioms common_cube
#print axioms common_cube_both
#print axioms selected_support
#print axioms mordell_transform
#print axioms ordinate_den
end OMA.SemiMagicCubes.WholeSquareSexticProjectiveCredit

