import WholeSquareRungePhases
import WholeSquareTwistMenuDescentStripHeight

/-! The Runge estimate on every omitted line of a full primitive grid. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge
open ResearchClaims PrimitiveRoots

/-- A common divisor of the six retained roots is coprime to every omitted
root because all three omitted cubes are equal modulo this divisor. -/
theorem omitted_coprime {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    {d : ℤ} {j : Fin 3} (ret : ∀ i l, l≠j → d∣G i l) (i : Fin 3) : IsCoprime (G i j) d := by
  obtain ⟨l,lj⟩ : ∃ l : Fin 3,l≠j := by fin_cases j <;> decide
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pu pd
  apply prim p hp
  intro r c
  by_cases cj : c=j
  · subst c
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    rw [show G r j^3=G i j^3+G r l^3-G i l^3 by linarith only [AxialSearch.rectangle hg r i j l]]
    exact dvd_sub (dvd_add (dvd_pow pu (by decide)) (dvd_pow (pd.trans (ret r l lj)) (by decide)))
      (dvd_pow (pd.trans (ret i l lj)) (by decide))
  · exact pd.trans (ret r c cj)

/-- Every omitted column has a Runge datum with the primitive retained
height controlling the geometric parameter. Apply also to the transpose. -/
theorem strip_chart {G : Grid ℤ} (hg : SortedRootGrid G) {j : Fin 3} {d X : ℤ}
    (dp : 0<d) (ret : ∀ i l, l≠j → d∣G i l)
    (height : ∀ i l, l≠j → G i l ≤ d*X) :
    ∃ t : Data, t.x=G 0 j ∧ t.y=G 1 j ∧ t.z=G 2 j ∧ t.d=d ∧ t.B≤X^3 := by
  obtain ⟨l,lj⟩ : ∃ l : Fin 3,l≠j := by fin_cases j <;> decide
  obtain ⟨s,hs⟩ := ret 0 l lj
  obtain ⟨u,hu⟩ := ret 1 l lj
  obtain ⟨v,hv⟩ := ret 2 l lj
  have va : G 1 j^3-G 0 j^3=(u^3-s^3)*d^3 := by
    have e := AxialSearch.rectangle hg 1 0 j l
    rw [hs,hu] at e
    linear_combination e
  have vb : G 2 j^3-G 0 j^3=(v^3-s^3)*d^3 := by
    have e := AxialSearch.rectangle hg 2 0 j l
    rw [hs,hv] at e
    linear_combination e
  let col : Column := ⟨_,_,_,d,_,_,hg.2.1 0 j,hg.2.2.2.1 j (by decide : (0:Fin 3)<1),
    hg.2.2.2.1 j (by decide : (1:Fin 3)<2),dp,va,vb⟩
  obtain ⟨t,ht⟩ := data_exists col
  have bs : 0<s := pos_of_mul_pos_right (hs ▸ hg.2.1 0 l) dp.le
  have vx : v≤X := (mul_le_mul_iff_right₀ dp).mp (hv ▸ height 2 l lj)
  have ex := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone vx
  refine ⟨t,congrArg Column.x ht,congrArg Column.y ht,congrArg Column.z ht,congrArg Column.d ht,?_⟩
  rw [ht]
  change v^3-s^3≤X^3
  linarith only [ex,pow_pos bs 3]

def SmallBranch (t : Data) : Prop :=
  t.m∣t.A ∨ t.n∣t.B ∨ (t.n-t.m)∣t.B-t.A ∨ t.c=1

theorem strip_maximum {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    {j : Fin 3} {X : ℤ} {t : Data} (hx : t.x=G 0 j) (hz : t.z=G 2 j)
    (ret : ∀ i l, l≠j → t.d∣G i l) (height : ∀ i l, l≠j → G i l≤t.d*X)
    (BX : t.B≤X^3) (sm : SmallBranch t) : G 2 2 ≤ 27*X^10 := by
  have cop : IsCoprime t.x t.d := hx ▸ omitted_coprime hg prim ret 0
  have bp := (sizes t).1.trans (sizes t).2.1
  have xp : 0<X := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using bp.trans_le BX)
  obtain ⟨bd,bz⟩ := one_branch_height t sm cop BX
  have cap : G 2 2≤27*X*t.B^3 := by
    by_cases hj : (2:Fin 3)=j
    · subst j; exact hz ▸ bz
    · have h := mul_le_mul_of_nonneg_right bd xp.le
      nlinarith only [height 2 2 hj,h]
  nlinarith only [cap,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le BX 3) xp.le]

/-- The selected strip can be any column omission. Transposition gives
the identical estimate for all three row omissions. -/
theorem one_strip {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    {j : Fin 3} {d X : ℤ} (dp : 0<d) (ret : ∀ i l, l≠j → d∣G i l)
    (height : ∀ i l, l≠j → G i l≤d*X)
    (miss : PhaseMissing (G 0 j) (G 1 j) (G 2 j) d) : G 2 2 ≤ 27*X^10 := by
  obtain ⟨t,hx,hy,hz,hd,BX⟩ := strip_chart hg dp ret height
  subst d
  apply strip_maximum hg prim hx hz ret height BX
  apply phase_divisors
  · rw [hx];exact omitted_coprime hg prim ret 0
  · rw [hy];exact omitted_coprime hg prim ret 1
  · rwa [hx,hy,hz]

theorem one_row_strip {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    {i : Fin 3} {d X : ℤ} (dp : 0<d) (ret : ∀ j k, k≠i → d∣G k j)
    (height : ∀ j k, k≠i → G k j≤d*X)
    (miss : PhaseMissing (G i 0) (G i 1) (G i 2) d) : G 2 2 ≤ 27*X^10 :=
  one_strip (AxialSearch.transpose_grid hg) (fun p hp all => prim p hp (fun r c => all c r)) dp ret height miss

#print axioms one_strip
#print axioms one_row_strip
#print axioms omitted_coprime
#print axioms strip_chart
#print axioms strip_maximum
end OMA.SemiMagicCubes.WholeSquareRunge
