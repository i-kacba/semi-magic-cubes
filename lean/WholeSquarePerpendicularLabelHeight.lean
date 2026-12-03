import WholeSquarePerpendicularLabel
import RationalGapDenominator

/-! Rational-root restriction for the two perpendicular label ordinates. -/
namespace OMA.SemiMagicCubes.WholeSquarePerpendicularLabel

def homogeneous (P Q R S m n : ℤ) : ℤ :=
  (P*S+Q*R)*(m^6+7*m^3*n^3+n^6)-
    (6*m^4*n^2+3*m*n^5)*P*R-(3*m^5*n+6*m^2*n^4)*Q*S

theorem clear_sextic {P Q R S m n : ℤ} (Qn : Q ≠ 0) (Sn : S ≠ 0) (nn : n ≠ 0)
    (h : let u : ℚ := (P:ℚ)/Q
         let v : ℚ := (R:ℚ)/S
         let t : ℚ := (m:ℚ)/n
         (u+v)*(t^6+7*t^3+1)-(6*t^4+3*t)*u*v-(3*t^5+6*t^2)=0) :
    homogeneous P Q R S m n=0 := by
  dsimp only at h
  have q : (Q:ℚ) ≠ 0 := by exact_mod_cast Qn
  have s : (S:ℚ) ≠ 0 := by exact_mod_cast Sn
  have n0 : (n:ℚ) ≠ 0 := by exact_mod_cast nn
  have e : (homogeneous P Q R S m n : ℚ) = 0 := by
    unfold homogeneous
    push_cast
    field_simp [q,s,n0] at h
    linear_combination h
  exact_mod_cast e

theorem endpoint_divisibilities {P Q R S m n : ℤ} (mn : IsCoprime m n)
    (mp : m ≠ 0) (np : n ≠ 0) (h : homogeneous P Q R S m n=0) :
    if P*S+Q*R=0 then (m ∣ 3*P*R) ∧ (n ∣ 3*Q*S)
    else (m ∣ P*S+Q*R) ∧ (n ∣ P*S+Q*R) := by
  let D := P*S+Q*R
  change if D=0 then _ else _ 
  change D*(m^6+7*m^3*n^3+n^6)-(6*m^4*n^2+3*m*n^5)*P*R-
    (3*m^5*n+6*m^2*n^4)*Q*S=0 at h
  split_ifs with z
  · rw [z,zero_mul,zero_sub] at h
    have e : -(m*n)*((6*m^3*n+3*n^4)*P*R+(3*m^4+6*m*n^3)*Q*S)=0 := by
      linear_combination h
    have k := (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (mul_ne_zero mp np))
    have mdiv : m ∣ (3*P*R)*n^4 := by
      refine ⟨-(6*m^2*n*P*R+(3*m^3+6*n^3)*Q*S),?_⟩
      linear_combination k
    have ndiv : n ∣ (3*Q*S)*m^4 := by
      refine ⟨-((6*m^3+3*n^3)*P*R+6*m*n^2*Q*S),?_⟩
      linear_combination k
    exact ⟨mn.pow_right.dvd_of_dvd_mul_right mdiv,mn.symm.pow_right.dvd_of_dvd_mul_right ndiv⟩
  · have mdiv : m ∣ D*n^6 := by
      refine ⟨-D*(m^5+7*m^2*n^3)+(6*m^3*n^2+3*n^5)*P*R+(3*m^4*n+6*m*n^4)*Q*S,?_⟩
      linear_combination h
    have ndiv : n ∣ D*m^6 := by
      refine ⟨-D*(7*m^3*n^2+n^5)+(6*m^4*n+3*m*n^4)*P*R+(3*m^5+6*m^2*n^3)*Q*S,?_⟩
      linear_combination h
    exact ⟨mn.pow_right.dvd_of_dvd_mul_right mdiv,mn.symm.pow_right.dvd_of_dvd_mul_right ndiv⟩

private theorem abs_le_of_dvd {a b : ℤ} (bn : b ≠ 0) (h : a ∣ b) :
    a.natAbs ≤ b.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr bn) (Int.natAbs_dvd_natAbs.mpr h)

/-- The corner-sum ratio is at most three times the product of the
multiplicative heights of the two label slopes. -/
theorem corner_ratio_height {P Q R S m n : ℤ} (mn : IsCoprime m n)
    (mp : m ≠ 0) (np : n ≠ 0) (pn : P ≠ 0) (qn : Q ≠ 0) (rn : R ≠ 0) (sn : S ≠ 0)
    (h : homogeneous P Q R S m n=0) :
    max m.natAbs n.natAbs ≤ 3*(max P.natAbs Q.natAbs)*(max R.natAbs S.natAbs) := by
  let U := max P.natAbs Q.natAbs
  let V := max R.natAbs S.natAbs
  have hp := le_max_left P.natAbs Q.natAbs
  have hq := le_max_right P.natAbs Q.natAbs
  have hr := le_max_left R.natAbs S.natAbs
  have hs := le_max_right R.natAbs S.natAbs
  change max m.natAbs n.natAbs ≤ 3*U*V
  have p := endpoint_divisibilities mn mp np h
  by_cases z : P*S+Q*R=0
  · rw [if_pos z] at p
    have lm := abs_le_of_dvd (mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0) pn) rn) p.1
    have ln := abs_le_of_dvd (mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0) qn) sn) p.2
    simp only [Int.natAbs_mul,show (3:ℤ).natAbs=3 by decide] at lm ln
    exact max_le (lm.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp) hr))
      (ln.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hq) hs))
  · rw [if_neg z] at p
    have g : (P*S+Q*R).natAbs ≤ 3*U*V := calc
      _ ≤ (P*S).natAbs+(Q*R).natAbs := Int.natAbs_add_le _ _
      _ ≤ U*V+U*V := by
        simpa only [Int.natAbs_mul] using Nat.add_le_add (Nat.mul_le_mul hp hs) (Nat.mul_le_mul hq hr)
      _ ≤ 3*U*V := by rw [mul_assoc]; omega
    exact max_le ((abs_le_of_dvd z p.1).trans g) ((abs_le_of_dvd z p.2).trans g)


open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform

/-- The contents of the two rectangles anchored at (0,0) and ending at
(1,1) and (2,2) are coprime in a primitive grid. -/
theorem anchored_contents_coprime {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {d e : ℤ}
    (d₀ : d ∣ g 0 0) (dh : d ∣ g 0 1) (dv : d ∣ g 1 0)
    (eh : e ∣ g 0 2) (ev : e ∣ g 2 0) : IsCoprime d e := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp hd he
  have rows (i : Fin 3) : (p:ℤ) ∣ g i 0 := by
    fin_cases i
    · exact hd.trans d₀
    · exact hd.trans dv
    · exact he.trans ev
  have cols (j : Fin 3) : (p:ℤ) ∣ g 0 j := by
    fin_cases j
    · exact hd.trans d₀
    · exact hd.trans dh
    · exact he.trans eh
  have rp (i) : (p:ℤ) ∣ g i 0^3-g 0 0^3 :=
    dvd_sub (dvd_pow (rows i) (by decide)) (dvd_pow (rows 0) (by decide))
  have cp (j) : (p:ℤ) ∣ g 0 j^3-g 0 0^3 :=
    dvd_sub (dvd_pow (cols j) (by decide)) (dvd_pow (rows 0) (by decide))
  exact prim p hp (PrimitiveRoots.common_prime_of_gap_content hg hp rp cp (rows 0))

/-- The product of the primitive heights of the two anchored rectangles
bounds the maximum root of the primitive whole grid. -/
theorem two_rectangle_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {d e M N : ℤ} (dp : 0 < d) (ep : 0 < e)
    (d₀ : d ∣ g 0 0) (dh : d ∣ g 0 1) (dv : d ∣ g 1 0)
    (e₀ : e ∣ g 0 0) (eh : e ∣ g 0 2) (ev : e ∣ g 2 0)
    (ne : g 1 1=d*M) (se : g 2 2=e*N) : g 2 2 ≤ M*N := by
  have co := anchored_contents_coprime hg prim d₀ dh dv eh ev
  have le : d*e ≤ g 0 0 := Int.le_of_dvd (hg.2.1 0 0) (co.mul_dvd d₀ e₀)
  have h : g 0 0 ≤ g 1 1 := (hg.2.2.1 0 (show (0:Fin 3)<1 by decide)).le.trans
    ((hg.2.2.2.1 1 (show (0:Fin 3)<1 by decide)).le)
  have eM : e ≤ M := by
    apply le_of_mul_le_mul_left ?_ dp
    rw [← ne]
    exact le.trans h
  have Np : 0 < N := pos_of_mul_pos_right (se ▸ hg.2.1 2 2) ep.le
  rw [se]
  exact mul_le_mul_of_nonneg_right eM Np.le

/-- The normalized boundary row and column of the two anchored rectangles
determine the whole primitive grid. -/
theorem anchored_axes_injective {g h : Grid ℤ} (hg : g ∈ candidates) (hh : h ∈ candidates)
    (top : ∀ j, normalize g 0 j=normalize h 0 j)
    (left : ∀ i, normalize g i 0=normalize h i 0) :
    g=h := by
  apply normalize_inj hg hh
  funext i j
  apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
  change normalize g i j^3=normalize h i j^3
  have a := (normalize_mem hg).1.2.2.2.2 i j
  have b := (normalize_mem hh).1.2.2.2.2 i j
  rw [top 0,top j,left i] at a
  linarith only [a,b]

#print axioms clear_sextic
#print axioms endpoint_divisibilities
#print axioms corner_ratio_height
#print axioms anchored_contents_coprime
#print axioms two_rectangle_height
#print axioms anchored_axes_injective
end OMA.SemiMagicCubes.WholeSquarePerpendicularLabel
