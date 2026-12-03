import WholeSquareCanonicalAbelianIntegral
import Mathlib.NumberTheory.FLT.Three

/-! Effective reductions for a fixed rectangle and bounded integral ninth section. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedSectionEffective

open ResearchClaims PrimitiveRoots WholeSquareCanonicalAbelianIntegral

def chart (a b c d s X Y U V e : ℤ) : Grid ℤ :=
  ![![s*a,s*b,U], ![s*c,s*d,V], ![X,Y,e]]

/-- The two exterior contents are coprime by primitivity of all nine roots. -/
theorem exterior_scales_coprime {a b c d s X Y U V e h j : ℤ}
    (prim : Primitive (chart a b c d s X Y U V e))
    (hs : h ∣ s) (hX : h ∣ X) (hY : h ∣ Y)
    (jU : j ∣ U) (jV : j ∣ V)
    (last : e^3+(s*a)^3=X^3+U^3) :
    IsCoprime h j := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hn
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
  have G : (p:ℤ) ∣ (Int.gcd h j : ℤ) := by exact_mod_cast pd
  have ph := G.trans (Int.gcd_dvd_left h j)
  have pj := G.trans (Int.gcd_dvd_right h j)
  have ps := ph.trans hs
  have px := ph.trans hX
  have py := ph.trans hY
  have pu := pj.trans jU
  have pv := pj.trans jV
  have ea : e^3=X^3+U^3-(s*a)^3 := by linarith only [last]
  have pe : (p:ℤ) ∣ e := by
    apply (Int.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp
    rw [ea]
    exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd px 3) (pow_dvd_pow_of_dvd pu 3))
      (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left ps _) 3)
  apply prim p hp
  intro i l
  fin_cases i <;> fin_cases l <;>
    first | exact px | exact py | exact pu | exact pv | exact pe |
      exact dvd_mul_of_dvd_left ps _

/-- The section parameter is exactly the complementary root times the
common denominator factor of the two elliptic triples. -/
theorem section_scale {e s h j H J N : ℤ}
    (ep : 0<e) (sp : 0<s) (hp : 0<h) (jp : 0<j)
    (cop : IsCoprime h j) (hs : s=h*H) (js : s=j*J)
    (sectionEq : e*s=h*j*N) :
    ∃ k : ℤ, 0<k ∧ s=h*j*k ∧ H=j*k ∧ J=h*k ∧
      (Int.gcd H J : ℤ)=k ∧ N=e*k ∧ e≤N := by
  obtain ⟨k,hk⟩ := cop.mul_dvd (show h ∣ s from ⟨H,hs⟩) (show j ∣ s from ⟨J,js⟩)
  have kp : 0<k := pos_of_mul_pos_right (hk ▸ sp) (mul_pos hp jp).le
  have hH : H=j*k := by
    apply mul_left_cancel₀ hp.ne'
    calc h*H = s := hs.symm
         _ = h*(j*k) := by rw [hk,mul_assoc]
  have hJ : J=h*k := by
    apply mul_left_cancel₀ jp.ne'
    calc j*J = s := js.symm
         _ = j*(h*k) := by rw [hk]; ring
  have nk : N=e*k := by
    apply mul_left_cancel₀ (mul_pos hp jp).ne'
    rw [←sectionEq,hk]
    ring
  have gcd : (Int.gcd H J : ℤ)=k := by
    rw [hH,hJ,Int.gcd_mul_right,Int.gcd_comm j h,Int.isCoprime_iff_gcd_eq_one.mp cop,
      one_mul,Int.natAbs_of_nonneg kp.le]
  have en : e≤N := by
    rw [nk]
    simpa using mul_le_mul_of_nonneg_left (show 1≤k by omega) ep.le
  exact ⟨k,kp,hk,hH,hJ,gcd,nk,en⟩

/-- Except when the omitted row and column both precede the corner,
an integral root step gives an effective bound on the actual scale. -/
theorem nonminimum_scale {a e s X U N : ℤ}
    (ap : 0<a) (sp : 0<s) (Xp : 0<X) (Up : 0<U)
    (en : e≤N) (eq : e^3+(s*a)^3=X^3+U^3)
    (step : s*a<X ∨ s*a<U) : s^2<N^3 := by
  have ps := mul_pos sp ap
  have sa : s ≤ s*a := by
    simpa using mul_le_mul_of_nonneg_left (show 1≤a by omega) sp.le
  have ss := pow_le_pow_left₀ sp.le sa 2
  have ne : e^3≤N^3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone en
  rcases step with hx | hu
  · have g := AxialSearch.square_lt_cube_gap ps hx
    have sx := pow_le_pow_left₀ ps.le hx.le 2
    linarith only [ss,sx,g,eq,ne,pow_pos Up 3]
  · have g := AxialSearch.square_lt_cube_gap ps hu
    have su := pow_le_pow_left₀ ps.le hu.le 2
    linarith only [ss,su,g,eq,ne,pow_pos Xp 3]

/-- Every nonidentity permutation except the last adjacent transposition
admits an inversion whose complement is not the least cell. -/
theorem nonminimum_inversion : ∀ σ : Equiv.Perm (Fin 3),
    σ ≠ 1 → σ ≠ Equiv.swap 1 2 →
    ∃ ρ : Equiv.Perm (Fin 3), ρ 0 < ρ 1 ∧ σ (ρ 1) < σ (ρ 0) ∧
      (ρ 0 < ρ 2 ∨ σ (ρ 1) < σ (ρ 2)) := by decide

theorem last_inversion_minimum : ∀ ρ : Equiv.Perm (Fin 3),
    ρ 0 < ρ 1 → (Equiv.swap (1:Fin 3) 2) (ρ 1) < (Equiv.swap 1 2) (ρ 0) →
    ρ 2 = 0 ∧ (Equiv.swap 1 2) (ρ 2) = 0 := by decide

/-- A bound for the actual scale and the complementary root bounds all
four unknown roots by direct use of the cube-value identities. -/
theorem exterior_root_cap {a b c d e s X Y U V M : ℤ}
    (dp : 0<d) (sp : 0<s) (mp : 0<M) (Xp : 0<X) (Up : 0<U)
    (bD : b≤d) (cD : c≤d) (sm : s≤M) (em : e≤M)
    (row : Y^3-X^3=(b^3-a^3)*s^3)
    (col : V^3-U^3=(c^3-a^3)*s^3)
    (last : e^3+(s*a)^3=X^3+U^3)
    (xy : X≤Y) (uv : U≤V) :
    max (max X Y) (max U V)<(d+1)*M := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have bM : s*b≤d*M :=
    calc s*b ≤ s*d := mul_le_mul_of_nonneg_left bD sp.le
         _ ≤ _ := by simpa only [mul_comm d M] using mul_le_mul_of_nonneg_right sm dp.le
  have cM : s*c≤d*M :=
    calc s*c ≤ s*d := mul_le_mul_of_nonneg_left cD sp.le
         _ ≤ _ := by simpa only [mul_comm d M] using mul_le_mul_of_nonneg_right sm dp.le
  have ey : Y^3+U^3=e^3+(s*b)^3 := by linear_combination row-last
  have ev : V^3+X^3=e^3+(s*c)^3 := by linear_combination col-last
  have ss : M^3+(d*M)^3<((d+1)*M)^3 := by
    have dlt : 1+d^3<(d+1)^3 := by nlinarith only [dp,sq_nonneg d]
    calc
      _ = (1+d^3)*M^3 := by ring
      _ < (d+1)^3*M^3 := mul_lt_mul_of_pos_right dlt (pow_pos mp 3)
      _ = _ := by ring
  have yb : Y<(d+1)*M := mono.lt_iff_lt.mp (by
    linarith only [ey,ss,mono.monotone em,mono.monotone bM,pow_pos Up 3])
  have vb : V<(d+1)*M := mono.lt_iff_lt.mp (by
    linarith only [ev,ss,mono.monotone em,mono.monotone cM,pow_pos Xp 3])
  exact max_lt (max_lt (xy.trans_lt yb) yb) (max_lt (uv.trans_lt vb) vb)

/-- A searchable integer box in the nonminimum-complement branch. -/
theorem nonminimum_box {a b c d e s X Y U V N : ℤ}
    (ap : 0<a) (dp : 0<d) (sp : 0<s) (Xp : 0<X) (Up : 0<U) (np : 0<N)
    (bD : b≤d) (cD : c≤d) (en : e≤N)
    (row : Y^3-X^3=(b^3-a^3)*s^3)
    (col : V^3-U^3=(c^3-a^3)*s^3)
    (last : e^3+(s*a)^3=X^3+U^3)
    (xy : X≤Y) (uv : U≤V) (step : s*a<X ∨ s*a<U) :
    s≤N^2 ∧ max (max X Y) (max U V)<(d+1)*N^2 := by
  have sq := nonminimum_scale ap sp Xp Up en last step
  have n1 : (1:ℤ)≤N := by omega
  have s2 : s≤N^2 := by
    by_contra! large
    have bad : N^3≤(N^2)^2 := by
      calc N^3 = 1*N^3 := by ring
           _ ≤ N*N^3 := mul_le_mul_of_nonneg_right n1 (pow_nonneg np.le 3)
           _ = _ := by ring
    exact (not_lt_of_ge (bad.trans (pow_le_pow_left₀ (sq_nonneg N) large.le 2))) sq
  have n2 : N≤N^2 := by
    simpa only [one_mul,pow_two] using (mul_le_mul_of_nonneg_right n1 np.le)
  exact ⟨s2, exterior_root_cap dp sp (pow_pos np 2) Xp Up bD cD s2
    (en.trans n2) row col last xy uv⟩

/-- Exact cancellation in the two matching products containing the
complementary cell. The other four contain one corner and two side roots. -/
theorem complementary_transversal_factors {a b c d s h j N e : ℤ}
    (eq : e*s=h*j*N) :
    (s*a)*(s*d)*e=(s*h*j)*(a*d*N) ∧ (s*b)*(s*c)*e=(s*h*j)*(b*c*N) := by
  constructor
  · linear_combination s*a*d*eq
  · linear_combination s*b*c*eq

/-- Clearing both normalized denominators gives the fixed-section cubic
surface in its integral coordinates. -/
theorem section_surface {a b c X Y U V H J N : ℤ}
    (row : Y^3-X^3=(b^3-a^3)*H^3)
    (col : V^3-U^3=(c^3-a^3)*J^3)
    (ninth : branchValue a X U H J=N^3) :
    (Y*J)^3-(X*J)^3=(b^3-a^3)*(H*J)^3 ∧
    (V*H)^3-(U*H)^3=(c^3-a^3)*(H*J)^3 ∧
    (X*J)^3+(U*H)^3-a^3*(H*J)^3=N^3 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination J^3*row
  · linear_combination H^3*col
  · unfold branchValue at ninth
    linear_combination ninth

theorem single_pair_thue {a X U H J N : ℤ}
    (ninth : branchValue a X U H J=N^3) :
    H^3*U^3+(X^3-a^3*H^3)*J^3=N^3 := by
  unfold branchValue at ninth
  linear_combination ninth

/-- In the distinct-root chart the binary cubic in the remaining
denominator and numerator has no rational projective root. -/
theorem thue_gap_noncube {a x : ℚ} (ha : a≠0) (hx : x≠0) (hxa : x≠a) :
    ¬ ∃ t : ℚ, t^3=a^3-x^3 := by
  rintro ⟨t,ht⟩
  have tn : t ≠ 0 := by
    rintro rfl
    apply hxa
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    linarith only [ht]
  exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree x t a hx tn ha
    (by linarith only [ht])

/-- Bounding one primitive denominator makes that entire positive pair
effectively enumerable before solving its binary cubic fibre. -/
theorem single_pair_bound {D X Y H : ℤ} (Dp : 0<D) (Hp : 0<H) (Xp : 0<X)
    (eq : Y^3-X^3=D*H^3) : X<Y ∧ Y^2≤D*H^3 := by
  have xy : X<Y := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp (by
    linarith only [eq,mul_pos Dp (pow_pos Hp 3)])
  have ns : 0≤Y^2+Y*X+X^2 := by have yp := Xp.trans xy; positivity
  have l : Y^2≤Y^2+Y*X+X^2 := by
    linarith only [mul_pos (Xp.trans xy) Xp,sq_nonneg X]
  refine ⟨xy,l.trans ?_⟩
  calc
    _ ≤ (Y-X)*(Y^2+Y*X+X^2) := by
      simpa using mul_le_mul_of_nonneg_right (show 1≤Y-X by omega) ns
    _ = _ := by linear_combination eq

/-- The boundary with the common denominator normalized to one is a
four-fold cube-root cover of the parameter line. -/
theorem boundary_radicals {K : Type*} [Field K] (a b c P Q U V : K) :
    (Q^3-P^3=b^3-a^3 ∧ V^3-U^3=c^3-a^3 ∧ P^3+U^3=a^3) ↔
      (Q^3=P^3+(b^3-a^3) ∧ U^3=a^3-P^3 ∧ V^3=c^3-P^3) := by
  constructor
  · rintro ⟨r,s,t⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination r
    · linear_combination t
    · linear_combination s+t
  · rintro ⟨r,s,t⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination r
    · linear_combination t-s
    · linear_combination s

/-- In the minimum-complement chamber the normalized centre cube can
approach zero with both neighboring cube values staying interior. -/
theorem minimal_real_window {A x ε : ℝ} (ex : ε<x) (xA : x<A) :
    ε<A+ε-x ∧ A+ε-x<A ∧ x+(A+ε-x)-A=ε := by
  constructor
  · linarith
  constructor <;> linarith

#print axioms exterior_scales_coprime
#print axioms section_scale
#print axioms nonminimum_scale
#print axioms nonminimum_inversion
#print axioms last_inversion_minimum
#print axioms exterior_root_cap
#print axioms nonminimum_box
#print axioms complementary_transversal_factors
#print axioms section_surface
#print axioms single_pair_thue
#print axioms thue_gap_noncube
#print axioms single_pair_bound
#print axioms boundary_radicals
#print axioms minimal_real_window

end OMA.SemiMagicCubes.WholeSquareFixedSectionEffective
