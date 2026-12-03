import WholeSquareHesseGrid
import WholeSquareHesseInert

/-! A strip prime carrying a Hesse pole has one surviving diagonal depth
when the even scores are primitive at the prime. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseStrip

open ResearchClaims PrimitiveRoots WholeSquareCanonicalFibres
open WholeSquareCyclicContent (strip strip_iff scale scale_pos prime_power_iff)
open WholeSquareCyclicGrowth (a b c x y z cube_balance)
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareHesseDenominator
open WholeSquareCubicSlopeDet (three_cases)

local notation "flipGrid" => WholeSquareCyclicContent.flip

private theorem survivor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p : ℕ} (hp : p.Prime) {i : Fin 3} (d : (p:ℤ)∣(strip g i:ℤ)) (j : Fin 3) :
    ¬ (p:ℤ)∣g i j := by
  let pr := Nat.prime_iff_prime_int.mp hp
  have outside := (strip_iff g i _).mp d
  intro dj
  apply prim p hp
  intro k l
  by_cases ki : k=i
  · subst k
    obtain ⟨r,ri⟩ := exists_ne i
    apply pr.dvd_of_dvd_pow (n:=3)
    rw [show g i l^3=g i j^3+g r l^3-g r j^3 by linarith only [AxialSearch.rectangle hg i r l j]]
    exact dvd_sub (dvd_add (dvd_pow dj (by decide)) (dvd_pow (outside r l ri) (by decide)))
      (dvd_pow (outside r j ri) (by decide))
  · exact outside k l ki

theorem unit_diagonal {g h : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (fac : ∀ i j, g i j=(scale g i*scale (flipGrid g) j)*h i j)
    {p : ℕ} (hp : p.Prime) (d : (p:ℤ)∣(content g:ℤ)) :
    ∃ i, ¬ (p:ℤ)∣h i i := by
  have e : (p:ℤ)^1∣(content g:ℤ) := by simpa only [pow_one] using d
  rcases (prime_power_iff hg prim hp Nat.one_pos).mp e with ⟨i,rd⟩ | ⟨i,cd⟩
  · refine ⟨i,?_⟩
    intro hdi
    apply survivor hg prim hp (by simpa only [pow_one] using rd) i
    rw [fac]
    exact dvd_mul_of_dvd_right hdi _
  · refine ⟨i,?_⟩
    intro hdi
    have hu := survivor (g:=flipGrid g) (AxialSearch.transpose_grid hg)
      (fun p pp d => prim p pp (fun j i => d i j)) hp (by simpa only [pow_one] using cd) i
    apply hu
    change (p:ℤ)∣g i i
    rw [fac]
    exact dvd_mul_of_dvd_right hdi _

theorem normalized_balance {g h : Grid ℤ} (hg : SortedRootGrid g)
    (fac : ∀ i j, g i j=(scale g i*scale (flipGrid g) j)*h i j) :
    sumCubes (a h) (b h) (c h)=sumCubes (x h) (y h) (z h) := by
  let F := (scale g 0*scale g 1*scale g 2)*(scale (flipGrid g) 0*scale (flipGrid g) 1*scale (flipGrid g) 2)
  have f (i : Fin 3) := scale_pos hg.2.1 i
  have fp2 (i : Fin 3) := scale_pos (g:=flipGrid g) (fun i j => hg.2.1 j i) i
  have fp : 0<F := mul_pos (mul_pos (mul_pos (f 0) (f 1)) (f 2)) (mul_pos (mul_pos (fp2 0) (fp2 1)) (fp2 2))
  have eq := cube_balance hg
  unfold sumCubes
  apply mul_left_cancel₀ (pow_pos fp 3).ne'
  unfold a b c x y z cycle trGrid at eq ⊢
  simp_rw [fac] at eq
  dsimp only [F]
  linear_combination eq

private theorem odd_matches_diagonal {h : Grid ℤ} {p : ℕ} (hp : p.Prime)
    (bu : ¬ (p:ℤ)∣b h) (cu : ¬ (p:ℤ)∣c h) :
    ((p:ℤ)∣y h ↔ (p:ℤ)∣h 0 0) ∧ ((p:ℤ)∣z h ↔ (p:ℤ)∣h 1 1) ∧
      ((p:ℤ)∣x h ↔ (p:ℤ)∣h 2 2) := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have b02 : ¬ (p:ℤ)∣h 0 2 := fun d => bu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
  have b10 : ¬ (p:ℤ)∣h 1 0 := fun d => bu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  have b21 : ¬ (p:ℤ)∣h 2 1 := fun d => bu (dvd_mul_of_dvd_right d _)
  have c20 : ¬ (p:ℤ)∣h 2 0 := fun d => cu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
  have c01 : ¬ (p:ℤ)∣h 0 1 := fun d => cu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  have c12 : ¬ (p:ℤ)∣h 1 2 := fun d => cu (dvd_mul_of_dvd_right d _)
  unfold x y z
  exact ⟨⟨fun d => ((pr.dvd_or_dvd ((pr.dvd_or_dvd d).resolve_right b21)).resolve_right c12),
      fun d => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _⟩,
    ⟨fun d => ((pr.dvd_or_dvd ((pr.dvd_or_dvd d).resolve_right c20)).resolve_left b02),
      fun d => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _⟩,
    ⟨fun d => (pr.dvd_or_dvd d).resolve_left (fun e => (pr.dvd_or_dvd e).elim c01 b10),
      fun d => dvd_mul_of_dvd_right d _⟩⟩

theorem single_diagonal_depth {g h : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (pos : ∀ i j, 0<h i j)
    (fac : ∀ i j, g i j=(scale g i*scale (flipGrid g) j)*h i j)
    {p : ℕ} (hp : p.Prime) (carrier : (p:ℤ)∣(content g:ℤ))
    (pe : PrimitiveAt p (a h) (b h) (c h))
    (pole : (p:ℤ)∣((cyclicSum (a h) (b h) (c h)).den:ℤ))
    (bad : (p:ℤ)∣badFactor (parameter (a h) (b h) (c h))) :
    ∃ i : Fin 3, (p:ℤ)∣h i i ∧ (∀ j, j≠i → ¬ (p:ℤ)∣h j j) ∧
      padicValInt p ((cyclicSum (a h) (b h) (c h)).den:ℤ)=padicValInt p (h i i) := by
  let : Fact p.Prime := ⟨hp⟩
  have pr := Nat.prime_iff_prime_int.mp hp
  have kp : 0<a h := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have up : 0<b h := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have vp : 0<c h := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have dk := (den_dvd (k:=a h) (u:=b h) (v:=c h))
  have pd : (p:ℤ)∣a h := pole.trans dk
  obtain ⟨_,nn⟩ := bad_units hp bad
  obtain ⟨_,bn,cn,_,_⟩ := pole_at_integral_parameter hp kp up vp pe pole nn
  obtain ⟨_,dep,_⟩ := joint_pole_levels hp kp up vp pe pole bad
  obtain ⟨dy,dz,dx⟩ := odd_matches_diagonal hp bn cn
  obtain ⟨i,iu⟩ := unit_diagonal hg prim fac hp carrier
  have ds : (p:ℤ)∣sumCubes (x h) (y h) (z h) := by
    have d : (p:ℤ)∣((parameter (a h) (b h) (c h)).den:ℤ)*sumCubes (a h) (b h) (c h) := by
      rw [relation kp up vp]
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pd _) _) _) _
    exact (normalized_balance hg fac) ▸ (pr.dvd_or_dvd d).resolve_left nn
  have noAll : ¬ ((p:ℤ)∣h 0 0 ∧ (p:ℤ)∣h 1 1 ∧ (p:ℤ)∣h 2 2) := by
    rintro ⟨d0,d1,d2⟩
    rcases three_cases i with rfl | rfl | rfl
    · exact iu d0
    · exact iu d1
    · exact iu d2
  have cub (q : ℤ) (d : (p:ℤ)∣q) := dvd_pow d (by decide : (3:ℕ)≠0)
  have h01 (d0 : (p:ℤ)∣h 0 0) (d1 : (p:ℤ)∣h 1 1) : False := by
    have v := dvd_sub (dvd_sub ds (cub _ (dy.mpr d0))) (cub _ (dz.mpr d1))
    have e : (x h)^3=sumCubes (x h) (y h) (z h)-(y h)^3-(z h)^3 := by unfold sumCubes; ring
    exact noAll ⟨d0,d1,dx.mp (pr.dvd_of_dvd_pow (e.symm ▸ v))⟩
  have h02 (d0 : (p:ℤ)∣h 0 0) (d2 : (p:ℤ)∣h 2 2) : False := by
    have v := dvd_sub (dvd_sub ds (cub _ (dy.mpr d0))) (cub _ (dx.mpr d2))
    have e : (z h)^3=sumCubes (x h) (y h) (z h)-(y h)^3-(x h)^3 := by unfold sumCubes; ring
    exact noAll ⟨d0,dz.mp (pr.dvd_of_dvd_pow (e.symm ▸ v)),d2⟩
  have h12 (d1 : (p:ℤ)∣h 1 1) (d2 : (p:ℤ)∣h 2 2) : False := by
    have v := dvd_sub (dvd_sub ds (cub _ (dz.mpr d1))) (cub _ (dx.mpr d2))
    have e : (y h)^3=sumCubes (x h) (y h) (z h)-(z h)^3-(x h)^3 := by unfold sumCubes; ring
    exact noAll ⟨dy.mp (pr.dvd_of_dvd_pow (e.symm ▸ v)),d1,d2⟩
  have val : padicValInt p (a h)=padicValInt p (h 0 0)+padicValInt p (h 1 1)+padicValInt p (h 2 2) := by
    unfold a
    rw [padicValInt.mul (mul_pos (pos _ _) (pos _ _)).ne' (pos _ _).ne',
      padicValInt.mul (pos _ _).ne' (pos _ _).ne']
  have sel {i : Fin 3} (di : (p:ℤ)∣h i i) (unit : ∀ j, j≠i → ¬ (p:ℤ)∣h j j) :
      ∃ i : Fin 3, (p:ℤ)∣h i i ∧ (∀ j, j≠i → ¬ (p:ℤ)∣h j j) ∧
        padicValInt p ((cyclicSum (a h) (b h) (c h)).den:ℤ)=padicValInt p (h i i) := by
    refine ⟨i,di,unit,?_⟩
    rw [dep,val]
    rcases three_cases i with rfl | rfl | rfl
    · rw [padicValInt.eq_zero_of_not_dvd (unit 1 (by decide)),
        padicValInt.eq_zero_of_not_dvd (unit 2 (by decide)),add_zero,add_zero]
    · rw [padicValInt.eq_zero_of_not_dvd (unit 0 (by decide)),
        padicValInt.eq_zero_of_not_dvd (unit 2 (by decide)),zero_add,add_zero]
    · rw [padicValInt.eq_zero_of_not_dvd (unit 0 (by decide)),
        padicValInt.eq_zero_of_not_dvd (unit 1 (by decide)),add_zero,zero_add]
  unfold a at pd
  rcases (pr.dvd_or_dvd pd) with p0 | p2
  · rcases pr.dvd_or_dvd p0 with d0 | d1
    · apply sel d0
      intro j j0
      rcases three_cases j with rfl | rfl | rfl
      · exact (j0 rfl).elim
      · exact h01 d0
      · exact h02 d0
    · apply sel d1
      intro j j1
      rcases three_cases j with rfl | rfl | rfl
      · exact fun d0 => h01 d0 d1
      · exact (j1 rfl).elim
      · exact h12 d1
  · apply sel p2
    intro j j2
    rcases three_cases j with rfl | rfl | rfl
    · exact fun d0 => h02 d0 p2
    · exact fun d1 => h12 d1 p2
    · exact (j2 rfl).elim

/-- The surviving inert collision primes spend their cubes against the
smaller normalized cycle, as their primes are units in the strip factor. -/
theorem collision_product_dvd {g : Grid ℤ} {k u v : ℤ}
    (ea : a g=(content g:ℤ)^2*k) (eb : b g=(content g:ℤ)^2*u) (ec : c g=(content g:ℤ)^2*v)
    (s : Finset ℕ) (primes : ∀ p∈s, p.Prime)
    (credit : ∀ p∈s, (¬ (p:ℤ)∣(content g:ℤ)) ∧ (p:ℤ)^3∣a g-b g ∧ (p:ℤ)^3∣a g-c g) :
    (∏ p∈s, (p:ℤ))^3 ∣ min u v-k := by
  rw [←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq pq
    exact ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr pq).isCoprime.pow
  · intro p hp
    obtain ⟨un,du,dv⟩ := credit p hp
    have pr := Nat.prime_iff_prime_int.mp (primes p hp)
    have co : IsCoprime ((p:ℤ)^3) ((content g:ℤ)^2) := (pr.coprime_iff_not_dvd.mpr un).pow
    rw [ea,eb,←mul_sub] at du
    rw [ea,ec,←mul_sub] at dv
    have du' : (p:ℤ)^3∣u-k := by
      simpa only [neg_sub,dvd_neg] using dvd_neg.mpr (co.dvd_of_dvd_mul_left du)
    have dv' : (p:ℤ)^3∣v-k := by
      simpa only [neg_sub,dvd_neg] using dvd_neg.mpr (co.dvd_of_dvd_mul_left dv)
    rcases le_total u v with uv|vu
    · simpa only [min_eq_left uv] using du'
    · simpa only [min_eq_right vu] using dv'

/-- Once a fourth-power bound fixes a finite parameter menu, the
nonsplit square-free denominator costs only primes of its denominator. -/
theorem nonsplit_squarefree_dvd {k u v : ℤ} (kp : 0<k) (up : 0<u) (vp : 0<v)
    (prim : ∀ p : ℕ, p.Prime → PrimitiveAt p k u v) {e : ℕ} (sq : Squarefree e)
    (ed : e∣(cyclicSum k u v).den) (ns : ∀ p ∈ e.primeFactors, p%3≠1) :
    e∣(parameter k u v).den := by
  have n0 := (parameter k u v).den_ne_zero
  rw [←Nat.prod_primeFactors_of_squarefree sq,Nat.prod_primeFactors_dvd_iff n0]
  intro p h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
  apply (Nat.mem_primeFactors_of_ne_zero n0).mpr
  refine ⟨hp,?_⟩
  by_contra hn
  have nn : ¬ (p:ℤ)∣((parameter k u v).den:ℤ) := fun h => hn (Int.natCast_dvd.mp h)
  have pd : (p:ℤ)∣((cyclicSum k u v).den:ℤ) := Int.natCast_dvd.mpr (d.trans ed)
  exact (ns p h) (pole_at_integral_parameter hp kp up vp (prim p hp) pd nn).1

/-- The derivative of the cube sum on the one-zero local seed is a unit
at every prime greater than three. -/
theorem one_zero_seed {K : Type*} [CommRing K] (d : K) :
    d*2*((-2:K)+1) + 1*((2:K)+d)*(-2) = -4*(d+1) := by ring

#print axioms unit_diagonal
#print axioms normalized_balance
#print axioms single_diagonal_depth
#print axioms collision_product_dvd
#print axioms nonsplit_squarefree_dvd
#print axioms one_zero_seed

end OMA.SemiMagicCubes.WholeSquareHesseStrip
