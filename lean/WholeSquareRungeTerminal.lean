import WholeSquareRungeCreditGrid

/-! Elimination of the terminal root from the two absolute cube gaps.
The resulting integer bounds the selected content even when the primitive
heights of every line are large. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint
open ResearchClaims WholeSquareSingleLineHeight PrimitiveRoots

def terminalFactor (a b : ℤ) := a*b*(b-a)*(a^2-a*b+b^2)

/-- Explicit integral combination of the two cubic differences. -/
theorem terminal_divides {m x a b : ℤ} (ha : m∣(x+a)^3-x^3) (hb : m∣(x+b)^3-x^3) :
    m∣terminalFactor a b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨3*b*(b-a)*i+(3*x+2*a-b)*(b*i-a*j),?_⟩
  unfold terminalFactor
  linear_combination (3*b*(b-a)+(3*x+2*a-b)*b)*hi-(3*x+2*a-b)*a*hj

private theorem factor_bound {a b : ℤ} (ap : 0<a) (ab : a<b) :
    0<terminalFactor a b ∧ terminalFactor a b≤b^5 := by
  have bp := ap.trans ab
  have cp := sub_pos.mpr ab
  have s : 0<a^2-a*b+b^2 := by nlinarith only [sq_pos_of_pos ap,mul_pos bp cp]
  have smax : a^2-a*b+b^2≤b^2 := by nlinarith only [mul_pos ap cp]
  have v := mul_le_mul (mul_le_mul_of_nonneg_right ab.le bp.le) (show b-a≤b by omega)
    cp.le (mul_nonneg bp.le bp.le)
  unfold terminalFactor
  exact ⟨mul_pos (mul_pos (mul_pos ap bp) cp) s,by nlinarith only [mul_le_mul v smax s.le (by positivity)]⟩

/-- Raw gap and the terminal factor reconstruct a tenth power of Z.
W is any earned divisor of the terminal root-difference product prime to the common cube-gap divisor H. -/
theorem terminal_reconstruction {x a b N H W : ℤ} (xp : 0<x) (ap : 0<a) (ab : a<b)
    (hp : 0<H) (cop : IsCoprime W H) (w : W∣a*b*(b-a))
    (ha : H∣(x+a)^3-x^3) (hb : (x+b)^3-x^3=N*H) :
    W*(x+b)^10 < N*(N*H)^4 := by
  have db : H∣(x+b)^3-x^3 := ⟨N,hb.trans (mul_comm _ _)⟩
  have h := terminal_divides ha db
  have wf : W∣terminalFactor a b := dvd_mul_of_dvd_left w _
  have full := cop.mul_dvd wf h
  have m := (Int.le_of_dvd (factor_bound ap ab).1 full).trans (factor_bound ap ab).2
  have bp := ap.trans ab
  have zp := add_pos xp bp
  have gap : b*(x+b)^2<N*H := by
    nlinarith only [hb,mul_pos bp (mul_pos xp (add_pos zp xp))]
  have high := pow_lt_pow_left₀ gap (mul_nonneg bp.le (sq_nonneg _)) (by decide : 5≠0)
  apply (mul_lt_mul_iff_left₀ hp).mp
  nlinarith only [high,mul_le_mul_of_nonneg_right m (pow_nonneg zp.le 10)]

/-- On every actual line the perpendicular strip product also divides the
terminal resultant. Both cubic gap equations are used. -/
theorem terminal_grid {G : Grid ℤ} (hg : SortedRootGrid G) (pr : Primitive G)
    {H M N : ℤ} (hp : 0<H) (ratio : Horizontal G H M N) (c : Fin 3 → ℤ) (keep : ∀ j i l,l≠j → c j∣G i l) :
    let W := c 0*c 1*c 2
    W*(G 2 2)^10 < N*(H*N)^4 := by
  let x := G 2 0
  let a := G 2 1-x
  let b := G 2 2-x
  have xp : 0<x := hg.2.1 2 0
  have ap : 0<a := sub_pos.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
  have ab : a<b := sub_lt_sub_right (hg.2.2.1 2 (by decide : (1:Fin 3)<2)) _
  have base (j : Fin 3) : H∣G 2 j^3-G 2 0^3 := by
    fin_cases j
    · simp
    · exact ⟨M,ratio.1⟩
    · exact ⟨N,ratio.2⟩
  have cp (j : Fin 3) : IsCoprime (c j) H := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p prime pc ph
    let l := leftCol j
    have lj : l≠j := by dsimp [l];fin_cases j <;> decide
    have dj : (p:ℤ)∣G 2 j^3-G 2 l^3 := by
      simpa using dvd_sub (ph.trans (base j)) (ph.trans (base l))
    have du : (p:ℤ)∣G 2 j^3 := by
      simpa using dvd_add dj (dvd_pow (pc.trans (keep j 2 l lj)) (by decide : 3≠0))
    have pi := Nat.prime_iff_prime_int.mp prime
    exact pi.not_isUnit ((omitted_coprime hg pr (keep j) 2).isUnit_of_dvd' (pi.dvd_of_dvd_pow du) pc)
  have diff : c 0∣b-a := by
    simpa [a,b,x] using dvd_sub (keep 0 2 2 (by decide)) (keep 0 2 1 (by decide))
  have bdiv : c 1∣b := dvd_sub (keep 1 2 2 (by decide)) (keep 1 2 0 (by decide))
  have adiv : c 2∣a := dvd_sub (keep 2 2 1 (by decide)) (keep 2 2 0 (by decide))
  have div : c 0*c 1*c 2∣a*b*(b-a) := by
    rw [show a*b*(b-a)=(b-a)*b*a by ring]
    exact mul_dvd_mul (mul_dvd_mul diff bdiv) adiv
  have xa : x+a=G 2 1 := by dsimp [a];ring
  have xb : x+b=G 2 2 := by dsimp [b];ring
  have ha : H∣(x+a)^3-x^3 := by rw [xa];exact base 1
  have hb : (x+b)^3-x^3=N*H := by rw [xb];exact ratio.2.trans (mul_comm _ _)
  simpa only [xb,mul_comm N H] using terminal_reconstruction xp ap ab hp
    (((cp 0).mul_left (cp 1)).mul_left (cp 2)) div ha hb

/-- Combine the terminal resultant with the all-grid determinant budget.
S = B^9 times both measured residuals. -/
theorem tenth_power {W Z B Δ S : ℤ} (wp : 0<W) (bp : 0<B)
    (term : W*Z^10<B*Δ^4) (cap : W^4*Δ^2<9*S) :
    W^9*Z^10<81*B*S^2 := by
  have v := pow_lt_pow_left₀ cap (mul_nonneg (pow_nonneg wp.le 4) (sq_nonneg _)) (by decide : 2≠0)
  nlinarith only [mul_lt_mul_of_pos_left term (pow_pos wp 8),mul_lt_mul_of_pos_left v bp]

/-- The credited score T=S/W^4 need not be formed by integer division.
Multiplying across gives W^81 Z^90 < 9^18 S^19. -/
theorem score_exponent {W Z B S : ℤ} (wp : 0<W) (zp : 0<Z)
    (h : W^9*Z^10<81*B*S^2) (base : B^9≤S) :
    W^81*Z^90<9^18*S^19 := by
  have p := pow_lt_pow_left₀ h (mul_nonneg (pow_nonneg wp.le 9) (pow_nonneg zp.le 10)) (by decide : 9≠0)
  nlinarith only [p,mul_le_mul_of_nonneg_right base (show 0≤9^18*S^18 by positivity)]

/-- Each row gives the improved exponent. The same reduced axis-ratio
numerator N works for all three and the transpose supplies the other axis. -/
theorem full_score {G : Grid ℤ} (hg : SortedRootGrid G) (pr : Primitive G) (L : Line G)
    {H M N : ℤ} (hp : 0<H) (ratio : Horizontal G H M N) (red : IsCoprime M N)
    (c : Fin 3 → ℤ) (pos : ∀ j,0<c j) (keep : ∀ j i l,l≠j → c j∣G i l) :
    let W := c 0*c 1*c 2
    ∃ P Q : Data,(∀ j,entry P j=G (leftCol L.r) j) ∧ (∀ j,entry Q j=G (rightCol L.r) j) ∧
      P.d=L.d ∧ Q.d=L.d ∧ P.B=L.a 2^3-L.a 0^3 ∧ N≤P.B ∧
      (let S := P.B^9*residual L.d (slopeDet P Q)^3*residual L.d (valueDet P Q)
       W^9*(G 2 2)^10<81*N*S^2 ∧ W^81*(G 2 2)^90<9^18*S^19) := by
  dsimp only
  obtain ⟨P,Q,pe,qe,pd,qd,pb,_,_,_,cap,_⟩ := transverse_credit hg pr L c pos keep
  have gaps (j : Fin 3) : G 2 j^3-G 2 0^3=(L.a j^3-L.a 0^3)*L.d^3 := by
    have e := AxialSearch.rectangle hg 2 L.r j 0
    rw [L.eq,L.eq] at e;linear_combination e
  have eq : H*N=P.B*L.d^3 := by rw [pb];exact ratio.2.symm.trans (gaps 2)
  have bp : 0<P.B := (sizes P).1.trans (sizes P).2.1
  have np : 0<N := pos_of_mul_pos_right (eq ▸ mul_pos bp (pow_pos L.pos 3)) hp.le
  obtain ⟨u,v,bez⟩ := red
  have dh : L.d^3∣H := by
    refine ⟨u*(L.a 1^3-L.a 0^3)+v*P.B,?_⟩
    linear_combination -H*bez+u*(gaps 1)-u*ratio.1+v*eq
  have le : L.d^3≤H := Int.le_of_dvd hp dh
  have nb : N≤P.B := by
    apply (mul_le_mul_iff_left₀ (pow_pos L.pos 3)).mp
    nlinarith only [eq,mul_le_mul_of_nonneg_left le np.le]
  let W := c 0*c 1*c 2
  let S := P.B^9*residual L.d (slopeDet P Q)^3*residual L.d (valueDet P Q)
  have wp : 0<W := mul_pos (mul_pos (pos 0) (pos 1)) (pos 2)
  have tr := terminal_grid hg pr hp ratio c keep
  rw [eq] at tr
  have cap' : W^4*(P.B*L.d^3)^2<9*S := by dsimp [S,W];linear_combination cap
  have ten := tenth_power wp np tr cap'
  have rpos (v : ℤ) : 1≤residual L.d v := by
    let k : ℤ := Int.gcd (L.d^3) v
    have kd : k∣L.d^3 := Int.gcd_dvd_left _ _
    have eq : k*residual L.d v=L.d^3 := Int.mul_ediv_cancel' kd
    have r := pos_of_mul_pos_right (eq ▸ pow_pos L.pos 3) (show 0≤k by dsimp [k];positivity)
    omega
  have r := pow_le_pow_left₀ (by decide : (0:ℤ)≤1) (rpos (slopeDet P Q)) 3
  simp only [one_pow] at r
  have b9 : N^9≤S := by
    apply ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 9)).monotone nb).trans
    have t := mul_le_mul r (rpos (valueDet P Q)) (by decide : (0:ℤ)≤1) (by positivity)
    dsimp [S];nlinarith only [mul_le_mul_of_nonneg_left t (pow_nonneg bp.le 9)]
  exact ⟨P,Q,pe,qe,pd,qd,pb,nb,ten,score_exponent wp (hg.2.1 2 2) ten b9⟩

/-- Even a quartic cap on the original score would already be effective. -/
theorem quartic_input_cutoff {W Z S C : ℤ} (zp : 0<Z) (sp : 0≤S)
    (floor : W^81*Z^90<9^18*S^19) (cap : S≤C*Z^4) :
    W^81*Z^14<9^18*C^19 := by
  have p := pow_le_pow_left₀ sp cap 19
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 76)).mp
  nlinarith only [floor,mul_le_mul_of_nonneg_left p (show (0:ℤ)≤9^18 by positivity)]

#print axioms quartic_input_cutoff
#print axioms full_score
#print axioms terminal_divides
#print axioms terminal_reconstruction
#print axioms terminal_grid
#print axioms tenth_power
#print axioms score_exponent
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
