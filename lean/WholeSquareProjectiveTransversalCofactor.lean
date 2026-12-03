import WholeSquareProjectiveTransversalGrowth

/-! Exact cancellation of the corner scale and the two primitive triples.
The remaining identity and opposite-pair factors can be compared on the
same two section equations. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveTransversalCofactor

open ResearchClaims WholeSquareCanonicalPrimitive WholeSquareCanonicalAbelianIntegral
open WholeSquareProjectiveTransversalBudget WholeSquareProjectiveTransversalFiniteness
open WholeSquareProjectiveTransversalGrowth

private theorem scale_dvd_content {g : Grid ℤ} {s h j a b c d X Y U V n : ℤ}
    (pos : 0<s*h*j) (sa : g 0 0=s*a) (sb : g 0 1=s*b)
    (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (hx : g 2 0=h*X) (hy : g 2 1=h*Y) (ju : g 0 2=j*U) (jv : g 1 2=j*V)
    (sn : g 2 2*s=h*j*n) : s*h*j ∣ (transversalContent g:ℤ) := by
  have all (σ : Perm) : s*h*j ∣ transProd g σ := by
    rcases perms σ with rfl|rfl|rfl|rfl|rfl|rfl
    · change s*h*j ∣ g 0 0*g 1 1*g 2 2
      refine ⟨a*d*n,?_⟩
      rw [sa,sd]
      linear_combination (s*a*d)*sn
    · change s*h*j ∣ g 0 1*g 1 0*g 2 2
      refine ⟨b*c*n,?_⟩
      rw [sb,sc]
      linear_combination (s*b*c)*sn
    · change s*h*j ∣ g 0 0*g 1 2*g 2 1
      refine ⟨a*V*Y,?_⟩
      rw [sa,jv,hy]
      ring
    · change s*h*j ∣ g 0 2*g 1 0*g 2 1
      refine ⟨c*U*Y,?_⟩
      rw [ju,sc,hy]
      ring
    · change s*h*j ∣ g 0 1*g 1 2*g 2 0
      refine ⟨b*V*X,?_⟩
      rw [sb,jv,hx]
      ring
    · change s*h*j ∣ g 0 2*g 1 1*g 2 0
      refine ⟨d*U*X,?_⟩
      rw [ju,sd,hx]
      ring
  have cast : ((s*h*j).natAbs:ℤ)=s*h*j := Int.natAbs_of_nonneg pos.le
  rw [←cast,Int.natCast_dvd_natCast,transversalContent]
  exact Finset.dvd_gcd fun σ _ => Int.natCast_dvd.mp (by simpa only [cast] using all σ)

private theorem triple_pos {s : ℤ} (x y : ℤ) (sp : 0<s) : 0<gcd3 s x y := by
  have p := Int.gcd_pos_of_ne_zero_left x sp.ne'
  unfold gcd3
  exact_mod_cast Int.gcd_pos_of_ne_zero_left y (show (Int.gcd s x:ℤ)≠0 by exact_mod_cast p.ne')

private theorem triple_dvds (s x y : ℤ) : gcd3 s x y∣x ∧ gcd3 s x y∣y :=
  ⟨(Int.gcd_dvd_left (Int.gcd s x:ℤ) y).trans (Int.gcd_dvd_right s x),
    Int.gcd_dvd_right _ _⟩

/-- After fixing the first rectangle, the projective identity coordinate
and the primitive section cube root differ by a ratio of fixed divisors.
This also records the opposite reduced ratio before cancellation. -/
theorem corner_cofactor {g : Grid ℤ} (hg : SortedRootGrid g)
    {s a b c d L : ℤ} (sp : 0<s) (lp : 0<L) (ab : a<b) (ac : a<c)
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (la : a∣L) (lb : b∣L) (lc : c∣L) (ld : d∣L) :
    let h := gcd3 s (g 2 0) (g 2 1)
    let j := gcd3 s (g 0 2) (g 1 2)
    ∃ n R : ℤ, 0<n ∧ 0<R ∧
      g 2 2*s=h*j*n ∧ (transversalContent g:ℤ)=s*h*j*R ∧
      R ∣ L*(b^3-a^3)*(c^3-a^3) ∧
      R*(score g 1:ℤ)=a*d*n ∧ R*(score g leftSwap:ℤ)=b*c*n ∧
      R*(score g rightSwap:ℤ)=a*(g 2 1/h)*(g 1 2/j) ∧
      branchValue a (g 2 0/h) (g 0 2/j) (s/h) (s/j)=n^3 := by
  dsimp only
  let h := gcd3 s (g 2 0) (g 2 1)
  let j := gcd3 s (g 0 2) (g 1 2)
  let G : ℤ := transversalContent g
  let B := transProd g leftSwap
  have pos := hg.2.1
  have gp : 0<G := content_pos pos
  have cap : g 0 1*g 1 0*g 2 2≤B*G := by
    exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (pos 0 1).le (pos 1 0).le) (pos 2 2).le)
      (by omega)
  have row : (g 2 1)^3-(g 2 0)^3=(b^3-a^3)*s^3 := by
    have e := AxialSearch.rectangle hg 2 0 1 0
    rw [sa,sb] at e
    linear_combination e
  have col : (g 1 2)^3-(g 0 2)^3=(c^3-a^3)*s^3 := by
    have e := AxialSearch.rectangle hg 1 0 2 0
    rw [sa,sc] at e
    linear_combination e
  obtain ⟨n,np,sn,fe,_⟩ := projective_section_budget pos gp sp lp ab ac sa sb sc sd
    la lb lc ld (content_dvd g) row col ((AxialSearch.rectangle hg 2 0 2 0).trans (add_comm _ _)) cap
  have hp : 0<h := triple_pos _ _ sp
  have jp : 0<j := triple_pos _ _ sp
  have shj := mul_pos (mul_pos sp hp) jp
  obtain ⟨hx,hy⟩ := triple_dvds s (g 2 0) (g 2 1)
  obtain ⟨ju,jv⟩ := triple_dvds s (g 0 2) (g 1 2)
  have clear {v t : ℤ} (dv : v∣t) : t=v*(t/v) := by rw [mul_comm,Int.ediv_mul_cancel dv]
  obtain ⟨R,gc⟩ := scale_dvd_content shj sa sb sc sd
    (clear hx) (clear hy) (clear ju) (clear jv) sn
  change G=s*h*j*R at gc
  have Rp : 0<R := pos_of_mul_pos_right (gc ▸ gp) shj.le
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  obtain ⟨qx,xq,qxdiv⟩ := exterior_quotient sp (sub_pos.mpr (mono ab)) row
  obtain ⟨qu,uq,qudiv⟩ := exterior_quotient sp (sub_pos.mpr (mono ac)) col
  have dv := exterior_content sa sb sc sd la lb lc ld (content_dvd g)
  change G ∣ _ at dv
  rw [gc,xq,uq] at dv
  have f : s*L*(h*qx)*(j*qu)=(s*h*j)*(L*qx*qu) := by ring
  rw [f] at dv
  have rd := (mul_dvd_mul_iff_left shj.ne').mp dv
  have rc : R ∣ L*(b^3-a^3)*(c^3-a^3) := rd.trans
    (mul_dvd_mul (mul_dvd_mul (dvd_refl L) ((dvd_pow_self _ (by decide : 3≠0)).trans qxdiv))
      ((dvd_pow_self _ (by decide : 3≠0)).trans qudiv))
  refine ⟨n,R,np,Rp,sn,gc,rc,?_,?_,?_,fe⟩
  · apply mul_left_cancel₀ shj.ne'
    have v := score_product hg 1
    change G*(score g 1:ℤ)=g 0 0*g 1 1*g 2 2 at v
    rw [gc,sa,sd] at v
    linear_combination v + (s*a*d)*sn
  · apply mul_left_cancel₀ shj.ne'
    have v := score_product hg leftSwap
    change G*(score g leftSwap:ℤ)=g 0 1*g 1 0*g 2 2 at v
    rw [gc,sb,sc] at v
    linear_combination v + (s*b*c)*sn
  · apply mul_left_cancel₀ shj.ne'
    have v := score_product hg rightSwap
    change G*(score g rightSwap:ℤ)=g 0 0*g 1 2*g 2 1 at v
    rw [gc,sa] at v
    calc _ = s*a*g 1 2*g 2 1 := by linear_combination v
      _ = _ := by
        calc _ = s*a*(j*(g 1 2/j))*(h*(g 2 1/h)) := by rw [←clear jv,←clear hy]
          _ = _ := by ring

/-- The diagonal section can equally be evaluated using the two larger
exterior coordinates. -/
theorem opposite_section {a b c d X Y U V H J n : ℤ}
    (corner : a^3+d^3=b^3+c^3)
    (row : Y^3-X^3=(b^3-a^3)*H^3)
    (col : V^3-U^3=(c^3-a^3)*J^3)
    (heq : branchValue a X U H J=n^3) :
    n^3+d^3*H^3*J^3=Y^3*J^3+V^3*H^3 := by
  unfold branchValue at heq
  linear_combination -heq - J^3*row - H^3*col + (H^3*J^3)*corner

/-- With primitive cubic triples, simultaneous cancellation from both
exterior numerators divides the fixed corner root. Each one-factor
cancellation divides the other cube difference to the third power. -/
theorem opposite_cancellation {d Y V H J n : ℤ}
    (yh : IsCoprime Y H) (vj : IsCoprime V J)
    (heq : n^3+d^3*H^3*J^3=Y^3*J^3+V^3*H^3) :
    (∀ q : ℤ, q∣n → q∣Y → q^3 ∣ V^3-(d*J)^3) ∧
    (∀ q : ℤ, q∣n → q∣V → q^3 ∣ Y^3-(d*H)^3) ∧
    (∀ q : ℤ, q∣n → q∣Y → q∣V → q∣d) := by
  refine ⟨?_,?_,?_⟩
  · intro q nq yq
    have c := (yh.of_isCoprime_of_dvd_left yq).pow (m:=3) (n:=3)
    apply c.dvd_of_dvd_mul_right
    have eq : (V^3-(d*J)^3)*H^3=n^3-Y^3*J^3 := by linear_combination -heq
    rw [eq]
    exact dvd_sub (pow_dvd_pow_of_dvd nq _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd yq _) _)
  · intro q nq vq
    have c := (vj.of_isCoprime_of_dvd_left vq).pow (m:=3) (n:=3)
    apply c.dvd_of_dvd_mul_right
    have eq : (Y^3-(d*H)^3)*J^3=n^3-V^3*H^3 := by linear_combination -heq
    rw [eq]
    exact dvd_sub (pow_dvd_pow_of_dvd nq _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd vq _) _)
  · intro q nq yq vq
    have eq : (d*(H*J))^3=Y^3*J^3+V^3*H^3-n^3 := by linear_combination heq
    have dv : q^3 ∣ (d*(H*J))^3 := by
      rw [eq]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd yq _) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd vq _) _)) (pow_dvd_pow_of_dvd nq _)
    exact ((yh.of_isCoprime_of_dvd_left yq).mul_right
      (vj.of_isCoprime_of_dvd_left vq)).dvd_of_dvd_mul_right
      ((Int.pow_dvd_pow_iff (by decide : 3≠0)).mp dv)

/-- On each fixed shape, every prime of the primitive section away from
the fixed cofactor occurs in the normalized identity coordinate. -/
theorem section_prime_support {n R a d C : ℤ} {k p : ℕ} (hp : p.Prime)
    (rd : R ∣ C) (eq : R*(k:ℤ)=a*d*n) (pn : (p:ℤ) ∣ n) :
    (p:ℤ) ∣ C ∨ p ∣ k := by
  have pk : p ∣ R.natAbs*k := by
    rw [← Int.natAbs_natCast k,←Int.natAbs_mul,eq]
    exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right pn _)
  rcases hp.dvd_mul.mp pk with h|h
  · exact Or.inl ((Int.natCast_dvd.mpr h).trans rd)
  · exact Or.inr h

#print axioms corner_cofactor
#print axioms opposite_section
#print axioms opposite_cancellation
#print axioms section_prime_support
#print axioms WholeSquareProjectiveTransversalBudget.exterior_quotient
end OMA.SemiMagicCubes.WholeSquareProjectiveTransversalCofactor
