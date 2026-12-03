import WholeSquareSecantElimination

/-! The two off-diagonal cube equations make the seven diagonal
roots primitive. Their primitive difference shape controls the height. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantElimination

open ResearchClaims PrimitiveRoots WholeSquareMixedDistortion WholeSquareSecantClosure

def Kept (i j : Fin 3) : Prop := (i,j)≠(0,2) ∧ (i,j)≠(2,0)

instance (i j : Fin 3) : Decidable (Kept i j) := by unfold Kept; infer_instance

def DiagonalPrimitive (g : Grid ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ∀ i j, Kept i j → (p:ℤ) ∣ g i j

/-- The two omitted entries cube to integral combinations of three
retained cubes. A common prime of the retained roots is therefore common. -/
theorem diagonal_primitive {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    DiagonalPrimitive g := by
  intro p hp all
  apply prim p hp
  have cub (i j : Fin 3) (mem : Kept i j) : (p:ℤ) ∣ g i j^3 :=
    dvd_pow (all i j mem) (by decide)
  have ne : (p:ℤ) ∣ g 0 2 := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    rw [show g 0 2^3=g 1 2^3+g 0 0^3-g 1 0^3 by linarith only [hg.2.2.2.2 1 2]]
    exact dvd_sub (dvd_add (cub 1 2 (by decide)) (cub 0 0 (by decide))) (cub 1 0 (by decide))
  have sw : (p:ℤ) ∣ g 2 0 := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    rw [show g 2 0^3=g 2 1^3+g 0 0^3-g 0 1^3 by linarith only [hg.2.2.2.2 2 1]]
    exact dvd_sub (dvd_add (cub 2 1 (by decide)) (cub 0 0 (by decide))) (cub 0 1 (by decide))
  intro i j
  by_cases q : (i,j)=(0,2)
  · rw [(Prod.mk.inj q).1,(Prod.mk.inj q).2]
    exact ne
  by_cases p : (i,j)=(2,0)
  · rw [(Prod.mk.inj p).1,(Prod.mk.inj p).2]
    exact sw
  exact all i j ⟨q,p⟩

theorem covered_moments {g h : Grid ℤ} {s : ℤ}
    (cover : ∀ i j, Kept i j → g i j=g 0 0+s*h i j) (k : ℕ) :
    moment (offset g) k 0 0=s^k*moment h k 0 0 ∧
      moment (offset g) k 1 1=s^k*moment h k 1 1 := by
  have e (i j : Fin 3) (mem : Kept i j) : offset g i j=s*h i j := by
    unfold offset
    linarith only [cover i j mem]
  constructor
  · change (offset g 0 1)^k+(offset g 1 0)^k-(offset g 0 0)^k-(offset g 1 1)^k =
      s^k*(h 0 1^k+h 1 0^k-h 0 0^k-h 1 1^k)
    rw [e 0 1 (by decide),e 1 0 (by decide),e 0 0 (by decide),e 1 1 (by decide)]
    simp only [mul_pow]
    ring
  · change (offset g 1 2)^k+(offset g 2 1)^k-(offset g 1 1)^k-(offset g 2 2)^k =
      s^k*(h 1 2^k+h 2 1^k-h 1 1^k-h 2 2^k)
    rw [e 1 2 (by decide),e 2 1 (by decide),e 1 1 (by decide),e 2 2 (by decide)]
    simp only [mul_pow]
    ring

theorem covered_den_num {g h : Grid ℤ} {s : ℤ}
    (cover : ∀ i j, Kept i j → g i j=g 0 0+s*h i j) :
    diagDen (offset g)=s^3*diagDen h ∧ diagNum (offset g)=s^4*diagNum h := by
  have p := covered_moments cover 1
  simp only [moment,pow_one] at p
  have q := covered_moments cover 2
  have r := covered_moments cover 3
  constructor
  · simp only [diagDen,p.1,p.2,q.1,q.2]
    ring
  · simp only [diagNum,p.1,p.2,r.1,r.2]
    ring

private theorem coprime_diagonal_scale {g h : Grid ℤ} {s : ℤ}
    (prim : DiagonalPrimitive g)
    (cover : ∀ i j, Kept i j → g i j=g 0 0+s*h i j) :
    IsCoprime s (g 0 0) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp ps pa
  apply prim p hp
  intro i j mem
  rw [cover i j mem]
  exact dvd_add pa (ps.mul_right _)

/-- The scale of any integral representative of the diagonal difference
shape is precisely the denominator left after cancelling the content. -/
theorem diagonal_scale {g h : Grid ℤ} {s : ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (hs : 0<s) (cover : ∀ i j, Kept i j → g i j=g 0 0+s*h i j) :
    0 < diagDen h ∧
      (Int.gcd (diagDen h) (diagNum h):ℤ)*s=diagDen h ∧
      (Int.gcd (diagDen h) (diagNum h):ℤ)*g 0 0=diagNum h := by
  have cubes : ∀ i j, moment g 3 i j=0 := adjacency_iff_anchor.mpr hg.2.2.2.2
  obtain ⟨pos,eq⟩ := reconstruct hg.2.1 hg.2.2.1 hg.2.2.2.1 (cubes 0 0) (cubes 1 1)
  obtain ⟨den,num⟩ := covered_den_num cover
  rw [den] at pos
  rw [den,num] at eq
  let D := diagDen h
  let N := diagNum h
  let a := g 0 0
  let C : ℤ := Int.gcd D N
  have dp : 0<D := pos_of_mul_pos_right pos (pow_nonneg hs.le _)
  have e : D*a=s*N := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hs.ne')
    linear_combination eq
  have cop : IsCoprime s a := coprime_diagonal_scale (diagonal_primitive hg prim) cover
  have sd : s∣D := cop.dvd_of_dvd_mul_right ⟨N,e⟩
  obtain ⟨k,dk⟩ := sd
  have nk : N=a*k := by
    apply mul_left_cancel₀ hs.ne'
    rw [dk] at e
    linear_combination -e
  have kp : 0<k := by
    have q : 0<s*k := dk ▸ dp
    exact pos_of_mul_pos_right q hs.le
  have kc : k∣C := Int.dvd_coe_gcd ⟨s,by rw [dk,mul_comm]⟩ ⟨a,by rw [nk,mul_comm]⟩
  have ck : C∣k := by
    obtain ⟨u,v,b⟩ := cop
    have q : k=u*D+v*N := by rw [dk,nk]; linear_combination -k*b
    rw [q]
    exact dvd_add ((Int.gcd_dvd_left D N).mul_left u) ((Int.gcd_dvd_right D N).mul_left v)
  have cp : 0<C := by
    have p := Int.gcd_pos_of_ne_zero_left N (show D≠0 from dp.ne')
    change (0:ℤ)<(Int.gcd D N:ℤ)
    exact_mod_cast p
  have eqC : C=k := le_antisymm (Int.le_of_dvd kp ck) (Int.le_of_dvd cp kc)
  change 0<D ∧ C*s=D ∧ C*a=N
  refine ⟨dp,?_,?_⟩
  · rw [eqC,dk]; ring
  · rw [eqC,nk]; ring

/-- In the full offset chart the primitive denominator already consumes
one factor of every mixed root difference and two factors of the raw
diagonal denominator. -/
theorem full_denominator_credit {h : Grid ℤ} {a s : ℤ} (h0 : h 0 0=0) (hs : 0<s)
    (hg : SortedRootGrid (translated h a s)) (prim : Primitive (translated h a s)) :
    (∀ i j, s∣mixed h i j) ∧ s^2 ∣ diagDen h := by
  let g := translated h a s
  have zero : g 0 0=a := by simp [g,translated,h0]
  have cover (i j : Fin 3) (_ : Kept i j) : g i j=g 0 0+s*h i j := by rw [zero]; rfl
  have cop : IsCoprime s a := by
    have t := coprime_diagonal_scale (diagonal_primitive hg prim) cover
    change IsCoprime s (g 0 0) at t
    rwa [zero] at t
  have r : WholeSquareRootStepProduct.RowSteps g s := by
    intro i j k
    refine ⟨h i k-h i j,?_⟩
    unfold g translated
    ring
  have c : WholeSquareRootStepProduct.ColSteps g s := by
    intro j i k
    refine ⟨h k j-h i j,?_⟩
    unfold g translated
    ring
  have m (i j : Fin 2) : s∣mixed h i j := by
    obtain ⟨k,e⟩ := WholeSquareRootStepProduct.grid_product hg prim r c
      i.castSucc i.succ j.castSucc j.succ
    change mixed (translated h a s) i j=s*s*k at e
    rw [mixed_translate] at e
    exact ⟨k,mul_left_cancel₀ hs.ne' (by nlinarith only [e])⟩
  have n : s∣diagNum h := by
    unfold diagNum
    exact dvd_sub ((m 1 1).mul_right _) ((m 0 0).mul_right _)
  have cubes : ∀ i j, moment g 3 i j=0 := adjacency_iff_anchor.mpr hg.2.2.2.2
  obtain ⟨_,eq⟩ := denominator_anchor h0 hs hg.2.1 hg.2.2.1 hg.2.2.2.1 (cubes 0 0) (cubes 1 1)
  refine ⟨m,cop.pow_left.dvd_of_dvd_mul_right ?_⟩
  rw [eq,sq]
  exact mul_dvd_mul (dvd_refl s) n

private theorem kept_mixed_credit {g h : Grid ℤ} {s : ℤ}
    (prim : DiagonalPrimitive g) (hs : 0<s)
    (cover : ∀ i j, Kept i j → g i j=g 0 0+s*h i j)
    (k : Fin 2)
    (m₀ : Kept k.castSucc k.castSucc) (m₁ : Kept k.castSucc k.succ)
    (m₂ : Kept k.succ k.castSucc) (m₃ : Kept k.succ k.succ)
    (cube : moment g 3 k k=0) :
    mixed g k k=s*mixed h k k ∧ s∣mixed h k k := by
  let a := g 0 0
  let b₀ := k.castSucc
  let b₁ := k.succ
  have d (i j r t : Fin 3) (ij : Kept i j) (rt : Kept r t) :
      s ∣ g i j-g r t := by
    refine ⟨h i j-h r t,?_⟩
    rw [cover i j ij,cover r t rt]
    ring
  have cop : IsCoprime (Int.gcd s s : ℤ) (g b₁ b₁) := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp ps pd
    have ps' := ps.trans (Int.gcd_dvd_left s s)
    have pa : (p:ℤ) ∣ a := by
      rw [cover b₁ b₁ m₃] at pd
      simpa only [add_sub_cancel_right] using dvd_sub pd (ps'.mul_right (h b₁ b₁))
    exact prim p hp (fun i j m => cover i j m ▸ dvd_add pa (ps'.mul_right (h i j)))
  have cb : g b₀ b₀^3+g b₁ b₁^3=g b₀ b₁^3+g b₁ b₀^3 := by
    change g b₀ b₁^3+g b₁ b₀^3-g b₀ b₀^3-g b₁ b₁^3=0 at cube
    linarith only [cube]
  obtain ⟨t,e⟩ := WholeSquareRootStepProduct.rectangle_product cb
    (d _ _ _ _ m₁ m₀) (d _ _ _ _ m₃ m₂) (d _ _ _ _ m₂ m₀) (d _ _ _ _ m₃ m₁) cop
  have eq : mixed g k k=s*mixed h k k := by
    change g b₀ b₁+g b₁ b₀-g b₀ b₀-g b₁ b₁ =
      s*(h b₀ b₁+h b₁ b₀-h b₀ b₀-h b₁ b₁)
    rw [cover b₀ b₁ m₁,cover b₁ b₀ m₂,cover b₀ b₀ m₀,cover b₁ b₁ m₃]
    ring
  change mixed g k k=s*s*t at e
  rw [eq,mul_assoc] at e
  exact ⟨eq,⟨t,mul_left_cancel₀ hs.ne' e⟩⟩

/-- The diagonal rectangles alone give a quadratic height bound once their
seven roots are primitive as a set. No cube equality through an omitted
cell is needed beyond the proof of that primitivity. -/
theorem height_of_saturated_diagonals {g h : Grid ℤ} {s : ℤ}
    (prim : DiagonalPrimitive g) (hs : 0<s)
    (pos : ∀ i j, 0<g i j) (row : ∀ i, StrictMono (g i))
    (col : ∀ j, StrictMono (fun i => g i j))
    (nw : moment g 3 0 0=0) (se : moment g 3 1 1=0)
    (cover : ∀ i j, Kept i j → g i j=g 0 0+s*h i j) :
    g 2 2 < 2*(h 2 2)^2 := by
  let X := h 2 2
  let E := h 1 1
  let A := g 0 0
  let Z := g 2 2
  let M := mixed h 0 0
  let U := mixed h 1 1
  have h0 : h 0 0=0 := by
    have e := cover 0 0 (by decide)
    have q : s*h 0 0=0 := by linarith only [e]
    exact (mul_eq_zero.mp q).resolve_left hs.ne'
  have span : Z=A+s*X := cover 2 2 (by decide)
  have center : g 1 1=A+s*E := cover 1 1 (by decide)
  have order (i j k l : Fin 3) (ij : Kept i j) (kl : Kept k l) (e : g i j<g k l) :
      h i j<h k l := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [e,cover i j ij,cover k l kl]
  have eb : h 0 1 < E := order 0 1 1 1 (by decide) (by decide) (col 1 (by decide))
  have ec : h 1 0 < E := order 1 0 1 1 (by decide) (by decide) (row 1 (by decide))
  have bp : 0<h 0 1 := by
    simpa only [h0] using order 0 0 0 1 (by decide) (by decide) (row 0 (by decide))
  have cp : 0<h 1 0 := by
    simpa only [h0] using order 0 0 1 0 (by decide) (by decide) (col 0 (by decide))
  have ex : E < X := order 1 1 2 2 (by decide) (by decide)
    ((row 1 (show (1:Fin 3)<2 by decide)).trans (col 2 (show (1:Fin 3)<2 by decide)))
  obtain ⟨m0,dm⟩ := kept_mixed_credit prim hs cover 0 (by decide) (by decide) (by decide) (by decide) nw
  obtain ⟨m1,du⟩ := kept_mixed_credit prim hs cover 1 (by decide) (by decide) (by decide) (by decide) se
  have c₀ : A^3+g 1 1^3=g 0 1^3+g 1 0^3 := by
    change g 0 1^3+g 1 0^3-g 0 0^3-g 1 1^3=0 at nw
    linarith only [nw]
  have c₁ : g 1 1^3+Z^3=g 1 2^3+g 2 1^3 := by
    change g 1 2^3+g 2 1^3-g 1 1^3-g 2 2^3=0 at se
    linarith only [se]
  have m0p : 0<M := pos_of_mul_pos_right (m0 ▸ mixed_difference_pos A (g 0 1) (g 1 0)
    (g 1 1) (pos 0 0) (row 0 (by decide)) (col 0 (by decide)) c₀) hs.le
  have m1p : 0<U := pos_of_mul_pos_right (m1 ▸ mixed_difference_pos (g 1 1) (g 1 2) (g 2 1)
    Z (pos 1 1) (row 1 (by decide)) (col 1 (by decide)) c₁) hs.le
  have sm : s≤M := Int.le_of_dvd m0p dm
  have su : s≤U := Int.le_of_dvd m1p du
  have sum : M+U<X := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    change s*(mixed h 0 0+mixed h 1 1)<s*X
    rw [mul_add,← m0,← m1]
    change g 0 1+g 1 0-A-g 1 1+(g 1 2+g 2 1-g 1 1-Z)<s*X
    linarith only [span,row 1 (show (0:Fin 3)<1 by decide),
      col 1 (show (0:Fin 3)<1 by decide),row 2 (show (1:Fin 3)<2 by decide),
      col 2 (show (1:Fin 3)<2 by decide)]
  have sx : s<X := by linarith only [sm,su,hs,sum]
  have r := WholeSquareCoupledSecants.rectangle_mixed_upper (pos 0 0) (row 0 (by decide))
    (col 0 (by decide)) (col 1 (by decide)) c₀
  change g 1 1*mixed g 0 0<2*((g 0 1-A)*(g 1 0-A)) at r
  rw [m0,cover 0 1 (by decide),cover 1 0 (by decide)] at r
  have r' : g 1 1*M < 2*s*(h 0 1*h 1 0) := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    nlinarith only [r]
  have gm := mul_le_mul_of_nonneg_left sm (pos 1 1).le
  have ge : g 1 1<2*(h 0 1*h 1 0) := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    nlinarith only [gm,r']
  have geb : g 1 1<2*E^2 := by
    have q := mul_le_mul eb.le ec.le cp.le (bp.trans eb).le
    nlinarith only [ge,q]
  have epx := mul_pos (sub_pos.mpr ex) (show 0<X+2*E by
    linarith only [ex,eb,bp])
  have sdiff := mul_lt_mul_of_pos_right sx (sub_pos.mpr ex)
  change Z<2*X^2
  nlinarith only [span,center,geb,epx,sdiff]

theorem height_of_diagonal_offsets {g h : Grid ℤ} {s : ℤ}
    (hg : SortedRootGrid g) (prim : Primitive g) (hs : 0<s)
    (cover : ∀ i j, Kept i j → g i j=g 0 0+s*h i j) :
    g 2 2 < 2*(h 2 2)^2 := by
  have cubes := adjacency_iff_anchor.mpr hg.2.2.2.2
  exact height_of_saturated_diagonals (diagonal_primitive hg prim) hs hg.2.1
    hg.2.2.1 hg.2.2.2.1 (cubes 0 0) (cubes 1 1) cover

#print axioms diagonal_primitive
#print axioms covered_moments
#print axioms covered_den_num
#print axioms diagonal_scale
#print axioms full_denominator_credit
#print axioms height_of_saturated_diagonals
#print axioms height_of_diagonal_offsets

end OMA.SemiMagicCubes.WholeSquareSecantElimination
