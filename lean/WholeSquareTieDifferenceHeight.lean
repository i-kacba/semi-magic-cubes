import WholeSquareCyclicGrowth
import WholeSquarePrimitiveFiniteness
import WholeSquareMixedDistortion

/-! A primitive full grid on either score tie has height of order at most
the three-halves power of its width in common root-difference units. -/
namespace OMA.SemiMagicCubes.WholeSquareTieDifferenceHeight

open ResearchClaims
open WholeSquareCyclicGrowth (b c x y)
open WholeSquareCanonicalCyclic (cycle trGrid)
open PrimitiveRoots (Primitive)
open WholeSquareMixedDistortion (mixed mixed_sum outside)

abbrev Triple := Fin 3 → ℤ

def sum (a : Triple) := a 0+a 1+a 2
def pair (a : Triple) := a 0*a 1+a 0*a 2+a 1*a 2
def prod (a : Triple) := a 0*a 1*a 2
def cubes (a : Triple) := (a 0)^3+(a 1)^3+(a 2)^3
def shift (m D : ℤ) (a : Triple) : Triple := fun i => m+D*a i
def quad (a b : Triple) := sum a^2+sum a*sum b+sum b^2-3*pair b

/-- Subtracting three times the tie from the common cube trace leaves a
linear equation in the translation and the scale. -/
theorem equations {m D : ℤ} {a b : Triple} (dn : D ≠ 0)
    (tie : prod (shift m D a)=prod (shift m D b))
    (trace : cubes (shift m D a)=cubes (shift m D b)) :
    m^2*(sum a-sum b)+m*D*(pair a-pair b)+D^2*(prod a-prod b)=0 ∧
    (sum a-sum b)*(3*m*(sum a+sum b)+D*quad a b)=
      3*(3*m+D*sum a)*(pair a-pair b) := by
  constructor
  · apply mul_left_cancel₀ dn
    unfold prod shift sum pair at *
    linear_combination tie
  · apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    unfold prod shift cubes quad sum pair at *
    linear_combination trace-3*tie

/-- The remaining linear coefficient cannot vanish for a disjoint tie
whose second triple has two distinct entries. -/
theorem linear_coefficient_nonzero {m D : ℤ} {a b : Triple} (dn : D ≠ 0)
    (un : sum a ≠ sum b) (bb : b 0 ≠ b 1)
    (tie : prod (shift m D a)=prod (shift m D b))
    (trace : cubes (shift m D a)=cubes (shift m D b)) :
    3*(pair a-pair b)-(sum a-sum b)*(sum a+sum b) ≠ 0 := by
  have l := (equations dn tie trace).2
  have v : 0 < sum b^2-3*pair b := by
    unfold sum pair
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr bb),
      sq_nonneg (b 0-b 2),sq_nonneg (b 1-b 2)]
  have e : (3*m+D*sum a)*(3*(pair a-pair b)-(sum a-sum b)*(sum a+sum b)) =
      D*(sum a-sum b)*(sum b^2-3*pair b) := by
    unfold quad at l
    linear_combination -l
  intro z
  rw [z,mul_zero] at e
  exact (mul_ne_zero (mul_ne_zero dn (sub_ne_zero.mpr un)) v.ne') e.symm

/-- The extra square divisibility comes from using both translated
equations and coprimality of the translation with the scale. -/
theorem square_dvd {m D U V W S A Q : ℤ} (dp : D ≠ 0)
    (cop : IsCoprime m D)
    (tie : m^2*U+m*D*V+D^2*W=0)
    (trace : U*(3*m*S+D*Q)=3*(3*m+D*A)*V) : D^2 ∣ 3*U := by
  have dU : D ∣ U := by
    have c : IsCoprime D (m^2) := cop.symm.pow_right
    apply c.dvd_of_dvd_mul_left
    exact ⟨-m*V-D*W, by linear_combination tie⟩
  obtain ⟨u,eu⟩ := dU
  have d3 : (3:ℤ) ∣ D*(D*u*Q) := by
    refine ⟨(3*m+D*A)*V-D*u*m*S,?_⟩
    linear_combination trace-(3*m*S+D*Q)*eu
  have p3 := Nat.prime_iff_prime_int.mp (show Nat.Prime 3 by decide)
  have d3' : (3:ℤ) ∣ D*u*Q :=
    (p3.dvd_mul.mp d3).elim
      (fun h => h.trans ((dvd_mul_right D u).trans (dvd_mul_right (D*u) Q))) id
  obtain ⟨q,eq⟩ := d3'
  have dV : D ∣ 3*V := by
    apply cop.symm.dvd_of_dvd_mul_left
    refine ⟨u*m*S+q-A*V,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination -trace+(3*m*S+D*Q)*eu+D*eq
  have duV : D ∣ m*u+V := by
    apply cop.symm.dvd_of_dvd_mul_left
    refine ⟨-W,?_⟩
    apply mul_left_cancel₀ dp
    linear_combination tie-m^2*eu
  have dmu : D ∣ m*(3*u) := by
    have e : m*(3*u)=3*(m*u+V)-3*V := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right duV _) dV
  obtain ⟨w,ew⟩ := cop.symm.dvd_of_dvd_mul_left dmu
  exact ⟨w,by linear_combination 3*eu+D*ew⟩

private theorem eq_sum_impossible {m D : ℤ} {a b : Triple}
    (mp : 0 < m) (dp : 0 < D) (an : ∀ i, 0 ≤ a i)
    (sep : ∀ i, a 0 ≠ b i)
    (tie : prod (shift m D a)=prod (shift m D b))
    (trace : cubes (shift m D a)=cubes (shift m D b)) : sum a ≠ sum b := by
  intro es
  obtain ⟨e,l⟩ := equations dp.ne' tie trace
  have sp : 0 ≤ sum a := add_nonneg (add_nonneg (an 0) (an 1)) (an 2)
  have ep : 0 < 3*(3*m+D*sum a) := by positivity
  have ev : pair a=pair b := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left ep.ne'
    simpa [es] using l.symm
  have ew : prod a=prod b := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 dp.ne')
    simpa [es,ev] using e
  have root : (a 0-b 0)*(a 0-b 1)*(a 0-b 2)=0 := by
    unfold sum at es
    unfold pair at ev
    unfold prod at ew
    linear_combination (a 0)^2*es-a 0*ev+ew
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (sep 0))
    (sub_ne_zero.mpr (sep 1))) (sub_ne_zero.mpr (sep 2))) root

private theorem product_width {N : ℤ} {b : Triple} (nn : 0 ≤ N)
    (bn : ∀ i, 0 ≤ b i) (bu : ∀ i, b i ≤ N) : 3*prod b ≤ N^2*sum b := by
  have h (i j k : Fin 3) : b i * (b j * b k) ≤ b i*N^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (bu j) (bu k) (bn k) nn) (bn i)
  unfold prod sum
  linarith only [show b 0*b 1*b 2 ≤ b 0*N^2 by simpa [mul_assoc] using h 0 1 2,
    show b 0*b 1*b 2 ≤ b 1*N^2 by simpa [mul_comm,mul_left_comm,mul_assoc] using h 1 0 2,
    show b 0*b 1*b 2 ≤ b 2*N^2 by simpa [mul_comm,mul_left_comm,mul_assoc] using h 2 0 1]

private theorem oriented_height {m D N C : ℤ} {a b : Triple}
    (mp : 0 < m) (dp : 0 < D) (np : 0 < N) (cp : 0 < C)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) (au : ∀ i, a i ≤ N) (bu : ∀ i, b i ≤ N)
    (su : sum b < sum a) (div : D^2 ∣ C*(sum a-sum b))
    (tie : prod (shift m D a)=prod (shift m D b))
    (trace : cubes (shift m D a)=cubes (shift m D b)) :
    D^2 ≤ 3*C*N ∧ (m+D*N)^2 < 4*C*N^3 := by
  obtain ⟨e,l⟩ := equations dp.ne' tie trace
  have sap : 0 ≤ sum a := add_nonneg (add_nonneg (an 0) (an 1)) (an 2)
  have sbp : 0 ≤ sum b := add_nonneg (add_nonneg (bn 0) (bn 1)) (bn 2)
  have q : 0 ≤ quad a b := by
    have cross := mul_nonneg sap sbp
    unfold sum at cross
    unfold quad sum pair
    nlinarith only [sq_nonneg (a 0+a 1+a 2),cross,
      sq_nonneg (b 0-b 1),sq_nonneg (b 0-b 2),sq_nonneg (b 1-b 2)]
  have lpos : 0 < (sum a-sum b)*(3*m*(sum a+sum b)+D*quad a b) := by
    exact mul_pos (sub_pos.mpr su)
      (add_pos_of_pos_of_nonneg (mul_pos (by positivity) (add_pos_of_pos_of_nonneg
        (lt_of_le_of_lt sbp su) sbp)) (mul_nonneg dp.le q))
  rw [l] at lpos
  have vpos : 0 < pair a-pair b := pos_of_mul_pos_right lpos (by positivity)
  have w : m^2*(sum a-sum b) < D^2*(prod b-prod a) := by
    linarith only [e,mul_pos (mul_pos mp dp) vpos]
  have wp : 0 < prod b-prod a := by
    apply pos_of_mul_pos_right _ (pow_nonneg dp.le 2)
    exact (mul_pos (pow_pos mp 2) (sub_pos.mpr su)).trans w
  have scale : D^2 ≤ C*(sum a-sum b) := Int.le_of_dvd (mul_pos cp (sub_pos.mpr su)) div
  have shift : m^2 < C*(prod b-prod a) := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr su.le)
    have h := w.trans_le (mul_le_mul_of_nonneg_right scale wp.le)
    nlinarith only [h]
  have sa : sum a ≤ 3*N := by unfold sum; linarith only [au 0,au 1,au 2]
  have sc := scale.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right sa _) cp.le)
  have bwidth := mul_le_mul_of_nonneg_left (product_width np.le bn bu) cp.le
  have ua : 0 ≤ prod a := mul_nonneg (mul_nonneg (an 0) (an 1)) (an 2)
  have sh := mul_lt_mul_of_pos_left shift (by decide : (0:ℤ) < 3)
  have sc' := mul_le_mul_of_nonneg_right sc (sq_nonneg N)
  constructor
  · nlinarith only [sc,mul_nonneg cp.le sbp]
  · nlinarith only [sh,sc',bwidth,mul_nonneg cp.le ua,sq_nonneg (3*m-D*N)]

/-- Unit-height normalization still distinguishes the two triples. The
conclusions include the stronger prime-to-three bound on the same grid. -/
theorem height_of_triples {m D N : ℤ} {a b : Triple}
    (mp : 0 < m) (dp : 0 < D) (np : 0 < N) (cop : IsCoprime m D)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) (au : ∀ i, a i ≤ N) (bu : ∀ i, b i ≤ N)
    (sep : ∀ i j, a i ≠ b j)
    (tie : prod (shift m D a)=prod (shift m D b))
    (trace : cubes (shift m D a)=cubes (shift m D b)) :
    sum a ≠ sum b ∧ D^2 ∣ 3*(sum a-sum b) ∧
    (D^2 ≤ 9*N ∧ (m+D*N)^2 < 12*N^3) ∧
    (IsCoprime (3:ℤ) D → D^2 ≤ 3*N ∧ (m+D*N)^2 < 4*N^3) := by
  have ne := eq_sum_impossible mp dp an (sep 0) tie trace
  obtain ⟨e,l⟩ := equations dp.ne' tie trace
  have div := square_dvd dp.ne' cop e l
  have bounds {C : ℤ} (cp : 0 < C) (d : D^2 ∣ C*(sum a-sum b)) :
      D^2 ≤ 3*C*N ∧ (m+D*N)^2 < 4*C*N^3 := by
    rcases lt_or_gt_of_ne ne with h|h
    · have dd : D^2 ∣ C*(sum b-sum a) := by
        rw [show C*(sum b-sum a) = -(C*(sum a-sum b)) by ring]
        exact dvd_neg.mpr d
      exact oriented_height mp dp np cp bn an bu au h dd tie.symm trace.symm
    · exact oriented_height mp dp np cp an bn au bu h d tie trace
  refine ⟨ne,div,by simpa using bounds (by decide : (0:ℤ) < 3) div,?_⟩
  intro c3
  have cop3 : IsCoprime (D^2) (3:ℤ) := c3.symm.pow_left
  have d := cop3.dvd_of_dvd_mul_left div
  simpa using bounds (by decide : (0:ℤ) < 1) (by simpa using d)

private theorem primitive_coprime {g h : Grid ℤ} {m D : ℤ}
    (p : Primitive g) (f : ∀ i j, g i j=m+D*h i j) : IsCoprime m D := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hn
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd hn
  have qg := Int.natCast_dvd_natCast.mpr qd
  have qm := qg.trans (Int.gcd_dvd_left m D)
  have qD := qg.trans (Int.gcd_dvd_right m D)
  exact p q qp fun i j => by rw [f]; exact dvd_add qm (qD.trans (dvd_mul_right _ _))

/-- The selected difference is between the adjacent mixed differences in
the off-diagonal positions for the cycles, and on the diagonal for the swaps. -/
def mixedTieDifference (g h : Grid ℤ) : ℤ :=
  if b g = c g then mixed h 0 1 - mixed h 1 0 else mixed h 0 0 - mixed h 1 1

/-- Both score ties force a nonzero signed difference of normalized mixed
differences and the associated three-halves-power height bound. -/
theorem grid_tie_height {g h : Grid ℤ} {m D N : ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (dp : 0 < D) (m0 : m = g 0 0) (n0 : N = h 2 2)
    (f : ∀ i j, g i j = m + D*h i j) (tie : b g = c g ∨ x g = y g) :
    let U := mixedTieDifference g h
    U ≠ 0 ∧ D^2 ∣ 3*U ∧ |U| < N ∧ (D^2 < 3*N ∧ (g 2 2)^2 < 12*N^3) ∧
      (IsCoprime (3:ℤ) D → D^2 < N ∧ (g 2 2)^2 < 4*N^3) := by
  dsimp only
  have mp : 0 < m := m0.symm ▸ hg.2.1 0 0
  have hh (i j : Fin 3) : m ≤ g i j ∧ g i j ≤ g 2 2 := by
    rw [m0]
    exact ⟨((hg.2.2.2.1 0).monotone (by omega)).trans
      ((hg.2.2.1 i).monotone (by omega)), ((hg.2.2.1 i).monotone (by omega)).trans
      ((hg.2.2.2.1 2).monotone (by omega))⟩
  have gn : ∀ i j, 0 ≤ h i j := by
    intro i j
    have z := (hh i j).1
    rw [f] at z
    exact (mul_nonneg_iff_of_pos_left dp).mp (by linarith only [z])
  have gu (i j : Fin 3) : h i j ≤ N := by
    have z := (hh i j).2
    rw [f i j,f 2 2,←n0] at z
    exact le_of_mul_le_mul_left (by linarith only [z] : D*h i j ≤ D*N) dp
  have zn : g 2 2 = m+D*N := by rw [f, n0]
  have mz : m < g 2 2 := by
    rw [m0]
    exact (hg.2.2.1 0 (by decide : (0:Fin 3) < 2)).trans (hg.2.2.2.1 2 (by decide))
  have np : 0 < N := by
    rw [zn] at mz
    exact pos_of_mul_pos_right (by linarith only [mz] : 0 < D*N) dp.le
  have pos (i j : Fin 2) : 0 < mixed h i j := by
    have p : 0 < mixed g i j :=
      mixed_difference_pos _ _ _ _ (hg.2.1 _ _)
        (hg.2.2.1 i.castSucc j.castSucc_lt_succ) (hg.2.2.2.1 j.castSucc i.castSucc_lt_succ)
        (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
    have e : mixed g i j = D*mixed h i j := by
      unfold mixed
      simp only [f]
      ring
    rw [e] at p
    exact pos_of_mul_pos_right p dp.le
  have span : mixed h 0 0 + mixed h 0 1 + mixed h 1 0 + mixed h 1 1 ≤ N := by
    rw [mixed_sum]
    unfold outside
    linarith only [gu 0 2,gu 2 0,gn 0 0,n0]
  have eGap : |mixed h 0 1 - mixed h 1 0| < N := by
    rw [abs_lt]
    constructor <;> linarith only [span,pos 0 0,pos 0 1,pos 1 0,pos 1 1]
  have oGap : |mixed h 0 0 - mixed h 1 1| < N := by
    rw [abs_lt]
    constructor <;> linarith only [span,pos 0 0,pos 0 1,pos 1 0,pos 1 1]
  have ca := primitive_coprime prim f
  have lift (α β : Fin 3 → Fin 3) (neq : ∀ i, α i ≠ β i) (U : ℤ)
      (ue : sum (fun i => h i (α i)) - sum (fun i => h i (β i)) = U)
      (cap : |U| < N)
      (prod_eq : prod (fun i => g i (α i)) = prod (fun i => g i (β i)))
      (cube_eq : cubes (fun i => g i (α i)) = cubes (fun i => g i (β i))) :
      U ≠ 0 ∧ D^2 ∣ 3*U ∧ |U| < N ∧ (D^2 < 3*N ∧ (g 2 2)^2 < 12*N^3) ∧
        (IsCoprime (3:ℤ) D → D^2 < N ∧ (g 2 2)^2 < 4*N^3) := by
    have sep (i j : Fin 3) : h i (α i) ≠ h j (β j) := by
      intro q
      have e : g i (α i) = g j (β j) := by rw [f,f,q]
      obtain ⟨e1,e2⟩ := hg.1 e
      subst j
      exact neq i e2
    rw [zn]
    obtain ⟨ne,dvd,base,good⟩ := height_of_triples (a:=fun i => h i (α i))
      (b:=fun i => h i (β i)) mp dp np ca (fun i => gn i _) (fun i => gn i _)
      (fun i => gu i _) (fun i => gu i _) sep (by simpa only [prod,shift,f] using prod_eq)
      (by simpa only [cubes,shift,f] using cube_eq)
    have un : U ≠ 0 := ue ▸ sub_ne_zero.mpr ne
    rw [ue] at dvd
    have dsize {C : ℤ} (cp : 0 < C) (d : D^2 ∣ C*U) : D^2 < C*N := by
      have ad : D^2 ∣ |C*U| := by
        rcases le_or_gt 0 (C*U) with hp|hn
        · rwa [abs_of_nonneg hp]
        · rw [abs_of_neg hn]
          exact dvd_neg.mpr d
      have le := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero cp.ne' un)) ad
      rw [abs_mul,abs_of_pos cp] at le
      exact le.trans_lt (mul_lt_mul_of_pos_left cap cp)
    refine ⟨un,dvd,cap,⟨dsize (by decide) dvd,base.2⟩,?_⟩
    intro c3
    have co : IsCoprime (D^2) (3:ℤ) := c3.symm.pow_left
    have e := co.dvd_of_dvd_mul_left dvd
    exact ⟨by simpa using dsize (by decide : (0:ℤ) < 1) (by simpa using e), (good c3).2⟩
  have ac := hg.2.2.2.2
  by_cases ht : b g = c g
  · rw [mixedTieDifference,if_pos ht]
    refine lift (![2,0,1]) (![1,2,0]) (by decide) _ ?_ eGap ?_ ?_
    · simp [sum,mixed] <;> ring
    · simpa [prod,b,c,cycle,trGrid,mul_comm,mul_left_comm,mul_assoc] using ht
    · simp [cubes]
      linarith only [ac 1 2,ac 2 1]
  · have ho := tie.resolve_left ht
    rw [mixedTieDifference,if_neg ht]
    refine lift (![1,0,2]) (![0,2,1]) (by decide) _ ?_ oGap ?_ ?_
    · simp [sum,mixed] <;> ring
    · simpa [prod,x,y] using ho
    · simp [cubes]
      linarith only [ac 2 2,ac 1 2,ac 2 1]

#print axioms equations
#print axioms linear_coefficient_nonzero
#print axioms square_dvd
#print axioms height_of_triples
#print axioms grid_tie_height

end OMA.SemiMagicCubes.WholeSquareTieDifferenceHeight
