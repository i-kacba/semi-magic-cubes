import WholeSquareLineRemainder

/-! The two transverse gaps ending at a corner cannot be close on an integral grid. -/
namespace OMA.SemiMagicCubes.WholeSquareDiagonalSpacing

open ResearchClaims WholeSquareRamifiedCofactor WholeSquareTwoAgreementResidual
open WholeSquareLineRemainder (remaining)

private theorem rectangle {a b c d : ℤ} (ha : 0 < a) (ab : a < b) (ac : a < c)
    (bd : b < d) (cd : c < d) (neq : b ≠ c) (eq : a^3+d^3=b^3+c^3) :
    let H := b^3-a^3
    let V := c^3-a^3
    let T := (d-a)*|b-c|
    0 < T ∧ d^2 < |H-V| ∧ T*d < |H-V| ∧ T*d^4 < |H^2-V^2| := by
  let H := b^3-a^3
  let V := c^3-a^3
  let T := (d-a)*|b-c|
  let N := b^2+b*c+c^2
  let M := d^2+d*a+a^2
  have hb := ha.trans ab
  have hc := ha.trans ac
  have hd := hb.trans bd
  have da := sub_pos.mpr (ab.trans bd)
  have dn := abs_pos.mpr (sub_ne_zero.mpr neq)
  have tp : 0 < T := mul_pos da dn
  have ns : d^2 < N := by
    have e : d^3 < d*(b^2+c^2) := by
      nlinarith only [eq,pow_pos ha 3,mul_pos (sub_pos.mpr bd) (sq_pos_of_pos hb),
        mul_pos (sub_pos.mpr cd) (sq_pos_of_pos hc)]
    have dc : d^2 < b^2+c^2 := by
      apply lt_of_mul_lt_mul_left (a := d) _ hd.le
      linarith only [e]
    dsimp [N]
    linarith only [dc,mul_pos hb hc]
  have ms : d^2 < M := by dsimp [M]; linarith only [mul_pos hd ha,sq_nonneg a]
  have np := (sq_nonneg d).trans_lt ns
  have mp := (sq_nonneg d).trans_lt ms
  have sub : |H-V| = |b-c| * N := by
    rw [show H-V=(b-c)*N by dsimp [H,V,N]; ring,abs_mul,abs_of_pos np]
  have add : H+V = (d-a)*M := by
    dsimp [H,V,M]
    linear_combination -eq
  have addp : 0 < H+V := add ▸ mul_pos da mp
  have factor : |H^2-V^2| = T*(M*N) := by
    rw [show H^2-V^2=(H+V)*(H-V) by ring,abs_mul,abs_of_pos addp,add,sub]
    dsimp [T]
    ring
  change 0<T ∧ d^2 < |H-V| ∧ T*d < |H-V| ∧ T*d^4 < |H^2-V^2|
  refine ⟨tp,?_,?_,?_⟩
  · rw [sub]
    have one : 1 ≤ |b-c| := dn
    nlinarith only [ns,mul_nonneg (sub_nonneg.mpr one) np.le]
  · rw [sub]
    have less : (d-a)*d < N := by nlinarith only [ns,mul_pos ha hd]
    calc
      T*d = |b-c| * ((d-a)*d) := by dsimp [T]; ring
      _ < _ := mul_lt_mul_of_pos_left less dn
  · rw [factor]
    apply mul_lt_mul_of_pos_left _ tp
    calc
      d^4 = d^2*d^2 := by ring
      _ < M*N := mul_lt_mul'' ms ns (sq_nonneg _) (sq_nonneg _)

def hGap (g : Grid ℤ) (j : Fin 3) : ℤ := g 2 2^3-g 2 j^3

def vGap (g : Grid ℤ) (i : Fin 3) : ℤ := g 2 2^3-g i 2^3

def diagonals (g : Grid ℤ) (i j : Fin 3) : ℤ := (g 2 2-g i j)*|g i 2-g 2 j|

theorem far_rectangle {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3} (hi : i<2) (hj : j<2) :
    let Z := g 2 2
    let H := hGap g j
    let V := vGap g i
    let T := diagonals g i j
    0<T ∧ Z^2 < |H-V| ∧ T*Z < |H-V| ∧ T*Z^4 < |H^2-V^2| := by
  have rectEq := AxialSearch.rectangle hg i 2 j 2
  have subh : hGap g j = g i 2^3-g i j^3 := by unfold hGap; linarith only [rectEq]
  have subv : vGap g i = g 2 j^3-g i j^3 := by unfold vGap; linarith only [rectEq]
  dsimp only
  rw [subh,subv]
  exact rectangle (hg.2.1 i j) (hg.2.2.1 i hj) (hg.2.2.2.1 j hi)
    (hg.2.2.2.1 2 hi) (hg.2.2.1 2 hj) (fun e => hi.ne (hg.1 e).1)
    (by linarith only [rectEq])

/-- After removing both diagonal root differences, retain the actual disparity
of the two transverse gaps at the far corner. -/
theorem split_disparity {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {i j : Fin 3} (hi : i<2) (hj : j<2) :
    (g 2 2)^41 < (2048*3^81)*
      (remaining (splitCofactor g S) (diagonals g i j) * |hGap g j-vGap g i|)^9 := by
  let Z := g 2 2
  let Q := splitCofactor g S
  let T := diagonals g i j
  let G : ℤ := Int.gcd Q T
  let R := remaining Q T
  let A : ℤ := 2048*3^81
  let L := |hGap g j-vGap g i|
  have zp : 0<Z := hg.2.1 2 2
  have qp : 0<Q := split_pos hg S
  have gp : 0<G := by dsimp only [G]; exact_mod_cast Int.gcd_pos_of_ne_zero_left T qp.ne'
  have eqn : R*G=Q := Int.ediv_mul_cancel (Int.gcd_dvd_left Q T)
  have rp : 0<R := pos_of_mul_pos_left (eqn.symm ▸ qp) gp.le
  have geo := far_rectangle hg hi hj
  have gz : G*Z < L := (mul_le_mul_of_nonneg_right
    (Int.le_of_dvd geo.1 (Int.gcd_dvd_right Q T)) zp.le).trans_lt geo.2.2.1
  have low : Z^32 < A*Q^9 := transverse_height_split hg prim hs
  calc
    Z^41 = Z^32*Z^9 := by ring
    _ < (A*Q^9)*Z^9 := mul_lt_mul_of_pos_right low (pow_pos zp 9)
    _ = A*(R*(G*Z))^9 := by rw [← eqn]; ring
    _ ≤ A*(R*L)^9 := mul_le_mul_of_nonneg_left
      ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).monotone
        (mul_le_mul_of_nonneg_left gz.le rp.le)) (by decide : 0 ≤ (2048*3^81 : ℤ))

theorem disparity_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {i j : Fin 3} (hi : i<2) (hj : j<2) {C : ℤ}
    (cap : (remaining (splitCofactor g S) (diagonals g i j) * |hGap g j-vGap g i|)^2 ≤
      C*(g 2 2)^9) : g 2 2 < (2048*3^81)^2*C^9 := by
  let Z := g 2 2
  let A : ℤ := 2048*3^81
  let U := remaining (splitCofactor g S) (diagonals g i j) * |hGap g j-vGap g i|
  have zp : 0<Z := hg.2.1 2 2
  have low : Z^41 < A*U^9 := split_disparity hg prim hs hi hj
  apply lt_of_mul_lt_mul_right (a := Z^81) _ (pow_nonneg zp.le _)
  calc
    Z*Z^81 = (Z^41)^2 := by ring
    _ < (A*U^9)^2 := pow_lt_pow_left₀ low (by positivity) (by decide)
    _ = A^2*(U^2)^9 := by ring
    _ ≤ A^2*(C*Z^9)^9 := mul_le_mul_of_nonneg_left
      ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).monotone cap) (sq_nonneg _)
    _ = _ := by ring

#print axioms far_rectangle
#print axioms split_disparity
#print axioms disparity_cutoff

end OMA.SemiMagicCubes.WholeSquareDiagonalSpacing
