import WholeSquareSexticCrossOverlap
import WholeSquareMixedMinor

/-! A common mixed minor for the selected overlap factors of all six lines. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticMixedCredit

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareSexticCrossOverlap WholeSquareMixedMinor

def step (g : Grid ℤ) (i : I) (j : Fin 2) : ℤ :=
  g i j.succ - g i j.castSucc

private def bracket (x y : Fin 2 → ℤ) : ℤ := x 0*y 1-x 1*y 0

private def rebased (g : Grid ℤ) (r : I) : ℤ :=
  bracket (fun j => step g (leftCol r) j - step g (rightCol r) j)
    (fun j => step g (leftCol r) j - step g r j)

private theorem rebased_eq (g : Grid ℤ) (r : I) :
    rebased g r=minor g ∨ rebased g r= -minor g := by
  fin_cases r
  · left
    simp [rebased,bracket,step,leftCol,rightCol,minor,m]
    ring
  · right
    simp [rebased,bracket,step,leftCol,rightCol,minor,m]
    ring
  · left
    simp [rebased,bracket,step,leftCol,rightCol,minor,m]
    ring

private theorem complementary {r i : I} (ne : i≠r) :
    i=leftCol r ∨ i=rightCol r := by
  fin_cases r <;> fin_cases i <;> simp_all [leftCol,rightCol,Matrix.cons_val_two]

private theorem dvd_of_cube_dvd_three_mul {D x : ℤ} (h : D^3 ∣ 3*x) : D ∣ x := by
  by_cases d : (3:ℤ) ∣ D
  · obtain ⟨k,hk⟩ := d
    have q : 3*D ∣ D^3 := by
      refine ⟨3*k^2,?_⟩
      rw [hk]
      ring
    exact (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp (q.trans h)
  · have p : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    exact ((p.coprime_iff_not_dvd.mpr d).symm).dvd_of_dvd_mul_left
      ((dvd_pow_self _ (by decide : 3≠0)).trans h)

private theorem overlap_dvd_content {g : Grid ℤ} (L : Line g) :
    (overlap L:ℤ) ∣ L.d := by
  have w : (width g L.d (leftCol L.r):ℤ) ∣ L.d := by
    unfold width root
    rw [←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  exact (Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)).trans w

/-- A marked line supplies one power and the complementary pair
supplies three powers to the same fixed determinant. -/
theorem row_credit {g : Grid ℤ} (L : Line g) {D : ℕ} (dv : D ∣ overlap L)
    (off : ∀ i, i≠L.r → ∀ j, (D:ℤ)^3 ∣ 3*step g i j) :
    (D:ℤ)^4 ∣ 3*minor g := by
  let r := L.r
  let i := leftCol r
  let k := rightCol r
  have ir : i≠L.r := by dsimp [i,r]; generalize L.r = s; fin_cases s <;> decide
  have kr : k≠L.r := by dsimp [k,r]; generalize L.r = s; fin_cases s <;> decide
  have md : (D:ℤ) ∣ L.d := (Int.natCast_dvd.mpr dv).trans (overlap_dvd_content L)
  have mark (j : Fin 2) : (D:ℤ) ∣ step g r j := by
    unfold step r
    rw [L.eq,L.eq,←mul_sub]
    exact md.mul_right _
  have deep (j : Fin 2) : (D:ℤ)^3 ∣ 3*(step g i j-step g k j) := by
    rw [mul_sub]
    exact dvd_sub (off i ir j) (off k kr j)
  have shallow (j : Fin 2) : (D:ℤ) ∣ step g i j-step g r j :=
    dvd_sub (dvd_of_cube_dvd_three_mul (off i ir j)) (mark j)
  have h : (D:ℤ)^4 ∣ 3*rebased g r := by
    rw [show (D:ℤ)^4=(D:ℤ)^3*(D:ℤ) by ring]
    have eq : 3*rebased g r =
        (3*(step g i 0-step g k 0))*(step g i 1-step g r 1) -
        (3*(step g i 1-step g k 1))*(step g i 0-step g r 0) := by
      dsimp [rebased,bracket,i,k]
      ring
    rw [eq]
    exact dvd_sub (mul_dvd_mul (deep 0) (shallow 1)) (mul_dvd_mul (deep 1) (shallow 0))
  rcases rebased_eq g r with e | e
  · rwa [e] at h
  · rwa [e,mul_neg,dvd_neg] at h

theorem row_nonsplit_steps {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {D : ℕ} (dv : D ∣ overlap L)
    (nonsplit : ∀ p : ℕ, p.Prime → p ∣ D → p%3 ≠ 1) :
    ∀ i, i≠L.r → ∀ j, (D:ℤ)^3 ∣ 3*step g i j := by
  intro i ne j
  apply nonsplit_step hg L _ nonsplit
  rcases complementary ne with e | e
  · rw [e]; exact dv.trans (Nat.gcd_dvd_left ..)
  · rw [e]; exact dv.trans (Nat.gcd_dvd_right ..)

/-- Split overlap is eligible when the ordinary phase on each
adjacent step of both unmarked rows is trivial. -/
theorem row_split_steps {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {D : ℕ} (dv : D ∣ overlap L)
    (split : ∀ p : ℕ, p.Prime → p ∣ D → p%3 = 1)
    (flat : ∀ i, i≠L.r → ∀ j : Fin 2, ∀ p : ℕ, p.Prime → p ∣ D →
      (p:ℤ) ∣ (root g L.d i j.succ).num-(root g L.d i j.castSucc).num) :
    ∀ i, i≠L.r → ∀ j, (D:ℤ)^3 ∣ 3*step g i j := by
  intro i ne j
  have w : D ∣ width g L.d i := by
    rcases complementary ne with e | e
    · rw [e]; exact dv.trans (Nat.gcd_dvd_left ..)
    · rw [e]; exact dv.trans (Nat.gcd_dvd_right ..)
  exact (split_step hg L w split (flat i ne j)).mul_left 3

/-- Proportional complementary step vectors give one power of their
common modulus, provided the marked vector is zero at that modulus. -/
theorem relative_phase_credit (g : Grid ℤ) (r : I) {D c : ℤ}
    (mark : ∀ j, D ∣ step g r j)
    (prop : ∀ j, D ∣ step g (rightCol r) j-c*step g (leftCol r) j) :
    D ∣ minor g := by
  let a (j : Fin 2) := step g (leftCol r) j-step g (rightCol r) j
  let b (j : Fin 2) := step g (leftCol r) j-step g r j
  let f (j : Fin 2) := a j-(1-c)*b j
  have fd (j : Fin 2) : D ∣ f j := by
    rw [show f j= -(step g (rightCol r) j-c*step g (leftCol r) j)+(1-c)*step g r j by
      dsimp [f,a,b]
      ring]
    exact dvd_add (dvd_neg.mpr (prop j)) ((mark j).mul_left _)
  have d : D ∣ rebased g r := by
    rw [show rebased g r=f 0*b 1-f 1*b 0 by dsimp [rebased,bracket,f,a,b]; ring]
    exact dvd_sub ((fd 0).mul_right _) ((fd 1).mul_right _)
  rcases rebased_eq g r with e | e
  · rwa [e] at d
  · rwa [e,dvd_neg] at d

private theorem overlap_dvd_ratio {g : Grid ℤ} (L M : Line g) (ne : M.r≠L.r) :
    overlap L ∣ ((M.d:ℚ)/L.d).den := by
  have e : root g L.d M.r 0 = ((M.d:ℚ)/L.d)*(M.a 0:ℚ) := by
    unfold root
    rw [M.eq]
    push_cast
    ring
  have w : overlap L ∣ width g L.d M.r := by
    rcases complementary ne with e | e
    · rw [e]; exact Nat.gcd_dvd_left ..
    · rw [e]; exact Nat.gcd_dvd_right ..
  apply w.trans
  simpa [width,e] using Rat.mul_den_dvd ((M.d:ℚ)/L.d) (M.a 0:ℚ)

private theorem coprime_divisors {a b c d : ℕ} (cop : a.Coprime b)
    (da : c ∣ a) (db : d ∣ b) : c.Coprime d := by
  change Nat.gcd c d=1
  apply Nat.dvd_one.mp
  rw [← cop.gcd_eq_one]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans da) ((Nat.gcd_dvd_right ..).trans db)

theorem same_axis_overlap_coprime {g : Grid ℤ} (L M : Line g) (ne : L.r≠M.r) :
    (overlap L).Coprime (overlap M) := by
  let t : ℚ := (M.d:ℚ)/L.d
  have tn : t ≠ 0 := div_ne_zero (by exact_mod_cast M.pos.ne') (by exact_mod_cast L.pos.ne')
  have e : t⁻¹ = (L.d:ℚ)/M.d := inv_div ..
  have cop : t.den.Coprime (t⁻¹).den := by
    rw [Rat.den_inv_of_ne_zero tn]
    exact t.reduced.symm
  exact coprime_divisors cop (overlap_dvd_ratio L M ne.symm)
    (e.symm ▸ overlap_dvd_ratio M L ne)

theorem transverse_overlap_coprime {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (L : Line g) (M : Line (fun i j => g j i)) :
    (overlap L).Coprime (overlap M) :=
  WholeSquareOneLineHeight.transverse_coprime hg prim (r:=L.r) (c:=M.r)
    (fun j => (L.eq j).symm ▸ (overlap_dvd_content L).mul_right (L.a j))
    (fun i => (M.eq i).symm ▸ (overlap_dvd_content M).mul_right (M.a i))

private theorem transpose_minor (g : Grid ℤ) : minor (fun i j => g j i)=minor g := by
  simp [minor,m]
  ring

/-- Both axes use the same carrier, so all six overlap factors
multiply instead of being charged to separate rectangles. -/
theorem six_line_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (L : I → Line g) (M : I → Line (fun i j => g j i))
    (hl : ∀ i,(L i).r=i) (hm : ∀ j,(M j).r=j) (D E : I → ℕ)
    (dl : ∀ i,D i ∣ overlap (L i)) (dm : ∀ j,E j ∣ overlap (M j))
    (h : ∀ i k, k≠(L i).r → ∀ j, ((D i:ℕ):ℤ)^3 ∣ 3*step g k j)
    (v : ∀ j k, k≠(M j).r → ∀ i, ((E j:ℕ):ℤ)^3 ∣ 3*step (fun r c => g c r) k i) :
    (((∏ i,D i)*(∏ j,E j):ℕ):ℤ)^4 ∣ 3*minor g := by
  let f : Sum I I → ℕ := Sum.elim D E
  have pair : Pairwise fun a b => (f a).Coprime (f b) := by
    intro a b ne
    cases a with
    | inl i =>
      cases b with
      | inl k =>
        apply coprime_divisors (same_axis_overlap_coprime (L i) (L k) _) (dl i) (dl k)
        intro e
        apply ne
        rw [hl,hl] at e
        exact congrArg Sum.inl e
      | inr j => exact coprime_divisors (transverse_overlap_coprime hg prim (L i) (M j)) (dl i) (dm j)
    | inr j =>
      cases b with
      | inl i => exact (coprime_divisors (transverse_overlap_coprime hg prim (L i) (M j))
          (dl i) (dm j)).symm
      | inr k =>
        apply coprime_divisors (same_axis_overlap_coprime (M j) (M k) _) (dm j) (dm k)
        intro e
        apply ne
        rw [hm,hm] at e
        exact congrArg Sum.inr e
  have single (a : Sum I I) : (f a:ℤ)^4 ∣ 3*minor g := by
    cases a with
    | inl i => exact row_credit (L i) (dl i) (h i)
    | inr j => rw [← transpose_minor g]; exact row_credit (M j) (dm j) (v j)
  have all : (∏ a : Sum I I, (f a:ℤ)^4) ∣ 3*minor g :=
    Finset.prod_dvd_of_coprime (fun a _ b _ ne => (pair ne).isCoprime.pow) (fun a _ => single a)
  simpa [Finset.prod_pow, Fintype.prod_sum_type, f, Nat.cast_prod] using all

theorem six_nonsplit {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (L : I → Line g) (M : I → Line (fun i j => g j i))
    (hl : ∀ i,(L i).r=i) (hm : ∀ j,(M j).r=j) (D E : I → ℕ)
    (dl : ∀ i,D i ∣ overlap (L i)) (dm : ∀ j,E j ∣ overlap (M j))
    (h : ∀ i (p : ℕ), p.Prime → p ∣ D i → p%3 ≠ 1)
    (v : ∀ j (p : ℕ), p.Prime → p ∣ E j → p%3 ≠ 1) :
    (((∏ i,D i)*(∏ j,E j):ℕ):ℤ)^4 ∣ 3*minor g :=
  six_line_credit hg prim L M hl hm D E dl dm
    (fun i => row_nonsplit_steps hg (L i) (dl i) (h i))
    (fun j => row_nonsplit_steps (AxialSearch.transpose_grid hg) (M j) (dm j) (v j))

theorem minor_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*minor g < g 2 2^2 := by
  have pm (i j : Fin 2) : 0 < m g i j := by
    have a : i.castSucc < i.succ := by fin_cases i <;> decide
    have b : j.castSucc < j.succ := by fin_cases j <;> decide
    have e := SpreadHeight.rectangle_mixed_at_least_six hg a b
    change 6 ≤ m g i j at e
    omega
  have sum : m g 0 0+m g 0 1+m g 1 0+m g 1 1 =
      g 0 2+g 2 0-g 0 0-g 2 2 := by
    simp [m]
    ring
  have bound : m g 0 0+m g 1 1 < g 2 2 := by
    have a : g 0 2 < g 2 2 := hg.2.2.2.1 2 (show (0:I)<2 by decide)
    have b : g 2 0 < g 2 2 := hg.2.2.1 2 (show (0:I)<2 by decide)
    have pos := hg.2.1 0 0
    have m01 := pm 0 1
    have m10 := pm 1 0
    omega
  have sq := pow_lt_pow_left₀ bound (by have a:=pm 0 0; have b:=pm 1 1; omega) (by decide : 2≠0)
  unfold minor
  nlinarith only [sq,sq_nonneg (m g 0 0-m g 1 1),mul_pos (pm 0 1) (pm 1 0)]

theorem six_line_bound {g : Grid ℤ} (hg : SortedRootGrid g) {O : ℤ}
    (dv : O^4 ∣ 3*minor g) : 4*O^4 < 3*g 2 2^2 := by
  have le := Int.le_of_dvd (mul_pos (by decide : (0:ℤ)<3) (minor_pos_int hg)) dv
  have ht := minor_height hg
  omega

/-- Remove the three-phase primes also credited by the mixed minor.
Here R is the remaining factor on the minor's side. -/
theorem combined_marking_budget {Z A R Jb J0 K S : ℤ}
    (zp : 0 < Z) (rp : 0 < R) (jp : 0 ≤ Jb) (sp : 0 ≤ S)
    (crossing : A^2*Z^36 < 3^18*K^2*S*(Jb*J0)^2)
    (carrier : 4*(R*Jb) < 3*Z^2) :
    16*(A*R)^2*Z^32 < 3^20*K^2*S*J0^2 := by
  have sq := pow_lt_pow_left₀ carrier (by positivity) (by decide : 2≠0)
  have hs : 16*R^2*Jb^2 < 9*Z^4 := by
    linear_combination (norm := (ring_nf; omega)) sq
  have h : (16*(A*R)^2*Z^32)*Z^4 < (3^20*K^2*S*J0^2)*Z^4 := by
    calc
      _ = (16*R^2)*(A^2*Z^36) := by ring
      _ < (16*R^2)*(3^18*K^2*S*(Jb*J0)^2) := mul_lt_mul_of_pos_left crossing (by positivity)
      _ = (3^18*K^2*S*J0^2)*(16*R^2*Jb^2) := by ring
      _ ≤ (3^18*K^2*S*J0^2)*(9*Z^4) := mul_le_mul_of_nonneg_left hs.le (by positivity)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right h (pow_nonneg zp.le 4)

#print axioms row_credit
#print axioms row_nonsplit_steps
#print axioms row_split_steps
#print axioms relative_phase_credit
#print axioms same_axis_overlap_coprime
#print axioms transverse_overlap_coprime
#print axioms six_line_credit
#print axioms six_nonsplit
#print axioms minor_height
#print axioms six_line_bound
#print axioms combined_marking_budget

end OMA.SemiMagicCubes.WholeSquareSexticMixedCredit
