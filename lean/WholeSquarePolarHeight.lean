import WholeSquarePhysicalScale
import WholeSquareReverseRowConjugateControl

/-! Effective height from the last primitive polar coordinate on one row and one column. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarHeight
open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale
open WholeSquareReverseRowConjugate

def content (x y z : ℤ) : ℤ := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)

def polarContent (x y z : ℤ) := content (polar x y z) (polar y z x) (polar z x y)

def polarLast (x y z : ℤ) := polar z x y / polarContent x y z

private theorem scale_content (s x y z : ℤ) :
    content (s*x) (s*y) (s*z) = (s.natAbs : ℤ)*content x y z := by
  simp [content,Int.natAbs_mul,Nat.gcd_mul_left]

private theorem divides_components (x y z : ℤ) :
    content x y z ∣ x ∧ content x y z ∣ y ∧ content x y z ∣ z := by
  simp only [content,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact ⟨Nat.gcd_dvd_left ..,(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..),
    (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)⟩

/-- The second polar, after making the first primitive, is an integral
multiple of the original primitive line. If its middle coordinate before
the second application is nonpositive the upper constant improves to one. -/
theorem inverse_height {x y z : ℤ} (xp : 0 < x) (xy : x < y) (yz : y < z) :
    let k := polarContent x y z
    let a := polar x y z/k
    let b := polar y z x/k
    let c := polarLast x y z
    let height := z/content x y z
    0 < c ∧ height ∣ c^2-a*b ∧ height ≤ c^2-a*b ∧
      c^2-a*b < 3*c^2 ∧ (b ≤ 0 → height ≤ c^2) := by
  let k := polarContent x y z
  let a := polar x y z/k
  let b := polar y z x/k
  let c := polarLast x y z
  let H := content x y z
  let J := conjugateNorm x y z
  have yp := xp.trans xy
  have zp := yp.trans yz
  have xz := xy.trans yz
  have pn : polar x y z < 0 := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_left xy xp,mul_lt_mul_of_pos_left xz yp]
  have pz : 0 < polar z x y := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_right xz yp,mul_lt_mul_of_pos_left yz zp]
  have kp : 0 < k := by
    dsimp [k,polarContent,content]
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr pn.ne)
  obtain ⟨ka0,kb0,kc0⟩ := divides_components (polar x y z) (polar y z x) (polar z x y)
  have ka : k*a=polar x y z := Int.mul_ediv_cancel' ka0
  have kb : k*b=polar y z x := Int.mul_ediv_cancel' kb0
  have kc : k*c=polar z x y := Int.mul_ediv_cancel' kc0
  have an : a < 0 := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    rwa [mul_zero,ka]
  have cp := pos_of_mul_pos_right (kc ▸ pz) kp.le
  have sp : 0 < x+y+z := by positivity
  have bc : b < c := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    rw [kb,kc]
    unfold polar
    nlinarith only [mul_pos (sub_pos.mpr yz) sp]
  have ac : -a < 2*c := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    rw [mul_neg,show k*(2*c)=2*(k*c) by ring,ka,kc]
    unfold polar
    nlinarith only [sq_nonneg (z-x),mul_pos (sub_pos.mpr yz) (show 0 < 2*x+z by positivity)]
  have jp : 0 < J := by
    have e : 2*J=(x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) := by dsimp [J,conjugateNorm]; ring
    have sq := sq_pos_of_pos (sub_pos.mpr xz)
    nlinarith only [e,mul_pos sp (show 0 < (x-y)^2+(y-z)^2+(z-x)^2 by positivity)]
  have i0 : k^2*(a^2-b*c)=J*x := by
    rw [show k^2*(a^2-b*c)=(k*a)^2-(k*b)*(k*c) by ring,ka,kb,kc]
    dsimp [polar,J,conjugateNorm]; ring
  have i1 : k^2*(b^2-c*a)=J*y := by
    rw [show k^2*(b^2-c*a)=(k*b)^2-(k*c)*(k*a) by ring,kb,kc,ka]
    dsimp [polar,J,conjugateNorm]; ring
  have i2 : k^2*(c^2-a*b)=J*z := by
    rw [show k^2*(c^2-a*b)=(k*c)^2-(k*a)*(k*b) by ring,kc,ka,kb]
    dsimp [polar,J,conjugateNorm]; ring
  let W := content (a^2-b*c) (b^2-c*a) (c^2-a*b)
  have scale : k^2*W=J*H := by
    have eq : content (k^2*(a^2-b*c)) (k^2*(b^2-c*a)) (k^2*(c^2-a*b)) =
        content (J*x) (J*y) (J*z) := by rw [i0,i1,i2]
    simpa only [scale_content,Int.natAbs_of_nonneg (sq_nonneg k),Int.natAbs_of_nonneg jp.le] using eq
  have hp : 0 < H := by
    dsimp [H,content]
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr xp.ne')
  have hz : H*(z/H)=z := Int.mul_ediv_cancel' (divides_components x y z).2.2
  have normalized : c^2-a*b=z/H*W := by
    apply mul_left_cancel₀ (pow_ne_zero 2 kp.ne')
    rw [i2]
    linear_combination -(z/H)*scale - J*hz
  have dp := pos_of_mul_pos_right (i2 ▸ mul_pos jp zp) (sq_nonneg k)
  have dv : z/H ∣ c^2-a*b := ⟨W,normalized⟩
  have le := Int.le_of_dvd dp dv
  change 0 < c ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨cp,dv,le,?_,?_⟩
  · have e := mul_lt_mul_of_pos_left bc (neg_pos.mpr an)
    have f := mul_lt_mul_of_pos_right ac cp
    nlinarith only [e,f]
  · intro nonpos
    exact le.trans (sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos an.le nonpos))

def lineLast (g : Grid ℤ) (i : Fin 3) := polarLast (g i 0) (g i 1) (g i 2)

private theorem row_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    0 < lineLast g i ∧ (rowHeight g i : ℤ) < 3*(lineLast g i)^2 := by
  have h := inverse_height (hg.2.1 i 0) (hg.2.2.1 i (by decide : (0:Fin 3)<1))
    (hg.2.2.1 i (by decide : (1:Fin 3)<2))
  refine ⟨h.1,?_⟩
  have eq : (rowHeight g i : ℤ) = g i 2/content (g i 0) (g i 1) (g i 2) := by
    change ((_ / _ : ℕ) : ℤ) = _
    rw [← Int.natAbs_of_nonneg (hg.2.1 i 2).le] at ⊢
    simp only [Int.natAbs_natCast,content]
    norm_cast
  exact eq ▸ h.2.2.1.trans_lt h.2.2.2.1

theorem crossing {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    g 2 2*(crossGcd g i j : ℤ) < 9*(lineLast g i*lineLast (fun a b => g b a) j)^2 := by
  have a := (row_bound hg i).2
  have b := (row_bound (AxialSearch.transpose_grid hg) j).2
  change (colHeight g j : ℤ) < _ at b
  have h := crossed_height hg prim i j
  have lhs : g 2 2*(crossGcd g i j : ℤ) ≤ (rowHeight g i : ℤ)*(colHeight g j : ℤ) := by
    have e : ((g 2 2).natAbs:ℤ)*(crossGcd g i j : ℤ) ≤ (rowHeight g i : ℤ)*(colHeight g j : ℤ) := by exact_mod_cast h
    simpa only [Int.natAbs_of_nonneg (hg.2.1 2 2).le] using e
  have bound := mul_lt_mul'' a b (by positivity) (by positivity)
  exact lhs.trans_lt (bound.trans_eq (by ring))

/-- A bound for the squared product, allowing the entire intersection gcd,
gives a physically searchable root height. The two lines may vary with the grid. -/
theorem cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) {C : ℤ}
    (bound : ∃ i j, (lineLast g i*lineLast (fun a b => g b a) j)^2 ≤ C*(crossGcd g i j : ℤ)) :
    g 2 2 < 9*C := by
  obtain ⟨i,j,h⟩ := bound
  have cmp := (crossing hg prim i j).trans_le (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 9))
  rw [←mul_assoc] at cmp
  exact lt_of_mul_lt_mul_right cmp (by positivity)

#print axioms cutoff
#print axioms inverse_height
#print axioms crossing
end OMA.SemiMagicCubes.WholeSquarePolarHeight
