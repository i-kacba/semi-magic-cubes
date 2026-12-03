import WholeSquareInterpolationWidthGrid

namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open ResearchClaims

def rowRat (g : Grid ℤ) (i : Fin 3) : ℚ :=
  ((g i 1:ℚ)-g i 0)/((g i 2:ℚ)-g i 0)

def colRat (g : Grid ℤ) (j : Fin 3) : ℚ :=
  ((g 1 j:ℚ)-g 0 j)/((g 2 j:ℚ)-g 0 j)

def southeast {K : Type} [Ring K] (s t : Fin 3 → K) : K := t 1*s 2-s 1*t 2

private theorem cast_grid {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp only; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp only; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp only; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp only; exact_mod_cast hg.2.2.2.2 i j

private theorem bias_cast (g : Grid ℤ) :
    ((bias (rowRat g) (colRat g):ℚ):ℝ) =
      bias (rowWeight (fun i j => (g i j:ℝ))) (colWeight (fun i j => (g i j:ℝ))) := by
  simp [bias,rowRat,colRat,rowWeight,colWeight]

theorem bias_pos {g : Grid ℤ} (hg : SortedRootGrid g) :
    0<bias (rowRat g) (colRat g) := by
  have hp : (0:ℝ)<((bias (rowRat g) (colRat g):ℚ):ℝ) := by
    rw [bias_cast]
    exact sub_pos.mpr (row_weight_strict (cast_grid hg))
  exact_mod_cast hp

theorem bias_lt_one {g : Grid ℤ} (hg : SortedRootGrid g) :
    bias (rowRat g) (colRat g) < 1 := by
  have between {a b c : ℚ} (ab : a<b) (bc : b<c) :
      0<(b-a)/(c-a) ∧ (b-a)/(c-a)<1 := by
    have d := sub_pos.mpr (ab.trans bc)
    exact ⟨div_pos (sub_pos.mpr ab) d,(div_lt_iff₀ d).mpr (by linarith only [bc])⟩
  have h (i : Fin 3) : 0<rowRat g i ∧ rowRat g i<1 :=
    between (by exact_mod_cast hg.2.2.1 i (show (0:Fin 3)<1 by decide))
      (by exact_mod_cast hg.2.2.1 i (show (1:Fin 3)<2 by decide))
  have v : 0<colRat g 1 ∧ colRat g 1<1 :=
    between (by exact_mod_cast hg.2.2.2.1 1 (show (0:Fin 3)<1 by decide))
      (by exact_mod_cast hg.2.2.2.1 1 (show (1:Fin 3)<2 by decide))
  have a := mul_lt_mul_of_pos_left (h 0).2 (sub_pos.mpr v.2)
  have b := mul_lt_mul_of_pos_left (h 2).2 v.1
  unfold bias
  linarith only [a,b,(h 1).1]

private theorem clears {q : ℚ} {D : ℕ} (h : q.den∣D) :
    ∃ z : ℤ, q*(D:ℚ)=(z:ℚ) := by
  obtain ⟨n,rfl⟩ := h
  refine ⟨q.num*n,?_⟩
  rw [Nat.cast_mul,←mul_assoc,Rat.mul_den_eq_num]
  push_cast
  ring

theorem bias_clears {s t : Fin 3 → ℚ} {D E : ℕ}
    (hs : ∀ i, (s i).den∣D) (ht : (t 1).den∣E) :
    ∃ z : ℤ, bias s t*(D:ℚ)*E=(z:ℚ) := by
  obtain ⟨a,ha⟩ := clears (hs 0)
  obtain ⟨b,hb⟩ := clears (hs 1)
  obtain ⟨c,hc⟩ := clears (hs 2)
  obtain ⟨d,hd⟩ := clears ht
  refine ⟨((E:ℤ)-d)*a+d*c-(E:ℤ)*b,?_⟩
  calc
    _ = ((E:ℚ)-t 1*E)*(s 0*D)+(t 1*E)*(s 2*D)-(E:ℚ)*(s 1*D) := by unfold bias; ring
    _ = _ := by rw [ha,hb,hc,hd]; push_cast; ring

theorem bias_floor {g : Grid ℤ} (hg : SortedRootGrid g) {D E : ℕ}
    (dp : 0<D) (ep : 0<E) (hs : ∀ i, (rowRat g i).den∣D) (ht : (colRat g 1).den∣E) :
    (1:ℚ)≤bias (rowRat g) (colRat g)*(D:ℚ)*E := by
  obtain ⟨z,hz⟩ := bias_clears hs ht
  have hp : (0:ℚ)<bias (rowRat g) (colRat g)*(D:ℚ)*E := by
    exact mul_pos (mul_pos (bias_pos hg) (by exact_mod_cast dp)) (by exact_mod_cast ep)
  have zp : 0<z := by rw [hz] at hp; exact_mod_cast hp
  rw [hz]
  exact_mod_cast (show 1≤z by omega)

/-- A reduced denominator for each of the three row weights and the
middle column weight enters through their common clearing factors. -/
theorem row_denominator_width {g : Grid ℤ} (hg : SortedRootGrid g) (sh : g 2 2≤2*g 0 0)
    {D E : ℕ} (dp : 0<D) (ep : 0<E)
    (hs : ∀ i, (rowRat g i).den∣D) (ht : (colRat g 1).den∣E) :
    (g 0 0)^9 ≤ 256*(D:ℤ)*E*min (lowerH g) (upperH g)*lowerV g*upperV g := by
  let f : Grid ℝ := fun i j => (g i j:ℝ)
  have sh' : f 2 2≤2*f 0 0 := by dsimp [f]; exact_mod_cast sh
  have up := row_bias_upper (cast_grid hg) sh'
  have low : (1:ℝ)≤(bias (rowRat g) (colRat g):ℚ)*(D:ℝ)*E := by
    exact_mod_cast bias_floor hg dp ep hs ht
  rw [bias_cast] at low
  have ap : 0<f 0 0 := (cast_grid hg).2.1 0 0
  have h : (f 0 0)^9≤256*(D:ℝ)*E*min (lowerH f) (upperH f)*lowerV f*upperV f := calc
    _ ≤ (bias (rowWeight f) (colWeight f)*(D:ℝ)*E)*(f 0 0)^9 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right low (pow_nonneg ap.le 9)
    _ = (bias (rowWeight f) (colWeight f)*(f 0 0)^9)*((D:ℝ)*E) := by ring
    _ ≤ (256*min (lowerH f) (upperH f)*lowerV f*upperV f)*((D:ℝ)*E) :=
      mul_le_mul_of_nonneg_right up (by positivity)
    _ = _ := by ring
  unfold lowerH upperH lowerV upperV at h ⊢
  dsimp only [f] at h
  exact_mod_cast h

/-- Both Jensen inequalities are linked by the ninth root and the mixed
root difference of the outer rectangle. -/
theorem corner_balance {K : Type} [CommRing K] (g : Grid K) (s t : Fin 3 → K)
    (hs : ∀ i, g i 1=(1-s i)*g i 0+s i*g i 2)
    (ht : ∀ j, g 1 j=(1-t j)*g 0 j+t j*g 2 j) :
    bias s t*(g 0 2-g 0 0)-bias t s*(g 2 0-g 0 0) =
      southeast s t*(g 0 2+g 2 0-g 0 0-g 2 2) := by
  have a := (hs 1).symm.trans (ht 1)
  rw [ht 0,ht 2,hs 0,hs 2] at a
  unfold bias southeast
  linear_combination -a

private theorem interpolate {a b c : ℚ} (ne : c-a≠0) :
    b=(1-(b-a)/(c-a))*a+((b-a)/(c-a))*c := by
  field_simp [ne]
  ring

/-- With one common clearing factor, the two positive numerators obey
an exact congruence modulo the outer mixed difference. -/
theorem corner_congruence {g : Grid ℤ} (hg : SortedRootGrid g) {D E : ℕ}
    (dp : 0<D) (ep : 0<E)
    (hs : ∀ i, (rowRat g i).den∣D) (ht : ∀ j, (colRat g j).den∣E) :
    ∃ p q k : ℤ, 0<p ∧ 0<q ∧
      bias (rowRat g) (colRat g)*(D:ℚ)*E=(p:ℚ) ∧
      bias (colRat g) (rowRat g)*(D:ℚ)*E=(q:ℚ) ∧
      (g 0 2-g 0 0)*p-(g 2 0-g 0 0)*q=(g 0 2+g 2 0-g 0 0-g 2 2)*k := by
  let s := rowRat g
  let t := colRat g
  obtain ⟨p,hp⟩ := bias_clears hs (ht 1)
  obtain ⟨q,hq'⟩ := bias_clears ht (hs 1)
  have hq : bias t s*(D:ℚ)*E=(q:ℚ) := by
    change bias t s*(E:ℚ)*D=(q:ℚ) at hq'
    calc _ = bias t s*(E:ℚ)*D := by ring
         _ = _ := hq'
  have pl := bias_floor hg dp ep hs (ht 1)
  rw [hp] at pl
  have ql := bias_floor (AxialSearch.transpose_grid hg) ep dp ht (hs 1)
  change (1:ℚ)≤bias t s*(E:ℚ)*D at ql
  rw [hq'] at ql
  have pi : 0<p := (show (0:ℤ)<1 by decide).trans_le (by exact_mod_cast pl)
  have qi : 0<q := (show (0:ℤ)<1 by decide).trans_le (by exact_mod_cast ql)
  obtain ⟨s1,e1⟩ := clears (hs 1)
  obtain ⟨s2,e2⟩ := clears (hs 2)
  obtain ⟨t1,f1⟩ := clears (ht 1)
  obtain ⟨t2,f2⟩ := clears (ht 2)
  let k := t1*s2-s1*t2
  have hk : southeast s t*(D:ℚ)*E=(k:ℚ) := by
    calc
      _ = (t 1*(E:ℚ))*(s 2*(D:ℚ))-(s 1*(D:ℚ))*(t 2*(E:ℚ)) := by unfold southeast; ring
      _ = _ := by rw [e1,e2,f1,f2]; unfold k; push_cast; ring
  let G : Grid ℚ := fun i j => g i j
  have h := corner_balance G s t
    (fun i => interpolate (by exact_mod_cast (sub_ne_zero.mpr (hg.2.2.1 i (by decide)).ne')))
    (fun j => interpolate (by exact_mod_cast (sub_ne_zero.mpr (hg.2.2.2.1 j (by decide)).ne')))
  refine ⟨p,q,k,pi,qi,hp,hq,?_⟩
  have e : (G 0 2-G 0 0)*(p:ℚ)-(G 2 0-G 0 0)*(q:ℚ)=(G 0 2+G 2 0-G 0 0-G 2 2)*(k:ℚ) := by
    rw [←hp,←hq,←hk]
    linear_combination (D:ℚ)*(E:ℚ)*h
  dsimp only [G] at e
  exact_mod_cast e

/-- The two widths give an absolute cutoff whenever their common
budget has a fixed one-power saving. -/
theorem biaxial_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (sh : g 2 2≤2*g 0 0)
    {D E I J : ℕ} (dp : 0<D) (ep : 0<E) (ip : 0<I) (jp : 0<J)
    (hs : ∀ i,(rowRat g i).den∣D) (ht : ∀ j,(colRat g j).den∣E)
    (hm : (rowRat g 1).den∣I) (hn : (colRat g 1).den∣J) {C : ℤ}
    (cap : (D:ℤ)*E*I*J*min (lowerH g) (upperH g)*min (lowerV g) (upperV g)*
      lowerH g*upperH g*lowerV g*upperV g ≤ C*(g 2 2)^17) :
    g 2 2≤2^18*256^2*C := by
  let Z := g 2 2
  let a := g 0 0
  let W := (D:ℤ)*E*I*J*min (lowerH g) (upperH g)*min (lowerV g) (upperV g)*
    lowerH g*upperH g*lowerV g*upperV g
  have ap : 0<a := hg.2.1 0 0
  have zp : 0<Z := hg.2.1 2 2
  have a9 : 0≤a^9 := by positivity
  have h := row_denominator_width hg sh dp jp hs hn
  have v := row_denominator_width (g := fun i j => g j i) (AxialSearch.transpose_grid hg)
    sh ep ip ht hm
  change a^9≤256*(E:ℤ)*I*min (lowerV g) (upperV g)*lowerH g*upperH g at v
  have prod := mul_le_mul h v a9 (a9.trans h)
  have bound : a^18≤256^2*W := by
    dsimp only [W,a]
    nlinarith only [prod]
  have z18 := pow_le_pow_left₀ zp.le sh 18
  apply le_of_mul_le_mul_right _ (pow_pos zp 17)
  calc
    _ = Z^18 := by ring
    _ ≤ (2*a)^18 := z18
    _ = 2^18*a^18 := by ring
    _ ≤ 2^18*(256^2*W) := mul_le_mul_of_nonneg_left bound (by decide)
    _ ≤ 2^18*(256^2*(C*Z^17)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (by decide)) (by decide)
    _ = _ := by ring

#print axioms bias_pos
#print axioms bias_lt_one
#print axioms bias_clears
#print axioms bias_floor
#print axioms row_denominator_width
#print axioms corner_balance
#print axioms corner_congruence
#print axioms biaxial_cutoff

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
