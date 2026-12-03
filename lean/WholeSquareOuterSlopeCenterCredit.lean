import WholeSquareOuterSlopeAllCharts

/-! Exact center divisibility and the part already present in the corner scales. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeCenterCredit

open ResearchClaims WholeSquareOuterSlopeCharts WholeSquareOuterSlopeGrid

abbrev I := Fin 3

def opposite : I ≃ I := Equiv.swap 0 2

private theorem kept : ∀ i r : I, i≠1 → (r≠opposite i ↔ r=1 ∨ r=i) := by
  decide +kernel

/-- At every modulus the center and its two adjacent arms determine the
content of their entire rectangle, including the opposite corner. -/
theorem corner_arm_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {i j : I}
    (hi : i≠1) (hj : j≠1) (d : ℕ) :
    d∣content g (opposite i) (opposite j) ↔
      (d:ℤ)∣g 1 1 ∧ (d:ℤ)∣g 1 j ∧ (d:ℤ)∣g i 1 := by
  have a := (kept i 1 hi).mpr (Or.inl rfl)
  have b := (kept j 1 hj).mpr (Or.inl rfl)
  have c := (kept i i hi).mpr (Or.inr rfl)
  have e := (kept j j hj).mpr (Or.inr rfl)
  constructor
  · intro hd
    have dd := Int.natCast_dvd_natCast.mpr hd
    exact ⟨dd.trans (content_dvd _ a b),dd.trans (content_dvd _ a e),
      dd.trans (content_dvd _ c b)⟩
  · rintro ⟨x,y,z⟩
    have E : g i j^3=g 1 j^3+g i 1^3-g 1 1^3 := by
      linear_combination AxialSearch.rectangle hg i 1 j 1
    have w : (d:ℤ)∣g i j := by
      apply (Int.pow_dvd_pow_iff (show (3:ℕ)≠0 by decide)).mp
      rw [E]
      exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd y 3) (pow_dvd_pow_of_dvd z 3))
        (pow_dvd_pow_of_dvd x 3)
    apply Finset.dvd_gcd
    rintro ⟨r,s⟩ rs
    have k := (Finset.mem_filter.mp rs).2
    apply Int.natCast_dvd.mp
    rcases (kept i r hi).mp k.1 with h|h <;> subst r <;>
      rcases (kept j s hj).mp k.2 with h|h <;> subst s <;> assumption

theorem corner_difference_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {i j : I}
    (hi : i≠1) (hj : j≠1) (d : ℕ) :
    d∣content g (opposite i) (opposite j) ↔
      (d:ℤ)∣g 1 1 ∧ (d:ℤ)∣g 1 j-g 1 1 ∧ (d:ℤ)∣g i 1-g 1 1 := by
  rw [corner_arm_dvd hg hi hj]
  constructor
  · rintro ⟨x,y,z⟩
    exact ⟨x,dvd_sub y x,dvd_sub z x⟩
  · rintro ⟨x,y,z⟩
    exact ⟨x,by simpa using dvd_add y x,by simpa using dvd_add z x⟩

private theorem raw_step {x y z : ℤ} (ne : z≠x) :
    ∃ k : ℤ, y-x=(WholeSquareOuterSlopeDenominators.slope x y z).num*k := by
  let s := WholeSquareOuterSlopeDenominators.slope x y z
  have m : (s.den:ℤ)∣z-x := by
    unfold s WholeSquareOuterSlopeDenominators.slope
    rw [←Int.cast_sub,←Int.cast_sub,←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  obtain ⟨k,hk⟩ := m
  have n : (z:ℚ)-(x:ℚ)≠0 := by exact_mod_cast sub_ne_zero.mpr ne
  have e : s*((z:ℚ)-(x:ℚ))=(y:ℚ)-(x:ℚ) := div_mul_cancel₀ _ n
  have h : (z:ℚ)-(x:ℚ)=(s.den:ℚ)*k := by exact_mod_cast hk
  rw [h,←mul_assoc,Rat.mul_den_eq_num] at e
  exact ⟨k,by exact_mod_cast e.symm⟩

/-- Common credit in the two primitive slope numerators is already charged
to the existing corner content. The other endpoints can lie on either side. -/
theorem reduced_numerators_charge {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j k l : I} (hi : i≠1) (hj : j≠1) (hk : k≠1) (hl : l≠1) (d : ℕ)
    (dc : (d:ℤ)∣g 1 1)
    (dh : (d:ℤ)∣(WholeSquareOuterSlopeDenominators.slope (g 1 1) (g 1 j) (g 1 l)).num)
    (dv : (d:ℤ)∣(WholeSquareOuterSlopeDenominators.slope (g 1 1) (g i 1) (g k 1)).num) :
    d∣content g (opposite i) (opposite j) := by
  obtain ⟨a,ha⟩ := raw_step (show g 1 l≠g 1 1 from fun eq => hl (hg.1 eq).2)
  obtain ⟨b,hb⟩ := raw_step (show g k 1≠g 1 1 from fun eq => hk (hg.1 eq).1)
  exact (corner_difference_dvd hg hi hj d).mpr
    ⟨dc,ha ▸ dh.mul_right _,hb ▸ dv.mul_right _⟩

private theorem content_eq_gcd_three {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j : I} (hi : i≠1) (hj : j≠1) :
    content g (opposite i) (opposite j)=Int.gcd (g 1 1) (Int.gcd (g 1 j) (g i 1):ℤ) := by
  have lim (d : ℕ) : d∣content g (opposite i) (opposite j) ↔
      d∣Int.gcd (g 1 1) (Int.gcd (g 1 j) (g i 1):ℤ) := by
    rw [corner_arm_dvd hg hi hj]
    simp only [Int.gcd,Nat.dvd_gcd_iff,Int.natAbs_natCast,Int.natCast_dvd]
  exact Nat.dvd_antisymm ((lim _).mp dvd_rfl) ((lim _).mpr dvd_rfl)

/-- Clearing both slopes at lcm denominators adds at most the lcm of
the two numerator inflation factors to the common credit. -/
theorem cleared_numerators_charge {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j k l : I} (hi : i≠1) (hj : j≠1) (hk : k≠1) (hl : l≠1)
    (d H V : ℕ)
    (dc : (d:ℤ)∣g 1 1)
    (dh : (d:ℤ)∣numerator (WholeSquareOuterSlopeDenominators.slope (g 1 1) (g 1 j) (g 1 l)) H)
    (dv : (d:ℤ)∣numerator (WholeSquareOuterSlopeDenominators.slope (g 1 1) (g i 1) (g k 1)) V) :
    d∣(H/(WholeSquareOuterSlopeDenominators.slope (g 1 1) (g 1 j) (g 1 l)).den).lcm
       (V/(WholeSquareOuterSlopeDenominators.slope (g 1 1) (g i 1) (g k 1)).den) *
       content g (opposite i) (opposite j) := by
  let s := WholeSquareOuterSlopeDenominators.slope (g 1 1) (g 1 j) (g 1 l)
  let t := WholeSquareOuterSlopeDenominators.slope (g 1 1) (g i 1) (g k 1)
  let u := H/s.den
  let v := V/t.den
  let L := u.lcm v
  obtain ⟨a,ha⟩ := raw_step (show g 1 l≠g 1 1 from fun eq => hl (hg.1 eq).2)
  obtain ⟨b,hb⟩ := raw_step (show g k 1≠g 1 1 from fun eq => hk (hg.1 eq).1)
  have hLift {n x k : ℤ} {u : ℕ} (du : u∣L) (dnu : (d:ℤ)∣n*(u:ℤ)) (e : x=n*k) :
      (d:ℤ)∣(L:ℤ)*x := by
    obtain ⟨y,ey⟩ := du
    rw [ey,Nat.cast_mul,e,show (u:ℤ)*(y:ℤ)*(n*k)=(n*(u:ℤ))*((y:ℤ)*k) by ring]
    exact dnu.mul_right _
  have hx : (d:ℤ)∣(L:ℤ)*g 1 j := by
    have e := hLift (Nat.dvd_lcm_left u v) dh ha
    exact (show (L:ℤ)*g 1 j=(L:ℤ)*(g 1 j-g 1 1)+(L:ℤ)*g 1 1 by ring) ▸
      dvd_add e (dc.mul_left _)
  have hy : (d:ℤ)∣(L:ℤ)*g i 1 := by
    have e := hLift (Nat.dvd_lcm_right u v) dv hb
    exact (show (L:ℤ)*g i 1=(L:ℤ)*(g i 1-g 1 1)+(L:ℤ)*g 1 1 by ring) ▸
      dvd_add e (dc.mul_left _)
  have gcd_scale {x y : ℤ} (h : (d:ℤ)∣(L:ℤ)*x) (k : (d:ℤ)∣(L:ℤ)*y) :
      (d:ℤ)∣(L:ℤ)*(Int.gcd x y:ℤ) := by
    rw [Int.gcd_eq_gcd_ab,mul_add,←mul_assoc,←mul_assoc]
    exact dvd_add (h.mul_right _) (k.mul_right _)
  change d∣L*content g (opposite i) (opposite j)
  rw [content_eq_gcd_three hg hi hj]
  apply Int.natCast_dvd_natCast.mp
  push_cast
  exact gcd_scale (dc.mul_left _) (gcd_scale hx hy)

def armRow (g : Grid ℤ) := (g 1 0).natAbs.lcm (g 1 2).natAbs
def armCol (g : Grid ℤ) := (g 0 1).natAbs.lcm (g 2 1).natAbs
def capture (g : Grid ℤ) := ((content g 0 0).lcm (content g 2 2)).lcm
  ((content g 0 2).lcm (content g 2 0))

/-- The four rectangles through the center capture exactly the smaller of
the central depth and the two maximum arm depths, prime by prime. -/
theorem capture_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) :
    (capture g).factorization p =
      min ((g 1 1).natAbs.factorization p)
        (min ((armRow g).factorization p) ((armCol g).factorization p)) := by
  have nz (i j : I) : (g i j).natAbs≠0 := Int.natAbs_ne_zero.mpr (hg.2.1 i j).ne'
  have cp (i j : I) (hi : i≠1) (hj : j≠1) :
      (content g (opposite i) (opposite j)).factorization p =
        min ((g 1 1).natAbs.factorization p)
          (min ((g 1 j).natAbs.factorization p) ((g i 1).natAbs.factorization p)) := by
    rw [content_eq_gcd_three hg hi hj]
    simp only [Int.gcd,Int.natAbs_natCast]
    rw [Nat.factorization_gcd (nz 1 1) (Nat.gcd_ne_zero_left (nz 1 j)),
      Nat.factorization_gcd (nz 1 j) (nz i 1),Finsupp.inf_apply,Finsupp.inf_apply]
  have cz (i j : I) (hi : i≠1) (hj : j≠1) :
      content g (opposite i) (opposite j)≠0 := by
    rw [content_eq_gcd_three hg hi hj]
    exact Nat.gcd_ne_zero_left (nz 1 1)
  have c0 := cz 2 2 (by decide) (by decide)
  have c1 := cz 0 0 (by decide) (by decide)
  have c2 := cz 2 0 (by decide) (by decide)
  have c3 := cz 0 2 (by decide) (by decide)
  have e0 := cp 2 2 (by decide) (by decide)
  have e1 := cp 0 0 (by decide) (by decide)
  have e2 := cp 2 0 (by decide) (by decide)
  have e3 := cp 0 2 (by decide) (by decide)
  change content g 0 0≠0 at c0
  change content g 2 2≠0 at c1
  change content g 0 2≠0 at c2
  change content g 2 0≠0 at c3
  change (content g 0 0).factorization p = _ at e0
  change (content g 2 2).factorization p = _ at e1
  change (content g 0 2).factorization p = _ at e2
  change (content g 2 0).factorization p = _ at e3
  unfold capture armRow armCol
  rw [Nat.factorization_lcm (Nat.lcm_ne_zero c0 c1) (Nat.lcm_ne_zero c2 c3),
    Nat.factorization_lcm c0 c1,Nat.factorization_lcm c2 c3,
    Nat.factorization_lcm (nz 1 0) (nz 1 2),Nat.factorization_lcm (nz 0 1) (nz 2 1)]
  simp only [Finsupp.sup_apply,e0,e1,e2,e3]
  omega

theorem capture_dvd_center (g : Grid ℤ) : capture g ∣ (g 1 1).natAbs := by
  have v {i j : I} (a : (1:I)≠i) (b : (1:I)≠j) :
      content g i j∣(g 1 1).natAbs := Int.natCast_dvd.mp (content_dvd _ a b)
  unfold capture
  exact Nat.lcm_dvd (Nat.lcm_dvd (v (by decide) (by decide)) (v (by decide) (by decide)))
    (Nat.lcm_dvd (v (by decide) (by decide)) (v (by decide) (by decide)))

#print axioms corner_arm_dvd
#print axioms reduced_numerators_charge
#print axioms cleared_numerators_charge
#print axioms capture_depth
#print axioms capture_dvd_center

end OMA.SemiMagicCubes.WholeSquareOuterSlopeCenterCredit
