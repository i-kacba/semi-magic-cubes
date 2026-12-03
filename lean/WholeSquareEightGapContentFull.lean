import WholeSquareEightGapContentScale

/-! Full common gap content one on a periodic subsequence of Pell grids. -/
namespace OMA.SemiMagicCubes.WholeSquareEightGapContent

open WholeSquarePellRectangle (a c corners horizontal vertical growth_and_units cube_rectangle)
open RationalGapDenominator Finset

private theorem sixth {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (h : b^3=a^3) (hne : b-a ≠ 0) : (b-a)^6 = -27*a^3*b^3 := by
  have prod : (b-a)*(b^2+b*a+a^2)=0 := by linear_combination h
  have quad := (mul_eq_zero.mp prod).resolve_left hne
  have sq : (b-a)^2 = -3*b*a := by linear_combination quad
  calc
    _ = ((b-a)^2)^3 := by ring
    _ = _ := by rw [sq]; ring

/-- The nonzero differences 9 and 3 of two pairs of equal cubes have equal
sixth powers at every common prime other than three. The vertical gap
itself excludes three. -/
theorem pell_prime_support (n p : ℕ) (hp : p.Prime) (hH : (p : ℤ) ∣ horizontal n)
    (hV : (p : ℤ) ∣ vertical n) : (p : ℤ) ∣ (728 : ℤ) := by
  have np3 : p ≠ 3 := by
    rintro rfl
    have unit := (growth_and_units n).2.2.2
    have pc := (growth_and_units n).2.2.1
    have dvd : (3 : ℤ) ∣ (a n)^3 := by
      have := dvd_sub (dvd_pow pc (by decide : (3 : ℕ) ≠ 0)) hV
      simpa [vertical] using this
    exact unit (prime_dvd_of_dvd_cube Nat.prime_three dvd)
  let _ : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a n
  let C : ZMod p := c n
  have nz : (3 : ZMod p) ≠ 0 := by
    intro z
    have d : (p : ℤ) ∣ (3 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using z)
    exact np3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d))
  have nz9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p)=(3 : ZMod p)^2 by ring]
    exact pow_ne_zero _ nz
  have h₁ : (A+9)^3=A^3 := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (horizontal n) p).mpr hH
    unfold horizontal at z
    push_cast at z
    exact sub_eq_zero.mp z
  have h₂ : C^3=A^3 := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (vertical n) p).mpr hV
    unfold vertical at z
    push_cast at z
    exact sub_eq_zero.mp z
  have h₃ : (C+3)^3=C^3 := by
    have box := congrArg (fun z : ℤ => (z : ZMod p)) (cube_rectangle n)
    push_cast at box
    change A^3+(C+3)^3=(A+9)^3+C^3 at box
    linear_combination box+h₁
  have nine : (9 : ZMod p)^6 = -27*A^3*(A+9)^3 := by
    have e := sixth h₁ (by simpa using nz9 : A+9-A ≠ 0)
    simpa using e
  have three : (3 : ZMod p)^6 = -27*C^3*(C+3)^3 := by
    have e := sixth h₃ (by simpa using nz : C+3-C ≠ 0)
    simpa using e
  rw [h₁] at nine
  rw [h₃,h₂] at three
  have h : (3 : ZMod p)^6*(728 : ZMod p)=0 := by
    calc
      _ = (9 : ZMod p)^6-(3 : ZMod p)^6 := by ring
      _ = 0 := sub_eq_zero.mpr (nine.trans three.symm)
  have z := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ nz)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using z)

private def step (r : ZMod 728 × ZMod 728) : ZMod 728 × ZMod 728 :=
  (2*r.1+r.2+6,3*r.1+2*r.2+15)

private theorem cycle24 : (step^[24]) ((1,9) : ZMod 728 × ZMod 728) = (1,9) := by
  decide +kernel

private theorem iterate_cycle (k : ℕ) :
    (step^[24*k]) ((1,9) : ZMod 728 × ZMod 728) = (1,9) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, cycle24, ih]

private theorem cast_corners (n : ℕ) :
    ((a n : ZMod 728),(c n : ZMod 728)) =
      (step^[n]) ((1,9) : ZMod 728 × ZMod 728) := by
  induction n with
  | zero => decide +kernel
  | succ k ih =>
    have ha : a (k+1)=2*a k+c k+6 := by simp [a,c,corners]
    have hc : c (k+1)=3*a k+2*c k+15 := by simp [a,c,corners]
    rw [ha,hc,Function.iterate_succ_apply',← ih]
    push_cast
    rfl

theorem pell_periodic_no_common_prime {n p : ℕ} (periodic : 24 ∣ n) (hp : p.Prime)
    (hH : (p : ℤ) ∣ horizontal n) (hV : (p : ℤ) ∣ vertical n) : False := by
  obtain ⟨k,hk⟩ := periodic
  have p728 := pell_prime_support n p hp hH hV
  have aEq : (a n : ZMod 728) = 1 := by
    rw [hk]
    have e := cast_corners n
    rw [hk,iterate_cycle] at e
    exact congrArg Prod.fst e
  have modH : (horizontal n : ZMod 728)=(999 : ZMod 728) := by
    unfold horizontal
    push_cast
    rw [aEq]
    ring
  have pDiff : (p : ℤ) ∣ horizontal n-999 :=
    p728.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      push_cast
      rw [modH,sub_self]))
  have p999 : (p : ℤ) ∣ (999 : ℤ) := by
    have := dvd_sub hH pDiff
    simpa using this
  have p1 : (p : ℤ) ∣ (1 : ℤ) := by
    have := dvd_sub (p728.mul_left 188) (p999.mul_left 137)
    norm_num at this
    exact this
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one p1)

/-- No prime, split or inert, survives on the primitive eight-cube extension
of a Pell rectangle with index divisible by 24. -/
theorem pell_full_content_one {n : ℕ} {y : Fin 8 → ℤ} {L : ℤ}
    (periodic : 24 ∣ n) (hy : Compatible y) (prim : Primitive y)
    (a : y 0=L*WholeSquarePellRectangle.a n)
    (b : y 1=L*(WholeSquarePellRectangle.a n+9))
    (c : y 2=L*WholeSquarePellRectangle.c n) : gapGcd y=1 := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  have divs (i : Fin 6) : (p : ℤ) ∣ gaps y i :=
    Int.ofNat_dvd_left.mpr (pd.trans (Finset.gcd_dvd (f := fun i => (gaps y i).natAbs) (mem_univ i)))
  have npL : ¬ (p : ℤ) ∣ L := by
    intro e
    apply base_unit hy prim hp divs
    rw [a]
    exact e.mul_right _
  have hor : gaps y 0=L^3*horizontal n := by simp [gaps,a,b,horizontal]; ring
  have vert : gaps y 3=L^3*vertical n := by simp [gaps,a,c,vertical]; ring
  have pp := Nat.prime_iff_prime_int.mp hp
  have cancel {z : ℤ} (h : (p : ℤ) ∣ L^3*z) : (p : ℤ) ∣ z :=
    (pp.dvd_or_dvd h).resolve_left (fun h => npL (pp.dvd_of_dvd_pow h))
  exact pell_periodic_no_common_prime periodic hp (cancel (hor ▸ divs 0)) (cancel (vert ▸ divs 3))

#print axioms pell_prime_support
#print axioms pell_periodic_no_common_prime
#print axioms pell_full_content_one

end OMA.SemiMagicCubes.WholeSquareEightGapContent
