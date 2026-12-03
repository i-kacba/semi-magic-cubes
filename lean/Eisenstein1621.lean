import EdgeProductGluing

/-! Reduction of Eisenstein phases when the only split primes in the cube gap are 7 and 13. -/
namespace OMA.SemiMagicCubes.Eisenstein1621

abbrev F := ZMod 1621
def z : F := 1436
private abbrev Coords := ℤ × ℤ
private def norm (x : Coords) := x.1^2 - x.1*x.2 + x.2^2
private def mul (x y : Coords) : Coords :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1-x.2*y.2)
private def ev (r : F) (x : Coords) : F := (x.1:F)+(x.2:F)*r
private def good (x : Coords) : Prop := ev z x ^ 162 = ev (z^2) x ^ 162
private instance (x : Coords) : Decidable (good x) :=
  inferInstanceAs (Decidable (ev z x ^ 162 = ev (z^2) x ^ 162))

private theorem norm_mul (x y : Coords) : norm (mul x y) = norm x * norm y := by
  simp [norm,mul]; ring

private theorem ev_mul {r : F} (h : r^2+r+1=0) (x y : Coords) :
    ev r (mul x y) = ev r x * ev r y := by
  simp [ev,mul]
  linear_combination -(x.2:F)*(y.2:F)*h

private theorem good_mul {x y : Coords} (hx : good x) (hy : good y) : good (mul x y) := by
  unfold good at *
  rw [ev_mul (by decide : z^2+z+1=0),ev_mul (by decide : (z^2)^2+z^2+1=0),mul_pow,mul_pow,hx,hy]

private theorem small (x : Coords) (hx : norm x = 1) : good x := by
  obtain ⟨a,b⟩ := x
  change a^2-a*b+b^2=1 at hx
  have ha : a^2 < (2:ℤ)^2 := by nlinarith [sq_nonneg (2*b-a)]
  have hb : b^2 < (2:ℤ)^2 := by nlinarith [sq_nonneg (2*a-b)]
  have ba := abs_lt.mp (show |a| < 2 by simpa using (sq_lt_sq.mp ha))
  have bb := abs_lt.mp (show |b| < 2 by simpa using (sq_lt_sq.mp hb))
  obtain ⟨_,_⟩ := ba
  obtain ⟨_,_⟩ := bb
  interval_cases a <;> interval_cases b <;> decide +kernel

private theorem step {p : ℕ} (hp : p.Prime) (r : ℤ) (hr : (p:ℤ)=r^2-r+1)
    (hf : good (r,1)) (hc : good (r-1,-1)) (x : Coords) (hx : (p:ℤ) ∣ norm x) :
    ∃ f y : Coords, x=mul f y ∧ norm f = p ∧ good f := by
  obtain ⟨a,b⟩ := x
  have e : (a-r*b)*(a+(r-1)*b) = norm (a,b) - p*b^2 := by rw [hr]; dsimp [norm]; ring
  have d : (p:ℤ) ∣ (a-r*b)*(a+(r-1)*b) := e ▸ dvd_sub hx (dvd_mul_right ..)
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d with h | h
  · obtain ⟨t,ht⟩ := h
    refine ⟨(r,1),(b+(r-1)*t,-t),?_,?_,hf⟩
    · apply Prod.ext <;> dsimp [mul] <;> rw [hr] at ht <;> first | ring_nf at ht ⊢; grind | ring
    · rw [hr]; dsimp [norm]; ring
  · obtain ⟨t,ht⟩ := h
    refine ⟨(r-1,-1),(-b+r*t,t),?_,?_,hc⟩
    · apply Prod.ext <;> dsimp [mul] <;> rw [hr] at ht <;> first | ring_nf at ht ⊢; grind | ring
    · rw [hr]; dsimp [norm]; ring

private def Supported (x : Coords) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ norm x → p=3 ∨ p=7 ∨ p=13

private theorem good_of_supported (x : Coords) (hx : 0<norm x) (hs : Supported x) : good x := by
  generalize eq : (norm x).natAbs = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have en : (n:ℤ)=norm x := by rw [← eq,Int.natAbs_of_nonneg hx.le]
    by_cases one : n=1
    · apply small x; omega
    have prime := Nat.minFac_prime one
    have div : (n.minFac:ℤ) ∣ norm x := by rw [← en]; exact_mod_cast Nat.minFac_dvd n
    have get : ∃ f y : Coords, x=mul f y ∧ norm f = n.minFac ∧ good f := by
      rcases hs n.minFac prime div with hp | hp | hp
      · rw [hp] at div ⊢; exact step (by decide) 2 (by decide) (by decide +kernel) (by decide +kernel) x div
      · rw [hp] at div ⊢; exact step (by decide) 3 (by decide) (by decide +kernel) (by decide +kernel) x div
      · rw [hp] at div ⊢; exact step (by decide) 4 (by decide) (by decide +kernel) (by decide +kernel) x div
    obtain ⟨f,y,ex,nf,gf⟩ := get
    have prod : norm x = (n.minFac:ℤ)*norm y := by rw [ex,norm_mul,nf]
    have big : (1:ℤ)<n.minFac := by exact_mod_cast prime.one_lt
    have yp : 0<norm y := pos_of_mul_pos_right (prod ▸ hx) (by omega)
    have ylt : (norm y).natAbs<n := by
      have lt : norm y < (n:ℤ) := by rw [en,prod]; simpa using mul_lt_mul_of_pos_right big yp
      exact_mod_cast (show ((norm y).natAbs:ℤ)<n by rw [Int.natAbs_of_nonneg yp.le]; exact lt)
    have ys : Supported y := fun p hp hy => hs p hp (hy.trans (prod ▸ dvd_mul_left ..))
    rw [ex]
    exact good_mul gf (ih _ ylt y yp ys rfl)

theorem edge_character {x y : ℤ} (hx : 0<x) (hy : 0<y)
    (hs : ∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ) ∣ y^3-x^3 → p=7 ∨ p=13) :
    ((x:F)-z*(y:F))^162 = ((x:F)-z^2*(y:F))^162 := by
  obtain ⟨g,a,b,hg,hcop,ha,hb⟩ := Int.exists_gcd_one' (m := x) (n := y)
    (Int.gcd_pos_of_ne_zero_left _ hx.ne')
  have apos : 0<a := pos_of_mul_pos_left (ha ▸ hx) (by positivity : 0≤(g:ℤ))
  have bpos : 0<b := pos_of_mul_pos_left (hb ▸ hy) (by positivity : 0≤(g:ℤ))
  have fac : y^3-x^3=norm (a,-b)*((b-a)*g^3) := by rw [ha,hb]; dsimp [norm]; ring
  have supp : Supported (a,-b) := by
    intro p prime div
    have dvd := div.trans (fac ▸ dvd_mul_right ..)
    by_cases hp3 : p=3
    · exact Or.inl hp3
    by_cases sp : p%3=1
    · exact Or.inr (hs p prime sp dvd)
    have hi : p%3=2 := by
      have n : ¬3 ∣ p := by
        intro d; exact hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d).symm)
      omega
    have : Fact p.Prime := ⟨prime⟩
    have red := (ZMod.intCast_zmod_eq_zero_iff_dvd (norm (a,-b)) p).mpr div
    have vals := EdgeGluing.inert_quadratic_residue hi (x := (a:ZMod p)) (y := (b:ZMod p))
      (by simpa [norm,sub_neg_eq_add] using red)
    have da := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp vals.1
    have db := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp vals.2
    have d := Int.dvd_gcd da db
    rw [hcop] at d
    exact False.elim (prime.not_dvd_one (by exact_mod_cast d))
  have npos : 0<norm (a,-b) := by dsimp [norm]; nlinarith [mul_pos apos bpos,sq_nonneg a,sq_nonneg b]
  have good := good_of_supported (a,-b) npos supp
  change ev z (a,-b)^162=ev (z^2) (a,-b)^162 at good
  simp only [ev, Int.cast_neg] at good
  rw [ha,hb]
  push_cast
  have pair (r : F) : (a:F)*g-r*((b:F)*g) = ((a:F)+ -(b:F)*r)*g := by ring
  rw [pair,pair,mul_pow,mul_pow,good]

#print axioms edge_character

end OMA.SemiMagicCubes.Eisenstein1621
