import ResidualRowDenominator

/-! The three quadratic factors of the cube gaps share the multiplier of the residual denominator. -/

namespace OMA.SemiMagicCubes.ResidualRowNorms

open RowLabelDenominators

def norm (x y : ℕ) := x^2+x*y+y^2

/-- Each quadratic factor times its coefficient is a gap times a complementary cube. -/
theorem norm_equations (r : Row) (s : r.Differences) {e : ℕ}
    (he : 3*s.h = e*(r.w / ∏ i : Fin 4, r.rootDen i)^3) :
    let D := ∏ i : Fin 4, r.rootDen i
    3*r.H*(D/r.rootDen 0)^3 = e*s.twist 0*norm r.a r.b ∧
    3*(r.K-r.H)*(D/r.rootDen 1)^3 = e*s.twist 1*norm r.b r.c ∧
    3*r.K*(D/r.rootDen 2)^3 = e*s.twist 2*norm r.a r.c := by
  let D := ∏ i : Fin 4, r.rootDen i
  let R := r.w/D
  have rp : 0<R := Nat.div_pos (Nat.le_of_dvd r.hw r.product_dvd)
    (Finset.prod_pos fun i _ => r.rootDen_pos i)
  have cell (i : Fin 3) {x y g : ℕ} (dy : y=x+s.step i*s.h) (eq : y^3=x^3+g*r.w^3) :
      3*g*(D/r.rootDen i.castSucc)^3 = e*s.twist i*norm x y := by
    let P := r.rootDen i.castSucc
    have part : P ∣ D := Finset.dvd_prod_of_mem r.rootDen (Finset.mem_univ _)
    have wp : R*(D/P*P)=r.w := by rw [Nat.div_mul_cancel part,Nat.div_mul_cancel r.product_dvd]
    have fact : g*r.w^3 = s.h*(s.twist i*P^3)*norm x y := by
      rw [←s.step_eq_twist,dy] ; rw [dy] at eq
      simp only [norm]
      nlinarith only [eq]
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.mul_pos rp (r.rootDen_pos i.castSucc)) 3)
    calc (3*g*(D/P)^3)*(R*P)^3 = 3*g*(R*(D/P*P))^3 := by ring
      _ = 3*g*r.w^3 := by rw [wp]
      _ = (3*s.h)*(s.twist i*P^3)*norm x y := by rw [mul_assoc 3 g,fact]; ring
      _ = (e*s.twist i*norm x y)*(R*P)^3 := by rw [he]; ring
  have le : r.H ≤ r.K := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h (pow_pos r.hw 3)
    have hb := r.hb; have hc := r.hc; have lt := Nat.pow_lt_pow_left r.bc (by decide : 3≠0)
    omega
  have middle : r.c^3=r.b^3+(r.K-r.H)*r.w^3 := by
    rw [r.hc,r.hb,add_assoc,←Nat.add_mul,Nat.add_sub_of_le le]
  exact ⟨cell 0 s.b_eq r.hb,cell 1 s.c_eq middle,cell 2 s.c_eq_a r.hc⟩

/-- When 3 does not divide both gaps, the denominator decides the factor of 3 in e. -/
theorem three_dvd_multiplier_iff (r : Row) (s : r.Differences) {e : ℕ}
    (he : 3*s.h = e*(r.w / ∏ i : Fin 4, r.rootDen i)^3) (unit : ¬3 ∣ r.H.gcd r.K) :
    3 ∣ e ↔ ¬3 ∣ r.w := by
  let D := ∏ i : Fin 4, r.rootDen i
  have dunit : ¬3 ∣ D := by
    intro hd
    obtain ⟨i,_,hi⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff r.rootDen).mp hd
    have := ((r.prime_dvd_rootDen_iff Nat.prime_three i).mp hi).2.1
    contradiction
  have not_complement (i : Fin 4) : ¬3 ∣ D/r.rootDen i := fun d =>
    dunit (d.trans (Nat.div_dvd_of_dvd (Finset.dvd_prod_of_mem r.rootDen (Finset.mem_univ i))))
  constructor
  · rintro ⟨k,hk⟩ hw
    have cell {x y g t m : ℕ} (eq : y^3=x^3+g*r.w^3) (ne : ¬3∣t)
        (se : 3*g*t^3=e*m*norm x y) : 3∣g := by
      have hxy : (y : ZMod 3)^3 = (x : ZMod 3)^3 := by
        have hcast := congrArg (fun z : ℕ => (z : ZMod 3)) eq
        push_cast at hcast
        simpa [(ZMod.natCast_eq_zero_iff ..).mpr hw] using hcast
      have finite : ∀ X Y : ZMod 3, Y^3=X^3 → X^2+X*Y+Y^2=0 := by decide
      have ndiv : 3∣norm x y := (ZMod.natCast_eq_zero_iff ..).mp (by
        push_cast [norm]; exact finite _ _ hxy)
      have eq' : g*t^3=k*m*norm x y := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (by
        rw [hk] at se; simpa only [mul_assoc] using se)
      have div : 3∣g*t^3 := eq' ▸ dvd_mul_of_dvd_right ndiv _
      exact (Nat.prime_three.dvd_mul.mp div).resolve_right (fun h => ne (Nat.prime_three.dvd_of_dvd_pow h))
    obtain ⟨a,_,c⟩ := norm_equations r s he
    exact unit (Nat.dvd_gcd (cell r.hb (not_complement 0) a) (cell r.hc (not_complement 2) c))
  · intro hw
    have hr : ¬3∣r.w/D := fun h => hw (h.trans (Nat.div_dvd_of_dvd r.product_dvd))
    have div : 3∣e*(r.w/D)^3 := he ▸ dvd_mul_right ..
    exact (Nat.prime_three.dvd_mul.mp div).resolve_right (fun h => hr (Nat.prime_three.dvd_of_dvd_pow h))

#print axioms norm_equations
#print axioms three_dvd_multiplier_iff

end OMA.SemiMagicCubes.ResidualRowNorms
