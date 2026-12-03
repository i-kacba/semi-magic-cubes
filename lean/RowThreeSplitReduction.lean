import RowThreeSplitCharts

/-! Reduction of integral rows to the two finite-field charts, including the
common zero of all three root differences on the denominator-zero chart. -/

namespace OMA.SemiMagicCubes.RowThreeSplitReduction

open RowThreeSplitCharts

private def quad {R : Type*} [CommRing R] (k : Fin 4) (x y z : R) : R :=
  ![x^2+x*z+z^2, x^2+x*y+y^2, x^2+x*y+y^2, x*(x+y+z)] k

private def rhs {R : Type*} [CommRing R] (k : Fin 4) (x y z : R) : R :=
  ![3*8727992*(z-y)*(x+y+z), 3*152551*(z-x)*(x+y+z),
    3*152551*(z-y)*(x+y+z), 3*(8727992*(y-x)-152551*(z-x))*x] k

private theorem integer_laws {w x y z n : ℤ} {k : Fin 4}
    (hw : 0<w) (hx : 0≤x) (xy : x<y) (yz : y<z)
    (hy : y^3=x^3+152551*w^3) (hz : z^3=x^3+8727992*w^3)
    (line : n*lin k x y z + 3*152551*(z-x)=3*8727992*(y-x)) :
    n*w^3=3*other k x y z ∧ n*quad k x y z=rhs k x y z := by
  have lp : lin k x y z ≠ 0 := by fin_cases k <;> simp [lin] <;> omega
  have product : n*w^3=3*other k x y z := by
    apply mul_left_cancel₀ lp
    fin_cases k <;> dsimp [lin, other] at line ⊢ <;>
      linear_combination w^3*line - 3*((y-x)*hz-(z-x)*hy)
  refine ⟨product,?_⟩
  have wp : w^3≠0 := pow_ne_zero _ hw.ne'
  fin_cases k <;> simp [quad,rhs] <;> simp [lin,other] at product line
  · apply mul_left_cancel₀ wp
    linear_combination (x^2+x*z+z^2)*product + 3*(z-y)*(x+y+z)*hz
  · apply mul_left_cancel₀ wp
    linear_combination (x^2+x*y+y^2)*product + 3*(z-x)*(x+y+z)*hy
  · apply mul_left_cancel₀ wp
    linear_combination (x^2+x*y+y^2)*product + 3*(z-y)*(x+y+z)*hy
  · linear_combination x*line

private theorem lin_smul {F : Type*} [Field F] (k : Fin 4) (x y z t : F) :
    lin k (x*t) (y*t) (z*t) = lin k x y z*t := by
  fin_cases k <;> simp [lin] <;> ring

private theorem other_smul {F : Type*} [Field F] (k : Fin 4) (x y z t : F) :
    other k (x*t) (y*t) (z*t) = other k x y z*t^3 := by
  fin_cases k <;> simp [other] <;> ring

/-- At every prime other than three a labelled primitive scale-133 row passes
the affine cubic-product test or the test on the denominator-zero chart. -/
theorem row_chart {p w a b c n : ℕ} {k : Fin 4} (hp : p.Prime) (p3 : p≠3)
    (hw : 0<w) (ab : a<b) (bc : b<c) (cop : a.Coprime w)
    (hb : b^3=a^3+152551*w^3) (hc : c^3=a^3+8727992*w^3)
    (hl : n*RowThreeSplitLines.form a b c k + 3*152551*(c-a)=3*8727992*(b-a)) :
    Chart p k n := by
  let : Fact p.Prime := ⟨hp⟩
  have hy : (b:ℤ)^3=(a:ℤ)^3+152551*(w:ℤ)^3 := by exact_mod_cast hb
  have hz : (c:ℤ)^3=(a:ℤ)^3+8727992*(w:ℤ)^3 := by exact_mod_cast hc
  have mapform : (RowThreeSplitLines.form a b c k : ℤ)=lin k (a:ℤ) b c := by
    fin_cases k <;> simp [RowThreeSplitLines.form,lin, Int.natCast_sub ab.le,
      Int.natCast_sub bc.le,Int.natCast_sub (ab.trans bc).le]
  have line := congrArg (fun t : ℕ => (t:ℤ)) hl
  push_cast [Int.natCast_sub ab.le,Int.natCast_sub (ab.trans bc).le] at line
  rw [mapform] at line
  obtain ⟨product,reg⟩ := integer_laws (by exact_mod_cast hw) (Int.natCast_nonneg a)
    (by exact_mod_cast ab) (by exact_mod_cast bc) hy hz line
  let cast := Int.castRingHom (ZMod p)
  have ym : (b:ZMod p)^3=(a:ZMod p)^3+152551*(w:ZMod p)^3 := by
    simpa [cast] using congrArg cast hy
  have zm : (c:ZMod p)^3=(a:ZMod p)^3+8727992*(w:ZMod p)^3 := by
    simpa [cast] using congrArg cast hz
  have lm : (n:ZMod p)*lin k (a:ZMod p) b c + 3*152551*((c:ZMod p)-a)
      =3*8727992*((b:ZMod p)-a) := by
    fin_cases k <;> have m := congrArg cast line <;> norm_num [cast,lin] at m ⊢ <;> exact m
  have pm : (n:ZMod p)*(w:ZMod p)^3=3*other k (a:ZMod p) b c := by
    fin_cases k <;> simpa [cast,other] using congrArg cast product
  by_cases zw : (w:ZMod p)=0
  · have az : (a:ZMod p)≠0 := by
      intro za
      have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp za) ((ZMod.natCast_eq_zero_iff ..).mp zw)
      exact hp.not_dvd_one (cop.gcd_eq_one ▸ d)
    simp [zw] at ym zm
    refine Or.inr ⟨(b:ZMod p)*(a:ZMod p)⁻¹,(c:ZMod p)*(a:ZMod p)⁻¹,?_,?_,?_,?_⟩
    · rw [mul_pow,ym]; field_simp
    · rw [mul_pow,zm]; field_simp
    · rw [←mul_inv_cancel₀ az, lin_smul]
      field_simp
      linear_combination lm
    · intro oneb onec
      have eqb : (b:ZMod p)=a := by field_simp at oneb; exact oneb
      have eqc : (c:ZMod p)=a := by field_simp at onec; exact onec
      have rm : (n:ZMod p)*quad k (a:ZMod p) b c=rhs k (a:ZMod p) b c := by
        fin_cases k <;> have m := congrArg cast reg <;> norm_num [cast,quad,rhs] at m ⊢ <;> exact m
      rw [eqb,eqc] at rm
      have nr : (n:ZMod p)*(3*(a:ZMod p)^2)=0 := by
        fin_cases k <;> dsimp [quad,rhs] at rm <;> linear_combination rm
      have three : (3:ZMod p)≠0 := by
        intro z
        exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp z))
      exact (mul_eq_zero.mp nr).resolve_right (mul_ne_zero three (pow_ne_zero _ az))
  · refine Or.inl ⟨(a:ZMod p)*(w:ZMod p)⁻¹,(b:ZMod p)*(w:ZMod p)⁻¹,
      (c:ZMod p)*(w:ZMod p)⁻¹,?_,?_,?_⟩
    · rw [mul_pow,mul_pow,ym]; field_simp
    · rw [mul_pow,mul_pow,zm]; field_simp
    · rw [other_smul]; field_simp
      linear_combination pm

#print axioms row_chart

end OMA.SemiMagicCubes.RowThreeSplitReduction
