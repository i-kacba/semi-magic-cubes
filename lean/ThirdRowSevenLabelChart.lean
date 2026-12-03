import RowThreeSplitCharts
import RowLabelDenominatorsIntegral

/-! The chart step for a rational row label. At a prime `p ≠ 3` not dividing the
reduced denominator `d` of a label `n/d` of a primitive scale-133 row, the residue
`n/d mod p` satisfies `RowThreeSplitCharts.Chart`. This includes the chart at infinity,
where `p` divides the root denominator, and its all-equal point, where the label
vanishes modulo `p`. -/

namespace OMA.SemiMagicCubes.ThirdRowSevenLabel

open RowThreeSplitCharts RowLabelDenominators RowThreeSplitFiniteness

private def quad {R : Type*} [CommRing R] (k : Fin 4) (x y z : R) : R :=
  ![x^2+x*z+z^2, x^2+x*y+y^2, x^2+x*y+y^2, x*(x+y+z)] k

private def rhs {R : Type*} [CommRing R] (k : Fin 4) (x y z : R) : R :=
  ![3*8727992*(z-y)*(x+y+z), 3*152551*(z-x)*(x+y+z),
    3*152551*(z-y)*(x+y+z), 3*(8727992*(y-x)-152551*(z-x))*x] k

private theorem laws {w x y z n d : ℤ} {k : Fin 4}
    (hw : 0<w) (hx : 0≤x) (xy : x<y) (yz : y<z)
    (hy : y^3=x^3+152551*w^3) (hz : z^3=x^3+8727992*w^3)
    (line : n*lin k x y z + d*(3*152551*(z-x)) = d*(3*8727992*(y-x))) :
    n*w^3=3*d*other k x y z ∧ n*quad k x y z=d*rhs k x y z := by
  have lp : lin k x y z ≠ 0 := by fin_cases k <;> simp [lin] <;> omega
  have product : n*w^3=3*d*other k x y z := by
    apply mul_left_cancel₀ lp
    fin_cases k <;> dsimp [lin, other] at line ⊢ <;>
      linear_combination w^3*line - 3*d*((y-x)*hz-(z-x)*hy)
  refine ⟨product,?_⟩
  have wp : w^3≠0 := pow_ne_zero _ hw.ne'
  fin_cases k <;> dsimp [quad,rhs,lin,other] at product line ⊢
  · apply mul_left_cancel₀ wp
    linear_combination (x^2+x*z+z^2)*product + 3*d*(z-y)*(x+y+z)*hz
  · apply mul_left_cancel₀ wp
    linear_combination (x^2+x*y+y^2)*product + 3*d*(z-x)*(x+y+z)*hy
  · apply mul_left_cancel₀ wp
    linear_combination (x^2+x*y+y^2)*product + 3*d*(z-y)*(x+y+z)*hy
  · linear_combination x*line

private theorem lin_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 4)
    (x y z : R) : f (lin k x y z) = lin k (f x) (f y) (f z) := by
  fin_cases k <;> simp [lin]

private theorem other_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 4)
    (x y z : R) : f (other k x y z) = other k (f x) (f y) (f z) := by
  fin_cases k <;> simp [other]

private theorem quad_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 4)
    (x y z : R) : f (quad k x y z) = quad k (f x) (f y) (f z) := by
  fin_cases k <;> simp [quad]

private theorem rhs_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 4)
    (x y z : R) : f (rhs k x y z) = rhs k (f x) (f y) (f z) := by
  fin_cases k <;> simp [rhs, map_ofNat]

private theorem lin_smul {F : Type*} [Field F] (k : Fin 4) (x y z t : F) :
    lin k (x*t) (y*t) (z*t) = lin k x y z*t := by
  fin_cases k <;> simp [lin] <;> ring

private theorem other_smul {F : Type*} [Field F] (k : Fin 4) (x y z t : F) :
    other k (x*t) (y*t) (z*t) = other k x y z*t^3 := by
  fin_cases k <;> simp [other] <;> ring

/-- The chart step for an integral line law with a denominator `d` prime to `p`:
`n * L_k + d·3H(c-a) = d·3K(b-a)` gives `Chart p k m` whenever `m·d ≡ n (mod p)`. -/
theorem chart_of_line {p w a b c n d m : ℕ} {k : Fin 4} (hp : p.Prime) (p3 : p≠3)
    (hd : (d : ZMod p) ≠ 0) (hw : 0<w) (ab : a<b) (bc : b<c) (cop : a.Coprime w)
    (hb : b^3=a^3+152551*w^3) (hc : c^3=a^3+8727992*w^3)
    (line : (n:ℤ)*lin k (a:ℤ) b c + d*(3*152551*((c:ℤ)-a)) = d*(3*8727992*((b:ℤ)-a)))
    (hm : (m : ZMod p) * d = n) : Chart p k m := by
  let : Fact p.Prime := ⟨hp⟩
  have hy : (b:ℤ)^3=(a:ℤ)^3+152551*(w:ℤ)^3 := by exact_mod_cast hb
  have hz : (c:ℤ)^3=(a:ℤ)^3+8727992*(w:ℤ)^3 := by exact_mod_cast hc
  obtain ⟨product,reg⟩ := laws (by exact_mod_cast hw) (Int.natCast_nonneg a)
    (by exact_mod_cast ab) (by exact_mod_cast bc) hy hz line
  let cast := Int.castRingHom (ZMod p)
  have ym : (b:ZMod p)^3=(a:ZMod p)^3+152551*(w:ZMod p)^3 := by
    have e := congrArg cast hy
    simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat] at e
    linear_combination e
  have zm : (c:ZMod p)^3=(a:ZMod p)^3+8727992*(w:ZMod p)^3 := by
    have e := congrArg cast hz
    simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat] at e
    linear_combination e
  have ln : (n:ZMod p)*lin k (a:ZMod p) b c + d*(3*152551*((c:ZMod p)-a))
      = d*(3*8727992*((b:ZMod p)-a)) := by
    have e := congrArg cast line
    simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, lin_map] at e
    linear_combination e
  have pn : (n:ZMod p)*(w:ZMod p)^3=3*d*other k (a:ZMod p) b c := by
    have e := congrArg cast product
    simp only [map_mul, map_pow, map_natCast, map_ofNat, other_map] at e
    linear_combination e
  have rn : (n:ZMod p)*quad k (a:ZMod p) b c=d*rhs k (a:ZMod p) b c := by
    have e := congrArg cast reg
    simp only [map_mul, map_natCast, quad_map, rhs_map] at e
    linear_combination e
  rw [← hm] at ln pn rn
  have lm : (m:ZMod p)*lin k (a:ZMod p) b c + 3*152551*((c:ZMod p)-a)
      = 3*8727992*((b:ZMod p)-a) := by
    apply mul_left_cancel₀ hd
    linear_combination ln
  have pm : (m:ZMod p)*(w:ZMod p)^3=3*other k (a:ZMod p) b c := by
    apply mul_left_cancel₀ hd
    linear_combination pn
  have rm : (m:ZMod p)*quad k (a:ZMod p) b c=rhs k (a:ZMod p) b c := by
    apply mul_left_cancel₀ hd
    linear_combination rn
  by_cases zw : (w:ZMod p)=0
  · have az : (a:ZMod p)≠0 := by
      intro za
      have dv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp za) ((ZMod.natCast_eq_zero_iff ..).mp zw)
      exact hp.not_dvd_one (cop.gcd_eq_one ▸ dv)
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
      rw [eqb,eqc] at rm
      have nr : (m:ZMod p)*(3*(a:ZMod p)^2)=0 := by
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

private theorem lin_cast (k : Fin 4) (a b c : ℕ) :
    ((lin k (a:ℤ) b c : ℤ) : ℚ) = rowForm k a b c := by
  fin_cases k <;> simp [lin, rowForm]

private theorem chart_of_value (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (k : Fin 4)
    {p m n d : ℕ} (hp : p.Prime) (p3 : p≠3) (hd : (d : ZMod p) ≠ 0)
    (nx : (n : ℚ) = r.label k * d) (hm : (m : ZMod p) * d = n) : Chart p k m := by
  have law := r.label_line k
  rw [hH, hK] at law
  push_cast at law
  have q : (((n:ℤ)*lin k (r.a:ℤ) r.b r.c + (d:ℤ)*(3*152551*((r.c:ℤ)-r.a)) : ℤ) : ℚ)
      = (((d:ℤ)*(3*8727992*((r.b:ℤ)-r.a)) : ℤ) : ℚ) := by
    push_cast
    rw [lin_cast, nx]
    linear_combination (d:ℚ)*law
  have hb := r.hb
  have hc := r.hc
  rw [hH] at hb
  rw [hK] at hc
  exact chart_of_line hp p3 hd r.hw r.ab r.bc r.cop hb hc (Int.cast_injective q) hm

/-- The rational-label chart step. At a prime `p ≠ 3` not dividing the reduced
denominator `d` of the label `n/d` of form `k`, `Chart p k m` holds for every `m`
with `m·d ≡ n (mod p)`. -/
theorem chart_of_label (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (k : Fin 4)
    {p m : ℕ} (hp : p.Prime) (p3 : p≠3) (hd : ((r.label k).den : ZMod p) ≠ 0)
    (hm : (m : ZMod p) * (r.label k).den = (r.label k).num.natAbs) : Chart p k m := by
  have xp : 0 < r.label k := r.label_pos k
  have nx : (((r.label k).num.natAbs : ℕ) : ℚ) = r.label k * (r.label k).den := by
    have j := Int.natAbs_of_nonneg (Rat.num_pos.mpr xp).le
    exact (Int.cast_natCast _).symm.trans
      ((congrArg (fun u : ℤ => (u:ℚ)) j).trans (r.label k).mul_den_eq_num.symm)
  exact chart_of_value r hH hK k hp p3 hd nx hm

#print axioms chart_of_line
#print axioms chart_of_label

end OMA.SemiMagicCubes.ThirdRowSevenLabel
