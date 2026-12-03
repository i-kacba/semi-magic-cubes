import WholeSquareRungeHeight
import RootDeterminantDivisibility

/-! Local phase incidences and the four integral Runge functions. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge

private theorem val_dvd {a b : ℤ} (ap : 0<a) (bp : 0<b)
    (test : ∀ p : ℕ,p.Prime → padicValInt p a ≤ padicValInt p b) : a∣b := by
  lift a to ℕ using ap.le
  lift b to ℕ using bp.le
  apply Int.natCast_dvd_natCast.mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p l hp hl
  have : Fact p.Prime := ⟨hp⟩
  have v := ((padicValInt_dvd_iff (p:=p) l (a:ℤ)).mp (by exact_mod_cast hl)).resolve_left ap.ne'
  exact_mod_cast (padicValInt_dvd_iff (p:=p) l (b:ℤ)).mpr (Or.inr (v.trans (test p hp)))

private def quad (x y : ℤ) := y^2+y*x+x^2
private theorem quad_pos {x y : ℤ} (xp : 0<x) (yp : 0<y) : 0<quad x y := by unfold quad;positivity

private theorem quad_val {p : ℕ} [hp : Fact p.Prime] {x y : ℤ}
    (unit : ¬(p:ℤ)∣x) (eq : (p:ℤ)∣y-x) : padicValInt p (quad x y)=if p=3 then 1 else 0 := by
  obtain ⟨k,hk⟩ := eq
  have yy : y=x+p*k := by linarith
  by_cases h : p=3
  · subst p
    have ux : ¬(3:ℤ)∣x^2+3*x*k+3*k^2 := by
      intro hx
      have hh : (3:ℤ)∣x^2 := by
        have div := dvd_sub hx (dvd_mul_right (3:ℤ) (x*k+k^2))
        rwa [show x^2+3*x*k+3*k^2-3*(x*k+k^2)=x^2 by ring] at div
      exact unit (Int.prime_three.dvd_of_dvd_pow hh)
    have pos : x^2+3*x*k+3*k^2≠0 := by intro h; exact ux (h ▸ dvd_zero _)
    rw [if_pos rfl,show quad x y=3*(x^2+3*x*k+3*k^2) by rw [yy];unfold quad;push_cast;ring]
    rw [padicValInt.mul (by decide) pos,padicValInt.eq_zero_of_not_dvd ux,add_zero]
    exact padicValInt_self
  · rw [if_neg h]
    apply padicValInt.eq_zero_of_not_dvd
    intro hd
    have f : quad x y=3*x^2+p*(3*x*k+p*k^2) := by rw [yy];unfold quad;ring
    rw [f] at hd
    have dvd : (p:ℤ)∣3*x^2 := by
      have div := dvd_sub hd (dvd_mul_right (p:ℤ) (3*x*k+p*k^2))
      simpa only [add_sub_cancel_right] using div
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp dvd with h3|hx
    · have h3' : p∣3 := by exact_mod_cast h3
      exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h3')
    · exact unit ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hx)

/-- If every denominator prime matching the first pair also matches the
second, the reduced first root difference divides the corresponding cube gap. -/
private theorem edge {a b g d A B x y u v : ℤ} (ap : 0<a) (bp : 0<b) (gp : 0<g)
    (dp : 0<d) (Ap : 0<A) (Bp : 0<B) (xp : 0<x) (yp : 0<y) (up : 0<u) (vp : 0<v)
    (cop : IsCoprime a b) (ua : IsCoprime x d) (ub : IsCoprime u d)
    (da : y-x=g*a) (db : v-u=g*b) (ha : y^3-x^3=A*d^3) (hb : v^3-u^3=B*d^3)
    (miss : ∀ p : ℕ,p.Prime → (p:ℤ)∣d → (p:ℤ)∣y-x → (p:ℤ)∣v-u) : a∣A := by
  apply val_dvd ap Ap
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have prime := Nat.prime_iff_prime_int.mp hp
  by_cases pa : (p:ℤ)∣a
  · have vb0 : padicValInt p b=0 := padicValInt.eq_zero_of_not_dvd
      (fun pb => prime.not_isUnit (cop.isUnit_of_dvd' pa pb))
    have f (i j k T : ℤ) (ip : 0 < i) (jp : 0<j) (kp : 0<k) (Tp : 0<T)
        (eq : j-i=g*k) (h : j^3-i^3=T*d^3) :
        padicValInt p g+padicValInt p k+padicValInt p (quad i j)=padicValInt p T+padicValInt p (d^3) := by
      have f0 : g*k*quad i j=T*d^3 := by rw [←eq];unfold quad;linear_combination h
      simpa only [padicValInt.mul (mul_ne_zero gp.ne' kp.ne') (quad_pos ip jp).ne',
        padicValInt.mul gp.ne' kp.ne',padicValInt.mul Tp.ne' (pow_ne_zero 3 dp.ne')] using congrArg (padicValInt p) f0
    have fa := f x y a A xp yp ap Ap da ha
    by_cases pd : (p:ℤ)∣d
    · have pn : (p:ℤ)∣y-x := da ▸ dvd_mul_of_dvd_right pa g
      have pm := miss p hp pd pn
      have va := quad_val (fun px => prime.not_isUnit (ua.isUnit_of_dvd' px pd)) pn
      have vb := quad_val (fun pu => prime.not_isUnit (ub.isUnit_of_dvd' pu pd)) pm
      have fb := f u v b B up vp bp Bp db hb
      omega
    · have vd : padicValInt p (d^3)=0 := padicValInt.eq_zero_of_not_dvd (fun h => pd (prime.dvd_of_dvd_pow h))
      omega
  · simp [padicValInt.eq_zero_of_not_dvd pa]

def PhaseMissing (x y z d : ℤ) : Prop :=
  (∀ p : ℕ,p.Prime → (p:ℤ)∣d → (p:ℤ)∣y-x → (p:ℤ)∣z-x) ∨
  (∀ p : ℕ,p.Prime → (p:ℤ)∣d → (p:ℤ)∣z-x → (p:ℤ)∣y-x) ∨
  (∀ p : ℕ,p.Prime → (p:ℤ)∣d → (p:ℤ)∣z-y → (p:ℤ)∣z-x) ∨
  (∀ p : ℕ,p.Prime → (p:ℤ)∣d → (p:ℤ)∣y-x ∨ (p:ℤ)∣z-x ∨ (p:ℤ)∣z-y)

private theorem all_distinct_missing (t : Data) (xu : IsCoprime t.x t.d) (yu : IsCoprime t.y t.d)
    (h : ∀ p : ℕ,p.Prime → (p:ℤ)∣t.d → (p:ℤ)∣t.y-t.x ∨ (p:ℤ)∣t.z-t.x ∨ (p:ℤ)∣t.z-t.y) : t.c=1 := by
  have yp := t.xp.trans t.xy
  have zp := yp.trans t.yz
  have ab := sizes t
  have cb : t.z^3-t.y^3=(t.B-t.A)*t.d^3 := by linear_combination t.b-t.a
  have d1 := sub_pos.mpr t.xy
  have d2 := sub_pos.mpr (t.xy.trans t.yz)
  have d3 := sub_pos.mpr t.yz
  have div : t.d^3∣(t.y-t.x)*(t.z-t.x)*(t.z-t.y) := by
    apply val_dvd (pow_pos t.dp 3) (mul_pos (mul_pos d1 d2) d3)
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have pr := Nat.prime_iff_prime_int.mp hp
    rw [padicValInt.mul (mul_pos d1 d2).ne' d3.ne',padicValInt.mul d1.ne' d2.ne']
    by_cases pd : (p:ℤ)∣t.d
    · have f {i j T : ℤ} (ip : 0 < i) (jp : 0<j) (ij : i < j) (Tp : 0<T)
          (unit : IsCoprime i t.d) (hit : (p:ℤ)∣j-i) (he : j^3-i^3=T*t.d^3) :
          padicValInt p (t.d^3) ≤ padicValInt p (j-i) + (if p=3 then 1 else 0) := by
        have eq : (j-i)*quad i j=T*t.d^3 := by unfold quad;linear_combination he
        have v := congrArg (padicValInt p) eq
        rw [padicValInt.mul (sub_pos.mpr ij).ne' (quad_pos ip jp).ne',padicValInt.mul Tp.ne' (pow_ne_zero _ t.dp.ne'),
          quad_val (fun pi => pr.not_isUnit (unit.isUnit_of_dvd' pi pd)) hit] at v
        omega
      have three {i j T : ℤ} (ij : i < j) (he : j^3-i^3=T*t.d^3) : (if p=3 then 1 else 0) ≤ padicValInt p (j-i) := by
        split_ifs with h3
        · subst p
          have hd : (3:ℤ)∣j^3-i^3 := he ▸ dvd_mul_of_dvd_right (dvd_pow pd (by decide)) _
          have di : (3:ℤ)∣j-i := by
            have div := dvd_add (dvd_sub hd (RootDeterminant.three_dvd_cube_sub j)) (RootDeterminant.three_dvd_cube_sub i)
            rwa [show j^3-i^3-(j^3-j)+(i^3-i)=j-i by ring] at div
          rcases (padicValInt_dvd_iff (p:=3) 1 (j-i)).mp (by simpa using di) with zero|ok
          · exact ((sub_pos.mpr ij).ne' zero).elim
          · exact ok
        · exact Nat.zero_le _
      rcases h p hp pd with h1|h2|h3
      · have val := f t.xp yp t.xy ab.1 xu h1 t.a
        have other := three (t.xy.trans t.yz) t.b
        omega
      · have val := f t.xp zp (t.xy.trans t.yz) (ab.1.trans ab.2.1) xu h2 t.b
        have other := three t.xy t.a
        omega
      · have val := f yp zp t.yz (sub_pos.mpr ab.2.1) yu h3 cb
        have other := three t.xy t.a
        omega
    · rw [padicValInt.eq_zero_of_not_dvd (fun h => pd (pr.dvd_of_dvd_pow h))]
      exact Nat.zero_le _
  obtain ⟨w,hw⟩ := div
  have eq : t.e=t.c*w := by
    apply mul_right_cancel₀ (pow_ne_zero 3 t.dp.ne')
    rw [←t.v,hw];ring
  have unit := t.frac.isUnit_of_dvd' (show t.c∣t.e from ⟨w,eq⟩) (dvd_refl _)
  rcases Int.isUnit_iff.mp unit with h|h
  · exact h
  · have := t.cp;omega

theorem phase_divisors (t : Data) (xu : IsCoprime t.x t.d) (yu : IsCoprime t.y t.d)
    (miss : PhaseMissing t.x t.y t.z t.d) :
    t.m∣t.A ∨ t.n∣t.B ∨ (t.n-t.m)∣t.B-t.A ∨ t.c=1 := by
  have ab := sizes t
  have yp := t.xp.trans t.xy
  have zp := yp.trans t.yz
  have cb : t.z^3-t.y^3=(t.B-t.A)*t.d^3 := by linear_combination t.b-t.a
  rcases miss with h|h|h|h
  · exact Or.inl (edge t.mp (t.mp.trans t.mn) t.gp t.dp ab.1 (ab.1.trans ab.2.1) t.xp yp t.xp zp
      t.cop xu xu t.u t.w t.a t.b h)
  · exact Or.inr (Or.inl (edge (t.mp.trans t.mn) t.mp t.gp t.dp (ab.1.trans ab.2.1) ab.1 t.xp zp t.xp yp
      t.cop.symm xu xu t.w t.u t.b t.a h))
  · have cop : IsCoprime (t.n-t.m) t.n := by
      obtain ⟨u,v,hv⟩ := t.cop;exact ⟨-u,v+u,by linear_combination hv⟩
    exact Or.inr (Or.inr (Or.inl (edge (sub_pos.mpr t.mn) (t.mp.trans t.mn) t.gp t.dp
      (sub_pos.mpr ab.2.1) (ab.1.trans ab.2.1) yp zp t.xp zp cop yu xu (differences t) t.w cb t.b h)))
  · exact Or.inr (Or.inr (Or.inr (all_distinct_missing t xu yu h)))

#print axioms phase_divisors
end OMA.SemiMagicCubes.WholeSquareRunge
