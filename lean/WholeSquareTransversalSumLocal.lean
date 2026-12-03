import WholeSquareTransversalSumIncidence
import SixGapSharpness

/-! Primitive local controls at a fixed normalized common sum, carrying an
arbitrary power of a private prime in a genuine integral root. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum

def offset (v : Cell) :=
  (![![0,14,10],![4,7,13],![20,3,1]] : Fin 3 → Fin 3 → ℕ) v.1 v.2
def K (B : ℕ) := 27*primorial B
def span (n k : ℕ) := k*(3*n^2+24*k*n+64*k^2)
def values (n k : ℕ) (v : Cell) := n^3+span n k*offset v
def total (n k : ℕ) := 3*(n+8*k)^3

theorem affine_values (n k : ℕ) :
    Common (values n k) (total n k) ∧ values n k (0,0)=n^3 ∧
    ∀ v, total n k-values n k v=2*n^3+span n k*(24-offset v) := by
  have shape : Common offset 24 := by unfold Common; decide
  have sum : total n k=3*n^3+24*span n k := by unfold total span; ring
  have bd : ∀ v, offset v≤24 := by decide
  refine ⟨⟨?_,?_⟩,by simp [values,offset],?_⟩
  · intro i
    simp only [values, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,shape.1,sum]
    ring
  · intro j
    simp only [values, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,shape.2,sum]
    ring
  · intro v
    have e := Nat.sub_add_cancel (bd v)
    have h := congrArg (span n k * ·) e
    unfold values
    rw [sum]
    simp only [Nat.mul_add] at h
    omega

theorem distinct_values {n k : ℕ} (kn : 0<k) : Function.Injective (values n k) := by
  have sp : 0<span n k := by unfold span; positivity
  have inj : Function.Injective offset := by unfold Function.Injective; decide
  intro i j eq
  exact inj (Nat.eq_of_mul_eq_mul_left sp (Nat.add_left_cancel eq))

private theorem inert_cube {p u : ℕ} [pr : Fact p.Prime] (pp : 24<p) (inert : p%3=2)
    (unit : ¬p∣u) : ∃ a : ℤ_[p], a^3=(u:ℤ_[p]) := by
  let t : ZMod p := u
  have tn : t≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr unit
  let e := (2*p-1)/3
  have he : e*3=(p-1)*2+1 := by dsimp [e]; omega
  let w := t^e
  have root : w^3=t := by
    dsimp [w]; rw [←pow_mul,he,pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one tn]; simp
  have wn : w≠0 := pow_ne_zero _ tn
  have nu : (3:ZMod p)≠0 := by
    apply (show ((3:ℕ):ZMod p)≠0 from (ZMod.natCast_eq_zero_iff _ _).not.mpr
      fun d => (by omega : ¬p≤3) (Nat.le_of_dvd (by decide) d))
  obtain ⟨x,hx⟩ := SixGapSharpness.cube_of_mod_p (p:=p) (u:=(u:ℤ)) (a:=(w.val:ℤ))
    (by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).not.mp
      simpa using mul_ne_zero nu (pow_ne_zero 2 wn))
    (by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simpa [t] using sub_eq_zero.mpr root)
  exact ⟨x,by simpa using hx⟩

private theorem k_unit {p B : ℕ} (hp : p.Prime) (pB : B<p) (big : 27<p) : ¬p∣K B := by
  intro h
  rcases hp.dvd_mul.mp h with u|u
  · have := Nat.le_of_dvd (by decide : 0<27) u; omega
  · exact (Nat.not_le_of_lt pB) (hp.dvd_primorial_iff.mp u)

theorem private_control {p B e : ℕ} [pr : Fact p.Prime] (pB : B<p) (big : 27<p)
    (inert : p%3=2) (ep : 0<e) :
    let n := p^e
    let k := K B
    (∀ v, v≠(0,0) → ¬p∣values n k v) ∧ ¬p∣total n k ∧
    (∀ v, ¬p∣total n k-values n k v) ∧
    (∀ v, ∃ x : ℤ_[p], x^3=(values n k v : ℤ_[p])) ∧
    (∀ t, t.Prime → (∀ v, t∣values n k v) → False) := by
  let n := p^e
  let k := K B
  have np : p∣n := dvd_pow_self p ep.ne'
  have nz : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr np
  have kn : (k:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (k_unit pr.out pB big)
  have noSmall {t : ℕ} (lo : 0<t) (hi : t<p) : (t:ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr fun h => hi.not_ge (Nat.le_of_dvd lo h)
  have two : (2:ZMod p)≠0 := noSmall (t:=2) (by decide) (by omega)
  have sixty : (64:ZMod p)≠0 := by
    rw [show (64:ZMod p)=2^6 by norm_num]; exact pow_ne_zero _ two
  have sn : (span n k:ZMod p)≠0 := by
    unfold span; push_cast; simp [nz,kn,sixty]
  have bd : ∀ v : Cell, offset v<24 ∧ (v≠(0,0) → 0<offset v) := by decide
  have priv (v : Cell) (v0 : v≠(0,0)) : ¬p∣values n k v := by
    apply (ZMod.natCast_eq_zero_iff _ p).not.mp
    unfold values
    push_cast
    simp [nz,sn,noSmall ((bd v).2 v0) ((bd v).1.trans (by omega))]
  have ts : total n k=3*n^3+24*span n k := by unfold total span; ring
  refine ⟨priv,?_,?_,?_,?_⟩
  · apply (ZMod.natCast_eq_zero_iff _ p).not.mp
    have unit24 : (24:ZMod p)≠0 := noSmall (t:=24) (by decide) (by omega)
    rw [ts]; push_cast; simp [nz,sn,unit24]
  · intro v
    rw [(affine_values n k).2.2]
    apply (ZMod.natCast_eq_zero_iff _ p).not.mp
    push_cast
    have num := noSmall (t:=24-offset v) (by have := (bd v).1; omega) (by omega)
    simp [nz,sn,num]
  · intro v
    by_cases v0 : v=(0,0)
    · rw [v0,(affine_values n k).2.1]; exact ⟨n,by push_cast; rfl⟩
    · exact inert_cube (by omega) inert (priv v v0)
  · intro t pt all
    have hit := all (0,0)
    rw [(affine_values n k).2.1] at hit
    have eq := (Nat.prime_dvd_prime_iff_eq pt pr.out).mp
      (pt.dvd_of_dvd_pow (n:=e) (pt.dvd_of_dvd_pow (n:=3) hit))
    exact priv (1,1) (by decide) (eq ▸ all (1,1))

theorem prescribed_places {p B e q : ℕ} (pp : p.Prime) (pB : B<p) [pr : Fact q.Prime] (qb : q≤B) :
    ∀ v, ∃ x : ℤ_[q], x^3=(values (p^e) (K B) v : ℤ_[q]) := by
  intro v
  let n := p^e
  let k := K B
  have nq : ¬q∣n := fun h => (by omega : q≠p) ((Nat.prime_dvd_prime_iff_eq pr.out pp).mp
    (pr.out.dvd_of_dvd_pow h))
  have gap (d : ℕ) (dk : d∣k) : (d:ℤ) ∣ (n:ℤ)^3-(values n k v:ℤ) := by
    have h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dk (3*n^2+24*k*n+64*k^2)) (offset v)
    unfold values span
    push_cast
    simpa using dvd_neg.mpr (by exact_mod_cast h :
      (d:ℤ) ∣ (k:ℤ)*(3*(n:ℤ)^2+24*(k:ℤ)*n+64*(k:ℤ)^2)*(offset v:ℤ))
  by_cases eq : q=3
  · subst q
    obtain ⟨x,hx⟩ := SixGapSharpness.cube_of_mod_27 (u:=(values n k v:ℤ)) (a:=(n:ℤ))
      (by exact_mod_cast nq) (gap 27 (dvd_mul_right _ _))
    exact ⟨x,by simpa using hx⟩
  · have q3 : ¬q∣3 := fun h => eq ((Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_three).mp h)
    have dq := dvd_mul_of_dvd_right (pr.out.dvd_primorial_iff.mpr qb) 27
    obtain ⟨x,hx⟩ := SixGapSharpness.cube_of_mod_p (p:=q) (u:=(values n k v:ℤ)) (a:=(n:ℤ))
      (by exact_mod_cast (show ¬ q∣3*n^2 from fun h =>
        (pr.out.dvd_mul.mp h).elim q3 (fun h => nq (pr.out.dvd_of_dvd_pow h)))) (gap q dq)
    exact ⟨x,by simpa using hx⟩

theorem fresh_prime (B : ℕ) : ∃ p, p.Prime ∧ B<p ∧ 27<p ∧ p%3=2 := by
  obtain ⟨p,h,pp,r⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 27)
    (q:=3) (a:=2) (by decide) (by decide)
  refine ⟨p,pp,by omega,by omega,?_⟩
  simpa [Nat.ModEq] using r

/-- The projective rescaling puts the six triples on the fixed surface of sum 3. -/
theorem normalized {n k : ℕ} (p : 0<n) :
    let L : ℚ := (n:ℚ)+8*k
    Common (fun v => (values n k v:ℚ)/L^3) 3 ∧
    (values n k (0,0):ℚ)/L^3=((n:ℚ)/L)^3 := by
  let L : ℚ := (n:ℚ)+8*k
  have L0 : L≠0 := by dsimp [L]; positivity
  have s (f : Fin 3 → ℕ) (h : ∑ i, f i=total n k) : (∑ i, (f i:ℚ)/L^3)=3 := by
    rw [←Finset.sum_div]
    have eq : (∑ i, (f i:ℚ))=(total n k:ℚ) := by exact_mod_cast h
    rw [eq]; unfold total; push_cast
    change 3*L^3/L^3=3
    field_simp
  exact ⟨⟨fun i => s _ ((affine_values n k).1.1 i),fun j => s _ ((affine_values n k).1.2 j)⟩,
    by rw [(affine_values n k).2.1,div_pow]; push_cast; rfl⟩

/-- A missing integer root is visible between consecutive cubes for every
sufficiently large parameter in this family. -/
theorem missing_root {n k : ℕ} (kp : 0<k) (kn : k≤n) (big : 28*k^2<n) :
    (n+k)^3<values n k (2,2) ∧ values n k (2,2)<(n+k+1)^3 := by
  change _<n^3+span n k*1 ∧ n^3+span n k*1<_
  unfold span
  have kb : k^3≤k^2*n := by
    simpa only [pow_succ k 2] using Nat.mul_le_mul_left (k^2) kn
  have nn : 28*k^2*n<n^2 := by
    simpa only [pow_two n] using Nat.mul_lt_mul_of_pos_right big (lt_of_lt_of_le kp kn)
  constructor
  · nlinarith only [show 0<k^3 by positivity]
  · nlinarith only [kb,nn]

/-- A new prime detects the missing rational lift even as the preassigned set grows. -/
theorem escaping_prime {p B e : ℕ} [pr : Fact p.Prime] (pB : B<p) (bigp : 27<p) (inert : p%3=2)
    (ep : 0<e) (kn : K B≤p^e) (large : 28*(K B)^2<p^e) :
    let Y := values (p^e) (K B) (2,2)
    ∃ q, q.Prime ∧ B<q ∧ q≠p ∧ ¬3∣Y.factorization q := by
  let Y := values (p^e) (K B) (2,2)
  have kp : 0<K B := by unfold K; exact Nat.mul_pos (by decide) (primorial_pos _)
  have ⟨lo,hi⟩ := missing_root kp kn large
  have Y0 : Y≠0 := (lt_of_le_of_lt (Nat.zero_le _) lo).ne'
  have ex : ∃ q∈Y.primeFactors, ¬3∣Y.factorization q := by
    by_contra! h
    let r := ∏ q∈Y.primeFactors, q^(Y.factorization q/3)
    have c : r^3=Y := by
      calc r^3 = ∏ q∈Y.primeFactors, (q^(Y.factorization q/3))^3 := by rw [Finset.prod_pow]
           _ = ∏ q∈Y.primeFactors, q^(Y.factorization q) := by
             apply Finset.prod_congr rfl
             intro q hq
             rw [←pow_mul,Nat.div_mul_cancel (h q hq)]
           _ = Y := (Nat.prod_primeFactors_pow_factorization Y0).symm
    have hi' : r<p^e+K B+1 := by
      apply lt_of_not_ge
      exact fun he => hi.not_ge ((Nat.pow_le_pow_left he 3).trans c.le)
    have lo' : p^e+K B<r := by
      apply lt_of_not_ge
      exact fun he => lo.not_ge (c.ge.trans (Nat.pow_le_pow_left he 3))
    omega
  obtain ⟨q,hq,bad⟩ := ex
  have pp := Nat.prime_of_mem_primeFactors hq
  have hit := Nat.dvd_of_mem_primeFactors hq
  have neq : q≠p := by
    intro h
    subst q
    exact (private_control pB bigp inert ep).1 (2,2) (by decide) hit
  have qb : B<q := by
    by_contra! small
    let _ : Fact q.Prime := ⟨pp⟩
    have knz := (ZMod.natCast_eq_zero_iff _ q).mpr
      (show q∣K B from dvd_mul_of_dvd_right (pp.dvd_primorial_iff.mpr small) 27)
    have un := (ZMod.natCast_eq_zero_iff _ q).not.mpr
      (show ¬q∣p from fun d => neq ((Nat.prime_dvd_prime_iff_eq pp pr.out).mp d))
    have no := (ZMod.natCast_eq_zero_iff _ q).mpr hit
    dsimp [Y,values,span] at no
    push_cast at no
    simp [knz,un] at no
  exact ⟨q,pp,qb,neq,bad⟩

#print axioms escaping_prime
#print axioms normalized
#print axioms missing_root
#print axioms affine_values
#print axioms distinct_values
#print axioms private_control
#print axioms prescribed_places
#print axioms fresh_prime

end OMA.SemiMagicCubes.WholeSquareTransversalSum
