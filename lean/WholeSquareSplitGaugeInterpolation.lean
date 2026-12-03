import ThreeGapDeterminant

/-! Interpolation when the additive cube coordinates are given to finite precision. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitGauge

open ResearchClaims CompatibleGap Polynomial

private noncomputable abbrev Bi := Polynomial (Polynomial ℤ)
private noncomputable abbrev con (z : ℤ) : Bi := C (C z)
private noncomputable abbrev ev (x y : ℤ) : Bi →+* ℤ :=
  (evalRingHom y).comp (evalRingHom (C x))
private noncomputable abbrev red (p : ℕ) (x y : ℤ) := (Int.castRingHom (ZMod p)).comp (ev x y)

private theorem indicator {p : ℕ} [hp : Fact p.Prime] (x t : ZMod p) :
    1-(x-t)^(p-1) = if x=t then 1 else 0 := by
  split_ifs with h
  · rw [h,sub_self,zero_pow (by have := hp.out.two_le; omega),sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h),sub_self]

private theorem seed {p : ℕ} [Fact p.Prime] (a b : Fin 3 → ℤ) (g : Grid ℤ)
    (compatible : ∀ i j k l, (a i : ZMod p)=(a k : ZMod p) →
      (b j : ZMod p)=(b l : ZMod p) → (g i j : ZMod p)=(g k l : ZMod p)) :
    ∃ P : Bi, ∀ i j, red p (a i) (b j) P=(g i j : ZMod p) := by
  classical
  let node (u v : ZMod p) (z : Fin 3 × Fin 3) : Prop :=
    (a z.1 : ZMod p)=u ∧ (b z.2 : ZMod p)=v
  let value (u v : ZMod p) : ℤ :=
    if h : ∃ z, node u v z then g h.choose.1 h.choose.2 else 0
  have val (i j : Fin 3) : (value (a i) (b j) : ZMod p)=(g i j : ZMod p) := by
    have h : ∃ z, node (a i) (b j) z := ⟨(i,j),rfl,rfl⟩
    simp only [value,dif_pos h]
    exact compatible _ _ _ _ h.choose_spec.1 h.choose_spec.2
  let I (X₀ : Bi) (u : ZMod p) := 1-(X₀-con u.val)^(p-1)
  have rc (x y z : ℤ) : red p x y (con z)=(z : ZMod p) := by simp [red,ev,con]
  have rx (x y : ℤ) : red p x y X=(x : ZMod p) := by simp [red,ev]
  have ry (x y : ℤ) : red p x y (C X)=(y : ZMod p) := by simp [red,ev]
  have ix (x y : ℤ) (u : ZMod p) : red p x y (I X u)=if (x : ZMod p)=u then 1 else 0 := by
    simp only [I,map_sub,map_one,map_pow,rx,rc,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact indicator _ _
  have iy (x y : ℤ) (u : ZMod p) : red p x y (I (C X) u)=if (y : ZMod p)=u then 1 else 0 := by
    simp only [I,map_sub,map_one,map_pow,ry,rc,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact indicator _ _
  refine ⟨∑ u : ZMod p, ∑ v : ZMod p, con (value u v)*I X u*I (C X) v, fun i j => ?_⟩
  simp only [map_sum,map_mul,ix,iy]
  simpa [mul_ite,ite_mul,red,ev,con] using val i j

private theorem improve {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    {x y : ℤ} (hx : ¬ (p : ℤ) ∣ x) {n : ℕ} (h : (p : ℤ)^(n+1) ∣ x-y) :
    (p : ℤ)^(n+2) ∣ x-(y+(x^3-y^3)*(3*y^2)^(p-2)) := by
  have same : (x : ZMod p)=(y : ZMod p) :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
      ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans h)).symm
  have ux : (x : ZMod p) ≠ 0 := fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    have pd : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hz)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp pd)
  have zero : (p : ℤ) ∣ 1-(x^2+x*y+y^2)*(3*y^2)^(p-2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [← same,show (x : ZMod p)^2+x*x+x^2=3*x^2 by ring,
      ← pow_succ',show p-2+1=p-1 by have := hp.out.two_le; omega,
      ZMod.pow_card_sub_one_eq_one (mul_ne_zero h3 (pow_ne_zero _ ux)),sub_self]
  rw [show x-(y+(x^3-y^3)*(3*y^2)^(p-2)) =
    (x-y)*(1-(x^2+x*y+y^2)*(3*y^2)^(p-2)) by ring,pow_succ]
  exact mul_dvd_mul h zero

/-- Two-axis interpolation only needs the additive cube coordinates modulo
the target modulus. This allows twists by cube roots of unity modulo that modulus. -/
theorem interpolation_mod {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    (a b : Fin 3 → ℤ) (g : Grid ℤ) (unit : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (compatible : ∀ i j k l, (a i : ZMod p)=(a k : ZMod p) →
      (b j : ZMod p)=(b l : ZMod p) → (g i j : ZMod p)=(g k l : ZMod p))
    (n : ℕ) (cube : ∀ i j, (p : ℤ)^(n+1) ∣ g i j^3-(a i+b j)) :
    ∃ P : Polynomial (Polynomial ℤ), ∀ i j, (p : ℤ)^(n+1) ∣
      g i j-(P.eval (C (a i))).eval (b j) := by
  induction n with
  | zero =>
    obtain ⟨P,hP⟩ := seed a b g compatible
    refine ⟨P,fun i j => ?_⟩
    rw [pow_one]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (hP i j)
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih (fun i j => (pow_dvd_pow _ (Nat.le_succ (n+1))).trans (cube i j))
    refine ⟨P+(X+C X-P^3)*(3*P^2)^(p-2),fun i j => ?_⟩
    change _ ∣ g i j-ev (a i) (b j) _
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat]
    have x : ev (a i) (b j) X=a i := by simp [ev]
    have y : ev (a i) (b j) (C X)=b j := by simp [ev]
    rw [x,y]
    let t := ev (a i) (b j) P
    change (p : ℤ)^(n+2) ∣ g i j-(t+(a i+b j-t^3)*(3*t^2)^(p-2))
    have step := improve hp3 (unit i j) (hP i j)
    change (p : ℤ)^(n+2) ∣ g i j-(t+(g i j^3-t^3)*(3*t^2)^(p-2)) at step
    have eq : g i j-(t+(a i+b j-t^3)*(3*t^2)^(p-2)) =
        (g i j-(t+(g i j^3-t^3)*(3*t^2)^(p-2)))+
        (g i j^3-(a i+b j))*(3*t^2)^(p-2) := by ring
    rw [eq]
    exact dvd_add step (dvd_mul_of_dvd_left (cube i j) _)

/-- Raising a representative to `p^n` lifts an order-three root of unity to
precision `p^(n+1)` and keeps its residue. -/
theorem lift_root_of_unity {p : ℕ} [Fact p.Prime] {ζ : ZMod p} (h : ζ^3=1) (n : ℕ) :
    ∃ t : ℤ, (t : ZMod p)=ζ ∧ (p : ℤ)^(n+1) ∣ t^3-1 := by
  let r : ℤ := ζ.val
  have rr : (r : ZMod p)=ζ := by
    dsimp [r]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have d : (p : ℤ) ∣ r^3-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    simp only [Int.cast_sub,Int.cast_pow,rr,h,Int.cast_one,sub_self])
  refine ⟨r^(p^n),?_ ,?_⟩
  · rw [Int.cast_pow,rr]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  · have hd := dvd_sub_pow_of_dvd_sub (p := p) (a := r^3) (b := 1) (by exact_mod_cast d) n
    rw [one_pow] at hd
    rwa [show (r^(p^n))^3 = (r^3)^(p^n) by rw [← pow_mul,← pow_mul,mul_comm]]

#print axioms interpolation_mod
#print axioms lift_root_of_unity

end OMA.SemiMagicCubes.WholeSquareSplitGauge
