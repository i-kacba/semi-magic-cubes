import RowUnitFiniteness
import RowPrimePatternControl
import WholeSquareCofactorCenterLocal

/-! Exact fixed-support input for the Eisenstein row equation and its
failure at freely chosen primes in full local cube tables. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticUnitSupport

open ResearchClaims RowUnitEquation RowUnitFiniteness

def norm (x y : ℤ) := x^2+x*y+y^2

private theorem scale_phase (x y : ℤ) (hy : y≠0) :
    ((norm x y : ℤ) : E)*phase ζ (x:ℚ) (y:ℚ) =
      ⟨((x^2-y^2:ℤ):ℚ), (-(2*x*y+y^2:ℤ):ℚ)⟩ := by
  have yr : (y:ℚ)≠0 := by exact_mod_cast hy
  unfold phase
  rw [←mul_div_assoc,div_eq_iff (den_ne yr)]
  ext <;> simp [norm,ζ,pow_two] <;> ring

private theorem phase_num_not_dvd {x y : ℤ} (cop : IsCoprime x y) {p : ℕ} (pr : p.Prime)
    (away : p≠3) (hit : (p:ℤ)∣norm x y) : ¬ (p:ℤ)∣2*x*y+y^2 := by
  let _ : Fact p.Prime := ⟨pr⟩
  let X : ZMod p := x
  let Y : ZMod p := y
  have sum : X^2+X*Y+Y^2=0 := by
    simpa [norm,X,Y] using (ZMod.intCast_zmod_eq_zero_iff_dvd (norm x y) p).mpr hit
  have hY : Y≠0 := by
    intro yy
    have xx : X=0 := by
      rw [yy,mul_zero,add_zero,zero_pow (by decide : 2≠0),add_zero] at sum
      exact eq_zero_of_pow_eq_zero sum
    have dx := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp xx
    have dy := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp yy
    have u := cop.isUnit_of_dvd' dx dy
    rw [Int.isUnit_iff_natAbs_eq,Int.natAbs_natCast] at u
    exact pr.ne_one u
  have three : (3:ZMod p)≠0 := by
    intro h
    exact away ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)))
  intro d
  have eq : Y*(2*X+Y)=0 := by
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*x*y+y^2) p).mpr d
    push_cast at a
    dsimp [X,Y]
    linear_combination a
  have z := (mul_eq_zero.mp eq).resolve_left hY
  have q : 3*Y^2=0 := by linear_combination 4*sum-(2*X+Y)*z
  exact (mul_ne_zero three (pow_ne_zero _ hY)) q

/-- At every prime away from three, the reduced pair norm is necessary
for a fixed support of its norm-one phase ratio. -/
theorem phase_support_necessary {x y : ℤ} (cop : IsCoprime x y) (hy : y≠0)
    {M p : ℕ} (pr : p.Prime) (away : p≠3) (hit : (p:ℤ)∣norm x y)
    (u : SUnit M (phase ζ (x:ℚ) (y:ℚ))) : p∣M := by
  obtain ⟨_,k,⟨a,b,ha,hb⟩,_⟩ := u
  have e : ((norm x y : ℤ) : E) * ((M:E)^k*phase ζ (x:ℚ) (y:ℚ)) =
      (M:E)^k * ⟨((x^2-y^2:ℤ):ℚ), (-(2*x*y+y^2:ℤ):ℚ)⟩ := by
    rw [←scale_phase x y hy]
    ring
  have e' := congrArg QuadraticAlgebra.im e
  have mc : (M:E)^k = (((M^k:ℕ):ℤ):E) := by norm_cast
  have im_mul_int (t : ℤ) (z : E) : ((t:E)*z).im = (t:ℚ)*z.im := by
    simp [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
  rw [im_mul_int,hb,mc,im_mul_int] at e'
  change (norm x y:ℚ)*(b:ℚ) = (((M^k:ℕ):ℤ):ℚ)*(-((2*x*y+y^2:ℤ):ℚ)) at e'
  have integral : norm x y*b = ((M^k:ℕ):ℤ) * (-(2*x*y+y^2)) := by exact_mod_cast e'
  have d : (p:ℤ) ∣ ((M^k:ℕ):ℤ) * (-(2*x*y+y^2)) := integral ▸ hit.mul_right b
  have prime := Nat.prime_iff_prime_int.mp pr
  rcases prime.dvd_mul.mp d with m | other
  · have mp : p∣M^k := by exact_mod_cast m
    exact pr.dvd_of_dvd_pow mp
  · exact (phase_num_not_dvd cop pr away hit) ((dvd_neg.mp other)) |>.elim

theorem phase_support_iff {x y : ℤ} (cop : IsCoprime x y) (hy : y≠0)
    {M : ℕ} (pos : 0<M) (three : 3∣M) :
    SUnit M (phase ζ (x:ℚ) (y:ℚ)) ↔
      ∀ p : ℕ, p.Prime → p≠3 → (p:ℤ)∣norm x y → p∣M := by
  constructor
  · intro h p pr away hit
    exact phase_support_necessary cop hy pr away hit h
  · intro support
    have hp : 0<norm x y := by
      unfold norm
      nlinarith only [sq_nonneg (2*x+y),sq_pos_of_ne_zero hy]
    let n := (norm x y).natAbs
    have n0 : n≠0 := Int.natAbs_ne_zero.mpr hp.ne'
    have cap : n∣M^n := dvd_pow_self_of_primes n0 pos.ne' (fun p prime d => by
      by_cases ram : p=3
      · subst p; exact three
      · have e := Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using d :
          (p:ℤ).natAbs ∣ (norm x y).natAbs)
        exact support p prime ram e)
    obtain ⟨q,hq⟩ := cap
    have eq : (M:ℤ)^n=norm x y*(q:ℤ) := by
      have e : ((M^n:ℕ):ℤ)=((n*q:ℕ):ℤ) := congrArg (Int.ofNat) hq
      simpa [n,Int.natAbs_of_nonneg hp.le] using e
    have yr : (y:ℚ)≠0 := by exact_mod_cast hy
    refine ⟨div_ne_zero (num_ne yr) (den_ne yr),n,?_⟩
    exact (by simpa only [mul_one] using eisInt_of_norm_dvd hy (show (1:ℤ)≠0 by decide) eq)

/-- A new split prime with a primitive phase, outside any finite list. -/
theorem split_outside (S : Finset ℕ) :
    ∃ p : ℕ, ∃ _pr : p.Prime, p∉S ∧ p%3=1 ∧
      ∃ w : ZMod p, w^2+w+1=0 ∧ w≠1 := by
  let M := 3 * ∏ q ∈ S.filter Nat.Prime,q
  have mp : 0<M := modulus_pos S
  let a := M^2+M+1
  have a1 : a≠1 := by dsimp [a]; omega
  let p := a.minFac
  have pp : p.Prime := Nat.minFac_prime a1
  have pd : p∣a := Nat.minFac_dvd a
  have nd : ¬ p∣M := by
    intro d
    have one : p∣1 := by
      have prod : p∣M^2+M := dvd_add (dvd_pow d (by decide)) d
      have e : p∣a-(M^2+M) := Nat.dvd_sub pd prod
      simpa [a] using e
    exact pp.not_dvd_one one
  have h3 : p≠3 := fun e => nd (dvd_modulus pp (Or.inl e))
  have split : p%3=1 := by
    apply (norm_prime (isCoprime_one_right : IsCoprime (M:ℤ) 1) pp ?_).resolve_left h3
    have e : (p:ℤ)∣(a:ℤ) := by exact_mod_cast pd
    simpa [a] using e
  let _ : Fact p.Prime := ⟨pp⟩
  let w : ZMod p := M
  have cyc : w^2+w+1=0 := by
    have z := (ZMod.natCast_eq_zero_iff a p).mpr pd
    simpa [a,w] using z
  have w1 : w≠1 := by
    intro e
    rw [e] at cyc
    have three : (3:ZMod p)=0 := by linear_combination cyc
    exact h3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using three)))
  exact ⟨p,pp,fun h => nd (dvd_modulus pp (Or.inr h)),split,w,cyc,w1⟩

theorem phase_lift {p : ℕ} [Fact p.Prime] (three : (3:ZMod p)≠0)
    {V : Grid ℤ} {F : Grid (ZMod p)}
    (unit : ∀ i j,F i j≠0) (cubes : ∀ i j,F i j^3=(V i j:ZMod p)) :
    ∃ g : Grid ℤ_[p], (∀ i j,g i j^3=(V i j:ℤ_[p])) ∧
      ∀ i j,PadicInt.toZMod (g i j)=F i j := by
  have cell (i j : Fin 3) : ∃ x : ℤ_[p], x^3=(V i j:ℤ_[p]) ∧ PadicInt.toZMod x=F i j := by
    let A : ℤ := (F i j).val
    have e : (A:ZMod p)=F i j := by
      dsimp [A]
      exact_mod_cast ZMod.natCast_zmod_val (F i j)
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near (u:=V i j) (A:=A)
      (by push_cast; rw [e]; exact mul_ne_zero three (pow_ne_zero _ (unit i j)))
      (by push_cast; rw [e,cubes i j,sub_self])
    exact ⟨x,hx,hr.trans e⟩
  choose g h using cell
  exact ⟨g,fun i j => (h i j).1,fun i j => (h i j).2⟩

/-- Every finite list misses a split prime admitted by a positive additive
table with all nine exact local unit cube roots. In every row and column
the phase is nontrivial on each pair of distinct indices. -/
theorem local_outside_fixed_support (S : Finset ℕ) :
    ∃ p : ℕ, ∃ pr : p.Prime, p∉S ∧ p%3=1 ∧
    (letI : Fact p.Prime := ⟨pr⟩
     ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3=(WholeSquareCofactorCenterLocal.values p i j:ℤ_[p])) ∧
      (∀ i j, PadicInt.toZMod (g i j)≠0) ∧
      (∀ i j k, j≠k → PadicInt.toZMod (g i j)≠PadicInt.toZMod (g i k)) ∧
      ∀ i k j, i≠k → PadicInt.toZMod (g i j)≠PadicInt.toZMod (g k j)) := by
  obtain ⟨p,pr,out,split,w,cyc,w1⟩ := split_outside S
  let _ : Fact p.Prime := ⟨pr⟩
  have w3 : w^3=1 := by linear_combination (w-1)*cyc
  have w0 : w≠0 := by intro h; rw [h,zero_pow (by decide : 3≠0)] at w3; exact zero_ne_one w3
  have distinct : ∀ i j : Fin 3,i≠j → w^i.val≠w^j.val := by
    have w2 : w^2≠1 := by
      intro h
      apply w1
      linear_combination w3-w*h
    have w21 : w^2≠w := by
      intro h
      apply w1
      exact (mul_left_cancel₀ w0 (show w*w=w*1 by linear_combination h)).trans rfl
    intro i j ij
    obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    all_goals
      obtain rfl | rfl | rfl : j=0 ∨ j=1 ∨ j=2 := by omega
      all_goals simp_all [Ne.symm w1,Ne.symm w2,Ne.symm w21]
  have three : (3:ZMod p)≠0 := by
    intro e
    have q := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e))
    omega
  let F : Grid (ZMod p) := fun i j => w^i.val*w^j.val
  have unit (i j : Fin 3) : F i j≠0 :=
    mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ w0)
  have cube (i j : Fin 3) : F i j^3=(WholeSquareCofactorCenterLocal.values p i j:ZMod p) := by
    have one (i : Fin 3) : (w^i.val)^3=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,w3,one_pow]
    simp [F,WholeSquareCofactorCenterLocal.values,mul_pow,one]
  obtain ⟨g,hg,res⟩ := phase_lift three unit cube
  refine ⟨p,pr,out,split,g,hg,fun i j => by simpa only [res] using unit i j,?_,?_⟩
  · intro i j k h e
    rw [res i j,res i k] at e
    change w^i.val*w^j.val=w^i.val*w^k.val at e
    exact distinct j k h (mul_left_cancel₀ (pow_ne_zero _ w0) e)
  · intro i k j h e
    rw [res i j,res k j] at e
    change w^i.val*w^j.val=w^k.val*w^j.val at e
    exact distinct i k h (mul_right_cancel₀ (pow_ne_zero _ w0) e)

#print axioms phase_support_necessary
#print axioms phase_support_iff
#print axioms split_outside
#print axioms local_outside_fixed_support

end OMA.SemiMagicCubes.WholeSquareQuarticUnitSupport
