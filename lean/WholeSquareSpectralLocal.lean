import SimultaneousLocal

/-! Simultaneous growth of all six spectral denominators on a primitive
additive value grid with local cube roots. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralLocal

open SixGapSharpness (gapProduct cube_of_mod_p)
open scoped BigOperators

def row : Fin 3 → ℤ := ![0,1,3]
def col : Fin 3 → ℤ := ![0,4,9]

def value (q T : ℤ) (i j : Fin 3) : ℤ := T+q*(row i+col j)

theorem additive (q T : ℤ) : SixGapSharpness.IsAdditive (value q T) := by
  intro i j
  unfold value
  ring

theorem positive {q T : ℤ} (hq : 0<q) (hT : 0<T) (i j : Fin 3) :
    0 < value q T i j := by
  fin_cases i <;> fin_cases j <;> norm_num [value,row,col] <;> positivity

theorem distinct {q T : ℤ} (hq : q≠0) : (value q T).Injective2 := by
  intro i k j l eq
  have e := mul_left_cancel₀ hq (add_left_cancel eq)
  have shape : Function.Injective (fun ij : Fin 3 × Fin 3 => row ij.1+col ij.2) := by
    decide
  exact Prod.mk_inj.mp (shape e)

theorem primitive {q T : ℤ} (cop : IsCoprime T q) {d : ℤ}
    (all : ∀ i j, d ∣ value q T i j) : d ∣ 1 := by
  have ht : d ∣ T := by simpa [value,row,col] using all 0 0
  have hab : d ∣ T+q := by simpa [value,row,col] using all 1 0
  have hq : d ∣ q := by simpa using dvd_sub hab ht
  obtain ⟨a,b,e⟩ := cop
  rw [← e]
  exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right hq _)

theorem gap_value (q T : ℤ) : gapProduct (value q T) = 1080*q^6 := by
  simp [gapProduct,SixGapSharpness.indexPair,Fin.prod_univ_three,value,row,col]
  ring

/-- Lists of column positions for the even and odd transversals, in row order. -/
def columns (odd : Bool) : Fin 3 → Fin 3 → Fin 3 :=
  if odd then ![![0,2,1],![1,0,2],![2,1,0]]
  else ![![0,1,2],![1,2,0],![2,0,1]]

def product (q T : ℤ) (odd : Bool) (k : Fin 3) : ℤ :=
  ∏ i : Fin 3, value q T i (columns odd k i)

def upper (odd : Bool) : Fin 3 → Fin 3 := if odd then ![0,2,2] else ![1,2,1]
def lower (odd : Bool) : Fin 3 → Fin 3 := if odd then ![1,0,1] else ![0,0,2]

def difference (q T : ℤ) (odd : Bool) (k : Fin 3) : ℤ :=
  product q T odd (upper odd k) - product q T odd (lower odd k)

def slope (odd : Bool) : Fin 3 → ℤ := if odd then ![6,17,23] else ![22,19,3]
def intercept (odd : Bool) : Fin 3 → ℤ := if odd then ![-48,135,87] else ![120,63,57]

theorem difference_eq (q T : ℤ) (odd : Bool) (k : Fin 3) :
    difference q T odd k = q^2*(slope odd k*T+intercept odd k*q) := by
  cases odd <;> fin_cases k <;>
    simp [difference,product,upper,lower,slope,intercept,columns,Fin.prod_univ_three,value,row,col] <;>
    ring

/-- The value family lies in the same parity chamber as a sorted physical grid.
The last score is the common endpoint of the two safe pairs. -/
theorem safe_order {q T : ℤ} (hq : 0<q) (hT : 16*q≤T) :
    product q T false 0 < product q T true 1 ∧
    product q T true 1 < product q T true 0 ∧
    product q T true 0 < product q T false 2 ∧
    product q T false 2 < product q T false 1 ∧
    product q T false 1 < product q T true 2 := by
  have lin {a b : ℤ} (p : 0<a*T+b*q) : 0<q^2*(a*T+b*q) :=
    mul_pos (sq_pos_of_pos hq) p
  refine ⟨sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_⟩
  · convert lin (show (0:ℤ)<4*T+48*q by omega) using 1
    simp [product,columns,Fin.prod_univ_three,value,row,col]
    ring
  · change 0 < difference q T true 0
    rw [difference_eq]
    exact lin (show (0:ℤ)<6*T+(-48)*q by omega)
  · convert lin (show (0:ℤ)<9*T+63*q by omega) using 1
    simp [product,columns,Fin.prod_univ_three,value,row,col]
    ring
  · change 0 < difference q T false 2
    rw [difference_eq]
    exact lin (show (0:ℤ)<3*T+57*q by omega)
  · convert lin (show (0:ℤ)<5*T+15*q by omega) using 1
    simp [product,columns,Fin.prod_univ_three,value,row,col]
    ring

private def second (A : Fin 3 → ℤ) : ℤ := A 0*A 1+A 0*A 2+A 1*A 2

/-- The signed second-symmetric difference is the same fixed gap product. -/
theorem signed_invariant (q T : ℤ) :
    second (product q T false) - second (product q T true) = gapProduct (value q T) := by
  rw [gap_value]
  simp [second,product,columns,Fin.prod_univ_three,value,row,col]
  ring

def parameter (q T : ℤ) (odd : Bool) (k : Fin 3) : ℚ :=
  (4 * (gapProduct (value q T) : ℚ)) / (difference q T odd k : ℚ)^2

private theorem denominator_mul {n d : ℤ} (hn : 0<n) (hd : d≠0) :
    d^2 ≤ n * ((((n:ℚ)/(d:ℚ)^2).den : ℕ) : ℤ) := by
  let D := (d^2).natAbs
  let G := Int.gcd (d^2) n
  let b := ((n:ℚ)/(d:ℚ)^2).den
  have eq : b = D/G := by
    unfold b D G
    rw [←Int.cast_pow,←Rat.divInt_eq_div,Rat.den_divInt,if_neg (pow_ne_zero _ hd)]
  have g : G ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn.ne') (Nat.gcd_dvd_right _ _)
  have h : b*G = D := by rw [eq]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have le : D ≤ n.natAbs*b := by
    rw [←h,mul_comm n.natAbs]
    exact Nat.mul_le_mul_left b g
  have hh : (D : ℤ) ≤ (n.natAbs:ℤ)*(b:ℤ) := by exact_mod_cast le
  simpa only [D, b, Int.natAbs_of_nonneg (sq_nonneg d), Int.natAbs_of_nonneg hn.le] using hh

/-- An explicit common lower bound for all six reduced denominators. -/
theorem denominator_bound {q T : ℤ} (hq : 0<q) (hT : 16*q≤T)
    (odd : Bool) (k : Fin 3) :
    T^2 ≤ 480*q^2*((parameter q T odd k).den : ℤ) := by
  let L := slope odd k*T+intercept odd k*q
  have tp : 0<T := by omega
  have big : 3*T ≤ L := by
    cases odd <;> fin_cases k <;> dsimp [L,slope,intercept] <;> omega
  have lp : 0<L := by omega
  have eq : parameter q T odd k = (4320*q^2:ℚ)/(L:ℚ)^2 := by
    rw [parameter,gap_value,difference_eq]
    push_cast
    have lc : (slope odd k:ℚ)*(T:ℚ)+(intercept odd k:ℚ)*(q:ℚ) = (L:ℚ) := by
      simp only [L,Int.cast_add,Int.cast_mul]
    rw [lc]
    have qr : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have lr : (L : ℚ) ≠ 0 := by exact_mod_cast lp.ne'
    field_simp [qr,lr]
    ring
  have b := denominator_mul (n:=4320*q^2) (d:=L) (by positivity) lp.ne'
  push_cast at b
  rw [←eq] at b
  have lo : (3*T)^2≤L^2 := pow_le_pow_left₀ (by omega) big 2
  nlinarith only [lo.trans b]

/-- The same integer value grid admits nine roots at each prime dividing the modulus,
with the extra divisibility by 9 covering the ramified prime. -/
theorem local_cubes {p : ℕ} [hp : Fact p.Prime] {m q T : ℤ}
    (hq : m ∣ q) (hm : (p:ℤ) ∣ m) (h9 : (9:ℤ) ∣ m) {s : ℤ} (hs : T=1+m*s) :
    ∃ g : Fin 3 → Fin 3 → ℤ_[p], ∀ i j, g i j ^ 3 = (value q T i j : ℤ_[p]) := by
  obtain ⟨k,hk⟩ := hq
  have one (i j : Fin 3) :
      ∃ x : ℤ_[p], x^3 = (value q T i j : ℤ_[p]) := by
    let b := s+k*(row i+col j)
    have e : value q T i j = 1+m*b := by rw [value,hs,hk]; dsimp [b]; ring
    by_cases h3 : p=3
    · subst p
      obtain ⟨r, hr⟩ := h9
      rw [e,hr, mul_assoc]
      exact SimultaneousLocal.cube_one_add_nine _
    · apply cube_of_mod_p (a := 1)
      · simp only [one_pow,mul_one]
        exact_mod_cast (show ¬ p∣3 from fun h =>
          h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h))
      · rw [e,show (1:ℤ)^3-(1+m*b)=m*(-b) by ring]
        exact hm.mul_right _
  choose g hg using one
  exact ⟨g,hg⟩

def base (q t : ℤ) : ℤ := (1+q*t)^3

theorem base_congruence (q t : ℤ) : ∃ s : ℤ, base q t=1+q*s := by
  exact ⟨3*t+3*q*t^2+q^2*t^3, by unfold base; ring⟩

theorem base_cube (q t : ℤ) : value q (base q t) 0 0 = (1+q*t)^3 := by
  simp [value,row,col,base]

theorem base_coprime (q t : ℤ) : IsCoprime (base q t) q := by
  obtain ⟨s,h⟩ := base_congruence q t
  exact ⟨1,-s, by rw [h]; ring⟩

theorem large_base {q t : ℤ} (hq : 0<q) (ht : 2≤t) :
    16*q≤base q t := by
  let r := 1+q*t
  have hmul := mul_le_mul_of_nonneg_left ht hq.le
  have rlb : 2*q≤r := by dsimp [r]; linarith
  have r3 : 3≤r := by dsimp [r]; linarith
  have rsq : 9≤r^2 := by
    have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤3) r3 2
    norm_num at h
    exact h
  have hc := mul_le_mul_of_nonneg_right rsq (show 0≤r by omega)
  change 16*q≤r^3
  nlinarith only [hc,rlb,hq]

/-- At fixed q all six denominators eventually exceed any specified integer. -/
theorem unbounded {q : ℤ} (hq : 0<q) (B : ℕ) :
    ∃ t : ℤ, 2≤t ∧ ∀ odd k, B < (parameter q (base q t) odd k).den := by
  let t : ℤ := 480*((B:ℤ)+1)
  have ht : 2≤t := by dsimp [t]; omega
  have r1 : 1≤1+q*t := by nlinarith only [mul_nonneg hq.le (show 0≤t by omega)]
  have r3 : q*t≤base q t := by
    have h := pow_le_pow_right₀ r1 (by decide : (1:ℕ)≤3)
    unfold base
    rw [pow_one] at h
    omega
  have hbig : 480*q^2*(B:ℤ)<base q t ^ 2 := by
    have prod := mul_le_mul_of_nonneg_left (show 1≤t by omega) hq.le
    have qle : q≤q*t := by simpa using prod
    have qT := qle.trans r3
    have htB : 480*(B:ℤ)<t := by dsimp [t]; omega
    calc
      480*q^2*(B:ℤ) = q^2*(480*(B:ℤ)) := by ring
      _ < q^2*t := mul_lt_mul_of_pos_left htB (by positivity)
      _ = q*(q*t) := by ring
      _ ≤ base q t*base q t :=
        mul_le_mul qT r3 (by positivity) (by omega)
      _ = base q t ^ 2 := by ring
  refine ⟨t,ht,fun odd k => ?_⟩
  have b := denominator_bound hq (large_base hq ht) odd k
  have p := mul_pos (by decide : (0:ℤ)<480) (sq_pos_of_pos hq)
  by_contra! contra
  have e : ((parameter q (base q t) odd k).den : ℤ) ≤ B := by exact_mod_cast contra
  exact (not_lt_of_ge (b.trans (mul_le_mul_of_nonneg_left e p.le))) hbig

/-- A fixed scale works at every prescribed finite prime set and leaves all
six denominators unbounded. The values have gcd one and a fixed cubical cell. -/
theorem simultaneous (S : Finset ℕ) (ps : ∀ p∈S, p.Prime) :
    ∃ q : ℤ, 0<q ∧ ∀ B : ℕ, ∃ t : ℤ, 2≤t ∧
      SixGapSharpness.IsAdditive (value q (base q t)) ∧ (value q (base q t)).Injective2 ∧
      (∀ i j, 0 < value q (base q t) i j) ∧
      (∀ d : ℤ, (∀ i j, d ∣ value q (base q t) i j) → d ∣ 1) ∧
      value q (base q t) 0 0 = (1+q*t)^3 ∧
      (∀ odd k, B < (parameter q (base q t) odd k).den) ∧
      ∀ p ∈ S, ∀ _ : Fact p.Prime,
        ∃ g : Fin 3 → Fin 3 → ℤ_[p], ∀ i j, g i j^3=(value q (base q t) i j : ℤ_[p]) := by
  let m := ∏ p ∈ S, (p:ℤ)
  let q := 9*m
  have mp : 0 < m := Finset.prod_pos fun p hp => by exact_mod_cast (ps p hp).pos
  have qp : 0<q := by dsimp [q]; positivity
  refine ⟨q,qp,fun B => ?_⟩
  obtain ⟨t,ht,bd⟩ := unbounded qp B
  have tp : 0<base q t := by have := large_base qp ht; omega
  refine ⟨t,ht,additive _ _,distinct qp.ne',positive qp tp,
    fun _ => primitive (base_coprime q t),base_cube q t,bd,fun p hp inst => ?_⟩
  obtain ⟨s,e⟩ := base_congruence q t
  have dp : (p:ℤ) ∣ m := Finset.dvd_prod_of_mem _ hp
  exact local_cubes (dvd_refl q) (dp.trans (dvd_mul_left m 9)) ⟨m,rfl⟩ e

def cubeStep (m t : ℤ) : ℤ := (1+m*t+m)^3-base m t

theorem two_cube_cells (m t : ℤ) :
    value (cubeStep m t) (base m t) 0 0 = (1+m*t)^3 ∧
    value (cubeStep m t) (base m t) 1 0 = (1+m*t+m)^3 := by
  simp [value,row,col,cubeStep,base]

theorem cube_step_divisible (m t : ℤ) : m ∣ cubeStep m t := by
  refine ⟨3*(1+m*t)^2+3*m*(1+m*t)+m^2,?_⟩
  unfold cubeStep base
  ring

theorem cube_step_coprime (m t : ℤ) : IsCoprime (base m t) (cubeStep m t) := by
  let n := 1+m*t
  have co : IsCoprime n (n+m) := ⟨1+t,-t, by dsimp [n]; ring⟩
  have powers : IsCoprime (n^3) ((n+m)^3) := co.pow_left.pow_right
  obtain ⟨a,b,e⟩ := powers
  refine ⟨a+b,b,?_⟩
  change (a+b)*n^3+b*((n+m)^3-n^3)=1
  linear_combination e

/-- Vary the scale of the gaps to impose two exact integer cubes while all six
denominators are still unbounded relative to the original local modulus. -/
theorem two_cube_bound {m t : ℤ} (hm : 0 < m) (ht : 112≤t) (odd : Bool) (k : Fin 3) :
    0<cubeStep m t ∧
    (1+m*t)^2 ≤ 23520*m^2*((parameter (cubeStep m t) (base m t) odd k).den : ℤ) := by
  let n := 1+m*t
  let q := cubeStep m t
  have nlb : 112*m≤n := by
    dsimp [n]
    nlinarith only [mul_le_mul_of_nonneg_left ht hm.le]
  have np : 0<n := by omega
  have mn : m≤n := by omega
  have eq : q=m*(3*n^2+3*m*n+m^2) := by
    dsimp [q,cubeStep,base,n]
    ring
  have qp : 0<q := by rw [eq]; positivity
  have qle : q≤7*m*n^2 := by
    have cross := mul_le_mul_of_nonneg_right mn np.le
    have sq := pow_le_pow_left₀ hm.le mn 2
    rw [eq,show 7*m*n^2=m*(7*n^2) by ring]
    apply mul_le_mul_of_nonneg_left _ hm.le
    nlinarith only [cross,sq]
  have cut : 16*q≤n^3 := by
    have e := mul_le_mul_of_nonneg_right nlb (sq_nonneg n)
    nlinarith only [qle,e]
  let d := ((parameter q (base m t) odd k).den : ℤ)
  have dn : 0≤d := by dsimp [d]; positivity
  have b := denominator_bound qp (show 16*q≤base m t from cut) odd k
  change (n^3)^2 ≤ 480*q^2*d at b
  have sq := pow_le_pow_left₀ qp.le qle 2
  have h : n^4*n^2≤n^4*(23520*m^2*d) := by
    calc
      _ = (n^3)^2 := by ring
      _ ≤ 480*q^2*d := b
      _ ≤ 480*(7*m*n^2)^2*d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by decide)) dn
      _ = _ := by ring
  exact ⟨qp,le_of_mul_le_mul_left h (by positivity)⟩

#print axioms additive
#print axioms positive
#print axioms distinct
#print axioms primitive
#print axioms gap_value
#print axioms difference_eq
#print axioms safe_order
#print axioms signed_invariant
#print axioms denominator_bound
#print axioms local_cubes
#print axioms base_congruence
#print axioms base_cube
#print axioms base_coprime
#print axioms large_base
#print axioms unbounded
#print axioms simultaneous
#print axioms two_cube_cells
#print axioms cube_step_divisible
#print axioms cube_step_coprime
#print axioms two_cube_bound

end OMA.SemiMagicCubes.WholeSquareSpectralLocal
