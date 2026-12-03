import WholeSquareTransversalDoubleNormPrime
import WholeSquareRectangleDefectShape
import RootDeterminantDivisibility

/-! Common-depth prime routing for the actual two transversal triples. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareScoreFermatDefects
open WholeSquareRectangleDefectShape (gapGcd rowGap colGap)
open WholeSquareCyclicGrowth (a b c x y z)
open WholeSquareCanonicalCyclic (cycle trGrid)

private theorem row_dvd (g : Grid ℤ) (i : I) : gapGcd g ∣ rowGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd,Int.natAbs_natCast]
  exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private theorem col_dvd (g : Grid ℤ) (i : I) : gapGcd g ∣ colGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd,Int.natAbs_natCast]
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private theorem row_base (g : Grid ℤ) (i : I) : gapGcd g ∣ g i 0 ^ 3-g 0 0 ^ 3 := by
  fin_cases i
  · change gapGcd g ∣ g 0 0 ^ 3-g 0 0 ^ 3
    rw [sub_self]
    exact dvd_zero _
  · exact row_dvd g 2
  · exact row_dvd g 1

private theorem col_base (g : Grid ℤ) (i : I) : gapGcd g ∣ g 0 i ^ 3-g 0 0 ^ 3 := by
  fin_cases i
  · change gapGcd g ∣ g 0 0 ^ 3-g 0 0 ^ 3
    rw [sub_self]
    exact dvd_zero _
  · exact col_dvd g 2
  · exact col_dvd g 1

/-- At every divisor of the six-gap gcd, the six score cubes agree
modulo its square. The linear term is the same on every transversal. -/
theorem score_cubes {g : Grid ℤ} (hg : g ∈ candidates) {D : ℤ} (dv : D ∣ gapGcd g) :
    ∃ B : ℤ, (∀ i, D^2 ∣ (evenScores g i)^3-B) ∧ (∀ i, D^2 ∣ (oddScores g i)^3-B) := by
  let R (i : I) := (g i 0 ^ 3-g 0 0 ^ 3)/D
  let C (j : I) := (g 0 j ^ 3-g 0 0 ^ 3)/D
  let m := g 0 0 ^ 3
  have r (i : I) : D*R i=g i 0 ^ 3-m := Int.mul_ediv_cancel' (dv.trans (row_base g i))
  have c (j : I) : D*C j=g 0 j ^ 3-m := Int.mul_ediv_cancel' (dv.trans (col_base g j))
  have h (i j : I) : g i j ^ 3=m+D*(R i+C j) := by
    rw [mul_add,r,c]
    dsimp [m]
    linarith only [hg.1.2.2.2.2 i j]
  let B := m^3+D*m^2*(R 0+R 1+R 2+C 0+C 1+C 2)
  have both (i j k : I) (add : C i+C j+C k=C 0+C 1+C 2) :
      D^2 ∣ (g 0 i*g 1 j*g 2 k)^3-B := by
    simp only [mul_pow,h]
    let u := R 0+C i
    let v := R 1+C j
    let w := R 2+C k
    refine ⟨m*(u*v+u*w+v*w)+D*u*v*w,?_⟩
    have e : B=m^3+D*m^2*(u+v+w) := by dsimp [B,u,v,w]; linear_combination -D*m^2*add
    rw [e]
    change (m+D*u)*(m+D*v)*(m+D*w)-(m^3+D*m^2*(u+v+w))=_
    ring
  refine ⟨B,?_,?_⟩
  · intro i
    fin_cases i
    · exact both 0 1 2 rfl
    · exact both 2 0 1 (by ring)
    · have h := both 1 2 0 (by ring)
      convert h using 1
      change ((g 2 0*g 0 1*g 1 2)^3-B)=_
      ring
  · intro i
    fin_cases i
    · exact both 1 0 2 (by ring)
    · exact both 0 2 1 (by ring)
    · exact both 2 1 0 (by ring)

theorem score_units {g : Grid ℤ} (hg : g ∈ candidates) {p : ℕ} (pp : p.Prime)
    (dv : (p:ℤ) ∣ gapGcd g) :
    (∀ i, ¬ (p:ℤ) ∣ evenScores g i) ∧ (∀ i, ¬ (p:ℤ) ∣ oddScores g i) := by
  have u := PrimitiveRoots.primitive_units_of_gap_content hg.1 hg.2 pp
    (fun i => dv.trans (row_base g i)) (fun j => dv.trans (col_base g j))
  let p' := Nat.prime_iff_prime_int.mp pp
  have up (i j k l m n : I) : ¬ (p:ℤ)∣g i j*g k l*g m n :=
    p'.not_dvd_mul (p'.not_dvd_mul (u i j) (u k l)) (u m n)
  constructor
  · intro i
    fin_cases i
    · exact up 0 0 1 1 2 2
    · exact up 0 2 1 0 2 1
    · exact up 2 0 0 1 1 2
  · intro i
    fin_cases i
    · exact up 0 1 1 0 2 2
    · exact up 0 0 1 2 2 1
    · exact up 0 2 1 1 2 0

def Equal (p : ℕ) (d : Scores) : Prop :=
  (p:ℤ) ∣ d 0-d 1 ∧ (p:ℤ) ∣ d 0-d 2

def Balanced (p : ℕ) (d : Scores) : Prop :=
  (¬ (p:ℤ) ∣ d 0-d 1) ∧ (¬ (p:ℤ) ∣ d 0-d 2) ∧ (¬ (p:ℤ) ∣ d 1-d 2)

private def Third (p : ℕ) (d : Scores) : Prop :=
  ∃ i : I, (p:ℤ) ∣ d i-d (i+1) ∧ ¬ (p:ℤ) ∣ d i-d (i+2)

private theorem three_patterns (p : ℕ) (d : Scores) : Equal p d ∨ Balanced p d ∨ Third p d := by
  by_cases a : (p:ℤ) ∣ d 0-d 1
  · by_cases b : (p:ℤ) ∣ d 0-d 2
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr (Or.inr ⟨0,a,b⟩)
  · by_cases b : (p:ℤ) ∣ d 0-d 2
    · right; right
      have c : ¬ (p:ℤ) ∣ d 2-d 1 := by
        intro h
        have u := dvd_add b h
        rw [sub_add_sub_cancel] at u
        exact a u
      refine ⟨2,?_,?_⟩
      · change (p:ℤ) ∣ d 2-d 0
        simpa only [neg_sub] using dvd_neg.mpr b
      · exact c
    · by_cases c : (p:ℤ) ∣ d 1-d 2
      · right; right
        refine ⟨1,c,?_⟩
        change ¬ (p:ℤ) ∣ d 1-d 0
        intro k
        exact a (by simpa only [neg_sub] using dvd_neg.mpr k)
      · exact Or.inr (Or.inl ⟨a,b,c⟩)

private def rotate (d : Scores) (i : I) : Scores := fun j => d (i+j)

private theorem rotate_sum (d : Scores) (i : I) : sum (rotate d i)=sum d := by
  fin_cases i
  · change d 0+d 1+d 2=_
    rfl
  · change d 1+d 2+d 0=d 0+d 1+d 2
    ring
  · change d 2+d 0+d 1=d 0+d 1+d 2
    ring

private theorem rotate_product (d : Scores) (i : I) : product (rotate d i)=product d := by
  fin_cases i
  · rfl
  · change d 1*d 2*d 0=d 0*d 1*d 2
    ring
  · change d 2*d 0*d 1=d 0*d 1*d 2
    ring

private theorem rotate_fermat (d : Scores) (i : I) : fermat (rotate d i)=fermat d := by
  unfold fermat
  rw [rotate_product]
  have e : traceC (rotate d i)=traceC d := rotate_sum (fun j => (d j)^3) i
  rw [e]

private theorem raw_norm (d : Scores) :
    norm (![d 0,d 1,d 2]:Scores)=norm d := rfl
private theorem raw_fermat (d : Scores) :
    fermat (![d 0,d 1,d 2]:Scores)=fermat d := rfl

private theorem power_dvd {p n : ℕ} (np : 0<n) : (p:ℤ) ∣ (p:ℤ)^n := dvd_pow_self _ np.ne'

/-- The nonbalanced, nonconstant pattern is exactly the one where the
common Fermat value is a unit. Its prime power is routed through the sums. -/
theorem prime_patterns {p n : ℕ} [pr : Fact p.Prime] (three : ¬ (p:ℤ) ∣ 3) (np : 0<n)
    (d e : Scores) (du : ∀ i, ¬ (p:ℤ) ∣ d i) (eu : ∀ i, ¬ (p:ℤ) ∣ e i)
    (dc : ∀ i j, (p:ℤ)^n ∣ (d i)^3-(d j)^3) (ec : ∀ i j, (p:ℤ)^n ∣ (e i)^3-(e j)^3)
    (xc : ∀ i j, (p:ℤ)^n ∣ (d i)^3-(e j)^3) (prod : product d=product e)
    (L : fermat d=fermat e) :
    ((¬ (p:ℤ) ∣ fermat d) ∧ (p:ℤ)^n ∣ (sum d)^3-(sum e)^3) ∨
      (((¬ (p:ℤ) ∣ sum d) ∧ (p:ℤ)^(2*n) ∣ norm d) ∨
        ((p:ℤ)^n ∣ sum d ∧ (p:ℤ)^n ∣ norm d)) ∧
      (((¬ (p:ℤ) ∣ sum e) ∧ (p:ℤ)^(2*n) ∣ norm e) ∨
        ((p:ℤ)^n ∣ sum e ∧ (p:ℤ)^n ∣ norm e)) := by
  have branch (d : Scores) (u : ∀ i, ¬ (p:ℤ) ∣ d i)
      (q : ∀ i j, (p:ℤ)^n ∣ (d i)^3-(d j)^3) :
      ((p:ℤ) ∣ fermat d ∧
        ((((¬ (p:ℤ) ∣ sum d) ∧ (p:ℤ)^(2*n) ∣ norm d)) ∨
          ((p:ℤ)^n ∣ sum d ∧ (p:ℤ)^n ∣ norm d))) ∨
       ((¬ (p:ℤ) ∣ fermat d) ∧ Third p d) := by
    rcases three_patterns p d with h|h|h
    · obtain ⟨s,t⟩ := constant_phase three (u 0) h.1 h.2 (q 0 1) (q 0 2)
      change ¬ (p:ℤ) ∣ sum d at s
      change (p:ℤ)^_ ∣ norm (![d 0,d 1,d 2]:Scores) at t
      rw [raw_norm] at t
      have one : 0<2*n := by omega
      exact Or.inl ⟨(factor d).symm ▸ ((power_dvd one).trans t).mul_left _, Or.inl ⟨s,t⟩⟩
    · obtain ⟨s,t⟩ := balanced_phase h.1 h.2.1 h.2.2 (q 0 1) (q 0 2)
      change (p:ℤ)^n ∣ sum d at s
      change (p:ℤ)^_ ∣ norm (![d 0,d 1,d 2]:Scores) at t
      rw [raw_norm] at t
      exact Or.inl ⟨(factor d).symm ▸ ((power_dvd np).trans s).mul_right _, Or.inr ⟨s,t⟩⟩
    · obtain ⟨i,hi,hj⟩ := h
      have no := repeated_phase_unit three (u i) hi hj
        ((power_dvd np).trans (q i (i+1))) ((power_dvd np).trans (q i (i+2)))
      change ¬ (p:ℤ) ∣ fermat (![d i,d (i+1),d (i+2)]:Scores) at no
      have E : d i=rotate d i 0 := by simp [rotate]
      nth_rw 1 [E] at no
      change ¬ (p:ℤ) ∣ fermat (![rotate d i 0,rotate d i 1,rotate d i 2]:Scores) at no
      rw [raw_fermat,rotate_fermat] at no
      exact Or.inr ⟨no,⟨i,hi,hj⟩⟩
  rcases branch d du dc with ⟨yes,inD⟩|⟨no,⟨i,hi,_⟩⟩ <;>
    rcases branch e eu ec with ⟨yes',inE⟩|⟨no',⟨j,hj,_⟩⟩
  · exact Or.inr ⟨inD,inE⟩
  · exact False.elim (no' (L ▸ yes))
  · exact False.elim (no (L.symm ▸ yes'))
  · left
    refine ⟨no,?_⟩
    have prod' : product (rotate d i)=product (rotate e j) := by rw [rotate_product,rotate_product,prod]
    have prod'' : d i*d (i+1)*d (i+2)=e j*e (j+1)*e (j+2) := by
      simpa only [product,rotate,add_zero] using prod'
    have h := repeated_sums three (du i) (eu j) hi hj (dc i (i+1)) (ec j (j+1)) (xc i j)
      prod''
    rw [←rotate_sum d i,←rotate_sum e j]
    simpa only [sum,rotate,add_zero] using h

theorem grid_prime_patterns {g : Grid ℤ} (hg : g ∈ candidates)
    {p k : ℕ} (pp : p.Prime) (away : ¬ (p:ℤ) ∣ 3) (kp : 0<k)
    (dv : (p:ℤ)^k ∣ gapGcd g) :
    let d := evenScores g
    let e := oddScores g
    ((¬ (p:ℤ) ∣ fermat d) ∧ (p:ℤ)^(2*k) ∣ (Matrix.of g).det*parityNorm (sum d) (sum e)) ∨
      (((¬ (p:ℤ) ∣ sum d) ∧ (p:ℤ)^(4*k) ∣ norm d) ∨
        ((p:ℤ)^(2*k) ∣ sum d ∧ (p:ℤ)^(2*k) ∣ norm d)) ∧
      (((¬ (p:ℤ) ∣ sum e) ∧ (p:ℤ)^(4*k) ∣ norm e) ∨
        ((p:ℤ)^(2*k) ∣ sum e ∧ (p:ℤ)^(2*k) ∣ norm e)) := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨B,C,D⟩ := score_cubes hg dv
  obtain ⟨u,v⟩ := score_units hg pp ((power_dvd kp).trans dv)
  have diff {a b : ℤ} (x : ((p:ℤ)^k)^2 ∣ a-B) (y : ((p:ℤ)^k)^2 ∣ b-B) : (p:ℤ)^(2*k) ∣ a-b := by
    rw [mul_comm 2 k,pow_mul,show a-b=(a-B)-(b-B) by ring]
    exact dvd_sub x y
  have h := prime_patterns away (n:=2*k) (by omega) _ _ u v
    (fun i j => diff (C i) (C j)) (fun i j => diff (D i) (D j)) (fun i j => diff (C i) (D j))
    (physical_data hg).1 (common_value hg).2
  rw [show 2*(2*k)=4*k by omega] at h
  have E : (sum (evenScores g))^3-(sum (oddScores g))^3 =
      (Matrix.of g).det*parityNorm (sum (evenScores g)) (sum (oddScores g)) := by
    rw [←sum_determinant]
    unfold parityNorm
    ring
  rw [E] at h
  exact h

/-- A prime power omitted by the Fermat value stays wholly in one
factor of the difference of the cubes of the sums. -/
theorem grid_unit_phase_budget {g : Grid ℤ} (hg : g ∈ candidates)
    {p k : ℕ} (pp : p.Prime) (away : ¬ (p:ℤ) ∣ 3) (kp : 0<k)
    (dv : (p:ℤ)^k ∣ gapGcd g) (unit : ¬ (p:ℤ) ∣ fermat (evenScores g)) :
    let Q := parityNorm (sum (evenScores g)) (sum (oddScores g))
    (((p:ℤ)^(2*k) ∣ (Matrix.of g).det) ∧ ¬ (p:ℤ) ∣ Q) ∨
      ((¬ (p:ℤ) ∣ (Matrix.of g).det) ∧ (p:ℤ)^(2*k) ∣ Q) := by
  let _ : Fact p.Prime := ⟨pp⟩
  let S := sum (evenScores g)
  let T := sum (oddScores g)
  have pu : ¬ (p:ℤ) ∣ S := by
    intro h
    exact unit (factor _ ▸ h.mul_right _)
  have dp : (p:ℤ)^(2*k) ∣ (Matrix.of g).det*parityNorm S T := by
    rcases grid_prime_patterns hg pp away kp dv with h|h
    · exact h.2
    · apply False.elim (unit _)
      rw [factor]
      have h₂ : 0<2*k := by omega
      have h₄ : 0<4*k := by omega
      rcases h.1 with h|h
      · exact ((power_dvd h₄).trans h.2).mul_left _
      · exact ((power_dvd h₂).trans h.1).mul_right _
  have diff : S-T=(Matrix.of g).det := sum_determinant g
  have pc := Nat.prime_iff_prime_int.mp pp
  by_cases same : (p:ℤ) ∣ (Matrix.of g).det
  · have other : ¬ (p:ℤ) ∣ parityNorm S T :=
      WholeSquareCrossNormCoupling.unit_quad away pu (diff.symm ▸ same)
    exact Or.inl ⟨((pc.coprime_iff_not_dvd.mpr other).pow_left).dvd_of_dvd_mul_right dp,other⟩
  · exact Or.inr ⟨same,((pc.coprime_iff_not_dvd.mpr same).pow_left).dvd_of_dvd_mul_left dp⟩

private theorem ramified_depth {n : ℕ} {a b : ℤ} (au : ¬ (3:ℤ) ∣ a)
    (dv : (3:ℤ)^(n+1) ∣ a^3-b^3) : (3:ℤ)^n ∣ a-b := by
  have cube : (3:ℤ) ∣ a^3-b^3 := (power_dvd (by omega : 0<n+1)).trans dv
  have same : (3:ℤ) ∣ a-b := by
    have t := dvd_add (dvd_sub cube (RootDeterminant.three_dvd_cube_sub a))
      (RootDeterminant.three_dvd_cube_sub b)
    rw [show a-b=(a^3-b^3-(a^3-a))+(b^3-b) by ring]
    exact t
  obtain ⟨r,hr⟩ := same
  let B := a^2-3*a*r+3*r^2
  have bu : ¬ (3:ℤ) ∣ B := by
    intro h
    have E : a^2=B+3*(a*r-r^2) := by dsimp [B]; ring
    have d : (3:ℤ) ∣ a^2 := E ▸ dvd_add h (dvd_mul_right ..)
    exact au (Int.prime_three.dvd_of_dvd_pow d)
  rw [pow_succ,show a^3-b^3=(a-b)*B*3 by
    dsimp [B]; rw [show b=a-3*r by linarith only [hr]]; ring] at dv
  have base : (3:ℤ)^n ∣ (a-b)*B := (mul_dvd_mul_iff_right (by decide : (3:ℤ)≠0)).mp dv
  exact ((Int.prime_three.coprime_iff_not_dvd.mpr bu).pow_left).dvd_of_dvd_mul_right base

/-- At the ramified prime the three scores in each parity agree to depth
`2*k-1`. Their sums contribute at least one further factor of three. -/
theorem grid_ramified_budget {g : Grid ℤ} (hg : g ∈ candidates)
    {k : ℕ} (kp : 0<k) (dv : (3:ℤ)^k ∣ gapGcd g) :
    let d := evenScores g
    let e := oddScores g
    ((3:ℤ) ∣ sum d ∧ (3:ℤ)^(4*k-2) ∣ norm d) ∧
    ((3:ℤ) ∣ sum e ∧ (3:ℤ)^(4*k-2) ∣ norm e) ∧
    (3:ℤ)^(4*k-1) ∣ fermat d := by
  obtain ⟨B,h₁,h₂⟩ := score_cubes hg dv
  have p : (3:ℤ) ∣ gapGcd g := (power_dvd kp).trans dv
  obtain ⟨u,v⟩ := score_units hg Nat.prime_three p
  let n := 2*k-1
  have np : 0<n := by dsimp [n]; omega
  have branch (d : Scores) (h : ∀ i, ((3:ℤ)^k)^2 ∣ (d i)^3-B)
      (un : ∀ i, ¬ (3:ℤ) ∣ d i) : (3:ℤ) ∣ sum d ∧ (3:ℤ)^(2*n) ∣ norm d := by
    have D (i j : I) : (3:ℤ)^n ∣ d i-d j := by
      apply ramified_depth (un i)
      rw [show n+1=k*2 by dsimp [n]; omega,pow_mul,
        show (d i)^3-(d j)^3=((d i)^3-B)-((d j)^3-B) by ring]
      exact dvd_sub (h i) (h j)
    constructor
    · unfold sum
      rw [show d 0+d 1+d 2=3*d 0-((d 0-d 1)+(d 0-d 2)) by ring]
      exact dvd_sub (dvd_mul_right ..) (dvd_add ((power_dvd np).trans (D 0 1))
        ((power_dvd np).trans (D 0 2)))
    · unfold norm
      rw [mul_comm 2 n,pow_mul,pow_two ((3:ℤ)^n),pow_two (d 0-d 1)]
      exact dvd_add (mul_dvd_mul (D 0 1) (D 0 1)) (mul_dvd_mul (D 0 2) (D 1 2))
  have A := branch _ h₁ u
  have B' := branch _ h₂ v
  have c := mul_dvd_mul A.1 A.2
  rw [←pow_succ',show 2*n+1=4*k-1 by dsimp [n]; omega,←factor] at c
  rw [show 2*n=4*k-2 by dsimp [n]; omega] at A B'
  exact ⟨A,B',c⟩

private theorem prime_square_dvd {D : ℕ} (d : D≠0) {N : ℤ}
    (power : ∀ p : ℕ, p.Prime → p ∣ D → (p:ℤ)^(2*D.factorization p) ∣ N) :
    (D:ℤ)^2 ∣ N := by
  by_cases z : N=0
  · simp [z]
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ d) (Int.natAbs_ne_zero.mpr z)).mp
  rw [Nat.factorization_pow]
  intro p
  change 2*D.factorization p≤N.natAbs.factorization p
  by_cases k : D.factorization p=0
  · simp [k]
  · have key := Nat.mem_primeFactors.mp (Nat.support_factorization (n:=D) ▸ Finsupp.mem_support_iff.mpr k)
    have v := Int.natAbs_dvd_natAbs.mpr (power p key.1 key.2.1)
    rw [Int.natAbs_pow,Int.natAbs_natCast] at v
    exact (key.1.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr z)).mp v

/-- Prime support can vary with the grid and the divisor. For balanced
phases on both triples, the entire square of that divisor fits in the
ordinary determinant. -/
theorem grid_balanced_block {g : Grid ℤ} (hg : g ∈ candidates) {D : ℕ} (dp : 0<D)
    (dg : (D:ℤ) ∣ gapGcd g)
    (phase : ∀ p : ℕ, p.Prime → p ∣ D → Balanced p (evenScores g) ∧ Balanced p (oddScores g)) :
    (D:ℤ)^2 ∣ (Matrix.of g).det := by
  apply prime_square_dvd dp.ne'
  intro p pp pd
  let _ : Fact p.Prime := ⟨pp⟩
  let k := D.factorization p
  have dv : (p:ℤ)^k ∣ (D:ℤ) := by
    exact_mod_cast (pp.pow_dvd_iff_le_factorization dp.ne').mpr (le_refl k)
  obtain ⟨B,h₁,h₂⟩ := score_cubes hg (dv.trans dg)
  have diff {a b : ℤ} (x : ((p:ℤ)^k)^2 ∣ a-B) (y : ((p:ℤ)^k)^2 ∣ b-B) : (p:ℤ)^(2*k) ∣ a-b := by
    rw [mul_comm 2 k,pow_mul,show a-b=(a-B)-(b-B) by ring]
    exact dvd_sub x y
  obtain ⟨E,O⟩ := phase p pp pd
  have e := (balanced_phase E.1 E.2.1 E.2.2 (diff (h₁ 0) (h₁ 1)) (diff (h₁ 0) (h₁ 2))).1
  have o := (balanced_phase O.1 O.2.1 O.2.2 (diff (h₂ 0) (h₂ 1)) (diff (h₂ 0) (h₂ 2))).1
  rw [←sum_determinant]
  exact dvd_sub e o

#print axioms score_cubes
#print axioms score_units
#print axioms prime_patterns
#print axioms grid_prime_patterns
#print axioms grid_unit_phase_budget
#print axioms grid_ramified_budget
#print axioms grid_balanced_block

end OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm
