import WholeSquarePivotDenominatorEscape
import WholeSquareRarityCount

/-! One homogeneous Euler branch in the primitive eight-root count. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityEulerDensity

open WholeSquareRarityCount (Cross I)
open WholeSquarePivotDenominatorEscape (ellipse ellipse_minus_one_mod31)
open WholeSquareMovingUnits (rawRoot)
open scoped Classical BigOperators

def root {R : Type*} [CommRing R] (n m : R) : Fin 8 → R :=
  ![26048*n^2+26048*n*m-21904*m^2, 136456*n^2+168424*n*m+46546*m^2,
    113220*n^2+178932*n*m+45177*m^2, 103452*n^2+80364*n*m-12321*m^2,
    181596*n^2+414252*n*m+220335*m^2, 195064*n^2+418840*n*m+221038*m^2,
    140676*n^2+1332*n*m-20535*m^2, 157048*n^2+35224*n*m-2738*m^2]

theorem specialize (n : ℤ) (i : Fin 8) : root n 1 i = rawRoot n i := by
  fin_cases i <;> simp [root,rawRoot]

def values {R : Type*} [CommRing R] (n m : R) : I → I → R :=
  ![![(root n m 0)^3,(root n m 3)^3,(root n m 4)^3],
    ![(root n m 2)^3,(root n m 1)^3,(root n m 5)^3],
    ![(root n m 6)^3,(root n m 7)^3,(root n m 4)^3+(root n m 6)^3-(root n m 0)^3]]

theorem values_specialize (n : ℤ) (i j : I) : values n 1 i j = ellipse n i j := by
  fin_cases i <;> fin_cases j <;> simp [values,ellipse,specialize]

theorem closures {R : Type*} [CommRing R] (n m : R) :
    (root n m 0)^3 + (root n m 1)^3 = (root n m 2)^3 + (root n m 3)^3 ∧
    (root n m 0)^3 + (root n m 5)^3 = (root n m 2)^3 + (root n m 4)^3 ∧
    (root n m 0)^3 + (root n m 7)^3 = (root n m 6)^3 + (root n m 3)^3 := by
  refine ⟨?_,?_,?_⟩ <;> simp [root] <;> ring

theorem fixed_euler_fibre {R : Type*} [CommRing R] (n m : R) :
    4*(root n m 0 + root n m 1) = 3*(root n m 2 + root n m 3) := by
  simp [root]
  ring

def cross (n m : ℤ) : Cross :=
  ⟨![root n m 0,root n m 3,root n m 4],![root n m 0,root n m 2,root n m 6]⟩

theorem cross_values (n m : ℤ) (i j : I) : (cross n m).value i j = values n m i j := by
  obtain ⟨a,b,c⟩ := closures n m
  fin_cases i <;> fin_cases j <;> simp [cross,Cross.value,values] <;> omega

def resultant : ℤ := 119505420288
def modulus : ℤ := 31*resultant

theorem bezout {R : Type*} [CommRing R] (n m : R) :
    119505420288*n^3 =
      -3589518*n*root n m 0 + 455877*m*root n m 0 +
      2058976*n*root n m 3 - 810448*m*root n m 3 ∧
    119505420288*m^3 =
      -1599312*n*root n m 0 - 6414984*m*root n m 0 +
      402688*n*root n m 3 + 1705088*m*root n m 3 := by
  constructor <;> simp [root] <;> ring

theorem no_common_zero {K : Type*} [Field K] [CharZero K] {n m : K}
    (a : root n m 0 = 0) (b : root n m 3 = 0) : n=0 ∧ m=0 := by
  obtain ⟨hn,hm⟩ := bezout n m
  simp only [a,b,mul_zero,add_zero,sub_zero] at hn hm
  exact ⟨(pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp hn).resolve_left (by norm_num)),
    (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp hm).resolve_left (by norm_num))⟩

theorem recover_monomials {R : Type*} [CommRing R] (n m : R) :
    201867264*n^2 = -1554*root n m 0 + 481*root n m 3 + 1369*root n m 6 ∧
    201867264*n*m = 372*root n m 0 + 2422*root n m 3 - 1850*root n m 6 := by
  constructor <;> simp [root] <;> ring

/-- The projective cross recovers the binary parameter using three entries. -/
theorem projective_parameter {n m n' m' s : ℚ} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (a : root n m 0 = s*root n' m' 0) (b : root n m 3 = s*root n' m' 3)
    (c : root n m 6 = s*root n' m' 6) : n*m'=n'*m := by
  obtain ⟨e,f⟩ := recover_monomials n m
  obtain ⟨e',f'⟩ := recover_monomials n' m'
  rw [a,b,c] at e f
  have e₂ : n^2=s*n'^2 := by linear_combination (e-s*e')/201867264
  have em : n*m=s*(n'*m') := by linear_combination (f-s*f')/201867264
  apply mul_left_cancel₀ (mul_ne_zero hn hn')
  have h : n^2*(n'*m')=(n*m)*n'^2 := by rw [e₂,em]; ring
  linear_combination h

theorem cross_injective {n m n' m' : ℤ} (hn : 0 < n) (hn' : 0 < n')
    (h : cross n m = cross n' m') : n=n' ∧ m=m' := by
  have a : root n m 0 = root n' m' 0 := congrArg (fun A : Cross => A.row 0) h
  have b : root n m 3 = root n' m' 3 := congrArg (fun A : Cross => A.row 1) h
  have c : root n m 6 = root n' m' 6 := congrArg (fun A : Cross => A.col 2) h
  obtain ⟨e,f⟩ := recover_monomials n m
  obtain ⟨e',f'⟩ := recover_monomials n' m'
  rw [a,b,c] at e f
  have ns : n^2=n'^2 := by linarith only [e,e']
  have nm : n*m=n'*m' := by linarith only [f,f']
  have nn : n=n' := (sq_eq_sq_iff_eq_or_eq_neg.mp ns).resolve_right (by omega)
  subst n'
  exact ⟨rfl,mul_left_cancel₀ hn.ne' nm⟩

theorem root_modeq {n m n' m' k : ℤ} (hn : n ≡ n' [ZMOD k])
    (hm : m ≡ m' [ZMOD k]) (i : Fin 8) : root n m i ≡ root n' m' i [ZMOD k] := by
  have pair (a b : ℤ) : a*n^2+b*n*m ≡ a*n'^2+b*n'*m' [ZMOD k] :=
    ((hn.pow 2).mul_left a).add ((hn.mul_left b).mul hm)
  have add (a b c : ℤ) := (pair a b).add ((hm.pow 2).mul_left c)
  have sub (a b c : ℤ) := (pair a b).sub ((hm.pow 2).mul_left c)
  fin_cases i
  · exact sub 26048 26048 21904
  · exact add 136456 168424 46546
  · exact add 113220 178932 45177
  · exact sub 103452 80364 12321
  · exact add 181596 414252 220335
  · exact add 195064 418840 221038
  · exact sub 140676 1332 20535
  · exact sub 157048 35224 2738

private theorem anchor_unit : 1676171*root (-1:ℤ) 1 0 +
    3410141*root (-1:ℤ) 1 3 - 18*root (-1:ℤ) 1 6 = 1 := by
  decide +kernel

theorem prime_dvd_resultant {n m : ℤ} (cop : IsCoprime n m) {p : ℕ} (pp : p.Prime)
    (a : (p:ℤ) ∣ root n m 0) (b : (p:ℤ) ∣ root n m 3) : (p:ℤ) ∣ resultant := by
  obtain ⟨en,em⟩ := bezout n m
  have dv (x y : ℤ) (h : (p:ℤ) ∣ y) : (p:ℤ) ∣ x*y := dvd_mul_of_dvd_right h x
  have dn : (p:ℤ) ∣ resultant*n^3 := by
    rw [resultant,en]
    exact dvd_sub (dvd_add (dvd_add (dv _ _ a) (dv _ _ a)) (dv _ _ b)) (dv _ _ b)
  have dm : (p:ℤ) ∣ resultant*m^3 := by
    rw [resultant,em]
    exact dvd_add (dvd_add (dvd_sub (dv _ _ a) (dv _ _ a)) (dv _ _ b)) (dv _ _ b)
  by_contra hn
  have pi := Nat.prime_iff_prime_int.mp pp
  have nn := pi.dvd_of_dvd_pow ((pi.dvd_mul.mp dn).resolve_left hn)
  have mn := pi.dvd_of_dvd_pow ((pi.dvd_mul.mp dm).resolve_left hn)
  obtain ⟨u,v,e⟩ := cop
  have one : (p:ℤ) ∣ 1 := e ▸ dvd_add (dv u n nn) (dv v m mn)
  exact pp.not_dvd_one (by exact_mod_cast one)

def Branch (n m : ℤ) : Prop :=
  IsCoprime n m ∧ n ≡ -1 [ZMOD modulus] ∧ m ≡ 1 [ZMOD modulus]

/-- The whole branch has primitive anchors, with fixed common gcd one. -/
theorem branch_primitive {n m : ℤ} (h : Branch n m) : (cross n m).primitive := by
  rintro p pp ⟨row,col⟩
  have a : (p:ℤ) ∣ root n m 0 := row 0
  have b : (p:ℤ) ∣ root n m 3 := row 1
  have c : (p:ℤ) ∣ root n m 6 := col 2
  have dp := prime_dvd_resultant h.1 pp a b
  have mod : (p:ℤ) ∣ modulus := dvd_mul_of_dvd_right dp _
  have lift (i : Fin 8) (v : (p:ℤ) ∣ root n m i) : (p:ℤ) ∣ root (-1:ℤ) 1 i := by
    have eq := root_modeq (h.2.1.of_dvd mod) (h.2.2.of_dvd mod) i
    exact (Int.modEq_zero_iff_dvd.mp (eq.symm.trans (Int.modEq_zero_iff_dvd.mpr v)))
  have one : (p:ℤ) ∣ 1 := by
    rw [← anchor_unit]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (lift 0 a) _)
      (dvd_mul_of_dvd_right (lift 3 b) _)) (dvd_mul_of_dvd_right (lift 6 c) _)
  exact pp.not_dvd_one (by exact_mod_cast one)

theorem values_modeq {n m n' m' k : ℤ} (hn : n ≡ n' [ZMOD k])
    (hm : m ≡ m' [ZMOD k]) (i j : I) : values n m i j ≡ values n' m' i j [ZMOD k] := by
  fin_cases i <;> fin_cases j <;> simp only [values] <;>
    first
    | exact (root_modeq hn hm _).pow 3
    | exact (((root_modeq hn hm 4).pow 3).add ((root_modeq hn hm 6).pow 3)).sub
        ((root_modeq hn hm 0).pow 3)

theorem branch_mod31 {n m : ℤ} (h : Branch n m) :
    ∀ x : ZMod 31, x^3 ≠ ((cross n m).value 2 2 : ZMod 31) := by
  have mod : (31:ℤ) ∣ modulus := dvd_mul_right _ _
  have eq := values_modeq (h.2.1.of_dvd mod) (h.2.2.of_dvd mod) 2 2
  rw [values_specialize,←cross_values] at eq
  rw [(ZMod.intCast_eq_intCast_iff _ _ 31).mpr eq]
  exact ellipse_minus_one_mod31

private theorem cubeMono : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

theorem root_band {n m : ℤ} (hn : 0 < n) (hm : 0 ≤ m) (small : 100*m ≤ n) :
    0 < root n m 0 ∧ root n m 0 < root n m 3 ∧ root n m 3 < root n m 2 ∧
    root n m 2 < root n m 1 ∧ root n m 1 < root n m 6 ∧ root n m 6 < root n m 7 ∧
    root n m 7 < root n m 4 ∧ root n m 4 < root n m 5 ∧ root n m 5 < 200000*n^2 := by
  have n2 : 0 < n^2 := sq_pos_of_pos hn
  have nm : 0 ≤ n*m := mul_nonneg hn.le hm
  have nm_le := mul_le_mul_of_nonneg_left small hn.le
  have m2_le := mul_le_mul small small (mul_nonneg (by norm_num : (0:ℤ) ≤ 100) hm) hn.le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [root] <;>
    nlinarith only [n2,nm,nm_le,m2_le,sq_nonneg m]

theorem missing_band {n m : ℤ} (hn : 0 < n) (hm : 0 ≤ m) (small : 100*m ≤ n) :
    (200000*n^2)^3 < values n m 2 2 ∧ values n m 2 2 < (220000*n^2)^3 := by
  have n2 : 0 < n^2 := sq_pos_of_pos hn
  have nm : 0 ≤ n*m := mul_nonneg hn.le hm
  have nm_le := mul_le_mul_of_nonneg_left small hn.le
  have m2_le := mul_le_mul small small (mul_nonneg (by norm_num : (0:ℤ) ≤ 100) hm) hn.le
  have a : root n m 0 < 27000*n^2 := by
    simp [root]
    nlinarith only [n2,nm_le,sq_nonneg m]
  have u : 180000*n^2 < root n m 4 ∧ root n m 4 < 190000*n^2 := by
    constructor <;> simp [root] <;>
      nlinarith only [n2,nm,nm_le,m2_le,sq_nonneg m]
  have s : 140000*n^2 < root n m 6 ∧ root n m 6 < 145000*n^2 := by
    constructor <;> simp [root] <;>
      nlinarith only [n2,nm,nm_le,m2_le,sq_nonneg m]
  change _ < (root n m 4)^3+(root n m 6)^3-(root n m 0)^3 ∧
    (root n m 4)^3+(root n m 6)^3-(root n m 0)^3 < _
  have np := pow_pos hn 6
  constructor
  · nlinarith only [np,cubeMono a,cubeMono u.1,cubeMono s.1]
  · have ap := pow_pos (root_band hn hm small).1 3
    nlinarith only [np,ap,cubeMono u.2,cubeMono s.2]

private def order : Fin 9 → I × I :=
  ![(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(0,2),(1,2),(2,2)]

private theorem distinct_values {n m : ℤ} (hn : 0 < n) (hm : 0 ≤ m) (sm : 100*m ≤ n) :
    (values n m).Injective2 := by
  obtain ⟨p,h1,h2,h3,h4,h5,h6,h7,h8⟩ := root_band hn hm sm
  have big := (cubeMono h8).trans (missing_band hn hm sm).1
  have onto : Function.Surjective order := by decide +kernel
  have mono : StrictMono (fun z : Fin 9 => values n m (order z).1 (order z).2) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro z
    fin_cases z
    · exact cubeMono h1
    · exact cubeMono h2
    · exact cubeMono h3
    · exact cubeMono h4
    · exact cubeMono h5
    · exact cubeMono h6
    · exact cubeMono h7
    · exact big
  intro i k j l eq
  obtain ⟨x,hx⟩ := onto (i,j)
  obtain ⟨y,hy⟩ := onto (k,l)
  have he : x=y := mono.injective (by simpa only [hx,hy] using eq)
  have pair_eq := hx.symm.trans ((congrArg order he).trans hy)
  exact ⟨congrArg Prod.fst pair_eq,congrArg Prod.snd pair_eq⟩

def Nonclosing (B : ℤ) (A : Cross) : Prop :=
  A.admissible B ∧ A.closes 1 1 ∧ A.closes 1 2 ∧ A.closes 2 1 ∧
    ∀ x : ZMod 31, x^3 ≠ (A.value 2 2 : ZMod 31)

/-- Every primitive pair in the band gives a member of the three-closure set
and is deleted by the archived fourth-corner obstruction. -/
theorem branch_nonclosing {B n m : ℤ} (branch : Branch n m)
    (hn : 0 < n) (hm : 0 ≤ m) (small : 100*m ≤ n)
    (lo : B ≤ 200000*n^2) (hi : 220000*n^2 ≤ 2*B) :
    Nonclosing B (cross n m) := by
  obtain ⟨p,h1,h2,h3,h4,h5,h6,h7,h8⟩ := root_band hn hm small
  obtain ⟨lb,ub⟩ := missing_band hn hm small
  have row : StrictMono (cross n m).row := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact h1
    · exact h2.trans (h3.trans (h4.trans (h5.trans h6)))
  have col : StrictMono (cross n m).col := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact h1.trans h2
    · exact h3.trans h4
  refine ⟨⟨rfl,row,col,?_,?_,?_,?_,branch_primitive branch⟩,?_,?_,?_,
    branch_mod31 branch⟩
  · intro i
    exact ⟨p.trans_le (row.monotone (Fin.zero_le i)),p.trans_le (col.monotone (Fin.zero_le i))⟩
  · intro i j k l eq
    simp only [cross_values] at eq
    exact distinct_values hn hm small eq
  · rw [cross_values]
    exact (cubeMono.monotone lo).trans lb.le
  · rw [cross_values]
    exact ub.trans_le (cubeMono.monotone hi)
  · exact ⟨root n m 1,(cross_values n m 1 1).symm⟩
  · exact ⟨root n m 5,(cross_values n m 1 2).symm⟩
  · exact ⟨root n m 7,(cross_values n m 2 1).symm⟩

def nParam (N i : ℕ) : ℤ := modulus * (2000*(N:ℤ)+i)-1
def mParam (N j : ℕ) : ℤ := modulus * (10*(N:ℤ)+j)+1

theorem parameter_box {N i j : ℕ} (hN : 0 < N) (hi : i < N) (hj : j < N) :
    1999*modulus*N ≤ nParam N i ∧ nParam N i ≤ 2001*modulus*N ∧
      0 < mParam N j ∧ mParam N j ≤ 11*modulus*N ∧
      100*mParam N j ≤ nParam N i := by
  have pos : 0 < modulus := by norm_num [modulus,resultant]
  have ni : 0 ≤ (i:ℤ) := by positivity
  have nj : 0 ≤ (j:ℤ) := by positivity
  have ip : (i:ℤ) < N := by exact_mod_cast hi
  have jp : (j:ℤ) < N := by exact_mod_cast hj
  have NN : (1:ℤ) ≤ N := by exact_mod_cast hN
  have lower := mul_le_mul_of_nonneg_left NN pos.le
  have ilt := mul_lt_mul_of_pos_left ip pos
  have jlt := mul_lt_mul_of_pos_left jp pos
  have iprod := mul_nonneg pos.le ni
  have jprod := mul_nonneg pos.le nj
  have q : 1 ≤ modulus*(N:ℤ) := by linarith only [lower,pos]
  have nl : 1999*modulus*N ≤ nParam N i := by dsimp [nParam]; nlinarith only [q,iprod]
  have nu : nParam N i ≤ 2001*modulus*N := by dsimp [nParam]; nlinarith only [ilt]
  have mp : 0 < mParam N j := by dsimp [mParam]; nlinarith only [q,jprod]
  have mu : mParam N j ≤ 11*modulus*N := by
    have jgap : (j:ℤ)+1 ≤ N := by omega
    have z := mul_le_mul_of_nonneg_left jgap pos.le
    dsimp [mParam]
    nlinarith only [z,pos]
  exact ⟨nl,nu,mp,mu,by nlinarith only [nl,mu,q]⟩

theorem parameter_branch {N i j : ℕ} (cop : IsCoprime (nParam N i) (mParam N j)) :
    Branch (nParam N i) (mParam N j) := by
  refine ⟨cop,?_ ,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(2000*(N:ℤ)+i),?_⟩
    dsimp [nParam]
    ring
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(10*(N:ℤ)+j),?_⟩
    dsimp [mParam]
    ring

noncomputable def coprimePairs (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range N).product (Finset.range N)).filter
    (fun p => IsCoprime (nParam N p.1) (mParam N p.2))

private def dividesIndices (N p : ℕ) (f : ℕ → ℤ) : Finset ℕ :=
  (Finset.range N).filter (fun i => (p:ℤ) ∣ f i)

private theorem divides_indices_card (N p : ℕ) (pp : p.Prime)
    {a b : ℤ} (hb : b=1 ∨ b= -1) :
    (dividesIndices N p (fun i => modulus*(a+i)+b)).card ≤ N/p+1 := by
  let indices := dividesIndices N p (fun i => modulus*(a+i)+b)
  have maps : Set.MapsTo (fun i : ℕ => i/p) (↑indices) (↑(Finset.range (N/p+1))) := by
    intro i hi
    have ilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ilt.le))
  rw [← Finset.card_range (N/p+1)]
  apply Finset.card_le_card_of_injOn _ maps
  intro i hi j hj hq
  have di := (Finset.mem_filter.mp hi).2
  have dj := (Finset.mem_filter.mp hj).2
  have nM : ¬ (p:ℤ) ∣ modulus := by
    intro div
    have db : (p:ℤ) ∣ b := by
      rw [show b = (modulus*(a+i)+b)-modulus*(a+i) by ring]
      exact dvd_sub di (dvd_mul_of_dvd_left div (a+i))
    have d1 : (p:ℤ) ∣ 1 := by rcases hb with rfl|rfl <;> simpa using db
    exact pp.not_dvd_one (by exact_mod_cast d1)
  have delta : (p:ℤ) ∣ modulus*((j:ℤ)-i) := by
    rw [show modulus*((j:ℤ)-i) = (modulus*(a+j)+b)-(modulus*(a+i)+b) by ring]
    exact dvd_sub dj di
  have di' := ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp delta).resolve_left nM
  have eq : i%p = j%p := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr di')
  have h₁ := Nat.mod_add_div i p
  have h₂ := Nat.mod_add_div j p
  change i/p=j/p at hq
  rw [eq,hq] at h₁
  exact h₁.symm.trans h₂

private def badAt (N p : ℕ) : Finset (ℕ × ℕ) :=
  if p.Prime then (dividesIndices N p (nParam N)).product (dividesIndices N p (mParam N))
  else ∅

private theorem bad_at_card (N p : ℕ) :
    (badAt N p).card ≤ (N/p+1)^2 := by
  by_cases hp : p.Prime
  · simp only [badAt, if_pos hp, pow_two]
    have ha := divides_indices_card N p hp (a:=2000*(N:ℤ)) (b:= -1) (Or.inr rfl)
    have hb := divides_indices_card N p hp (a:=10*(N:ℤ)) (b:=1) (Or.inl rfl)
    have cp : ((dividesIndices N p (nParam N)).product (dividesIndices N p (mParam N))).card =
        (dividesIndices N p (nParam N)).card * (dividesIndices N p (mParam N)).card :=
      Finset.card_product _ _
    rw [cp]
    change (dividesIndices N p (fun i => modulus*(2000*(N:ℤ)+i)-1)).card *
      (dividesIndices N p (fun i => modulus*(10*(N:ℤ)+i)+1)).card ≤ _
    simpa only [sub_eq_add_neg] using Nat.mul_le_mul ha hb
  · simp [badAt,hp]

/-- Every lost pair is counted by a prime up to 2012 times the side length.
The displayed sum extends that union bound to all integers in the range. -/
theorem primitive_pair_union_bound (N : ℕ) :
    N^2 ≤ (coprimePairs N).card + ∑ d ∈ Finset.range (2012*N), (N/(d+2)+1)^2 := by
  classical
  let box := (Finset.range N).product (Finset.range N)
  let bad := box.filter (fun ij => ¬ IsCoprime (nParam N ij.1) (mParam N ij.2))
  let carrier := Finset.range (2012*N)
  have subset : bad ⊆ carrier.biUnion (fun d => badAt N (d+2)) := by
    intro ij h
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hb
    have ih := Finset.mem_range.mp hi
    have jh := Finset.mem_range.mp hj
    have ng : Int.gcd (nParam N ij.1) (mParam N ij.2) ≠ 1 :=
      fun e => hc (Int.isCoprime_iff_gcd_eq_one.mpr e)
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ng
    have pd' : (p:ℤ) ∣ (Int.gcd (nParam N ij.1) (mParam N ij.2):ℤ) := by exact_mod_cast pd
    have dn := pd'.trans (Int.gcd_dvd_left (nParam N ij.1) (mParam N ij.2))
    have dm := pd'.trans (Int.gcd_dvd_right (nParam N ij.1) (mParam N ij.2))
    have no : ¬ (p:ℤ) ∣ modulus := by
      intro md
      have one : (p:ℤ) ∣ 1 := by
        have := dvd_sub (dvd_mul_of_dvd_left md (2000*(N:ℤ)+ij.1)) dn
        simpa [nParam] using this
      exact hp.not_dvd_one (by exact_mod_cast one)
    have total : (p:ℤ) ∣ modulus*(2010*(N:ℤ)+ij.1+ij.2) := by
      rw [show modulus*(2010*(N:ℤ)+ij.1+ij.2) =
        nParam N ij.1 + mParam N ij.2 by unfold nParam mParam; ring]
      exact dvd_add dn dm
    have dT := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp total).resolve_left no
    have low : 0 < 2010*(N:ℤ)+ij.1+ij.2 := by omega
    have ple : (p:ℤ) ≤ 2010*(N:ℤ)+ij.1+ij.2 := Int.le_of_dvd low dT
    have pe : p-2+2=p := by have := hp.two_le; omega
    refine Finset.mem_biUnion.mpr ⟨p-2,Finset.mem_range.mpr (by omega),?_⟩
    rw [pe,badAt,if_pos hp]
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hi,dn⟩,Finset.mem_filter.mpr ⟨hj,dm⟩⟩
  have bound : bad.card ≤ ∑ d ∈ Finset.range (2012*N), (N/(d+2)+1)^2 :=
    (Finset.card_le_card subset).trans <|
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => bad_at_card N (d+2))
  have eq : (coprimePairs N).card + bad.card = N^2 := calc
    _ = box.card := Finset.card_filter_add_card_filter_not (s:=box)
      (fun p => IsCoprime (nParam N p.1) (mParam N p.2))
    _ = N*N := (Finset.card_product (Finset.range N) (Finset.range N)).trans (by simp)
    _ = _ := by rw [pow_two]
  omega

private theorem inv_square_sum_succ (L : ℕ) :
    (∑ d ∈ Finset.range (L+1), (1:ℚ)/((d:ℚ)+2)^2) ≤ 3/4-1/((L:ℚ)+2) := by
  induction L with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have a : 0 < (k:ℚ)+2 := by positivity
    have b : 0 < (k:ℚ)+1+2 := by positivity
    apply (add_le_add ih (le_refl (1/((k:ℚ)+1+2)^2))).trans
    field_simp [a.ne',b.ne']
    nlinarith

private theorem inv_square_sum (L : ℕ) :
    (∑ d ∈ Finset.range L, (1:ℚ)/((d:ℚ)+2)^2) ≤ 3/4 := by
  cases L with
  | zero => norm_num
  | succ k =>
    exact (inv_square_sum_succ k).trans (sub_le_self _ (by positivity))

private theorem inv_sum (L K : ℕ) (hK : 0 < K) :
    (∑ d ∈ Finset.range L, (1:ℚ)/((d:ℚ)+2)) ≤ K+(L:ℚ)/K := by
  have local_bound (d : ℕ) : (1:ℚ)/((d:ℚ)+2) ≤ (if d<K then 1 else 0)+1/(K:ℚ) := by
    have pd : 0 < (d:ℚ)+2 := by positivity
    by_cases h : d<K
    · rw [if_pos h]
      have e : (1:ℚ)/((d:ℚ)+2) ≤ 1 := (div_le_iff₀ pd).mpr (by
        have : 0 ≤ (d:ℚ) := by positivity
        linarith)
      exact e.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h,zero_add]
      have hk : (K:ℚ) ≤ (d:ℚ) := by exact_mod_cast (le_of_not_gt h)
      exact one_div_le_one_div_of_le (by exact_mod_cast hK) (by linarith)
  have cards : ((Finset.range L).filter (fun d => d<K)).card ≤ K := by
    calc
      _ ≤ (Finset.range K).card :=
        Finset.card_le_card (fun d h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
      _ = K := Finset.card_range K
  have filtered :
      (∑ d ∈ Finset.range L, (if d<K then (1:ℚ) else 0)) ≤ K := by
    rw [← Finset.sum_filter]
    simpa using (show (((Finset.range L).filter (fun d => d<K)).card:ℚ) ≤ K by exact_mod_cast cards)
  calc
    _ ≤ ∑ d ∈ Finset.range L, ((if d<K then (1:ℚ) else 0)+1/(K:ℚ)) :=
      Finset.sum_le_sum (fun d _ => local_bound d)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      exact add_le_add filtered le_rfl

private theorem union_sum_bound {N : ℕ} (hN : 10000000 ≤ N) :
    ((∑ d ∈ Finset.range (2012*N), (N/(d+2)+1)^2 : ℕ) : ℚ) ≤ (13/16)*(N:ℚ)^2 := by
  let L := 2012*N
  have term (d : ℕ) : (((N/(d+2)+1 : ℕ):ℚ))^2 ≤ ((N:ℚ)/((d:ℚ)+2)+1)^2 := by
    have v : ((N/(d+2):ℕ):ℚ) ≤ (N:ℚ)/((d:ℚ)+2) := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using
        (Nat.cast_div_le (α:=ℚ) (m:=N) (n:=d+2))
    have step : ((N/(d+2)+1:ℕ):ℚ) ≤ (N:ℚ)/((d:ℚ)+2)+1 := by
      simpa only [Nat.cast_add,Nat.cast_one] using add_le_add v (le_refl (1:ℚ))
    exact pow_le_pow_left₀ (by positivity) step 2
  have identity (d : ℕ) :
      ((N:ℚ)/((d:ℚ)+2)+1)^2 =
        (N:ℚ)^2*(1/((d:ℚ)+2)^2)+(2*(N:ℚ))*(1/((d:ℚ)+2))+1 := by
    rw [← one_div_pow,div_eq_mul_one_div (N:ℚ)]
    ring
  have expand : (∑ d ∈ Finset.range L, ((N:ℚ)/((d:ℚ)+2)+1)^2) =
      (N:ℚ)^2*(∑ d ∈ Finset.range L, 1/((d:ℚ)+2)^2) +
        (2*(N:ℚ))*(∑ d ∈ Finset.range L, 1/((d:ℚ)+2)) + L := by
    simp only [identity,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one]
  have sq := mul_le_mul_of_nonneg_left (inv_square_sum L) (sq_nonneg (N:ℚ))
  have lin := mul_le_mul_of_nonneg_left (inv_sum L 128768 (by decide))
    (show 0 ≤ 2*(N:ℚ) by positivity)
  have kn : (8305536:ℚ) ≤ N := by
    exact_mod_cast (show 8305536 ≤ N by omega)
  have kMul := mul_le_mul_of_nonneg_right kn (show 0 ≤ (N:ℚ) by positivity)
  change ((∑ d ∈ Finset.range L, (N/(d+2)+1)^2 : ℕ) : ℚ) ≤ _
  calc
    _ ≤ ∑ d ∈ Finset.range L, ((N:ℚ)/((d:ℚ)+2)+1)^2 := by
      push_cast
      exact Finset.sum_le_sum (fun d _ => by simpa only [Nat.cast_add,Nat.cast_one] using term d)
    _ ≤ _ := by
      rw [expand]
      dsimp [L] at lin ⊢
      push_cast at lin ⊢
      nlinarith only [sq,lin,kMul]

theorem coprime_count {N : ℕ} (hN : 10000000 ≤ N) :
    3*N^2 ≤ 16*(coprimePairs N).card := by
  have lb : (N:ℚ)^2 ≤ (coprimePairs N).card +
      ((∑ d ∈ Finset.range (2012*N), (N/(d+2)+1)^2 : ℕ) : ℚ) := by
    exact_mod_cast primitive_pair_union_bound N
  have h : 3*(N:ℚ)^2 ≤ 16*((coprimePairs N).card:ℚ) := by
    linarith only [lb,union_sum_bound hN]
  exact_mod_cast h

theorem exact_card_transfer {B : ℤ} {N : ℕ} (hN : 0 < N)
    (lo : B ≤ 200000*(1999*modulus*N)^2)
    (hi : 220000*(2001*modulus*N)^2 ≤ 2*B) :
    ∃ C : Finset Cross, C.card = (coprimePairs N).card ∧ ∀ A ∈ C, Nonclosing B A := by
  classical
  let enc (p : ℕ × ℕ) := cross (nParam N p.1) (mParam N p.2)
  have spec (p : ℕ × ℕ) (hp : p ∈ coprimePairs N) :
      p.1 < N ∧ p.2 < N ∧ Branch (nParam N p.1) (mParam N p.2) := by
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hp
    have ij := Finset.mem_product.mp hm
    exact ⟨Finset.mem_range.mp ij.1,Finset.mem_range.mp ij.2,parameter_branch hc⟩
  have pos (p : ℕ × ℕ) (hp : p ∈ coprimePairs N) : 0 < nParam N p.1 := by
    have z := (parameter_box hN (spec p hp).1 (spec p hp).2.1).1
    have hM : 0 < modulus := by norm_num [modulus,resultant]
    have hNZ : 0 < (N:ℤ) := by exact_mod_cast hN
    exact (by positivity : 0 < 1999*modulus*(N:ℤ)).trans_le z
  refine ⟨(coprimePairs N).image enc,Finset.card_image_of_injOn ?_,?_⟩
  · intro p hp q hq e
    obtain ⟨a,b⟩ := cross_injective (pos p hp) (pos q hq) e
    have nm : modulus ≠ 0 := by norm_num [modulus,resultant]
    have na : (2000*(N:ℤ)+p.1) = 2000*(N:ℤ)+q.1 := by
      apply mul_left_cancel₀ nm
      simpa only [nParam,sub_left_inj] using a
    have mb : (10*(N:ℤ)+p.2) = 10*(N:ℤ)+q.2 := by
      apply mul_left_cancel₀ nm
      simpa only [mParam,add_left_inj] using b
    exact Prod.ext (by omega) (by omega)
  · intro A hA
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ip,jp,br⟩ := spec p hp
    obtain ⟨nl,nu,mp,mu,slope⟩ := parameter_box hN ip jp
    have hM : 0 < modulus := by norm_num [modulus,resultant]
    have Np : 0 < (N:ℤ) := by exact_mod_cast hN
    have nlow : 0 ≤ 1999*modulus*(N:ℤ) := by positivity
    have npos := pos p hp
    apply branch_nonclosing br npos mp.le slope
    · exact lo.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nlow nl 2) (by norm_num))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ npos.le nu 2) (by norm_num)).trans hi

def lowerCoefficient : ℕ := 200000*(1999*modulus.toNat)^2
private def upperCoefficient : ℕ := 220000*(2001*modulus.toNat)^2

/-- Every sufficiently large dyadic window contains linearly many primitive
crosses on this one certified nonclosing branch. -/
theorem dyadic_density {B : ℕ} (hB : lowerCoefficient*10000000^2 ≤ B) :
    ∃ C : Finset Cross, 3*B ≤ (16*lowerCoefficient)*C.card ∧
      ∀ A ∈ C, Nonclosing (B:ℤ) A := by
  let s := Nat.sqrt (B/lowerCoefficient)
  let N := s+1
  have cl : 0 < lowerCoefficient := by norm_num [lowerCoefficient,modulus,resultant]
  have sl : s^2 ≤ B/lowerCoefficient := Nat.sqrt_le' _
  have sB : lowerCoefficient*s^2 ≤ B := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le cl).mp sl
  have big : 10000000 ≤ s := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le cl).mpr
    simpa only [Nat.mul_comm] using hB
  have bigN : 10000000 ≤ N := big.trans (by dsimp [N]; omega)
  have nB : B < lowerCoefficient*N^2 := by
    have t : B/lowerCoefficient < N^2 := Nat.lt_succ_sqrt' _
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul cl).mp t
  have ratio : 10*N ≤ 11*s := by dsimp [N]; omega
  have cc : 121*upperCoefficient ≤ 200*lowerCoefficient := by
    decide +kernel
  have hnB : 100*(upperCoefficient*N^2) ≤ 200*B := by
    calc
      _ = upperCoefficient*(10*N)^2 := by ring
      _ ≤ upperCoefficient*(11*s)^2 := by gcongr
      _ = (121*upperCoefficient)*s^2 := by ring
      _ ≤ (200*lowerCoefficient)*s^2 := Nat.mul_le_mul_right _ cc
      _ = 200*(lowerCoefficient*s^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ sB
  have ub : upperCoefficient*N^2 ≤ 2*B := by omega
  have lc : (lowerCoefficient:ℤ)=200000*(1999*modulus)^2 := by
    norm_num [lowerCoefficient,modulus,resultant]
  have uc : (upperCoefficient:ℤ)=220000*(2001*modulus)^2 := by
    norm_num [upperCoefficient,modulus,resultant]
  have lo : (B:ℤ) ≤ 200000*(1999*modulus*N)^2 := by
    have h : (B:ℤ) ≤ (lowerCoefficient:ℤ)*(N:ℤ)^2 := by exact_mod_cast nB.le
    rw [lc] at h
    convert h using 1; ring
  have hi : 220000*(2001*modulus*N)^2 ≤ 2*(B:ℤ) := by
    have h : (upperCoefficient:ℤ)*(N:ℤ)^2 ≤ 2*(B:ℤ) := by exact_mod_cast ub
    rw [uc] at h
    convert h using 1; ring
  obtain ⟨C,card,ok⟩ := exact_card_transfer (by omega : 0<N) lo hi
  refine ⟨C,?_,ok⟩
  calc
    3*B ≤ 3*(lowerCoefficient*N^2) := Nat.mul_le_mul_left _ nB.le
    _ = lowerCoefficient*(3*N^2) := by ring
    _ ≤ lowerCoefficient*(16*(coprimePairs N).card) :=
      Nat.mul_le_mul_left _ (coprime_count bigN)
    _ = (16*lowerCoefficient)*C.card := by rw [card]; ring

theorem delete_nonclosing {B : ℤ} {pool bad : Finset Cross}
    (cover : ∀ A : WholeSquareRarityCount.ClosedCrosses B, A.val ∈ pool)
    (excluded : ∀ A ∈ bad, Nonclosing B A) :
    ∀ A : WholeSquareRarityCount.ClosedCrosses B, A.val ∈ pool \ bad := by
  classical
  intro A
  refine Finset.mem_sdiff.mpr ⟨cover A,?_⟩
  intro mem
  obtain ⟨r,eq⟩ := A.property.2.2.2.2
  have h : ¬ ∃ x : ℚ, (A.val.value 2 2 : ℚ) = x^3 :=
    OMA.WitnessTripleContact.not_rat_cube_of_zmod (p := 31) (excluded A.val mem).2.2.2.2
  exact h ⟨r,by exact_mod_cast eq.symm⟩

theorem finite_exception_cutoff {E : Set (ResearchClaims.Grid ℤ)} (finite : E.Finite) :
    ∃ B : ℤ, ∀ b ≥ B, ∀ A : WholeSquareRarityCount.DyadicGrids b, A.val ∉ E := by
  obtain ⟨bound,hbound⟩ := (finite.image (fun g => g 2 2)).bddAbove
  refine ⟨bound+1,fun b hb A mem => ?_⟩
  have hu : A.val 2 2 ≤ bound := hbound ⟨A.val,mem,rfl⟩
  have hl := A.property.2.2.1
  omega

#print axioms no_common_zero
#print axioms fixed_euler_fibre
#print axioms projective_parameter
#print axioms cross_injective
#print axioms branch_primitive
#print axioms branch_mod31
#print axioms root_band
#print axioms missing_band
#print axioms branch_nonclosing
#print axioms exact_card_transfer
#print axioms primitive_pair_union_bound
#print axioms coprime_count
#print axioms dyadic_density
#print axioms delete_nonclosing
#print axioms finite_exception_cutoff

end OMA.SemiMagicCubes.WholeSquareRarityEulerDensity
