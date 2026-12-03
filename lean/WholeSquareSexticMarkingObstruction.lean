import RowPrimePatternControl
import WholeSquareRungeJointLocal
import WholeSquareRungeRatio

/-! Phase disagreement after cancelling the strip depth, and local nine-root
profiles with an arbitrary choice of the marked line. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticMarkingObstruction

open ResearchClaims WholeSquareRunge

/-- In the order unit, lower-depth, marked, the last two entries have
scales s and st. The signed slope and step-product differences factor
by s before reduction modulo a prime dividing s and t. -/
theorem deep_minors {R : Type*} [CommRing R] (a b c A B C s t : R) :
    (a-s*t*c)*(s*B-s*t*C)-(A-s*t*C)*(s*b-s*t*c) =
      s*((a-s*t*c)*(B-t*C)-(A-s*t*C)*(b-t*c)) ∧
    (A-s*t*C)*(s*B-s*t*C)*(s*B-A)-(a-s*t*c)*(s*b-s*t*c)*(s*b-a) =
      s*((A-s*t*C)*(B-t*C)*(s*B-A)-(a-s*t*c)*(b-t*c)*(s*b-a)) := by
  constructor <;> ring

/-- In the positive lower-depth case, both determinants are nonzero
after removal of the common strip factor at a mismatched prime. -/
theorem deep_residue_units {F : Type*} [Field F] {a b A B : F}
    (unit : a ≠ 0) (cubes : a^3=A^3) (mismatch : a*B-A*b ≠ 0) :
    a*B-A*b ≠ 0 ∧ a^2*b-A^2*B ≠ 0 := by
  refine ⟨mismatch,fun h => mismatch ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 unit)
  linear_combination B*cubes-A*h

/-- At equal unit depths the step-product exception is a sum rather
than a phase equality. The ratio inputs are relative to the unit row. -/
theorem equal_depth_exception {F : Type*} [Field F] {a A u v : F}
    (unit : a ≠ 0) (cubes : a^3=A^3) (mismatch : u≠v) :
    A*(A*v)*(A*v-A)-a*(a*u)*(a*u-a)=0 ↔ u+v=1 := by
  have fact : A*(A*v)*(A*v-A)-a*(a*u)*(a*u-a) =
      a^3*(v-u)*(u+v-1) := by
    linear_combination -(v*(v-1))*cubes
  rw [fact]
  constructor
  · intro h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (pow_ne_zero 3 unit) (sub_ne_zero.mpr mismatch.symm)))
  · intro h
    rw [h,sub_self,mul_zero]

def depth (r i : I) (n : ℕ) : ℕ :=
  if i=r then 2*n else if i=rightCol r then n else 0

def rowOffset (p n : ℕ) (r i : I) : ℤ :=
  if i=r then 0 else if i=rightCol r then (p:ℤ)^(3*n) else 1

def colOffset (p n : ℕ) (j : I) : ℤ := (p:ℤ)^(6*n)*(j.val+1:ℤ)^3

def seed (z : ℤ) (r i j : I) : ℤ :=
  if i=r then (j.val+1:ℤ) else if i=rightCol r then z^j.val else 1

/-- The profile is indexed by the marked line in its own orientation. -/
def LocalMark (p n : ℕ) [Fact p.Prime] (r : I) (A B : I → ℤ) : Prop :=
  ∃ g u : Grid ℤ_[p],
    (∀ i j, g i j^3=((A i+B j : ℤ):ℤ_[p])) ∧
    (∀ i j, g i j=(p:ℤ_[p])^depth r i n*u i j) ∧
    (∀ i j, PadicInt.toZMod (u i j)≠0) ∧
    ∀ j k, j≠k →
      PadicInt.toZMod (u (leftCol r) j)*PadicInt.toZMod (u (rightCol r) k) ≠
      PadicInt.toZMod (u (leftCol r) k)*PadicInt.toZMod (u (rightCol r) j)

private theorem normalized_values {p : ℕ} [Fact p.Prime] (pbig : 3 < p) (n : ℕ) (hn : 0<n)
    {z : ℤ} (z3 : (z:ZMod p)^3=1) (r i j : I) (m : ℤ) :
    ∃ u : ℤ,
      rowOffset p n r i+colOffset p n j+(p:ℤ)^(6*n+1)*m=(p:ℤ)^(3*depth r i n)*u ∧
      (u:ZMod p)=(seed z r i j:ZMod p)^3 ∧ (seed z r i j:ZMod p)≠0 := by
  have pu : (p:ZMod p)=0 := by simp
  have az : ((j.val+1:ℕ):ZMod p) ≠ 0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff _ _).mp e
    have l := Nat.le_of_dvd (by omega : 0 < j.val+1) d
    omega
  by_cases ir : i=r
  · refine ⟨(j.val+1:ℤ)^3+(p:ℤ)*m,?_,?_,?_⟩
    · simp only [rowOffset,colOffset,depth,ir,if_true,zero_add]
      rw [show 3*(2*n)=6*n by omega,pow_succ (p:ℤ) (6*n)]
      ring
    · simp [seed,ir]
    · simpa [seed,ir] using az
  by_cases ik : i=rightCol r
  · subst i
    have rightNe : rightCol r ≠ r := by fin_cases r <;> decide
    refine ⟨1+(p:ℤ)^(3*n)*(j.val+1:ℤ)^3+(p:ℤ)^(3*n+1)*m,?_,?_,?_⟩
    · simp only [rowOffset,colOffset,depth,rightNe,if_false,if_true]
      have h₁ : (p:ℤ)^(6*n)=(p:ℤ)^(3*n)*(p:ℤ)^(3*n) := by
        rw [←pow_add]
        congr 1
        omega
      have h₂ : (p:ℤ)^(6*n+1)=(p:ℤ)^(3*n)*(p:ℤ)^(3*n+1) := by
        rw [←pow_add]
        congr 1
        omega
      rw [h₂,h₁]
      ring
    · simp only [seed,rightNe,if_false,if_true,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_one]
      rw [pu,zero_pow (by omega : 3*n≠0),zero_pow (by omega : 3*n+1≠0),zero_mul,zero_mul,add_zero,add_zero,
        ←pow_mul,mul_comm j.val 3,pow_mul,z3,one_pow]
    · simp only [seed,rightNe,if_false,if_true,Int.cast_pow]
      exact pow_ne_zero _ (fun h : (z:ZMod p)=0 => by
        rw [h,zero_pow (by decide : 3≠0)] at z3
        exact zero_ne_one z3)
  · refine ⟨1+(p:ℤ)^(6*n)*(j.val+1:ℤ)^3+(p:ℤ)^(6*n+1)*m,?_,?_,?_⟩
    · simp [rowOffset,colOffset,depth,ir,ik]
    · simp [seed,ir,ik,zero_pow (by omega : 6*n≠0),zero_pow (by omega : 6*n+1≠0)]
    · simp [seed,ir,ik]

/-- Every additive lift of the prescribed value residues has all nine
local roots, with depths 0,n,2n and pairwise distinct relative phases
between the two unmarked rows. -/
theorem local_mark {p : ℕ} [Fact p.Prime] (pbig : 3<p) (n : ℕ) (hn : 0<n)
    {z : ℤ} (z3 : (z:ZMod p)^3=1)
    (distinct : Function.Injective (fun j : I => (z:ZMod p)^j.val))
    (r : I) (A B : I → ℤ)
    (matchValue : ∀ i j, ∃ m : ℤ,
      A i+B j=rowOffset p n r i+colOffset p n j+(p:ℤ)^(6*n+1)*m) :
    LocalMark p n r A B := by
  have leftNe (r : I) : leftCol r≠r := by fin_cases r <;> decide
  have rightNe (r : I) : rightCol r≠r := by fin_cases r <;> decide
  have apart (r : I) : leftCol r≠rightCol r := by fin_cases r <;> decide
  choose m hm using matchValue
  choose v hv hc hu using fun i j => normalized_values pbig n hn z3 r i j (m i j)
  have three : (3:ZMod p) ≠ 0 := by
    intro h
    have q : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact (not_le_of_gt pbig) (Nat.le_of_dvd (by decide) q)
  have lift (i j : I) : ∃ t : ℤ_[p], t^3=v i j ∧
      PadicInt.toZMod t=seed z r i j := by
    apply RowPrimePatternControl.root_near
    · push_cast
      exact mul_ne_zero three (pow_ne_zero 2 (hu i j))
    · push_cast
      rw [hc i j,sub_self]
  choose u cub res using lift
  refine ⟨fun i j => (p:ℤ_[p])^depth r i n*u i j,u,?_,fun _ _ => rfl,?_,?_⟩
  · intro i j
    rw [hm,hv,mul_pow,←pow_mul,cub,mul_comm (depth r i n) 3]
    push_cast
    rfl
  · intro i j
    rw [res]
    exact hu i j
  · intro j k jk
    simp only [res]
    simpa [seed,leftNe r,rightNe r,apart r] using distinct.ne jk.symm

/-- CRT combines prescribed additive row and column offsets, while
keeping exact additivity over the integers. -/
theorem affine_crt {ι : Type*} [Fintype ι] (q : ι → ℕ) (a b : ι → I → ℕ)
    (nz : ∀ i,q i≠0) (cop : Pairwise fun i j => (q i).Coprime (q j)) :
    ∃ A B : I → ℕ, ∀ s i j, A i+B j ≡ a s i+b s j [MOD q s] := by
  classical
  let recover (f : ι → ℕ) := Nat.chineseRemainderOfFinset f q Finset.univ
    (fun s _ => nz s) (fun _ _ _ _ ne => cop ne)
  refine ⟨fun i => recover (fun s => a s i),fun j => recover (fun s => b s j),?_⟩
  intro s i j
  exact ((recover (fun t => a t i)).property s (Finset.mem_univ _)).add
    ((recover (fun t => b t j)).property s (Finset.mem_univ _))

private theorem offset_cast (p n : ℕ) (r i j : I) :
    ((rowOffset p n r i).toNat:ℤ)=rowOffset p n r i ∧
      ((colOffset p n j).toNat:ℤ)=colOffset p n j := by
  constructor <;> apply Int.toNat_of_nonneg
  · unfold rowOffset
    split
    · exact le_rfl
    split <;> positivity
  · unfold colOffset
    positivity

/-- Every depth is attained by one additive integer table at the six
chosen primes, with a mismatched prime on each axis at every crossing.
The second orientation reads the very same table by transposition. -/
theorem all_markings (p : Bool × I → ℕ) (n : ℕ) (hn : 0<n)
    (hp : ∀ s, (p s).Prime) (big : ∀ s, 3<p s)
    (inj : Function.Injective p) (z : Bool × I → ℤ)
    (cube : ∀ s, (z s:ZMod (p s))^3=1)
    (distinct : ∀ s, Function.Injective (fun j : I => (z s:ZMod (p s))^j.val)) :
    ∃ A B : I → ℤ,
      (∀ r, @LocalMark (p (false,r)) n ⟨hp (false,r)⟩ r A B) ∧
      (∀ c, @LocalMark (p (true,c)) n ⟨hp (true,c)⟩ c B A) := by
  let q (s : Bool × I) := (p s)^(6*n+1)
  let a (s : Bool × I) (i : I) :=
    if s.1 then (colOffset (p s) n i).toNat else (rowOffset (p s) n s.2 i).toNat
  let b (s : Bool × I) (i : I) :=
    if s.1 then (rowOffset (p s) n s.2 i).toNat else (colOffset (p s) n i).toNat
  have cop : Pairwise fun s t => (q s).Coprime (q t) := by
    intro s t ne
    exact Nat.coprime_pow_primes _ _ (hp s) (hp t) (fun h => ne (inj h))
  obtain ⟨A,B,h⟩ := affine_crt q a b (fun s => pow_ne_zero _ (hp s).ne_zero) cop
  have congr (s : Bool × I) (i j : I) :
      ∃ m : ℤ, (A i:ℤ)+(B j:ℤ)=(a s i:ℤ)+(b s j:ℤ)+((p s:ℕ):ℤ)^(6*n+1)*m := by
    obtain ⟨m,hm⟩ := Nat.modEq_iff_dvd.mp (h s i j).symm
    refine ⟨m,?_⟩
    dsimp only [q] at hm
    push_cast at hm
    omega
  refine ⟨fun i => A i,fun j => B j,?_,?_⟩
  · intro r
    apply @local_mark (p (false,r)) ⟨hp (false,r)⟩ (big (false,r)) n hn _
      (cube (false,r)) (distinct (false,r))
    intro i j
    obtain ⟨m,hm⟩ := congr (false,r) i j
    exact ⟨m,by simpa [a,b,(offset_cast (p (false,r)) n r i j).1,
      (offset_cast (p (false,r)) n r i j).2] using hm⟩
  · intro c
    apply @local_mark (p (true,c)) ⟨hp (true,c)⟩ (big (true,c)) n hn _
      (cube (true,c)) (distinct (true,c))
    intro i j
    obtain ⟨m,hm⟩ := congr (true,c) j i
    refine ⟨m,?_⟩
    simpa [a,b,add_comm,(offset_cast (p (true,c)) n c i j).1,
      (offset_cast (p (true,c)) n c i j).2] using hm

def witnessPrime : Bool × I → ℕ
  | (false,i) => ![13,19,31] i
  | (true,i) => ![37,43,61] i

theorem witnessPrime_isPrime (s : Bool × I) : (witnessPrime s).Prime := by
  rcases s with ⟨axis,i⟩
  cases axis <;> fin_cases i <;> decide

/-- A fixed choice of six primes suffices for arbitrary depth, with
no assumptions on a prime supply in this countermodel. -/
theorem unbounded_marking_obstruction (n : ℕ) (hn : 0<n) :
    ∃ A B : I → ℤ,
      (∀ r, @LocalMark (witnessPrime (false,r)) n ⟨witnessPrime_isPrime (false,r)⟩ r A B) ∧
      (∀ c, @LocalMark (witnessPrime (true,c)) n ⟨witnessPrime_isPrime (true,c)⟩ c B A) := by
  let seedUnit : Bool × I → ℤ
    | (false,i) => ![3,7,5] i
    | (true,i) => ![10,6,13] i
  have big (s : Bool × I) : 3<witnessPrime s := by
    rcases s with ⟨axis,i⟩
    cases axis <;> fin_cases i <;> decide
  have inj : Function.Injective witnessPrime := by
    intro s t
    rcases s with ⟨a,i⟩
    rcases t with ⟨b,j⟩
    cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> decide
  have cube (s : Bool × I) : (seedUnit s:ZMod (witnessPrime s))^3=1 := by
    rcases s with ⟨axis,i⟩
    cases axis <;> fin_cases i <;> decide
  have distinct (s : Bool × I) :
      Function.Injective (fun j : I => (seedUnit s:ZMod (witnessPrime s))^j.val) := by
    intro j k
    rcases s with ⟨axis,i⟩
    cases axis <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  exact all_markings witnessPrime n hn witnessPrime_isPrime big inj seedUnit cube distinct

/-- A fixed prime can have strictly greater content depth than both
complementary lines at only one choice of marked line on an axis. -/
theorem active_unique (v : I → ℕ) {r s : I}
    (hr : ∀ i, i≠r → v i < v r) (hs : ∀ i, i≠s → v i < v s) : r=s := by
  by_contra ne
  exact (not_lt_of_gt (hr s (fun h => ne h.symm))) (hs r ne)

/-- Divide the three cube differences by unit linear factors at a
split prime. The sum of the three distinct phases then vanishes at
the full cube depth, even over a prime-power residue ring. -/
theorem three_phase_sum {R : Type*} [CommRing R] {x y z : R}
    (xy : x^3=y^3) (xz : x^3=z^3)
    (u : IsUnit (x-y)) (v : IsUnit (x-z)) (w : IsUnit (y-z)) :
    x+y+z=0 := by
  have f : x^2+x*y+y^2=0 := by
    apply u.mul_right_cancel
    linear_combination xy
  have h : x^2+x*z+z^2=0 := by
    apply v.mul_right_cancel
    linear_combination xz
  apply w.mul_right_cancel
  linear_combination f-h

/-- A second divisibility for three distinct phases that can use the
real spread between the complementary lines. -/
theorem three_phase_endpoint_product {R : Type*} [CommRing R] {x y z : R}
    (xy : x^3=y^3) (xz : x^3=z^3)
    (u : IsUnit (x-y)) (v : IsUnit (x-z)) (w : IsUnit (y-z)) :
    x^2=y*z := by
  have f : x^2+x*y+y^2=0 := by
    apply u.mul_right_cancel
    linear_combination xy
  have sum := three_phase_sum xy xz u v w
  linear_combination f-y*sum

/-- A phase vector charges zero, two, or three complementary markings.
This count applies at each active prime before making a global choice. -/
theorem marking_count {α : Type*} [DecidableEq α] (f : I → α) :
    (∑ j : I, if f (leftCol j)=f (rightCol j) then (0:ℕ) else 1) =
      if f 0=f 1 ∧ f 1=f 2 then 0
      else if f 0≠f 1 ∧ f 0≠f 2 ∧ f 1≠f 2 then 3 else 2 := by
  rw [Fin.sum_univ_three]
  change (if f 1=f 2 then (0:ℕ) else 1)+(if f 0=f 2 then 0 else 1)+
    (if f 0=f 1 then 0 else 1)=_
  by_cases a : f 0=f 1 <;> by_cases b : f 0=f 2 <;> by_cases c : f 1=f 2 <;> simp_all

#print axioms deep_minors
#print axioms deep_residue_units
#print axioms equal_depth_exception
#print axioms local_mark
#print axioms affine_crt
#print axioms all_markings
#print axioms unbounded_marking_obstruction
#print axioms active_unique
#print axioms three_phase_sum
#print axioms three_phase_endpoint_product
#print axioms marking_count

end OMA.SemiMagicCubes.WholeSquareSexticMarkingObstruction
