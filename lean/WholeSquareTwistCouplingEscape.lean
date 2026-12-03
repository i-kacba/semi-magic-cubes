import WholeSquareTwistCoupling
import RectangleQuotientRank

/-! Fresh gap primes on rational eight-cube strips. The two outside inputs
are Faltings for a displayed genus-two curve and recurrence in neighborhoods
of rational points on the positive-rank elliptic strip. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistCouplingEscape

abbrev Strip (h x : ℚ) : Prop := ∃ y : ℚ, y^3=x^3+h
def D (a x : ℚ) := x^3-a^3

/-- For the stated parameters the four branch points are 0, -h, a³ and infinity. -/
def FaltingsInput : Prop := ∀ h a c : ℚ, 0<h → 0<a → c≠0 →
    {t : ℚ | ∃ z : ℚ, c^2*z^3=t*(t+h)*(t-a^3)^2}.Finite

theorem fixed_raw_finite (F : FaltingsInput) {h a c : ℚ} (hp : 0<h) (ap : 0<a) (cn : c≠0) :
    {x : ℚ | Strip h x ∧ ∃ q : ℚ, D a x=c*q^3}.Finite := by
  apply Set.Finite.of_injOn (f := fun x : ℚ => x^3) (ht := F h a c hp ap cn)
  · rintro x ⟨⟨y,hy⟩,q,hq⟩
    refine ⟨x*y*q^2,?_⟩
    change x^3-a^3=c*q^3 at hq; rw [hq,← hy]; ring
  · exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.injOn

theorem rat_cube_of_digits {q : ℚ} (hq : q ≠ 0)
    (divs : ∀ p : ℕ, p.Prime → (3:ℤ) ∣ padicValRat p q) : ∃ t : ℚ, q=t^3 := by
  let m : ℤ := q.num * (q.den : ℤ)^2
  have den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eq : (m : ℚ) = q*(q.den : ℚ)^3 := by
    dsimp [m]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have mn : m ≠ 0 := by
    intro e; rw [e,Int.cast_zero] at eq; exact mul_ne_zero hq (pow_ne_zero _ den) eq.symm
  obtain ⟨n,hn⟩ := RectangleQuotientRank.int_cube mn (by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have v := congrArg (padicValRat p) eq
    rw [padicValRat.of_int,padicValRat.mul hq (pow_ne_zero _ den),padicValRat.pow] at v
    have := divs p hp; push_cast at v; omega)
  refine ⟨n/(q.den : ℚ),?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero _ den),← eq,hn,Int.cast_pow]

def supported (S : Finset ℕ) (u : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p u % 3 = 0

theorem tag_support {a b : ℚ} (ha : a≠0) (hb : b≠0) (hg : b^3-a^3≠0) (S : Finset ℕ) :
    supported S (WholeSquareProjectiveUniform.tag (a/b)) ↔
      supported S (b^3-a^3) ∧ supported S (a/b) := by
  constructor
  · intro h
    have zero (p : ℕ) (pp : p.Prime) (out : p∉S) :
        padicValRat p (b^3-a^3)%3=0 ∧ padicValRat p (a/b)%3=0 := by
      have : Fact p.Prime := ⟨pp⟩
      have e := (WholeSquareTwistCoupling.tag_digits (p:=p) ha hb hg).2
      have t := h p pp out; omega
    exact ⟨fun p pp out => (zero p pp out).1,fun p pp out => (zero p pp out).2⟩
  · rintro ⟨h,r⟩ p pp out
    have : Fact p.Prime := ⟨pp⟩
    rw [(WholeSquareTwistCoupling.tag_digits (p:=p) ha hb hg).2,h p pp out,r p pp out]; rfl

/-- For a good prime, a nonzero digit of one moving gap means a positive
valuation there and zero valuation at the other moving gap. -/
theorem private_gap {p : ℕ} [Fact p.Prime] {a b x : ℚ} (az : a ≠ 0) (xz : x ≠ 0)
    (Dne : D a x ≠ 0) (other : D b x ≠ 0) (ab : a^3-b^3 ≠ 0)
    (unit : padicValRat p a=0) (sep : padicValRat p (a^3-b^3)=0)
    (digit : padicValRat p (D a x)%3 ≠ 0) :
    padicValRat p x=0 ∧ 0 < padicValRat p (D a x) ∧ padicValRat p (D b x)=0 := by
  have xu : padicValRat p x=0 := by
    by_contra xn
    have ne : padicValRat p a ≠ padicValRat p x := by omega
    have e := WholeSquareTwistCoupling.unequal_gap az xz Dne ne
    unfold D at digit; omega
  have ge : 0 ≤ padicValRat p (D a x) := by
    rw [D,sub_eq_add_neg] at Dne ⊢
    have e := padicValRat.min_le_padicValRat_add (p:=p) Dne
    rw [padicValRat.neg,padicValRat.pow,padicValRat.pow,unit,xu] at e; simpa using e
  have pos : 0<padicValRat p (D a x) := by omega
  refine ⟨xu,pos,?_⟩
  have eq : D b x=(a^3-b^3)+D a x := by dsimp [D]; ring
  rw [eq] at other ⊢
  rw [padicValRat.add_eq_of_lt other ab Dne (by omega),sep]

#print axioms tag_support
#print axioms private_gap

/-- Finite support outside cubes yields finitely many strip points even when
the common denominator and the ordinary prime factors of the gap vary. -/
theorem supported_finite (F : FaltingsInput) {h a : ℚ} (hp : 0<h) (ap : 0<a) (S : Finset ℕ) :
    {x : ℚ | Strip h x ∧ D a x ≠ 0 ∧ supported S (D a x)}.Finite := by
  classical
  let C := {x : ℚ | Strip h x ∧ D a x ≠ 0 ∧ supported S (D a x)}
  let code (x : ℚ) : S → Fin 3 := fun p => ⟨((padicValRat p.val (D a x))%3).toNat,by omega⟩
  have fiber (k : S → Fin 3) : {x ∈ C | code x=k}.Finite := by
    by_cases nonempty : ∃ x ∈ C, code x=k
    · obtain ⟨y,hy,cy⟩ := nonempty
      apply (fixed_raw_finite F hp ap hy.2.1).subset
      rintro x ⟨hx,cx⟩
      have e : code x=code y := cx.trans cy.symm
      obtain ⟨t,ht⟩ := rat_cube_of_digits (div_ne_zero hx.2.1 hy.2.1) (by
        intro p pp
        have : Fact p.Prime := ⟨pp⟩
        rw [padicValRat.div hx.2.1 hy.2.1]
        by_cases ps : p∈S
        · have eq := congrArg Fin.val (congrFun e ⟨p,ps⟩)
          change ((padicValRat p (D a x))%3).toNat=((padicValRat p (D a y))%3).toNat at eq
          omega
        · have ex := hx.2.2 p pp ps; have ey := hy.2.2 p pp ps; omega)
      exact ⟨hx.1,t,by rw [div_eq_iff hy.2.1] at ht; simpa [mul_comm] using ht⟩
    · apply Set.finite_empty.subset; rintro x ⟨hx,e⟩; exact (nonempty ⟨x,hx,e⟩).elim
  apply (Set.finite_iUnion fiber).subset
  intro x hx; exact Set.mem_iUnion.mpr ⟨code x,hx,rfl⟩

def digit (A : Fin 2 → ℚ) (x : ℚ) (p : ℕ) (j : Fin 2) : ℤ := padicValRat p (D (A j) x)%3

/-- The needed elliptic recurrence freezes actual valuation digits on any
finite set at any rational point of the given archimedean/p-adic open set. -/
def Recurrent (W : Set ℚ) (A : Fin 2 → ℚ) : Prop :=
  ∀ x ∈ W, ∀ P : Finset ℕ, {y ∈ W | ∀ p ∈ P, digit A y p=digit A x p}.Infinite

/-- Grow a distinct fresh witness prime for each requested label on the two
moving gaps, preserving all earlier digits. The finite avoidance set is arbitrary. -/
theorem many_primes (F : FaltingsInput) {h : ℚ} (hp : 0<h) {A : Fin 2 → ℚ} (ap : ∀ j, 0<A j)
    {W : Set ℚ} (nonempty : W.Nonempty) (valid : ∀ x ∈ W, Strip h x ∧ ∀ j, D (A j) x ≠ 0)
    (recurs : Recurrent W A) (bad : Finset ℕ) {n : ℕ} (label : Fin n → Fin 2) :
    ∃ x ∈ W, ∃ p : Fin n → ℕ, Function.Injective p ∧
      ∀ i, (p i).Prime ∧ p i ∉ bad ∧ digit A x (p i) (label i) ≠ 0 := by
  classical
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,hx,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,p,inj,marks⟩ := ih (fun i => label i.succ)
    let P := Finset.univ.image p
    let B := bad ∪ P
    let W' := {y ∈ W | ∀ q ∈ P, digit A y q=digit A x q}
    have inf : W'.Infinite := recurs x hx P
    have fresh : ∃ y ∈ W', ∃ q : ℕ, q.Prime ∧ q ∉ B ∧ digit A y q (label 0) ≠ 0 := by
      by_contra! contra
      apply inf
      apply (supported_finite F hp (ap (label 0)) B).subset
      intro y hy
      exact ⟨(valid y hy.1).1,(valid y hy.1).2 _,fun q hq qb => contra y hy q hq qb⟩
    obtain ⟨y,hy,q,hq,avoid,new⟩ := fresh
    have out : q ∉ Set.range p := by
      rintro ⟨i,rfl⟩; exact avoid (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    refine ⟨y,hy.1,Fin.cons q p,?_,?_⟩
    · intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact (out ⟨_,e.symm⟩).elim
      · exact (out ⟨_,e⟩).elim
      · exact congrArg Fin.succ (inj e)
    · intro i; cases i using Fin.cases with
      | zero => exact ⟨hq,fun m => avoid (Finset.mem_union_left _ m),new⟩
      | succ i =>
        change _ ∧ _ ∧ digit A y (p i) (label i.succ) ≠ 0
        rw [hy.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
        exact marks i

/-- After the first outer root X is fixed, only finitely many Z in the second
strip can make the ninth entry a rational cube. -/
theorem full_completions_finite (shiftFin : WholeSquareProjectiveUniform.ShiftFiniteness)
    {X : ℚ} (large : 9<X) :
    {Z : ℚ | Strip 728 Z ∧ ∃ w : ℚ, w^3=X^3+Z^3-1}.Finite := by
  apply Set.Finite.of_injOn (f := fun z : ℚ => z^3-1) (ht := shiftFin 9 X (by norm_num) large)
  · rintro Z ⟨⟨y,hy⟩,w,hw⟩
    refine ⟨Z*y*w^2,?_⟩
    have e1 : Z^3-1+9^3 = y^3 := by linarith
    have e2 : Z^3-1+X^3 = w^3 := by linarith
    rw [e1,e2]; ring
  · intro x _ y _ e
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    change x^3-1=y^3-1 at e
    linarith

#print axioms full_completions_finite

#print axioms fixed_raw_finite
#print axioms rat_cube_of_digits
#print axioms supported_finite
#print axioms many_primes

end OMA.SemiMagicCubes.WholeSquareTwistCouplingEscape

