import WitnessSearch
import WholeSquareStrictSquareMarks
import WholeSquareShiftFinitenessBridge

/-! Physical line and ordinary-root support of the three matching marks. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchingRootSupport

open ResearchClaims
open WholeSquareProjectiveUniform (normalized)
open WholeSquareTwistMenuDescent (evenP oddP commonRow commonCol H V signed_edge shared)
open WholeSquareVandermondeCover (orient)
abbrev I := Fin 3

def diag (g : Grid ℚ) (i j : I) := g (i+1) (j+1)*g (i+2) (j+2)
def anti (g : Grid ℚ) (i j : I) := g (i+1) (j+2)*g (i+2) (j+1)

/-- The two axes and the two ordinary roots on one complementary diagonal. -/
theorem physical_marks {g : Grid ℚ} (hg : g∈normalized) (r c : I) :
    let i := commonRow r c
    let j := commonCol r c
    orient (evenP g r/oddP g c) = H g j*V g i*diag g i j*(g i j/oddP g c)^4 ∧
    orient (oddP g c/evenP g r) = -(H g j*V g i*anti g i j)*(g i j/evenP g r)^4 := by
  dsimp only
  let i := commonRow r c
  let j := commonCol r c
  obtain ⟨he,ho⟩ := shared (g:=g) r c
  change evenP g r=g i j*diag g i j at he
  change oddP g c=g i j*anti g i j at ho
  have nz (i j : I) : g i j≠0 := (hg.1.2.1 i j).ne'
  have en : evenP g r≠0 := mul_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _)
  have onz : oddP g c≠0 := mul_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _)
  have diff : oddP g c^3-evenP g r^3=g i j^3*H g j*V g i := signed_edge hg r c
  constructor
  · unfold orient
    field_simp [onz]
    linear_combination evenP g r*diff+(g i j)^3*H g j*V g i*he
  · unfold orient
    field_simp [en]
    linear_combination -(oddP g c)*diff-(g i j)^3*H g j*V g i*ho

theorem affine_matching : ∀ a b c : I, a≠b → a≠c → b≠c →
    (b=a+1 ∧ c=a+2) ∨ (b=a-1 ∧ c=a-2) := by decide

/-- All six perfect matchings are exactly the three physical rows and three
physical columns in the common-cell chart. -/
theorem physical_lines (π : Equiv.Perm I) :
    (∃ i : I, ∀ r, commonRow r (π r)=i) ∨ (∃ j : I, ∀ r, commonCol r (π r)=j) := by
  have h := affine_matching (π 0) (π 1) (π 2) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide))
  rcases h with ⟨hb,hc⟩ | ⟨hb,hc⟩
  · left; refine ⟨-(π 0),?_⟩
    intro r
    fin_cases r <;> simp [commonRow,hb,hc]
  · right; refine ⟨-(π 0),?_⟩
    intro r
    have ar : ∀ a : I, commonCol 1 (a-1)= -a ∧ commonCol 2 (a-2)= -a := by decide
    fin_cases r
    · simp [commonCol,commonRow]
    · change commonCol 1 (π 1) = -(π 0)
      rw [hb]; exact (ar _).1
    · change commonCol 2 (π 2) = -(π 0)
      rw [hc]; exact (ar _).2

/-- Taking square classes descends to the rational cube-value grid. -/
theorem cube_descent {x : ℚ} (h : x≠0) :
    orient x = x^3*(1-x^3)*(1/x)^2 := by unfold orient; field_simp

theorem base_classes {p q : ℚ} (hp : p≠0) (hq : q≠0) :
    (p/q)*(1-p/q)=(p*(q-p))*(1/q)^2 ∧
    (q/p)*(1-q/p)=(q*(p-q))*(1/p)^2 := by constructor <;> field_simp

theorem reduced_gap {b c g B C H V : ℤ} (hb : b=g*B) (hc : c=g*C) (gap : c^3-b^3=H*V) :
    H*V=g^3*(C^3-B^3) ∧ b*(H*V)=g^4*(B*(C^3-B^3)) ∧
    c*(H*V)=g^4*(C*(C^3-B^3)) := by
  rw [← gap,hb,hc]
  exact ⟨by ring,by ring,by ring⟩

theorem reduced_coprime {B C : ℤ} (h : IsCoprime B C) :
    IsCoprime B (C^3-B^3) ∧ IsCoprime C (C^3-B^3) := by
  constructor
  · rw [pow_succ B,IsCoprime.sub_mul_right_right_iff]
    exact h.pow_right
  · rw [pow_succ C,IsCoprime.mul_sub_right_right_iff]
    exact h.symm.pow_right

/-- Odd prime support and its positive squarefree representative. -/
def oddSupport (n : ℕ) := n.primeFactors.filter (fun p => Odd (n.factorization p))
def sf (n : ℕ) := (oddSupport n).prod id

theorem sf_rep {n : ℕ} (hn : 0 < n) :
    Squarefree (sf n) ∧ ∃ k : ℕ, k^2*sf n=n := by
  obtain ⟨d,k,dp,kp,eq,hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have same : oddSupport n = d.primeFactors := by
    ext p
    have order := congrArg (fun z : ℕ => z.factorization p) eq.symm
    change n.factorization p = (k^2*d).factorization p at order
    rw [Nat.factorization_mul (pow_ne_zero _ kp.ne') dp.ne',Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at order
    have bound := hf.natFactorization_le_one p
    constructor
    · intro h
      obtain ⟨pp,_,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h).2
      by_contra outside
      have nd : ¬p ∣ d := fun pd => outside (Nat.mem_primeFactors.mpr ⟨pp,pd,dp.ne'⟩)
      have := Nat.factorization_eq_zero_of_not_dvd nd
      omega
    · intro h
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp h
      have pn : p ∣ n := eq ▸ (pd.trans (dvd_mul_left d (k^2)))
      have low := pp.factorization_pos_of_dvd dp.ne' pd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,hn.ne'⟩,
        ⟨k.factorization p,by omega⟩⟩
  have ident : sf n=d := by unfold sf; rw [same]; exact Nat.prod_primeFactors_of_squarefree hf
  exact ident ▸ ⟨hf,k,eq⟩

theorem sf_dvd (n : ℕ) : sf n ∣ n := by
  apply Dvd.dvd.trans _ (Nat.prod_primeFactors_dvd n)
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

theorem sf_mul {a b : ℕ} (an : a≠0) (bn : b≠0) (ab : a.Coprime b) :
    sf (a*b)=sf a*sf b := by
  have dis := ab.disjoint_primeFactors
  have union : oddSupport (a*b)=oddSupport a ∪ oddSupport b := by
    ext p
    by_cases pa : p∈a.primeFactors
    · have nb := (Finset.disjoint_left.mp dis) pa
      have pp := (Nat.mem_primeFactors.mp pa).1
      have bz := Nat.factorization_eq_zero_of_not_dvd (fun h => nb (Nat.mem_primeFactors.mpr ⟨pp,h,bn⟩))
      simp [oddSupport,Nat.primeFactors_mul an bn,Nat.factorization_mul an bn,pa,nb,bz]
    · by_cases pb : p∈b.primeFactors
      · have pp := (Nat.mem_primeFactors.mp pb).1
        have az := Nat.factorization_eq_zero_of_not_dvd (fun h => pa (Nat.mem_primeFactors.mpr ⟨pp,h,an⟩))
        simp [oddSupport,Nat.primeFactors_mul an bn,Nat.factorization_mul an bn,pa,pb,az]
      · simp [oddSupport,Nat.primeFactors_mul an bn,pa,pb]
  unfold sf
  rw [union]
  have disjoint : Disjoint (oddSupport a) (oddSupport b) := dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  exact Finset.prod_union disjoint

/-- Forced common divisor and least cost over the two edge orientations. -/
theorem orientation_cost {K B C : ℕ} (kn : K ≠ 0) (bn : B ≠ 0) (cn : C ≠ 0)
    (kb : K.Coprime B) (kc : K.Coprime C) (bc : B.Coprime C) :
    (sf (K*B)).gcd (sf (K*C))=sf K ∧
    min (sf (K*B)) (sf (K*C))=sf K*min (sf B) (sf C) := by
  have cop : (sf B).Coprime (sf C) := (bc.of_dvd_left (sf_dvd B)).of_dvd_right (sf_dvd C)
  rw [sf_mul kn bn kb,sf_mul kn cn kc,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
  exact ⟨rfl,(mul_min_of_nonneg _ _ (Nat.zero_le (sf K))).symm⟩

def smoothParity (S : Set ℕ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∉S → Even (n.factorization p)

theorem split_support {a b : ℕ} (an : a≠0) (bn : b≠0) (h : a.Coprime b) (S : Set ℕ) :
    smoothParity S (a*b) ↔ smoothParity S a ∧ smoothParity S b := by
  have cn (p : ℕ) (pp : p.Prime) : a.factorization p=0 ∨ b.factorization p=0 := by
    by_cases pa : p∣a
    · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd (fun pb => pp.not_dvd_one
        (by simpa [h.gcd_eq_one] using Nat.dvd_gcd pa pb)))
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd pa)
  unfold smoothParity
  simp only [Nat.factorization_mul an bn,Finsupp.add_apply]
  constructor
  · intro hs
    constructor
    · intro p pp ps
      rcases cn p pp with hz|hz
      · simp [hz]
      · simpa [hz] using hs p pp ps
    · intro p pp ps
      rcases cn p pp with hz|hz
      · simpa [hz] using hs p pp ps
      · simp [hz]
  · rintro ⟨ha,hb⟩ p pp ps
    exact (ha p pp ps).add (hb p pp ps)

theorem clean_edge {a b c : ℕ} (an : a≠0) (bn : b≠0) (cn : c≠0)
    (ab : a.Coprime b) (ac : a.Coprime c) (S : Set ℕ) :
    (smoothParity S (a*b) ∨ smoothParity S (a*c)) ↔
      smoothParity S a ∧ (smoothParity S b ∨ smoothParity S c) := by
  rw [split_support an bn ab,split_support an cn ac]
  tauto

/-- In a band a local valuation of a reduced cross product is the
positive part of the difference of the two column ratio valuations. -/
theorem band_orders (aj bj ak bk : ℤ) :
    let n := aj+bk
    let d := bj+ak
    n-min n d=max ((aj-bj)-(ak-bk)) 0 ∧
      d-min n d=max ((ak-bk)-(aj-bj)) 0 := by dsimp only; omega

theorem shared_order (h v a b : ℤ) :
    (h+v)-3*min a b ≡ h+v+min a b [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨2*min a b,by ring⟩

def rowOrCol (F : I → I → Prop) : Prop := (∃ i,∀ j,F i j) ∨ (∃ j,∀ i,F i j)

theorem missing_lines (F : I → I → Prop) :
    ¬rowOrCol F ↔ (∀ i,∃ j,¬F i j) ∧ (∀ j,∃ i,¬F i j) := by
  classical
  simp [rowOrCol,not_or]

/-- At unit roots the axial parity table is a row bit plus a column bit.
A single fresh prime blocks every matching exactly if neither a row nor
a column can be made identically even. -/
theorem unit_line_iff (v h : I → ZMod 2) :
    rowOrCol (fun i j => v i+h j=0) ↔
    (∃ i,∀ j,h j=v i) ∨ (∃ j,∀ i,v i=h j) := by
  have cancel (a b : ZMod 2) : a+b=0 ↔ a=b := by revert a b; decide
  simp only [rowOrCol,cancel]
  constructor <;> rintro (⟨i,hi⟩ | ⟨j,hj⟩)
  · exact Or.inl ⟨i,fun j => (hi j).symm⟩
  · exact Or.inr ⟨j,hj⟩
  · exact Or.inl ⟨i,fun j => (hi j).symm⟩
  · exact Or.inr ⟨j,hj⟩

def oddAtMiddle : I → ZMod 2 := ![0,1,0]

theorem one_prime_blocks : ¬ rowOrCol (fun i j => oddAtMiddle i+oddAtMiddle j=0) := by
  unfold rowOrCol oddAtMiddle
  decide +kernel

/-- A root in the physical main diagonal at the first prime and the
antidiagonal at the second has odd depth. Neither prime divides a gap. -/
def rootBit (reverse : Bool) (i j : I) : ZMod 2 :=
  if j = (if reverse then 2-i else i) then 1 else 0

def privateBit (rev sourceOdd : Bool) (r c : I) : ZMod 2 :=
  let i := commonRow r c
  let j := commonCol r c
  let j' := if sourceOdd then j+2 else j+1
  let k' := if sourceOdd then j+1 else j+2
  rootBit rev (i+1) j'+rootBit rev (i+2) k'

theorem prime_orientations : ∀ r c : I,
    privateBit false false r c=0 ∧ privateBit true true r c=0 ∧
    (privateBit false true r c=0 ↔ r=0) ∧ (privateBit true false r c=0 ↔ c=2) := by
  decide +kernel

theorem incompatible_primes (π : Equiv.Perm I) :
    ¬ ∀ r, ∃ d : Bool, privateBit false d r (π r)=0 ∧ privateBit true d r (π r)=0 := by
  intro clean
  have forced (r : I) (hn : r≠0) : π r=2 := by
    obtain ⟨d,a,b⟩ := clean r
    rcases d with _|_
    · exact (prime_orientations r (π r)).2.2.2.mp b
    · exact (hn ((prime_orientations r (π r)).2.2.1.mp a)).elim
  exact (by decide : (1:I)≠2) (π.injective ((forced 1 (by decide)).trans (forced 2 (by decide)).symm))

/-- Gaps of the axis with shape m/(m+n). A prime in m and one in n
exchange the even end gap. Both global axial classes still come from split_axes. -/
theorem split_end_gaps {m n : ℚ} (mn : m+n ≠ 0) (d h : ℚ) :
    let a := m/(m+n)
    let u := d*WholeSquareVandermondeCover.shape a*h^2
    u*a = d*m^2*n*h^2/(m+n)^3 ∧ u = d*m*n*h^2/(m+n)^2 ∧
      u*(1-a) = d*m*n^2*h^2/(m+n)^3 := by
  dsimp [WholeSquareVandermondeCover.shape]
  constructor
  · field_simp [mn]; ring
  · constructor <;> field_simp [mn] <;> ring

/-- Opposite constant parity triples necessarily ramify the total axial product. -/
theorem all_odd_ramifies (v h : I → ZMod 2) (allOdd : ∀ i j,v i+h j=1) :
    (v 0+v 1+v 2)+(h 0+h 1+h 2)=1 := by
  calc
    _ = (v 0+h 0)+(v 1+h 1)+(v 2+h 2) := by ring
    _ = 1 := by rw [allOdd,allOdd,allOdd]; decide

/-- At unit roots away from D one prime can force at most six physical
cells. The two orientations at each such cell have the same parity. -/
theorem unramified_unit_count : ∀ (v h : I → ZMod 2),
    (v 0+v 1+v 2)+(h 0+h 1+h 2)=0 →
    let cells := (Finset.univ.filter (fun ij : I × I => v ij.1+h ij.2=1)).card
    cells=0 ∨ cells=4 ∨ cells=6 := by decide +kernel

theorem diagonal_grid (y t : ℤ) :
    let u := t^2
    let Y := fun (i j : ℤ) => y+i+u*j
    (Y 1 0-Y 0 0)*(Y 2 0-Y 0 0)*(Y 2 0-Y 1 0)*
    ((Y 0 1-Y 0 0)*(Y 0 2-Y 0 0)*(Y 0 2-Y 0 1))=(2*t^3)^2 := by dsimp only; ring

theorem depth_increment {n u m k : ℤ} (h : n=u+m) (e : m=2*k+1-u) :
    Odd n := by exact ⟨k,by omega⟩

/-- One integer shifts finitely many formal-logarithm depths to odd values. -/
theorem simultaneous_odd_depths (S : Finset ℕ) (pr : ∀ p∈S,p.Prime) (e : ℕ → ℕ) :
    ∃ m : ℕ, m≠0 ∧ ∀ p∈S, Odd (e p + m.factorization p) := by
  classical
  let T := S.filter (fun p => Even (e p))
  have prime (q : ℕ) (hq : q∈T) := pr q (Finset.mem_filter.mp hq).1
  refine ⟨T.prod id,Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero),?_⟩
  intro p ps
  change Odd (e p + (∏ q ∈ T, q).factorization p)
  rw [Nat.factorization_prod_apply (fun q hq => (prime q hq).ne_zero)]
  have away (q : ℕ) (hq : q∈T) (hne : q≠p) : q.factorization p=0 := by
    by_contra hn
    exact hne ((prime q hq).eq_of_factorization_pos hn)
  by_cases ep : Even (e p)
  · have pt : p∈T := Finset.mem_filter.mpr ⟨ps,ep⟩
    rw [Finset.sum_eq_single_of_mem p pt (fun q hq hne => away q hq hne), (pr p ps).factorization_self]
    obtain ⟨k,hk⟩ := ep
    exact ⟨k,by omega⟩
  · have np : p∉T := fun pt => ep (Finset.mem_filter.mp pt).2
    rw [Finset.sum_eq_zero (fun q hq => away q hq (fun eq => np (eq ▸ hq))),add_zero]
    exact Nat.not_even_iff_odd.mp ep

theorem staggered_order {p : ℕ} [Fact p.Prime] {a b : ℚ} (an : a ≠ 0) (bn : b ≠ 0)
    (ab : a ≠ b) (v : padicValRat p a ≠ padicValRat p b) :
    padicValRat p (a-b) = min (padicValRat p a) (padicValRat p b) := by
  rw [sub_eq_add_neg, padicValRat.add_eq_min (by simpa only [←sub_eq_add_neg] using sub_ne_zero.mpr ab) an (neg_ne_zero.mpr bn)
    (by simpa only [padicValRat.neg] using v), padicValRat.neg]

/-- With depths n and n+3 at the two new rows, the vertical Vandermonde
has order divisible by six and both possible row assignments hit every gap. -/
theorem swapped_depths (k : ℤ) :
    let n := 2*k+1
    let A : I → ℤ := ![n,n+3,n]
    let B : I → ℤ := ![n+3,n,n]
    (∀ i, Odd (A i) ∨ Odd (B i)) ∧ 6 ∣ (A 0+A 1+A 2) ∧ 6 ∣ (B 0+B 1+B 2) := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> simp
  · constructor <;> exact ⟨k+1,by simp; ring⟩

theorem corner :
    (1:ℚ)^3+12^3=9^3+10^3 ∧ (9:ℚ)^3-1=728 ∧ (10:ℚ)^3-1=999 ∧
    6*((1:ℚ)+9+9^2)/(1+9)=273/5 ∧ 6*((1:ℚ)+10+10^2)/(1+10)=666/11 := by norm_num

theorem eight_values {c f h i : ℚ} (hc : f^3-c^3=999) (hh : i^3-h^3=728) :
    let t := c^3-1
    let u := h^3-1
    f^3=10^3+t ∧ i^3=9^3+u ∧ (c^3+h^3-1)=1+t+u ∧
      (h^3-1)-(h^3-10^3)=999 ∧ (c^3-1)-(c^3-9^3)=728 := by
  dsimp only
  exact ⟨by linarith, by linarith,by ring,by ring,by ring⟩

open WholeSquareProjectiveUniform (shifts ShiftFiniteness)

/-- The shift attached to a rational ninth cell lies in the existing
fixed-column genus-two quotient. -/
theorem completed_shift {b h c f z : ℚ} (hf : f^3 = b^3+c^3-1) (hz : z^3 = h^3+c^3-1) :
    c^3-1 ∈ shifts b h := by
  refine ⟨c*f*z^2,?_⟩
  calc
    (c*f*z^2)^3 = c^3 * f^3 * (z^3)^2 := by ring
    _ = _ := by rw [hf,hz]; ring

theorem finite_ninth (sf : ShiftFiniteness) {b h : ℚ} (hb : 1 < b) (hh : b < h) :
    {c : ℚ | ∃ f z : ℚ, f^3=b^3+c^3-1 ∧ z^3=h^3+c^3-1}.Finite := by
  have inj : Function.Injective (fun c : ℚ => c^3-1) := by
    intro x y he
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    change x^3-1=y^3-1 at he
    linarith
  refine ((sf b h hb hh).preimage inj.injOn).subset ?_
  rintro c ⟨f,z,hf,hz⟩
  exact completed_shift hf hz

/-- Local arithmetic input on one difference cubic. The formal logarithm and
the real circle give this for positive pairs. The real cutoff is on the
first coordinate of the next pair. -/
def pairChoices (a b R : ℚ) (S : Finset ℕ) (lower : ℕ → ℤ) (odd : Bool) : Set ℚ :=
  {u | R < u ∧ (∃ v : ℚ, 0 < v ∧ v^3-u^3=b^3-a^3) ∧
    ∀ p∈S, let w := padicValRat p (u^3-a^3)
           lower p < w ∧ (if odd then Odd w else Even w)}

def PairApproximation : Prop := ∀ a b : ℚ, 0 < a → a < b → ∀ (R : ℚ) (S : Finset ℕ),
  (∀ p∈S,p.Prime) → ∀ (lower : ℕ → ℤ) (odd : Bool), (pairChoices a b R S lower odd).Infinite

/-- Compose two row choices and infinitely many third-column choices.
Every vertical gap has odd order on the whole prescribed set. The moving
horizontal gap has positive even order there. Finite-shift finiteness
deletes all rational ninth completions. -/
theorem eight_odd_gaps (approx : PairApproximation) (shift : ShiftFiniteness)
    (S : Finset ℕ) (pr : ∀ p∈S,p.Prime) :
    ∃ d e h i : ℚ, 10 < d ∧ d+10 < h ∧ 0 < e ∧ 0 < i ∧
      e^3-d^3=728 ∧ i^3-h^3=728 ∧
      (∀ p∈S, Odd (padicValRat p (d^3-1)) ∧ Odd (padicValRat p (h^3-1)) ∧
        Odd (padicValRat p (h^3-d^3)) ∧ 0 < padicValRat p (d^3-1)) ∧
      {c : ℚ | h+10 < c ∧ (∃ f : ℚ, 0 < f ∧ f^3-c^3=d^3-1) ∧
        (¬∃ z : ℚ, z^3=h^3+c^3-1) ∧
        ∀ p∈S, 0 < padicValRat p (c^3-1) ∧ Even (padicValRat p (c^3-1))}.Infinite := by
  obtain ⟨d,hd⟩ := (approx 1 9 (by norm_num) (by norm_num) 10 S pr (fun _ => 0) true).nonempty
  obtain ⟨d10, ⟨e,ep,ed⟩, dep⟩ := hd
  norm_num at ed
  have epow : d^3 < e^3 := by linarith
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have dp : 0 < d := by linarith
  have de : d < e := mono.lt_iff_lt.mp epow
  obtain ⟨h,hh⟩ := (approx d e dp de (d+10) S pr (fun p => padicValRat p (d^3-1)) true).nonempty
  obtain ⟨hd10,⟨i,ip,ih⟩,he⟩ := hh
  have od : 1 < d := by linarith
  have dh : d < h := by linarith
  refine ⟨d,e,h,i,d10,hd10,ep,ip,ed,by linarith,?_,?_⟩
  · intro p ps
    let _ : Fact p.Prime := ⟨pr p ps⟩
    have low : 0 < padicValRat p (d^3-1) ∧ Odd (padicValRat p (d^3-1)) := by simpa using dep p ps
    have high : padicValRat p (d^3-1) < padicValRat p (h^3-d^3) ∧
        Odd (padicValRat p (h^3-d^3)) := by simpa using he p ps
    have pos1 : 0 < d^3-1 := by linarith [mono od]
    have pos2 : 0 < h^3-d^3 := sub_pos.mpr (mono dh)
    have val := padicValRat.add_eq_of_lt (add_pos pos1 pos2).ne' pos1.ne' pos2.ne' high.1
    rw [show (d^3-1)+(h^3-d^3)=h^3-1 by ring] at val
    exact ⟨low.2,val ▸ low.2,high.2,low.1⟩
  · have supply := approx 1 d (by norm_num) od (h+10) S pr (fun _ => 0) false
    have rem := supply.sdiff (finite_ninth shift od dh)
    apply rem.mono
    rintro c ⟨⟨hc,⟨f,fp,fc⟩,localOrder⟩,missing⟩
    have ef : f^3-c^3=d^3-1 := by simpa using fc
    refine ⟨hc,⟨f,fp,ef⟩,?_,fun p hp => by simpa using localOrder p hp⟩
    rintro ⟨z,hz⟩
    exact missing ⟨f,z,by linarith,hz⟩

/-- Fixing the first column removes only finitely many cubical ninth
values from any infinite supply of compatible third columns. -/
theorem infinitely_many_missing {C bad : Set ℚ} (hc : C.Infinite) (hb : bad.Finite) :
    (C \ bad).Infinite := hc.sdiff hb

theorem line_permutations : ∀ (i : I),
    (Function.Injective (fun r : I => r-i) ∧ ∀ r : I, commonRow r (r-i)=i) ∧
    (Function.Injective (fun r : I => -r-i) ∧ ∀ r : I, commonCol r (-r-i)=i) := by
  unfold Function.Injective
  decide +kernel

theorem mul_grid_scale (V H a b L : ℚ) :
    (L^3*V)*(L^3*H)*(L*a)*(L*b)=(L^4)^2*(V*H*a*b) := by ring

/-- Only subsets of S occur as prime supports of the absolute squarefree
representatives. This turns the prime cutoff into a literal finite menu. -/
def menu (S : Finset ℕ) := S.powerset.image (fun T => T.prod id)

theorem supported_menu {S : Finset ℕ} {n : ℕ} (hn : 0<n) (hs : smoothParity (↑S) n) :
    ∃ d ∈ menu S, ∃ k : ℕ, k^2*d=n := by
  obtain ⟨d,k,_,hk,eq,hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have sub : d.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨pp,pd,dn⟩ := Nat.mem_primeFactors.mp hp
    by_contra outside
    have old := hs p pp outside
    rw [←eq,Nat.factorization_mul (pow_ne_zero _ hk.ne') dn,Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at old
    have low := pp.factorization_pos_of_dvd dn pd
    have high := hf.natFactorization_le_one p
    rcases old with ⟨a,ha⟩
    omega
  refine ⟨d,Finset.mem_image.mpr ⟨d.primeFactors,Finset.mem_powerset.mpr sub,?_⟩,k,eq⟩
  exact Nat.prod_primeFactors_of_squarefree hf

theorem finite_matching_iff {G : Type*} (P : Set G) (label : G → I → I → Bool → ℕ)
    (pos : ∀ g∈P,∀ i j d,0<label g i j d)
    (matching : ∀ m : Finset ℕ, {g∈P | rowOrCol (fun i j => ∃ d,∃ c∈m,∃ k : ℕ,
          k^2*c=label g i j d)}.Finite) :
    P.Finite ↔ ∃ S : Finset ℕ, ∀ g∈P, rowOrCol (fun i j => ∃ d,smoothParity (↑S) (label g i j d)) := by
  classical
  constructor
  · intro fp
    let T (g : G) := Finset.univ.biUnion (fun j : I => (label g 0 j false).primeFactors)
    refine ⟨fp.toFinset.biUnion T,?_⟩
    intro g hg
    refine Or.inl ⟨0,fun j => ⟨false,?_⟩⟩
    intro p pp outside
    have nd : ¬p ∣ label g 0 j false := by
      intro pd
      apply outside
      exact Finset.mem_biUnion.mpr ⟨g,fp.mem_toFinset.mpr hg,Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_univ _,Nat.mem_primeFactors.mpr ⟨pp,pd,(pos g hg _ _ _).ne'⟩⟩⟩
    rw [Nat.factorization_eq_zero_of_not_dvd nd]
    exact ⟨0,rfl⟩
  · rintro ⟨S,hS⟩
    apply (matching (menu S)).subset
    intro g hg
    refine ⟨hg,?_⟩
    have extend (i j : I) (h : ∃ d,smoothParity (↑S) (label g i j d)) :
        ∃ d,∃ c∈menu S,∃ k : ℕ,k^2*c=label g i j d := by
      obtain ⟨d,hs⟩ := h
      exact ⟨d,supported_menu (pos g hg _ _ _) hs⟩
    rcases hS g hg with ⟨i,hi⟩|⟨j,hj⟩
    · exact Or.inl ⟨i,fun j => extend i j (hi j)⟩
    · exact Or.inr ⟨j,fun i => extend i j (hj i)⟩

namespace Example

def L : ℕ := 143149360782510
def c : ℕ := 4747772832027417
def f : ℕ := 4790717597274417
def h : ℕ := 3838501812030310
def i : ℕ := 3886218175714390
def Z : ℕ := 163575115673822232681040437575006616515312060713

theorem eight : c^3+(10*L)^3=f^3+L^3 ∧ h^3+(9*L)^3=i^3+L^3 ∧
    h^3+c^3=Z+L^3 ∧ (12*L)^3+L^3=(10*L)^3+(9*L)^3 := by decide +kernel

theorem strict : 0 < L ∧ L < 9*L ∧ 9*L < 10*L ∧ 10*L < 12*L ∧ 12*L < h ∧ h < i ∧ i < c ∧ c < f ∧
    f^3 < Z := by decide +kernel

theorem unit_and_gaps : L%61=10 ∧ c%61≠0 ∧ f%61≠0 ∧ h%61≠0 ∧ i%61≠0 ∧
    (h^3-L^3)%3721=2809 ∧ (h^3-(10*L)^3)%3721=2074 ∧
    (c^3-L^3)%3721=2283 ∧ (c^3-(9*L)^3)%3721=183 ∧
    2074=34*61 ∧ 183=3*61 ∧ Z%61=53 ∧ 28^3%61=53 ∧ 3*28^2%61≠0 := by decide +kernel

theorem not_cube_mod : ((Z : ℕ) : ZMod 97)=2 ∧ ∀ a : ZMod 97,a^3≠2 := by decide +kernel

theorem ninth_nonintegral_cube (a : ℕ) : a^3≠Z := by
  intro eq
  have e := congrArg (fun n : ℕ => (n : ZMod 97)) eq
  push_cast at e
  exact not_cube_mod.2 _ (e.trans not_cube_mod.1)

theorem ninth_nonrational_cube (x : ℚ) : x^3 ≠ (Z : ℚ) := by
  intro eq
  obtain ⟨a,ha⟩ := OMA.WitnessSearch.int_cube_of_rat_cube (M := (Z : ℤ)) (by exact_mod_cast eq.symm)
  have bad := congrArg (fun z : ℤ => (z : ZMod 97)) ha
  push_cast at bad
  exact not_cube_mod.2 _ (bad.symm.trans not_cube_mod.1)

end Example

#print axioms Example.ninth_nonrational_cube

#print axioms line_permutations
#print axioms mul_grid_scale
#print axioms supported_menu
#print axioms finite_matching_iff
#print axioms Example.eight
#print axioms Example.strict
#print axioms Example.unit_and_gaps
#print axioms Example.not_cube_mod
#print axioms Example.ninth_nonintegral_cube
#print axioms physical_marks
#print axioms affine_matching
#print axioms physical_lines
#print axioms cube_descent
#print axioms base_classes
#print axioms reduced_gap
#print axioms reduced_coprime
#print axioms split_support
#print axioms clean_edge
#print axioms band_orders
#print axioms shared_order
#print axioms missing_lines
#print axioms unit_line_iff
#print axioms one_prime_blocks
#print axioms prime_orientations
#print axioms incompatible_primes
#print axioms diagonal_grid
#print axioms depth_increment
#print axioms corner
#print axioms eight_values
#print axioms unramified_unit_count
#print axioms split_end_gaps
#print axioms all_odd_ramifies
#print axioms eight_odd_gaps
#print axioms sf_rep
#print axioms sf_dvd
#print axioms sf_mul
#print axioms orientation_cost
#print axioms swapped_depths
#print axioms staggered_order
#print axioms simultaneous_odd_depths
#print axioms completed_shift
#print axioms finite_ninth
#print axioms infinitely_many_missing
end OMA.SemiMagicCubes.WholeSquareMatchingRootSupport
