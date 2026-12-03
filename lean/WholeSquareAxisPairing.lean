import WholeSquareMixedCubicMarks
import WholeSquareMixedCubicTransversals

/-! Simultaneous prime digits on the two primitive axial gap triples. -/
namespace OMA.SemiMagicCubes.WholeSquareAxisPairing

open WholeSquareMixedCubicMarks (I Flags count)
open WholeSquareMixedCubicTransversals (collinearPair)

abbrev Digits := I → ZMod 3

def spike (i : I) (d : ZMod 3) : Digits := fun k => if k=i then d else 0
def mixedDigit (c : ZMod 3) (x y : Digits) (i j : I) := c+x i+y j
def Sparse (x : Digits) : Prop := ∀ i j, x i≠0 → x j≠0 → i=j

@[simp] private theorem spike_zero (i : I) : spike i 0=0 := by
  funext k
  simp [spike]

private theorem sparse_spike (x : Digits) (h : Sparse x) :
    ∃ i d, x=spike i d := by
  by_cases hn : ∃ i, x i≠0
  · obtain ⟨i,hi⟩ := hn
    refine ⟨i,x i,?_⟩
    funext j
    by_cases hj : j=i
    · simp [spike,hj]
    · exact (not_not.mp (fun hp => hj (h j i hp hi))).trans (by simp [spike,hj])
  · push Not at hn
    exact ⟨0,0,funext fun j => by simpa [spike] using hn j⟩

private theorem sum_spike (i : I) (d : ZMod 3) :
    ∑ k, spike i d k=d := by simp [spike]

/-- Outside the support of the product class, nonzero digits occur at
one index on each axis with opposite signs. -/
theorem paired_digits {x y : Digits} (hx : Sparse x) (hy : Sparse y)
    (total : (∑ i, x i)+(∑ j, y j)=0) :
    ∃ i j d, x=spike i d ∧ y=spike j (-d) := by
  obtain ⟨i,d,rd⟩ := sparse_spike x hx
  obtain ⟨j,e,re⟩ := sparse_spike y hy
  rw [rd,re,sum_spike,sum_spike] at total
  exact ⟨i,j,d,rd,by rw [re,eq_neg_of_add_eq_zero_right total]⟩

def edgeMask (i j : I) : Flags := fun k l => decide (k=i ↔ l=j)

/-- With zero content digit, a paired prime leaves a complementary
block together with the paired position. -/
theorem paired_zero_mask {i j : I} {d : ZMod 3} (hd : d≠0) (k l : I) :
    mixedDigit 0 (spike i d) (spike j (-d)) k l=0 ↔ edgeMask i j k l=true := by
  by_cases h : k=i <;> by_cases q : l=j <;> simp [mixedDigit,spike,edgeMask,h,q,hd]

/-- A nonzero combined content digit allows at most two marks after pairing,
including the case in which both normalized digits vanish. -/
theorem content_limit : ∀ (i j : I) (c d : ZMod 3), c≠0 →
    count (fun k l => decide (mixedDigit c (spike i d) (spike j (-d)) k l=0)) ≤ 2 := by
  decide +kernel

def maskInter (f g : Flags) : Flags := fun i j => f i j && g i j

/-- If two distinct pairs are used, any three common zeros form a transversal.
The numerical bound also includes two pairs sharing one index. -/
theorem distinct_pairs : ∀ i j k l : I, (i,j)≠(k,l) →
    let m := maskInter (edgeMask i j) (edgeMask k l)
    count m ≤ 3 ∧ (3≤count m →
      (∀ a b c, m a b=true → m a c=true → b=c) ∧
      (∀ a b c, m a c=true → m b c=true → a=b)) := by
  decide +kernel

/-- Four particular pairings suffice to remove all nine putative marks. -/
theorem four_pairs : ∀ i j : I,
    ¬ (edgeMask 1 0 i j=true ∧ edgeMask 1 2 i j=true ∧
      edgeMask 0 1 i j=true ∧ edgeMask 2 1 i j=true) := by
  decide +kernel

/-- Three pairing positions leave a common zero unless the pairings
fill an entire row or column of the omitted-index table. -/
theorem three_pairs_or_band : ∀ i j k l r s : I,
    (∃ a b : I, edgeMask i j a b=true ∧ edgeMask k l a b=true ∧ edgeMask r s a b=true) ∨
      (i=k ∧ k=r ∧ j≠l ∧ j≠s ∧ l≠s) ∨
      (j=l ∧ l=s ∧ i≠k ∧ i≠r ∧ k≠r) := by
  decide +kernel

private theorem count_mono {f g : Flags} (sub : ∀ i j, f i j=true → g i j=true) :
    count f≤count g := by
  unfold count
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  cases e : f i j
  · simp
  · simp [sub i j e]

/-- In the product-class zero locus, three nontransversal marks imply
zero common content and the same pairing at every active prime. -/
theorem pair_concentration {W : Type*} (x y : W → Digits) (c : W → ZMod 3)
    (hx : ∀ p, Sparse (x p)) (hy : ∀ p, Sparse (y p))
    (total : ∀ p, (∑ i, x p i)+(∑ j, y p j)=0) {f : Flags}
    (three : 3≤count f) (shared : collinearPair f)
    (marks : ∀ p i j, f i j=true → mixedDigit (c p) (x p) (y p) i j=0) :
    ∃ i j : I, ∀ p, c p=0 ∧
      ∃ d, x p=spike i d ∧ y p=spike j (-d) := by
  have pair (p : W) := paired_digits (hx p) (hy p) (total p)
  have c0 (p : W) : c p=0 := by
    by_contra nz
    obtain ⟨i,j,d,ex,ey⟩ := pair p
    have le := count_mono (f := f) (g := fun k l =>
      decide (mixedDigit (c p) (spike i d) (spike j (-d)) k l=0)) (fun k l hit =>
        decide_eq_true (by simpa only [ex,ey] using marks p k l hit))
    have lim := content_limit i j (c p) d nz
    omega
  have allowed {p : W} {i j : I} {d : ZMod 3}
      (dn : d≠0) (ex : x p=spike i d) (ey : y p=spike j (-d)) (k l : I)
      (hit : f k l=true) : edgeMask i j k l=true :=
    (paired_zero_mask dn k l).mp (by simpa only [c0 p,ex,ey] using marks p k l hit)
  by_cases active : ∃ p k, x p k≠0
  · obtain ⟨p,k,nz⟩ := active
    obtain ⟨i,j,d,ex,ey⟩ := pair p
    have dn : d≠0 := by intro h; apply nz; simp [ex,h,spike]
    refine ⟨i,j,fun q => ⟨c0 q,?_⟩⟩
    obtain ⟨a,b,e,fx,fy⟩ := pair q
    by_cases en : e=0
    · exact ⟨0,by simp [fx,en],by simp [fy,en]⟩
    · have eq : (i,j)=(a,b) := by
        by_contra neq
        let m := maskInter (edgeMask i j) (edgeMask a b)
        have inc (k l : I) (hit : f k l=true) : m k l=true := by
          simp [m,maskInter,allowed dn ex ey k l hit,allowed en fx fy k l hit]
        obtain ⟨_,bound⟩ := distinct_pairs i j a b neq
        obtain ⟨noRow,noCol⟩ := bound (three.trans (count_mono inc))
        rcases shared with ⟨a,b,c,ne,fb,fc⟩|⟨c,a,b,ne,fa,fb⟩
        · exact ne (noRow a b c (inc a b fb) (inc a c fc))
        · exact ne (noCol a b c (inc a c fa) (inc b c fb))
      have ea : i=a := congrArg Prod.fst eq
      have eb : j=b := congrArg Prod.snd eq
      subst a
      subst b
      exact ⟨e,fx,fy⟩
  · push Not at active
    refine ⟨0,0,fun p => ⟨c0 p,?_⟩⟩
    obtain ⟨i,j,d,ex,ey⟩ := pair p
    have e : d=0 := by simpa [ex,spike] using active p i
    exact ⟨0,by simp [ex,e],by simp [ey,e]⟩

/-- Three corners of a block force zero content and leave only the two
opposite axial positions. No relation between the two remaining digits
is needed, so this also applies to a variable product class. -/
theorem block_digits {c : ZMod 3} {x y : Digits} (hx : Sparse x) (hy : Sparse y) :
    (mixedDigit c x y 0 0=0 ∧ mixedDigit c x y 0 1=0 ∧ mixedDigit c x y 1 0=0) ↔
      c=0 ∧ x 0=0 ∧ x 1=0 ∧ y 0=0 ∧ y 1=0 := by
  have pair (z : Digits) (h : Sparse z) (e : z 0=z 1) : z 0=0 ∧ z 1=0 := by
    by_cases z0 : z 0=0
    · exact ⟨z0,e.symm.trans z0⟩
    · exact False.elim ((by decide : (0:I)≠1) (h 0 1 z0 (e ▸ z0)))
  constructor
  · rintro ⟨u,v,w⟩
    unfold mixedDigit at u v w
    have xx : x 0=x 1 := by linear_combination u-w
    have yy : y 0=y 1 := by linear_combination u-v
    obtain ⟨x0,x1⟩ := pair x hx xx
    obtain ⟨y0,y1⟩ := pair y hy yy
    exact ⟨by simpa [x0,y0] using u,x0,x1,y0,y1⟩
  · rintro ⟨r,x0,x1,y0,y1⟩
    simp [mixedDigit,r,x0,x1,y0,y1]

/-- Exact positive shape family on the fixed product-class surface.
The triples are primitive if the two parameters are coprime of opposite parity. -/
theorem family_product {R : Type*} [CommRing R] (m n : R) :
    let A := m^2
    let B := n^2-m^2
    let C := (n-m)^2
    let D := 4*m*n
    C+D=(n+m)^2 ∧ A*B*(A+B)*C*D*(C+D)=4*(m*n*(n^2-m^2))^3 := by
  dsimp only
  constructor <;> ring

theorem shape_curve {K : Type*} [Field K] {x : K} (h : 1+x≠0) :
    let t := x^2
    let s := ((1-x)/(1+x))^2
    t*(1-t)*s*(1-s)=4*(x*(1-x)/(1+x))^3 := by
  dsimp only
  field_simp [h]
  ring

#print axioms paired_digits
#print axioms paired_zero_mask
#print axioms content_limit
#print axioms distinct_pairs
#print axioms four_pairs
#print axioms three_pairs_or_band
#print axioms pair_concentration
#print axioms block_digits
#print axioms family_product
#print axioms shape_curve

end OMA.SemiMagicCubes.WholeSquareAxisPairing
