import WholeSquareRarityCuspSteps
import WholeSquareFarArmSteps

/-! Arithmetic of the exact translation between the first two rows, and
rigidity of a separated cusp under permutations of its actual entries. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCuspDoubleRow

open ResearchClaims AxialSearch
open WholeSquareRarityCuspCount (stepL stepR)

def offset (g : Grid ℤ) := g 1 0^3 - g 0 0^3

def verticalStep (g : Grid ℤ) (j : Fin 3) := g 1 j - g 0 j

def rightCubeGap (g : Grid ℤ) := g 0 2^3 - g 0 1^3
def leftCubeGap (g : Grid ℤ) := g 0 1^3 - g 0 0^3

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

private theorem offset_pair_read {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : Fin 3) :
    (g i j+(g k j-g i j))^3-g i j^3=g k 0^3-g i 0^3 := by
  rw [show g i j+(g k j-g i j)=g k j by ring]
  linarith only [rectangle hg k i j 0]

theorem offset_read {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    (g 0 j+verticalStep g j)^3-g 0 j^3=offset g :=
  offset_pair_read hg 0 1 j

theorem offset_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    offset g+leftCubeGap g+rightCubeGap g<g 1 2^3 := by
  unfold offset leftCubeGap rightCubeGap
  linarith only [rectangle hg 1 0 2 0,pow_pos (hg.2.1 0 0) 3]

theorem steps_drop {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j<l) :
    verticalStep g l+6≤verticalStep g j := by
  have eq : g 0 j^3+g 1 l^3=g 0 l^3+g 1 j^3 := by
    linarith only [rectangle hg 0 1 j l]
  have pos := mixed_difference_pos _ _ _ _ (hg.2.1 0 j) (hg.2.2.1 0 jl)
    (hg.2.2.2.1 j (by decide : (0:Fin 3)<1)) eq
  have div := six_dvd_mixed_difference _ _ _ _ eq
  have le := Int.le_of_dvd pos div
  change 6 ≤ g 0 l + g 1 j - g 0 j - g 1 l at le
  unfold verticalStep
  omega

private theorem vstep_pos {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    0<verticalStep g j := sub_pos.mpr (hg.2.2.2.1 j (by decide))

theorem norm_identity {x y d e D : ℤ}
    (hd : (x+d)^3-x^3=D) (he : (y+e)^3-y^3=D) :
    (3*d*(2*x+d))^2 - 9*d*e*(2*y+e)^2 = 3*d*(e^3-d^3) := by
  linear_combination 12*d*(hd-he)

theorem translated_norm {g : Grid ℤ} (hg : SortedRootGrid g) :
    let d := verticalStep g 1
    let e := verticalStep g 2
    (3*d*(2*g 0 1+d))^2-9*d*e*(2*g 0 2+e)^2=3*d*(e^3-d^3) ∧
      0<e ∧ e+6≤d ∧ 3*d*(e^3-d^3)≠0 := by
  dsimp only
  have ep := vstep_pos hg 2
  have dp := vstep_pos hg 1
  have de := steps_drop hg (show (1:Fin 3)<2 by decide)
  refine ⟨norm_identity (offset_read hg 1) (offset_read hg 2),ep,de,?_⟩
  exact mul_ne_zero (mul_pos (by decide) dp).ne'
    (sub_ne_zero.mpr (cube_mono (show verticalStep g 2<verticalStep g 1 by omega)).ne)

theorem divisor_labels {g : Grid ℤ} (hg : SortedRootGrid g) :
    stepR g ∣ rightCubeGap g ∧ verticalStep g 0 ∣ offset g := by
  constructor
  · have eq : rightCubeGap g=g 2 2^3-g 2 1^3 := by
      unfold rightCubeGap
      linarith only [rectangle hg 0 2 2 1]
    rw [eq]
    exact ⟨g 2 2^2+g 2 2*g 2 1+g 2 1^2,by unfold stepR; ring⟩
  · exact ⟨g 1 0^2+g 1 0*g 0 0+g 0 0^2,by unfold verticalStep offset; ring⟩

/-- A translated pair of rows can be taken from any two row indices.
The labels on the remaining row and first column determine the grid. -/
theorem reconstruction_any_rows {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    {i k l : Fin 3} (ik : i < k) (rows : ∀ r, r=i ∨ r=k ∨ r=l)
    (x : g i 1=h i 1) (y : g i 2=h i 2)
    (d : g k 1-g i 1=h k 1-h i 1)
    (b : g l 2-g l 1=h l 2-h l 1) (f : g k 0-g i 0=h k 0-h i 0) : g=h := by
  have off : g k 0^3-g i 0^3=h k 0^3-h i 0^3 := by
    rw [←offset_pair_read hg i k 1,←offset_pair_read hh i k 1,d,x]
  have zero : g i 0=h i 0 :=
    (WholeSquareSumsetAmplification.gap_step_injective
      (hg.2.1 i 0) (hh.2.1 i 0)
      (sub_pos.mpr (hg.2.2.2.1 0 ik) : 0 < g k 0-g i 0) (by
        conv_rhs => rw [f]
        rw [offset_pair_read hg i k 0,offset_pair_read hh i k 0,off])).2
  have low : g l 1=h l 1 := by
    apply (WholeSquareSumsetAmplification.gap_step_injective
      (hg.2.1 l 1) (hh.2.1 l 1)
      (sub_pos.mpr (hg.2.2.1 l (show (1:Fin 3)<2 by decide)) : 0 < g l 2-g l 1) ?_).2
    rw [show g l 1+(g l 2-g l 1)=g l 2 by ring,b,
      show h l 1+(h l 2-h l 1)=h l 2 by ring]
    have rg := rectangle hg i l 2 1
    rw [x,y] at rg
    linarith only [rg,rectangle hh i l 2 1]
  have high : g l 2=h l 2 := by omega
  have left : g l 0=h l 0 := by
    apply cube_mono.injective
    change g l 0^3=h l 0^3
    have rg := rectangle hg i l 1 0
    rw [zero,x,low] at rg
    linarith only [rg,rectangle hh i l 1 0]
  have match_i : g i=h i := by
    funext j
    fin_cases j
    · exact zero
    · exact x
    · exact y
  have match_k : g k=h k := by
    funext j
    apply cube_mono.injective
    change g k j^3=h k j^3
    have a := rectangle hg k i j 0
    have c := rectangle hh k i j 0
    rw [congrFun match_i j] at a
    linarith only [a,c,off]
  have match_l : g l=h l := by
    funext j
    fin_cases j
    · exact left
    · exact low
    · exact high
  funext r
  rcases rows r with rfl | rfl | rfl
  · exact match_i
  · exact match_k
  · exact match_l

/-- After the two translated pairs are given, two ordinary-step divisors
determine the whole grid. There is no label for either X or the left bottom step. -/
theorem reconstruction {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (x : g 0 1=h 0 1) (y : g 0 2=h 0 2)
    (d : verticalStep g 1=verticalStep h 1)
    (b : stepR g=stepR h) (f : verticalStep g 0=verticalStep h 0) : g=h :=
  reconstruction_any_rows (i := 0) (k := 1) (l := 2) hg hh (by decide)
    (by decide) x y d b f

structure TranslatedPairs where
  x : ℤ
  y : ℤ
  d : ℤ
  e : ℤ
deriving DecidableEq

def pairKey (g : Grid ℤ) : TranslatedPairs :=
  ⟨g 0 1,g 0 2,verticalStep g 1,verticalStep g 2⟩

def pairGap (p : TranslatedPairs) : ℤ := p.y^3-p.x^3

def pairOffset (p : TranslatedPairs) : ℤ := (p.x+p.d)^3-p.x^3

private def divisorIndex {m n : ℤ} (mp : 0 < m) (np : 0 < n) (h : m ∣ n) :
    ↥n.toNat.divisors := by
  refine ⟨m.toNat,Nat.mem_divisors.mpr ⟨?_,by omega⟩⟩
  exact_mod_cast (show (m.toNat:ℤ) ∣ (n.toNat:ℤ) by
    simpa [Int.toNat_of_nonneg mp.le,Int.toNat_of_nonneg np.le] using h)

/-- The two translated pairs cost just the two divisor multiplicities.
The finite cover can impose any desired height, content or offset window. -/
theorem count_transfer (P : Grid ℤ → Prop) (keys : Finset TranslatedPairs)
    (cover : ∀ g, SortedRootGrid g → P g → pairKey g ∈ keys) :
    Nat.card {g : Grid ℤ // SortedRootGrid g ∧ P g} ≤
      ∑ p ∈ keys, (pairGap p).toNat.divisors.card * (pairOffset p).toNat.divisors.card := by
  classical
  let G := {g : Grid ℤ // SortedRootGrid g ∧ P g}
  let Labels := Σ p : ↥keys, ↥(pairGap p.val).toNat.divisors × ↥(pairOffset p.val).toNat.divisors
  have bpos (g : G) : 0 < stepR g.val :=
    sub_pos.mpr (g.property.1.2.2.1 2 (show (1:Fin 3)<2 by decide))
  let encode (g : G) : Labels := by
    have hg := g.property.1
    have off : pairOffset (pairKey g.val)=offset g.val := offset_read hg 1
    have gap : 0 < rightCubeGap g.val :=
      sub_pos.mpr (cube_mono (hg.2.2.1 0 (show (1:Fin 3)<2 by decide)))
    have dp : 0 < offset g.val :=
      sub_pos.mpr (cube_mono (hg.2.2.2.1 0 (show (0:Fin 3)<1 by decide)))
    exact ⟨⟨pairKey g.val,cover _ hg g.property.2⟩,
      divisorIndex (bpos g) gap (divisor_labels hg).1,
      divisorIndex (vstep_pos hg 0) (off.symm ▸ dp) (off.symm ▸ (divisor_labels hg).2)⟩
  have inj : Function.Injective encode := by
    intro g h eq
    have rect := congrArg (fun p : Labels => p.1.val) eq
    have b := congrArg (fun p : Labels => p.2.1.val) eq
    have f := congrArg (fun p : Labels => p.2.2.val) eq
    change (stepR g.val).toNat=(stepR h.val).toNat at b
    change (verticalStep g.val 0).toNat=(verticalStep h.val 0).toNat at f
    apply Subtype.ext
    apply reconstruction g.property.1 h.property.1
      (congrArg TranslatedPairs.x rect) (congrArg TranslatedPairs.y rect)
      (congrArg TranslatedPairs.d rect)
    · have bg := bpos g
      have bh := bpos h
      omega
    · have dg := vstep_pos g.property.1 0
      have dh := vstep_pos h.property.1 0
      omega
  calc
    Nat.card G ≤ Nat.card Labels := Nat.card_le_card_of_injective encode inj
    _ = _ := by
      change Nat.card (Σ p : ↥keys, ↥(pairGap p.val).toNat.divisors ×
        ↥(pairOffset p.val).toNat.divisors) = _
      rw [Nat.card_sigma]
      simp only [Nat.card_prod,Nat.card_eq_finsetCard]
      exact Finset.sum_coe_sort keys (fun p =>
        (pairGap p).toNat.divisors.card * (pairOffset p).toNat.divisors.card)

/-- The first bottom step and comparable right endpoint force the
middle abscissa of the small row to have cube of order a X². -/
theorem middle_root_floor {g : Grid ℤ} (hg : SortedRootGrid g) (long : g 2 2≤2*g 2 1) :
    stepL g*g 2 2^2<4*g 0 1^3 := by
  have below := (WholeSquareFarArmSteps.gap_bounds
    (hg.2.1 2 0) (hg.2.2.1 2 (by decide : (0:Fin 3)<1))).1
  change stepL g*(g 2 1)^2 < _ at below
  have cross := rectangle hg 0 2 1 0
  have sq := pow_le_pow_left₀ (hg.2.1 2 2).le long 2
  have ap : 0 ≤ stepL g := sub_nonneg.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1)).le
  have scaled := mul_le_mul_of_nonneg_left sq ap
  linarith only [scaled,below,cross,pow_pos (hg.2.1 0 0) 3]

private theorem offset_floor {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    3*verticalStep g j*(g 0 j)^2<offset g := by
  have dp := vstep_pos hg j
  have xp := hg.2.1 0 j
  nlinarith only [offset_read hg j, mul_pos (mul_pos (by decide : (0:ℤ)<3) xp) (sq_pos_of_pos dp),
    pow_pos dp 3]

/-- Separate labels use the first cube gap and the full horizontal cube
span. This version does not require the bottom middle root to be large. -/
theorem span_label_caps {g : Grid ℤ} (hg : SortedRootGrid g) :
    27*(verticalStep g 1)^3*(leftCubeGap g)^2 < (offset g)^3 ∧
      27*(verticalStep g 2)^3*(leftCubeGap g+rightCubeGap g)^2 < (offset g)^3 := by
  have gap (j : Fin 3) (hj : 0<j) :
      27*(verticalStep g j)^3*(g 0 j^3-g 0 0^3)^2 < (offset g)^3 := by
    have low : 0≤g 0 j^3-g 0 0^3 := sub_nonneg.mpr (cube_mono (hg.2.2.1 0 hj)).le
    have lt : g 0 j^3-g 0 0^3<g 0 j^3 := sub_lt_self _ (pow_pos (hg.2.1 0 0) 3)
    have p := pow_lt_pow_left₀ lt low (by decide : 2≠0)
    have d := vstep_pos hg j
    have bound := mul_lt_mul_of_pos_left p (show 0<27*(verticalStep g j)^3 by positivity)
    have high := pow_lt_pow_left₀ (offset_floor hg j)
      (by positivity : 0≤3*verticalStep g j*(g 0 j)^2) (by decide : 3≠0)
    linarith only [bound,high]
  refine ⟨gap 1 (by decide),?_⟩
  rw [show leftCubeGap g+rightCubeGap g=g 0 2^3-g 0 0^3 by
    unfold leftCubeGap rightCubeGap; ring]
  exact gap 2 (by decide)

theorem label_cap {g : Grid ℤ} (hg : SortedRootGrid g) (long : g 2 2≤2*g 2 1) :
    27*(verticalStep g 1)^3*(stepL g)^2*g 2 2^4<16*(offset g)^3 := by
  have a : 0 < stepL g := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have d := vstep_pos hg 1
  have lo := pow_lt_pow_left₀ (middle_root_floor hg long) (by positivity : 0 ≤ stepL g*g 2 2^2)
    (by decide : 2≠0)
  have hi := pow_lt_pow_left₀ (offset_floor hg 1) (by positivity : 0≤3*verticalStep g 1*(g 0 1)^2)
    (by decide : 3≠0)
  have scale1 := mul_lt_mul_of_pos_left lo (show 0<27*(verticalStep g 1)^3 by positivity)
  have scale2 := mul_lt_mul_of_pos_left hi (show (0:ℤ)<16 by decide)
  linarith only [scale1,scale2]

/-- On the square branch the integer factorization controls the
starting root, retaining the squarefree factor of the ordinary steps. -/
theorem square_start {x y k r s D : ℤ} (xp : 0<x) (yp : 0<y) (kp : 0<k)
    (sp : 0<s) (sr : s<r)
    (hd : (x+k*r^2)^3-x^3=D) (he : (y+k*s^2)^3-y^3=D) :
    36*x^2<(k*r^2)^5 := by
  have rp := sp.trans sr
  let A := r*(2*x+k*r^2)
  let B := s*(2*y+k*s^2)
  have Ap : 0<A := by dsimp [A]; positivity
  have Bp : 0<B := by dsimp [B]; positivity
  have eq : 3*(B-A)*(B+A)=k^2*(r^6-s^6) := by
    have c : k*(3*(B-A)*(B+A)-k^2*(r^6-s^6))=0 := by
      dsimp [A,B]
      linear_combination 4*(he-hd)
    exact sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_left kp.ne')
  have hp := sub_pos.mpr (pow_lt_pow_left₀ sr sp.le (by decide : 6≠0))
  have BA : 0<B-A := by
    have c : 0<3*(B-A)*(B+A) := by rw [eq]; exact mul_pos (sq_pos_of_pos kp) hp
    have h := pos_of_mul_pos_left c (add_nonneg Bp.le Ap.le)
    linarith
  have prod := mul_le_mul_of_nonneg_right (show 1≤B-A from BA) (add_nonneg Bp.le Ap.le)
  have ax : 2*r*x<A := by
    dsimp [A]
    nlinarith only [mul_pos (pow_pos rp 3) kp]
  have v : 6*r*x<k^2*r^6 := by
    linarith only [ax,eq,prod,Bp,mul_pos (sq_pos_of_pos kp) (pow_pos sp 6)]
  have w := pow_lt_pow_left₀ v (by positivity : 0≤6*r*x) (by decide : 2≠0)
  have w' : r^2*(36*x^2) < r^2*(k^4*r^10) := by linarith only [w]
  have base := lt_of_mul_lt_mul_left w' (sq_nonneg r)
  calc
    _ < k^4*r^10 := base
    _ ≤ k^5*r^10 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1≤k from kp) (by decide)) (by positivity)
    _ = _ := by ring

/-- An effective power cutoff on the square-product branch of the two
vertical translations, with no hypothesis on the six-root content. -/
theorem square_offset_floor {g : Grid ℤ} (hg : SortedRootGrid g) (long : g 2 2≤2*g 2 1)
    {k r s : ℤ} (kp : 0<k) (sp : 0<s) (sr : s<r)
    (d : verticalStep g 1=k*r^2) (e : verticalStep g 2=k*s^2) :
    (stepL g)^4*g 2 2^8<(offset g)^5 := by
  have ap : 0 < stepL g := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have dp := vstep_pos hg 1
  have hd := offset_read hg 1
  have he := offset_read hg 2
  rw [d] at hd
  rw [e] at he
  have h := square_start (hg.2.1 0 1) (hg.2.1 0 2) kp sp sr hd he
  rw [←d] at h
  have lo := pow_lt_pow_left₀ (middle_root_floor hg long) (by positivity : 0 ≤ stepL g*g 2 2^2)
    (by decide : 4≠0)
  have hi := pow_lt_pow_left₀ (offset_floor hg 1) (by positivity : 0≤3*verticalStep g 1*(g 0 1)^2)
    (by decide : 5≠0)
  have scale := mul_lt_mul_of_pos_right h (pow_pos (hg.2.1 0 1) 10)
  have x := pow_pos (hg.2.1 0 1) 12
  linarith only [lo,hi,scale,x]


private theorem grid_minmax {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g 0 0≤g i j ∧ g i j≤g 2 2 := by
  refine ⟨?_,?_⟩
  · exact ((hg.2.2.2.1 0).monotone (show 0 ≤ i by omega)).trans
      ((hg.2.2.1 i).monotone (show 0 ≤ j by omega))
  · exact ((hg.2.2.1 i).monotone (show j ≤ 2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show i ≤ 2 by omega))

private theorem lower_rows {g : Grid ℤ} (hg : SortedRootGrid g) {M : ℤ}
    (cap : g 1 2^3≤M) {i : Fin 3} (hi : i≠2) (j : Fin 3) :
    g i j^3≤M := by
  have il : i≤1 := by omega
  exact (cube_mono.monotone (((hg.2.2.1 i).monotone (show j ≤ 2 by omega)).trans
    ((hg.2.2.2.1 2).monotone il))).trans cap

theorem upper_row {g : Grid ℤ} (hg : SortedRootGrid g) {M : ℤ}
    (cap : g 1 2^3≤M) (j : Fin 3) :
    g 2 2^3-M<g 2 j^3 := by
  have e := rectangle hg 0 2 2 0
  have lo : g 2 2^3-M<g 2 0^3 := by
    linarith only [e,lower_rows hg cap (by decide : (0:Fin 3)≠2) 2,pow_pos (hg.2.1 0 0) 3]
  exact lo.trans_le (cube_mono.monotone ((hg.2.2.1 2).monotone (show 0 ≤ j by omega)))

private theorem ordered_triples {r s : Fin 3 → ℤ} (hr : StrictMono r) (hs : StrictMono s)
    (inside : ∀ j, ∃ k, r j=s k) : r=s := by
  choose p hp using inside
  have pm : StrictMono p := by
    intro i j ij
    have e := hr ij
    rw [hp i,hp j] at e
    exact hs.lt_iff_lt.mp e
  have h01 : (p 0).val < (p 1).val := pm (by decide : (0:Fin 3)<1)
  have h12 : (p 1).val < (p 2).val := pm (by decide : (1:Fin 3)<2)
  have p0 : p 0=0 := Fin.ext (by omega)
  have p1 : p 1=1 := Fin.ext (by omega)
  have p2 : p 2=2 := Fin.ext (by omega)
  funext j
  have q := hp j
  fin_cases j
  · exact q.trans (congrArg s p0)
  · exact q.trans (congrArg s p1)
  · exact q.trans (congrArg s p2)

private def SameValues (g f : Grid ℤ) : Prop :=
  ∀ z, (∃ i j, g i j=z) ↔ (∃ i j, f i j=z)

private theorem same_extremes {g f : Grid ℤ} (hg : SortedRootGrid g) (hf : SortedRootGrid f)
    (same : SameValues g f) : f 0 0=g 0 0 ∧ f 2 2=g 2 2 := by
  obtain ⟨i,j,e⟩ := (same (g 0 0)).mp ⟨0,0,rfl⟩
  obtain ⟨i',j',e'⟩ := (same (f 0 0)).mpr ⟨0,0,rfl⟩
  obtain ⟨k,l,c⟩ := (same (g 2 2)).mp ⟨2,2,rfl⟩
  obtain ⟨k',l',c'⟩ := (same (f 2 2)).mpr ⟨2,2,rfl⟩
  exact ⟨le_antisymm (e ▸ (grid_minmax hf i j).1) (e' ▸ (grid_minmax hg i' j').1),
    le_antisymm (c' ▸ (grid_minmax hg k' l').2) (c ▸ (grid_minmax hf k l).2)⟩

private theorem same_if_upper_row {g f : Grid ℤ} (hg : SortedRootGrid g) (hf : SortedRootGrid f)
    (same : SameValues g f) {M : ℤ} (cap : g 1 2^3≤M) (hi : M<f 2 0^3) :
    f=g := by
  have bot : f 2=g 2 := by
    apply ordered_triples (hf.2.2.1 2) (hg.2.2.1 2)
    intro j
    obtain ⟨i,k,e⟩ := (same (f 2 j)).mpr ⟨2,j,rfl⟩
    have upper : M<f 2 j^3 := hi.trans_le (cube_mono.monotone
      ((hf.2.2.1 2).monotone (show 0 ≤ j by omega)))
    have eq : i=2 := by
      by_contra hn
      have lo := lower_rows hg cap hn k
      rw [e] at lo
      omega
    exact ⟨k,by simpa only [eq] using e.symm⟩
  have top : f 0=g 0 := by
    funext j
    apply cube_mono.injective
    change f 0 j^3=g 0 j^3
    have e := rectangle hf 0 2 j 0
    rw [congrFun bot 0,congrFun bot j,(same_extremes hg hf same).1] at e
    linarith only [e,rectangle hg 0 2 j 0]
  have middle : f 1=g 1 := by
    apply ordered_triples (hf.2.2.1 1) (hg.2.2.1 1)
    intro j
    obtain ⟨i,k,e⟩ := (same (f 1 j)).mpr ⟨1,j,rfl⟩
    have eq : i=1 := by
      fin_cases i
      · have bad := (hf.1 ((congrFun top k).trans e)).1
        exact ((by decide : (0:Fin 3)≠1) bad).elim
      · rfl
      · have bad := (hf.1 ((congrFun bot k).trans e)).1
        exact ((by decide : (2:Fin 3)≠1) bad).elim
    exact ⟨k,by simpa only [eq] using e.symm⟩
  funext i
  fin_cases i
  · exact top
  · exact middle
  · exact bot

/-- If the six small values are separated from the other three by the
cube bands, even a permutation special to the given grid preserves
the sorted layout up to transposition. -/
theorem separated_rearrangement {g f : Grid ℤ} (hg : SortedRootGrid g) (hf : SortedRootGrid f)
    (same : ∀ z, (∃ i j, g i j=z) ↔ (∃ i j, f i j=z))
    {M : ℤ} (cap : g 1 2^3≤M) (sep : 2*M≤g 2 2^3) :
    f=g ∨ (fun i j => f j i)=g := by
  have maxf := (same_extremes hg hf same).2
  by_cases bot : M<f 2 0^3
  · exact Or.inl (same_if_upper_row hg hf same cap bot)
  have right : M<f 0 2^3 := by
    by_contra! hr
    have e := rectangle hf 0 2 0 2
    rw [maxf] at e
    linarith only [sep,e,le_of_not_gt bot,hr,pow_pos (hf.2.1 0 0) 3]
  refine Or.inr (same_if_upper_row hg (transpose_grid hf) ?_ cap right)
  intro z
  exact (same z).trans ⟨fun ⟨i,j,e⟩ => ⟨j,i,e⟩,fun ⟨i,j,e⟩ => ⟨j,i,e⟩⟩

/-- In a distinct grid a horizontal gap cannot equal a vertical gap,
even when one or both span the entire respective axis. -/
theorem cross_axis_gap_ne {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i<k) (_jl : j<l) :
    g 0 l^3-g 0 j^3 ≠ g k 0^3-g i 0^3 := by
  intro e
  have same : g i l^3=g k j^3 := by
    linarith only [hg.2.2.2.2 i l,hg.2.2.2.2 k j,e]
  exact ik.ne (hg.1 (cube_mono.injective same)).1

#print axioms offset_read
#print axioms offset_budget
#print axioms steps_drop
#print axioms translated_norm
#print axioms divisor_labels
#print axioms reconstruction
#print axioms reconstruction_any_rows
#print axioms count_transfer
#print axioms middle_root_floor
#print axioms span_label_caps
#print axioms label_cap
#print axioms square_start
#print axioms square_offset_floor
#print axioms upper_row
#print axioms separated_rearrangement
#print axioms cross_axis_gap_ne

end OMA.SemiMagicCubes.WholeSquareRarityCuspDoubleRow
