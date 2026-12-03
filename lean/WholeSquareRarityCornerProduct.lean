import AxialGapSearch
import WholeSquareUnitaryCubes

/-! Height bounds for rectangles in the original semi-magic square. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCornerProduct

open WholeSquareUnitaryCubes
open ResearchClaims (Grid)

structure Physical (g : Grid ℤ) (S : ℤ) : Prop where
  pos : ∀ i j, 0 < g i j
  distinct : Function.Injective2 g
  rows : ∀ i, ∑ j, g i j ^ 3 = S
  cols : ∀ j, ∑ i, g i j ^ 3 = S

private theorem Physical.ne {g : Grid ℤ} {S : ℤ} (h : Physical g S)
    {i j k l : I} (ne : (i,j) ≠ (k,l)) : g i j ≠ g k l := by
  intro eq
  obtain ⟨rfl,rfl⟩ := h.distinct eq
  exact ne rfl

private theorem Physical.reindex {g : Grid ℤ} {S : ℤ} (h : Physical g S)
    (r c : Equiv.Perm I) : Physical (fun i j => g (r i) (c j)) S where
  pos i j := h.pos (r i) (c j)
  distinct _ _ _ _ e := ⟨r.injective (h.distinct e).1,c.injective (h.distinct e).2⟩
  rows i := (Equiv.sum_comp c (fun j => g (r i) j ^ 3)).trans (h.rows (r i))
  cols j := (Equiv.sum_comp r (fun i => g i (c j) ^ 3)).trans (h.cols (c j))

private theorem Physical.transpose {g : Grid ℤ} {S : ℤ} (h : Physical g S) :
    Physical (fun i j => g j i) S :=
  ⟨fun i j => h.pos j i,fun _ _ _ _ e => ⟨(h.distinct e).2,(h.distinct e).1⟩,h.cols,h.rows⟩

private theorem cube_mono : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem twice_square_lt_gap {x y : ℤ} (lt : x < y) (hy : 3 ≤ y) :
    2 * y^2 < y^3-x^3 := by
  have p := cube_mono.monotone (show x ≤ y-1 by omega)
  have n := mul_nonneg (show 0 ≤ y by omega) (show 0 ≤ y-3 by omega)
  nlinarith only [p,n]

/-- If the sum is below a+3b, only a/b and b/a enter this square bound. -/
private theorem sum_square {S a b c k : ℤ} (s0 : 0 ≤ S) (slt : S < a+3*b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ba : b ≤ a) (ab : a ≤ k*b)
    (ck : k+15 ≤ c) : S^2 < a*b*c := by
  have aa := mul_le_mul_of_nonneg_left ab ha
  have bb := mul_le_mul_of_nonneg_left ba hb
  calc
    S^2 < (a+3*b)^2 := by gcongr
    _ ≤ (a*b)*(k+15) := by nlinarith only [aa,bb]
    _ ≤ a*b*c := mul_le_mul_of_nonneg_left ck (mul_nonneg ha hb)

private theorem two_large {S a b c d : ℤ}
    (s0 : 0 ≤ S) (sl : S < a^3+b^3+c^3+d^3)
    (ha : 5 ≤ a) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c) (dp : 0 < d)
    (large : a^2 < c^3) :
    S^2 < (a*b*c*d)^3 := by
  have cp : 0 < c := by omega
  have bp : 0 < b := by omega
  have ap : 0 < a := by omega
  have cb := cube_mono.monotone hc
  have dc := cube_mono.monotone hd
  have asl : S < a^3+3*b^3 := by linarith only [sl,cb,dc]
  have ab : a^3 ≤ a*b^3 := by
    have t := mul_le_mul_of_nonneg_left (large.le.trans cb) ap.le
    nlinarith only [t]
  have ck : a+15 ≤ c^3 := by
    have t := mul_nonneg (show 0 ≤ a-5 by omega) (show 0 ≤ a+4 by omega)
    nlinarith only [large,t]
  have hs := sum_square s0 asl (pow_nonneg ap.le _) (pow_nonneg bp.le _)
    (cube_mono.monotone hb) ab ck
  have dn : 1 ≤ d^3 := by simpa using cube_mono.monotone (show 1 ≤ d by omega)
  rw [mul_pow,mul_pow,mul_pow]
  exact hs.trans_le (le_mul_of_one_le_right (by positivity) dn)

private theorem positioned {g : Grid ℤ} {S : ℤ} (h : Physical g S)
    (ab : g 0 1 ≤ g 0 0) (bc : g 1 0 ≤ g 0 1) (ad : g 1 1 ≤ g 0 0) :
    S^2 < (g 0 0*g 0 1*g 1 0*g 1 1)^3 := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let f := g 1 2
  let p := g 2 0
  let q := g 2 1
  let k := g 2 2
  change b ≤ a at ab
  change c ≤ b at bc
  change d ≤ a at ad
  change S^2 < (a*b*c*d)^3
  have ap : 0 < a := h.pos _ _
  have bp : 0 < b := h.pos _ _
  have cp : 0 < c := h.pos _ _
  have dp : 0 < d := h.pos _ _
  have fp : 0 < f := h.pos _ _
  have qp : 0 < q := h.pos _ _
  have kp : 0 < k := h.pos _ _
  have ep : 0 < g 0 2 ^ 3 := pow_pos (h.pos _ _) _
  have r₀ : a^3+b^3+g 0 2^3=S := by simpa only [Fin.sum_univ_three] using h.rows 0
  have r₁ : c^3+d^3+f^3=S := by simpa only [Fin.sum_univ_three] using h.rows 1
  have r₂ : p^3+q^3+k^3=S := by simpa only [Fin.sum_univ_three] using h.rows 2
  have c₀ : a^3+c^3+p^3=S := by simpa only [Fin.sum_univ_three] using h.cols 0
  have c₁ : b^3+d^3+q^3=S := by simpa only [Fin.sum_univ_three] using h.cols 1
  have s0 : 0 ≤ S := by rw [←r₁]; positivity
  have sum_lt : S < a^3+b^3+c^3+d^3 := by
    have t : 0 < k^3 := by positivity
    linarith only [r₂,c₀,c₁,t]
  have klt : k^3 < c^3+d^3 := by linarith only [sum_lt,r₀,ep,r₂,c₀,c₁]
  have fq : f^3-q^3=b^3-c^3 := by linarith only [r₁,c₁]
  have aq : a^3-q^3=k^3-c^3 := by linarith only [r₂,c₀]
  have cbl : c < b := lt_of_le_of_ne bc (h.ne (by decide : ((1,0) : I × I) ≠ (0,1)))
  have bal : b < a := lt_of_le_of_ne ab (h.ne (by decide : ((0,1) : I × I) ≠ (0,0)))
  have qfl : q < f := cube_mono.lt_iff_lt.mp (by linarith only [fq,cube_mono cbl])
  have fsq : f^2 < b^3 := by
    linarith only [AxialSearch.square_lt_cube_gap qp qfl,fq,pow_pos cp 3]
  have b3 : 3 ≤ b := by
    by_contra! bs
    have b2 : b = 2 := by omega
    have c1 : c = 1 := by omega
    have fl : f ≤ 2 := by
      by_contra! e
      have h9 := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 3) e 2
      rw [b2] at fsq
      norm_num at fsq h9
      omega
    have nf1 : f ≠ c := h.ne (by decide : ((1,2) : I × I) ≠ (1,0))
    have nf2 : f ≠ b := h.ne (by decide : ((1,2) : I × I) ≠ (0,1))
    omega
  by_cases db : b ≤ d
  · have b27 : 27 ≤ b^3 := by
      simpa using cube_mono.monotone b3
    have twice : 2*f^2 < b^3 := by
      by_cases f3 : 3 ≤ f
      · linarith only [twice_square_lt_gap qfl f3,fq,pow_pos cp 3]
      · have fe := pow_le_pow_left₀ fp.le (show f ≤ 2 by omega) 2
        nlinarith only [fe,b27]
    have f6 : 8*f^6 < b^9 := by nlinarith only [cube_mono twice]
    have db6 : b^9 ≤ d^6*b^3 := by
      rw [show b^9 = b^6*b^3 by ring]
      gcongr
    have aux : 32*d^6 ≤ (3*b^3)*d^6 :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have s2 : S^2 ≤ 2*f^6+8*d^6 := by
      have sl : S ≤ f^3+2*d^3 := by
        linarith only [r₁,cube_mono.monotone (bc.trans db)]
      calc
        S^2 ≤ (f^3+2*d^3)^2 := by gcongr
        _ ≤ _ := by nlinarith only [sq_nonneg (f^3-2*d^3)]
    have hs : S^2 < d^6*b^3 := by nlinarith only [s2,f6,db6,aux]
    have cn : 1 ≤ c^3 := by simpa using cube_mono.monotone (show 1 ≤ c by omega)
    calc
      S^2 < d^6*b^3 := hs
      _ = d^3*d^3*b^3 := by ring
      _ ≤ a^3*d^3*b^3 := by gcongr
      _ ≤ a^3*d^3*b^3*c^3 := le_mul_of_one_le_right (by positivity) cn
      _ = (a*b*c*d)^3 := by ring
  · have qal : q ≠ a := h.ne (by decide : ((2,1) : I × I) ≠ (0,0))
    have size : a^2 < c^3 ∨ a^2 < d^3 := by
      rcases lt_or_gt_of_ne qal with ha|ha
      · exact Or.inr (by linarith only [AxialSearch.square_lt_cube_gap qp ha,aq,klt])
      · have sa := pow_le_pow_left₀ ap.le ha.le 2
        exact Or.inl (by linarith only [AxialSearch.square_lt_cube_gap ap ha,sa,aq,pow_pos kp 3])
    have cb' : c < b := cbl
    have db' : d < b := lt_of_not_ge db
    have a5 : 5 ≤ a := by
      by_contra! small
      have a4 : a=4 := by omega
      have c2 := cube_mono.monotone (show c ≤ 2 by omega)
      have d2 := cube_mono.monotone (show d ≤ 2 by omega)
      rw [a4] at size
      norm_num at size c2 d2
      omega
    rcases le_total d c with dc|cd
    · have large : a^2 < c^3 := size.elim id (fun e => e.trans_le (cube_mono.monotone dc))
      exact two_large s0 sum_lt a5 ab bc dc dp large
    · have large : a^2 < d^3 := size.elim (fun e => e.trans_le (cube_mono.monotone cd)) id
      have sl : S < a^3+b^3+d^3+c^3 := by linarith only [sum_lt]
      simpa only [mul_right_comm,mul_comm,mul_left_comm] using
        (two_large s0 sl a5 ab db'.le cd cp large)

private theorem largest_corner {g : Grid ℤ} {S : ℤ} (h : Physical g S)
    (ab : g 0 1 ≤ g 0 0) (ac : g 1 0 ≤ g 0 0) (ad : g 1 1 ≤ g 0 0) :
    S^2 < (g 0 0*g 0 1*g 1 0*g 1 1)^3 := by
  rcases le_total (g 1 0) (g 0 1) with bc|cb
  · exact positioned h ab bc ad
  · have e := positioned h.transpose ac cb ad
    simpa only [mul_right_comm,mul_comm,mul_left_comm] using e

private theorem first_rectangle {g : Grid ℤ} {S : ℤ} (h : Physical g S) :
    S^2 < (g 0 0*g 0 1*g 1 0*g 1 1)^3 := by
  have choose :
      (g 0 1 ≤ g 0 0 ∧ g 1 0 ≤ g 0 0 ∧ g 1 1 ≤ g 0 0) ∨
      (g 0 0 ≤ g 0 1 ∧ g 1 1 ≤ g 0 1 ∧ g 1 0 ≤ g 0 1) ∨
      (g 1 1 ≤ g 1 0 ∧ g 0 0 ≤ g 1 0 ∧ g 0 1 ≤ g 1 0) ∨
      (g 1 0 ≤ g 1 1 ∧ g 0 1 ≤ g 1 1 ∧ g 0 0 ≤ g 1 1) := by omega
  rcases choose with h₀|h₁|h₂|h₃
  · exact largest_corner h h₀.1 h₀.2.1 h₀.2.2
  · have e := largest_corner (h.reindex 1 (Equiv.swap 0 1)) h₁.1 h₁.2.1 h₁.2.2
    simpa [mul_right_comm,mul_comm,mul_left_comm] using e
  · have e := largest_corner (h.reindex (Equiv.swap 0 1) 1) h₂.1 h₂.2.1 h₂.2.2
    simpa [mul_right_comm,mul_comm,mul_left_comm] using e
  · have e := largest_corner (h.reindex (Equiv.swap 0 1) (Equiv.swap 0 1)) h₃.1 h₃.2.1 h₃.2.2
    simpa [mul_right_comm,mul_comm,mul_left_comm] using e

private def pairOrder (i : I) : Equiv.Perm I :=
  ![1, Equiv.swap 1 2, (Equiv.swap 1 2).trans (Equiv.swap 0 1)] i

private theorem pairOrder_first (i : I) : pairOrder i 0 = first i := by
  fin_cases i <;> decide

private theorem pairOrder_second (i : I) : pairOrder i 1 = second i := by
  fin_cases i <;> decide

def product (g : Grid ℤ) (r c : I) : ℤ :=
  g (first r) (first c) * g (first r) (second c) *
  g (second r) (first c) * g (second r) (second c)

theorem sum_square_lt_product_cube {g : Grid ℤ} {S : ℤ} (h : Physical g S) (r c : I) :
    S^2 < product g r c ^ 3 := by
  simpa only [product,pairOrder_first,pairOrder_second] using
    first_rectangle (h.reindex (pairOrder r) (pairOrder c))

private theorem root_cube_lt_sum {g : Grid ℤ} {S : ℤ} (h : Physical g S) (i j : I) :
    g i j ^ 3 < S := by
  have eq := h.rows i
  simp only [Fin.sum_univ_three] at eq
  fin_cases j
  · change g i 0 ^ 3 < S
    linarith only [eq,pow_pos (h.pos i 1) 3,pow_pos (h.pos i 2) 3]
  · change g i 1 ^ 3 < S
    linarith only [eq,pow_pos (h.pos i 0) 3,pow_pos (h.pos i 2) 3]
  · change g i 2 ^ 3 < S
    linarith only [eq,pow_pos (h.pos i 0) 3,pow_pos (h.pos i 1) 3]

theorem root_sixth_lt_product_cube {g : Grid ℤ} {S : ℤ} (h : Physical g S) (i j r c : I) :
    g i j ^ 6 < product g r c ^ 3 := by
  calc
    g i j ^ 6 = (g i j ^ 3)^2 := by ring
    _ < S^2 := by
      have e := root_cube_lt_sum h i j
      exact pow_lt_pow_left₀ e (pow_nonneg (h.pos i j).le _) (by decide)
    _ < _ := sum_square_lt_product_cube h r c

theorem root_square_lt_product {g : Grid ℤ} {S : ℤ} (h : Physical g S) (i j r c : I) :
    g i j ^ 2 < product g r c := by
  apply cube_mono.lt_iff_lt.mp
  simpa only [← pow_mul] using root_sixth_lt_product_cube h i j r c

theorem root_fifth_lt_product_cube {g : Grid ℤ} {S : ℤ} (h : Physical g S) (i j r c : I) :
    g i j ^ 5 < product g r c ^ 3 := by
  have hp := pow_le_pow_right₀ (show 1 ≤ g i j by have := h.pos i j; omega) (by decide : 5 ≤ 6)
  exact hp.trans_lt (root_sixth_lt_product_cube h i j r c)

def height (g : Grid ℤ) : ℤ :=
  ((Finset.univ : Finset (I × I)).image (fun p => g p.1 p.2)).max' (Finset.univ_nonempty.image _)

theorem height_attained (g : Grid ℤ) : ∃ i j, height g = g i j := by
  have hm : height g ∈ (Finset.univ : Finset (I × I)).image (fun p => g p.1 p.2) :=
    Finset.max'_mem _ _
  obtain ⟨⟨i,j⟩,_,eq⟩ := Finset.mem_image.mp hm
  exact ⟨i,j,eq.symm⟩

theorem root_le_height (g : Grid ℤ) (i j : I) : g i j ≤ height g := by
  let f (p : I × I) := g p.1 p.2
  let values := Finset.univ.image f
  have mem : f (i,j) ∈ values :=
    Finset.mem_image_of_mem f (Finset.mem_univ (i,j))
  change f (i,j) ≤ values.max' (Finset.univ_nonempty.image f)
  exact Finset.le_max' values (f (i,j)) mem

def abscissa (g : Grid ℤ) (r c : I) : ℤ := 4 * product g r c

theorem abscissa_eq (g : Grid ℤ) (r c : I) :
    (abscissa g r c : ℚ) = 4 * rectangle (fun i j => (g i j : ℚ)) r c := by
  unfold abscissa product rectangle pairProduct
  push_cast
  ring

def minAbscissa (g : Grid ℤ) : ℤ :=
  ((Finset.univ : Finset (I × I)).image (fun p => abscissa g p.1 p.2)).min'
    (Finset.univ_nonempty.image _)

theorem min_abscissa_attained (g : Grid ℤ) : ∃ r c, minAbscissa g = abscissa g r c := by
  have hm : minAbscissa g ∈ (Finset.univ : Finset (I × I)).image (fun p => abscissa g p.1 p.2) :=
    Finset.min'_mem _ _
  obtain ⟨⟨r,c⟩,_,eq⟩ := Finset.mem_image.mp hm
  exact ⟨r,c,eq.symm⟩

theorem height_square_lt_min_abscissa {g : Grid ℤ} {S : ℤ} (h : Physical g S) :
    4 * height g ^ 2 < minAbscissa g := by
  obtain ⟨i,j,hi⟩ := height_attained g
  obtain ⟨r,c,hr⟩ := min_abscissa_attained g
  rw [hi,hr,abscissa]
  linarith only [root_square_lt_product h i j r c]

theorem sum_lt_min_abscissa {g : Grid ℤ} {S : ℤ} (h : Physical g S) :
    64*S^2 < minAbscissa g ^ 3 := by
  obtain ⟨r,c,hr⟩ := min_abscissa_attained g
  rw [hr,abscissa]
  nlinarith only [sum_square_lt_product_cube h r c]

theorem abscissa_spread {g : Grid ℤ} {S : ℤ} (h : Physical g S) (r c : I) :
    4 * abscissa g r c < minAbscissa g ^ 2 := by
  let Z := height g
  let M := minAbscissa g
  have zp : 0 ≤ Z := (h.pos 0 0).le.trans (root_le_height g 0 0)
  have ub : product g r c ≤ Z ^ 4 := by
    let a := g (first r) (first c)
    let b := g (first r) (second c)
    let c₀ := g (second r) (first c)
    let d := g (second r) (second c)
    have ap : 0 < a := h.pos _ _
    have bp : 0 < b := h.pos _ _
    have cp : 0 < c₀ := h.pos _ _
    have dp : 0 < d := h.pos _ _
    have za : a ≤ Z := root_le_height _ _ _
    have zb : b ≤ Z := root_le_height _ _ _
    have zc : c₀ ≤ Z := root_le_height _ _ _
    have zd : d ≤ Z := root_le_height _ _ _
    have ab := mul_le_mul za zb bp.le zp
    have abc := mul_le_mul ab zc cp.le (mul_nonneg zp zp)
    calc
      product g r c = a*b*c₀*d := rfl
      _ ≤ Z*Z*Z*Z := mul_le_mul abc zd dp.le (mul_nonneg (mul_nonneg zp zp) zp)
      _ = Z^4 := by ring
  have small : 4 * Z^2 < M := height_square_lt_min_abscissa h
  have sq := pow_lt_pow_left₀ small
    (mul_nonneg (by norm_num : (0:ℤ) ≤ 4) (sq_nonneg Z)) (by decide : (2:ℕ) ≠ 0)
  change 4*(4*product g r c) < M^2
  nlinarith only [sq,ub]

#print axioms sum_square_lt_product_cube
#print axioms root_square_lt_product
#print axioms root_fifth_lt_product_cube
#print axioms abscissa_eq
#print axioms height_square_lt_min_abscissa
#print axioms sum_lt_min_abscissa
#print axioms abscissa_spread

end OMA.SemiMagicCubes.WholeSquareRarityCornerProduct
