import WholeSquareEightGapContentFull
import WholeSquareEightGapContentTangent

/-! Primitive eight-cube grids with every axial gap unbounded and with
trivial inert gap content. The ninth entry is an unrestricted integer. -/
namespace OMA.SemiMagicCubes.WholeSquareEightGapContent

open WholeSquarePellRectangle (a c horizontal vertical growth_and_units cube_rectangle InertSupported)

private theorem cube_strict : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)

private def ascending {R : Type*} [Ring R] (x : Fin 8 → R) : Fin 9 → R :=
  ![x 4^3,x 5^3,x 0^3,x 1^3,x 2^3,x 3^3,x 4^3+x 6^3-x 0^3,x 6^3,x 7^3]

private def index : Fin 3 → Fin 3 → Fin 9 :=
  ![![2,3,7],![4,5,8],![0,1,6]]

private theorem index_injective : index.Injective2 := by
  unfold Function.Injective2
  decide +kernel

private theorem ascending_scale {x : Fin 8 → ℚ} {y : Fin 8 → ℤ} {L : ℤ}
    (hy : ∀ i, (y i : ℚ) = (L : ℚ)*x i) (i : Fin 9) :
    ((ascending y i : ℤ) : ℚ) = (L : ℚ)^3*ascending x i := by
  fin_cases i <;> simp [ascending, Int.cast_add, Int.cast_sub, Int.cast_pow,hy] <;> ring

private theorem rational_data (M : ℤ) :
    ∃ (n : ℕ) (x : Fin 8 → ℚ),
      24 ∣ n ∧ x 0=(a n : ℚ) ∧ x 1=((a n+9 : ℤ) : ℚ) ∧ x 2=(c n : ℚ) ∧
      Compatible x ∧ (∀ i, 0<x i) ∧ StrictMono (ascending x) ∧
      (∀ j, (M : ℚ) < gaps x j ∧ 0 < gaps x j) ∧
      (∀ j, gaps x 0 ≤ gaps x j) ∧ x 7 ≤ 8*(a n : ℚ) := by
  let n := 24*(M.toNat+336)
  have hn : 336 ≤ n := by dsimp [n]; omega
  have ha := (growth_and_units n).1
  let A : ℚ := a n
  let C : ℚ := c n
  have big : 336 ≤ A := by dsimp [A]; exact_mod_cast (show (336 : ℤ) ≤ a n by omega)
  have AM : (M : ℚ) < A := by
    dsimp [A]
    have hn' : M < (n : ℤ) := by dsimp [n]; omega
    exact_mod_cast hn'.trans ha
  have apos : 0 < A := by linarith only [big]
  obtain ⟨clo,chi⟩ := pell_ratio hn
  have lo : 17*A ≤ 10*C := by dsimp [A,C]; exact_mod_cast clo
  have hi : 10*C ≤ 18*A := by dsimp [A,C]; exact_mod_cast chi
  obtain ⟨h,k,hpos,hk,kmax,hr⟩ := WholeSquarePellStrip.third_rational_row n (by omega)
  obtain ⟨l,m,lmin,hlm,mmax,vc⟩ := third_rational_column n hn
  have kbd : k ≤ 7*A/8 := by change k ≤ 3*A/4+42 at kmax; linarith only [kmax,big]
  have kA : k < A := by linarith only [kbd,apos]
  have bC : A+9 < C := by linarith only [lo,big]
  have C3l : C+3 < l := by
    change 2*A < l at lmin
    linarith only [hi,lmin,big]
  have rect : A^3+(C+3)^3=(A+9)^3+C^3 := by
    dsimp [A,C]
    exact_mod_cast cube_rectangle n
  have row : k^3-h^3=(A+9)^3-A^3 := by
    simpa only [horizontal,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,A] using hr
  have col : m^3-l^3=C^3-A^3 := by
    simpa only [vertical,Int.cast_sub,Int.cast_pow,A,C] using vc
  let x : Fin 8 → ℚ := ![A,A+9,C,C+3,h,k,l,m]
  have hC : h^3 < A^3 := cube_strict (hk.trans kA)
  have upperCorner : h^3+l^3-A^3 < l^3 := by linarith only [hC]
  have lowerCorner : (C+3)^3 < h^3+l^3-A^3 := by
    have d := cube_strict.monotone (show C+3 ≤ 19*A/10 by linarith only [hi,big])
    have low := cube_strict lmin
    nlinarith only [d,low,pow_pos hpos 3,pow_pos apos 3]
  have mono : StrictMono (ascending x) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact cube_strict hk
    · exact cube_strict kA
    · exact cube_strict (by linarith : A < A+9)
    · exact cube_strict bC
    · exact cube_strict (by linarith : C < C+3)
    · exact lowerCorner
    · exact upperCorner
    · exact cube_strict hlm
  have pos : ∀ i, 0 < x i := by
    intro i
    fin_cases i <;> simp [x] <;> linarith only [apos,hpos,hk,bC,C3l,hlm]
  have hbig : 4*A ≤ A^3 := by
    have first : (2 : ℚ)^2 ≤ A^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [big] : 2 ≤ A) _
    nlinarith only [mul_le_mul_of_nonneg_right first apos.le]
  have gh : A < (A+9)^3-A^3 := by nlinarith only [apos,sq_nonneg A]
  have gv : A < C^3-A^3 := gh.trans (sub_lt_sub_right (cube_strict bC) _)
  have gr' : A^3/4 < A^3-h^3 := by
    have e := cube_strict (hk.trans_le kbd)
    nlinarith only [e,pow_pos apos 3]
  have gl' : A^3/4 < l^3-(A+9)^3 := by
    have eh := cube_strict lmin
    have eb := cube_strict.monotone (show A+9 ≤ 3*A/2 by linarith only [big])
    nlinarith only [eh,eb,pow_pos apos 3]
  have agr : A ≤ A^3/4 := by linarith only [hbig]
  have gr := agr.trans_lt gr'
  have gl := agr.trans_lt gl'
  have large (j : Fin 6) : A < gaps x j := by
    fin_cases j <;> simp [gaps,x] <;> linarith only [gh,gv,gr,gl,apos]
  have horSmall : (A+9)^3-A^3 < A^3/4 := by
    have a2 := mul_le_mul_of_nonneg_right big apos.le
    have a3 := mul_le_mul_of_nonneg_right big (sq_nonneg A)
    nlinarith only [a2,a3,big]
  have least (i : Fin 6) : gaps x 0 ≤ gaps x i := by
    fin_cases i <;> simp [gaps,x] <;>
      linarith only [horSmall,gr',gl',cube_strict bC,gv,gh,apos,pow_pos apos 3]
  refine ⟨n,x,⟨M.toNat+336,rfl⟩,rfl,?_,rfl,?_,pos,mono,
    fun j => ⟨AM.trans (large j),apos.trans (large j)⟩,least,mmax⟩
  · simp [x,A]
  · exact ⟨rect,row,col⟩

/-- The periodic Pell family has full gap gcd one. The least gap is the
original horizontal gap, and it grows at least quadratically in the largest
integer root. -/
theorem periodic_family (M : ℤ) :
    ∃ y : Fin 8 → ℤ, Compatible y ∧ Primitive y ∧
      (∀ i, 0 < y i) ∧ (∀ i j, 0 < values y i j) ∧ (values y).Injective2 ∧
      (∀ j, M < gaps y j ∧ 0 < gaps y j) ∧
      gapGcd y = 1 ∧ (∀ j, gaps y 0 ≤ gaps y j) ∧ 27*(y 7)^2 ≤ 64*gaps y 0 ∧
      (∀ q : ℤ, 0 < q → InertSupported q → (∀ j, q ∣ gaps y j) → q=1) := by
  obtain ⟨n,x,periodic,xa,xb,xc,hx,hxpos,hmono,xbig,xleast,xmax⟩ := rational_data M
  obtain ⟨L,hL,y,prim,hy⟩ := primitive_clear xa xb (WholeSquarePellRectangle.primitive n)
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hLone : (1 : ℚ) ≤ L := by exact_mod_cast (show (1 : ℤ) ≤ L by omega)
  have hLcube : (1 : ℚ) ≤ (L : ℚ)^3 := by simpa using cube_strict.monotone hLone
  have comp := compatible_scale hy hx
  have ypos (i : Fin 8) : 0<y i := by
    have e : (0 : ℚ)<y i := by rw [hy]; exact mul_pos hLq (hxpos i)
    exact_mod_cast e
  have mono : StrictMono (ascending y) := by
    intro i j ij
    have eq := mul_lt_mul_of_pos_left (hmono ij) (pow_pos hLq 3)
    rw [← ascending_scale hy i,← ascending_scale hy j] at eq
    exact_mod_cast eq
  have entry (i j : Fin 3) : values y i j = ascending y (index i j) := by
    rw [values_eq comp]
    fin_cases i <;> fin_cases j <;> rfl
  have positive (i j : Fin 3) : 0<values y i j := by
    rw [entry]
    have small : 0 < ascending y 0 := by
      change 0 < (y 4)^3
      exact pow_pos (ypos 4) 3
    exact small.trans_le (mono.monotone (Fin.zero_le _))
  have distinct : (values y).Injective2 := by
    intro i j k l eq
    rw [entry,entry] at eq
    exact index_injective (mono.injective eq)
  have gap (j : Fin 6) : M < gaps y j ∧ 0 < gaps y j := by
    obtain ⟨hg,pos⟩ := xbig j
    have e : gaps x j ≤ ((gaps y j : ℤ) : ℚ) := by
      rw [gaps_scale hy j]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hLcube pos.le
    have greater := hg.trans_le e
    have above := pos.trans_le e
    exact ⟨by exact_mod_cast greater,by exact_mod_cast above⟩
  have sa : y 0=L*a n := by have := hy 0; rw [xa] at this; exact_mod_cast this
  have sb : y 1=L*(a n+9) := by have := hy 1; rw [xb] at this; exact_mod_cast this
  have sc : y 2=L*c n := by have := hy 2; rw [xc] at this; exact_mod_cast this
  have least (j : Fin 6) : gaps y 0 ≤ gaps y j := by
    have e := mul_le_mul_of_nonneg_left (xleast j) (pow_nonneg hLq.le 3)
    rw [← gaps_scale hy 0,← gaps_scale hy j] at e
    exact_mod_cast e
  have quadratic : 27*(y 7)^2 ≤ 64*gaps y 0 := by
    let A : ℚ := a n
    have a0 : 0 ≤ A := by have a := (growth_and_units n).1; dsimp [A]; exact_mod_cast (show 0 ≤ WholeSquarePellRectangle.a n by omega)
    have ga : 27*A^2 ≤ gaps x 0 := by
      simp [gaps,xa,xb,A]
      nlinarith only [a0]
    have zm : (x 7)^2 ≤ (8*A)^2 := pow_le_pow_left₀ (hxpos 7).le xmax 2
    have el : (L : ℚ)^2 ≤ (L : ℚ)^3 := pow_le_pow_right₀ hLone (by decide)
    have e : 27*((y 7 : ℤ) : ℚ)^2 ≤ 64*((gaps y 0 : ℤ) : ℚ) := by
      rw [hy,gaps_scale hy 0]
      have one := mul_le_mul_of_nonneg_left zm (sq_nonneg (L : ℚ))
      have two := mul_le_mul_of_nonneg_right el (sq_nonneg A)
      have three := mul_le_mul_of_nonneg_left ga (pow_nonneg hLq.le 3)
      nlinarith only [one,two,three]
    exact_mod_cast e
  exact ⟨y,comp,prim,ypos,positive,distinct,gap,
    pell_full_content_one periodic comp prim sa sb sc,least,quadratic,
    fun _ hq supp divs => pell_inert_content_one comp prim sa sb sc hq supp divs⟩

theorem arbitrarily_large_gaps (M : ℤ) :
    ∃ y : Fin 8 → ℤ, Compatible y ∧ Primitive y ∧
      (∀ i, 0 < y i) ∧ (∀ i j, 0 < values y i j) ∧ (values y).Injective2 ∧
      (∀ j, M < gaps y j ∧ 0 < gaps y j) ∧
      (∀ q : ℤ, 0 < q → InertSupported q → (∀ j, q ∣ gaps y j) → q=1) := by
  obtain ⟨y,comp,prim,pos,vpos,dist,large,_,_,_,q⟩ := periodic_family M
  exact ⟨y,comp,prim,pos,vpos,dist,large,q⟩

/-- Even allowing the choice of the positive inert common divisor, the
proposed bound (H \le K q^4) fails on the at-least-eight-cube class. -/
theorem no_quartic_gap_bound :
    ¬ ∃ K : ℝ, ∀ y : Fin 8 → ℤ, Compatible y → Primitive y →
      (∀ i, 0 < y i) → (∀ i j, 0 < values y i j) → (values y).Injective2 →
      ∃ q : ℤ, 0 < q ∧ InertSupported q ∧ (∀ j, q ∣ gaps y j) ∧
        ∃ j, |((gaps y j : ℤ) : ℝ)| ≤ K*(q : ℝ)^4 := by
  rintro ⟨K,bound⟩
  obtain ⟨M,hM⟩ := exists_int_gt K
  obtain ⟨y,compat,prim,roots,vals,dist,big,content⟩ := arbitrarily_large_gaps M
  obtain ⟨q,hq,supp,divs,j,small⟩ := bound y compat prim roots vals dist
  obtain ⟨bigj,pos⟩ := big j
  have hj : (M : ℝ) < ((gaps y j : ℤ) : ℝ) := by exact_mod_cast bigj
  have hpos : (0 : ℝ) ≤ ((gaps y j : ℤ) : ℝ) := by exact_mod_cast pos.le
  rw [content q hq supp divs, abs_of_nonneg hpos] at small
  exact (hM.trans hj).not_ge (by simpa using small)

#print axioms periodic_family
#print axioms arbitrarily_large_gaps
#print axioms no_quartic_gap_bound

end OMA.SemiMagicCubes.WholeSquareEightGapContent
