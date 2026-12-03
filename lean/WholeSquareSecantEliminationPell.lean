import WholeSquareSecantEliminationSaturation
import WholeSquareEightGapContentScale
import WholeSquareEightGapContentTangent

/-! The reflected Pell chord and doubled tangent give saturated
diagonal data of unbounded normalized width, with one missing cubic. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantElimination

open ResearchClaims WholeSquareSecantClosure

private def pellRank : Grid (Fin 9) :=
  ![![0,1,6],![2,3,7],![4,5,8]]

private theorem rank_order : pellRank.Injective2 ∧
    (∀ i, StrictMono (pellRank i)) ∧ (∀ j, StrictMono (fun i => pellRank i j)) := by
  unfold Function.Injective2 StrictMono
  decide +kernel

abbrev Cell := Fin 3 × Fin 3

def RetainedAfter (p q r : Cell) : Prop := r ≠ p ∧ r ≠ q

instance (p q r : Cell) : Decidable (RetainedAfter p q r) := by
  unfold RetainedAfter
  infer_instance

/-- Every seven-cell subset retains a pair from the two-entry group or
two entries from the disjoint three-entry group. -/
private theorem short_pair_survives : ∀ p q : Cell,
    let K := RetainedAfter p q
    (K (1,0) ∧ K (1,1)) ∨ (K (2,0) ∧ K (2,1)) ∨
      (K (2,0) ∧ K (0,2)) ∨ (K (2,1) ∧ K (0,2)) := by
  decide +kernel

private theorem end_groups_survive : ∀ p q : Cell,
    let K := RetainedAfter p q
    (K (0,0) ∨ K (0,1) ∨ K (1,0)) ∧ (K (0,2) ∨ K (1,2) ∨ K (2,2)) := by
  decide +kernel

/-- Every large Pell index gives positive, distinct and increasing integer
roots closing both diagonal rectangles and the southwest rectangle. The
seven diagonal roots are primitive as a set. Every choice of seven cells
has unbounded normalized width, for every common difference divisor. -/
theorem pell_saturated_width (n : ℕ) (hn : 336≤n) :
    ∃ g : Grid ℤ, g.Injective2 ∧ DiagonalPrimitive g ∧
      (∀ i j, 0<g i j) ∧ (∀ i, StrictMono (g i)) ∧
      (∀ j, StrictMono (fun i => g i j)) ∧ moment g 3 0 0=0 ∧
      moment g 3 1 1=0 ∧ moment g 3 1 0=0 ∧ moment g 3 0 1<0 ∧
      (∀ (h : Grid ℤ) (s : ℤ), 0<s →
        (∀ i j, Kept i j → g i j=g 0 0+s*h i j) → (n:ℤ)<9*h 2 2) ∧
      ∀ (p q : Cell) (b s W : ℤ), 0<s →
        (∀ r : Cell, RetainedAfter p q r →
          ∃ u : ℤ, 0≤u ∧ u≤W ∧ g r.1 r.2=b+s*u) → (n:ℤ)<18*W := by
  let a := WholeSquarePellRectangle.a n
  let c := WholeSquarePellRectangle.c n
  have na : (n:ℤ)<a := (WholeSquarePellRectangle.growth_and_units n).1
  have abig : 336≤a := by omega
  have abigq : (336:ℚ)≤(a:ℚ) := by exact_mod_cast abig
  obtain ⟨clo,chi⟩ := WholeSquareEightGapContent.pell_ratio hn
  obtain ⟨h,k,hp,hk,kmax,hgap⟩ := WholeSquarePellStrip.third_rational_row n (by omega)
  obtain ⟨l,m,lmin,lm,_,vgap⟩ := WholeSquareEightGapContent.third_rational_column n hn
  change k≤3*(a:ℚ)/4+42 at kmax
  change 2*(a:ℚ)<l at lmin
  have ka : k<(a:ℚ) := by linarith only [kmax,abigq]
  let x : Fin 8 → ℚ := ![(a:ℚ),((a+9:ℤ):ℚ),(c:ℚ),((c+3:ℤ):ℚ),h,k,l,m]
  have hx : WholeSquareEightGapContent.Compatible x := by
    refine ⟨?_,?_,?_⟩
    · change (a:ℚ)^3+((c+3:ℤ):ℚ)^3=((a+9:ℤ):ℚ)^3+(c:ℚ)^3
      exact_mod_cast WholeSquarePellRectangle.cube_rectangle n
    · change k^3-h^3=((a+9:ℤ):ℚ)^3-(a:ℚ)^3
      simpa only [WholeSquarePellRectangle.horizontal,Int.cast_sub,Int.cast_pow] using hgap
    · change m^3-l^3=(c:ℚ)^3-(a:ℚ)^3
      simpa only [WholeSquarePellRectangle.vertical,Int.cast_sub,Int.cast_pow] using vgap
  obtain ⟨L,hL,y,yp,hy⟩ := WholeSquareEightGapContent.primitive_clear
    (x:=x) rfl rfl (WholeSquarePellRectangle.primitive n)
  have hLq : (0:ℚ)<(L:ℚ) := by exact_mod_cast hL
  have a₀ : y 0=L*a := by have e := hy 0; change ((y 0:ℤ):ℚ)=(L:ℚ)*(a:ℚ) at e; exact_mod_cast e
  have b₀ : y 1=L*(a+9) := by
    have e := hy 1
    change ((y 1:ℤ):ℚ)=(L:ℚ)*((a+9:ℤ):ℚ) at e
    exact_mod_cast e
  have c₀ : y 2=L*c := by
    have e := hy 2
    change ((y 2:ℤ):ℚ)=(L:ℚ)*(c:ℚ) at e
    exact_mod_cast e
  have d₀ : y 3=L*(c+3) := by
    have e := hy 3
    change ((y 3:ℤ):ℚ)=(L:ℚ)*((c+3:ℤ):ℚ) at e
    exact_mod_cast e
  obtain ⟨box,hr,vc⟩ := WholeSquareEightGapContent.compatible_scale hy hx
  have cast_pos : 0<y 4 := by
    have q := hy 4
    change ((y 4:ℤ):ℚ)=(L:ℚ)*h at q
    exact_mod_cast (q.symm ▸ mul_pos hLq hp : (0:ℚ)<(y 4:ℚ))
  have lift_lt (i j : Fin 8) (rel : x i<x j) : y i<y j := by
    have q := mul_lt_mul_of_pos_left rel hLq
    rw [← hy i,← hy j] at q
    exact_mod_cast q
  have hk' : y 4<y 5 := lift_lt 4 5 hk
  have ka' : y 5<y 0 := lift_lt 5 0 ka
  have ab' : y 0<y 1 := lift_lt 0 1 (by
    change (a:ℚ)<((a+9:ℤ):ℚ)
    exact_mod_cast (show a<a+9 by omega))
  have bc' : y 1<y 2 := lift_lt 1 2 (by
    change ((a+9:ℤ):ℚ)<(c:ℚ)
    exact_mod_cast (show a+9<c by omega))
  have cd' : y 2<y 3 := lift_lt 2 3 (by
    change (c:ℚ)<((c+3:ℤ):ℚ)
    exact_mod_cast (show c<c+3 by omega))
  have lm' : y 6<y 7 := lift_lt 6 7 lm
  have low : 2*y 0<y 6 := by
    have q := mul_lt_mul_of_pos_left lmin hLq
    have r := hy 6
    change ((y 6:ℤ):ℚ)=(L:ℚ)*l at r
    have t : 2*((y 0:ℤ):ℚ)<((y 6:ℤ):ℚ) := by
      rw [a₀,Int.cast_mul,r]
      linarith only [q]
    exact_mod_cast t
  have pad : 10*(c+4)≤19*a := by omega
  have pad' := mul_le_mul_of_nonneg_left pad hL.le
  have tHi : 10*(y 3+1)≤19*y 0 := by
    rw [a₀,d₀]
    nlinarith only [pad',show 1≤L by omega]
  have tLt : y 3+1<y 6 := by
    linarith only [tHi,low,cast_pos,hk',ka']
  let v : Fin 9 → ℤ := ![y 4,y 5,y 0,y 1,y 2,y 3,y 3+1,y 6,y 7]
  have inc : StrictMono v := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact hk'
    · exact ka'
    · exact ab'
    · exact bc'
    · exact cd'
    · change y 3<y 3+1; omega
    · exact tLt
    · exact lm'
  let g : Grid ℤ := fun i j => v (pellRank i j)
  have inj : g.Injective2 := fun _ _ _ _ e => rank_order.1 (inc.injective e)
  have pos (i j : Fin 3) : 0<g i j := cast_pos.trans_le (inc.monotone (Fin.zero_le _))
  have row (i : Fin 3) : StrictMono (g i) := inc.comp (rank_order.2.1 i)
  have col (j : Fin 3) : StrictMono (fun i => g i j) := inc.comp (rank_order.2.2 j)
  have prim : DiagonalPrimitive g := by
    intro p hp all
    have get (i j : Fin 3) (mem : Kept i j) := all i j mem
    have pa : (p:ℤ) ∣ y 0 := get 1 0 (by decide)
    have pb : (p:ℤ) ∣ y 1 := get 1 1 (by decide)
    have pd : (p:ℤ) ∣ y 3 := get 2 1 (by decide)
    have pc : (p:ℤ) ∣ y 2 := by
      apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
      rw [show y 2^3=y 0^3+y 3^3-y 1^3 by linarith only [box]]
      exact dvd_sub (dvd_add (dvd_pow pa (by decide)) (dvd_pow pd (by decide))) (dvd_pow pb (by decide))
    apply yp p hp
    intro i
    fin_cases i
    · exact pa
    · exact pb
    · exact pc
    · exact pd
    · exact get 0 0 (by decide)
    · exact get 0 1 (by decide)
    · exact get 1 2 (by decide)
    · exact get 2 2 (by decide)
  have nw : moment g 3 0 0=0 := by
    change y 5^3+y 0^3-y 4^3-y 1^3=0
    linarith only [hr]
  have se : moment g 3 1 1=0 := by
    change y 6^3+y 3^3-y 1^3-y 7^3=0
    linarith only [box,vc]
  have sw : moment g 3 1 0=0 := by
    change y 1^3+y 2^3-y 0^3-y 3^3=0
    linarith only [box]
  have ne : moment g 3 0 1<0 := by
    change (y 3+1)^3+y 1^3-y 5^3-y 6^3<0
    have cube : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
    have U := cube.monotone tHi
    have V := cube low
    have pp : 0<y 0 := cast_pos.trans (hk'.trans ka')
    nlinarith only [U,V,hr,pow_pos pp 3,pow_pos cast_pos 3]
  refine ⟨g,inj,prim,pos,row,col,nw,se,sw,ne,?_,?_⟩
  · intro u s hs cover
    have e₁ := cover 1 0 (by decide)
    have e₂ := cover 1 1 (by decide)
    change y 0=y 4+s*u 1 0 at e₁
    change y 1=y 4+s*u 1 1 at e₂
    have step : s∣9*L := ⟨u 1 1-u 1 0,by
      rw [a₀] at e₁
      rw [b₀] at e₂
      linarith only [e₁,e₂]⟩
    have sl : s≤9*L := Int.le_of_dvd (by positivity) step
    have span := cover 2 2 (by decide)
    change y 7=y 4+s*u 2 2 at span
    have w : y 0<s*u 2 2 := by linarith only [span,ka',hk',lm',low]
    have up : 0<u 2 2 := pos_of_mul_pos_right
      ((cast_pos.trans (hk'.trans ka')).trans w) hs.le
    have ww := mul_le_mul_of_nonneg_right sl up.le
    have aa : L*a<L*(9*u 2 2) := by rw [← a₀]; nlinarith only [w,ww]
    exact na.trans ((mul_lt_mul_iff_right₀ hL).mp (by
      simpa only [mul_comm L] using aa))
  · intro p q b s W hs fit
    let val (r : Cell) := g r.1 r.2
    have scale_le (i j : Cell) (ki : RetainedAfter p q i) (kj : RetainedAfter p q j)
        (small : 0<val j-val i ∧ val j-val i≤9*L) : s≤9*L := by
      obtain ⟨u,_,_,eu⟩ := fit i ki
      obtain ⟨v,_,_,ev⟩ := fit j kj
      have divs : s∣val j-val i := ⟨v-u,by
        change val i=b+s*u at eu
        change val j=b+s*v at ev
        linarith only [eu,ev]⟩
      exact (Int.le_of_dvd small.1 divs).trans small.2
    have sl : s≤9*L := by
      rcases short_pair_survives p q with A | A | A | A
      · apply scale_le (1,0) (1,1) A.1 A.2
        change 0<y 1-y 0 ∧ y 1-y 0≤9*L
        rw [b₀,a₀]
        constructor <;> nlinarith only [hL]
      · apply scale_le (2,0) (2,1) A.1 A.2
        change 0<y 3-y 2 ∧ y 3-y 2≤9*L
        rw [d₀,c₀]
        constructor <;> nlinarith only [hL]
      · apply scale_le (2,0) (0,2) A.1 A.2
        change 0<y 3+1-y 2 ∧ y 3+1-y 2≤9*L
        rw [d₀,c₀]
        constructor <;> nlinarith only [show 1≤L by omega]
      · apply scale_le (2,1) (0,2) A.1 A.2
        change 0<y 3+1-y 3 ∧ y 3+1-y 3≤9*L
        constructor <;> omega
    obtain ⟨small,large⟩ := end_groups_survive p q
    have f : ∃ i : Cell, RetainedAfter p q i ∧ val i≤y 0 := by
      rcases small with small | small | small
      · exact ⟨(0,0),small,(hk'.trans ka').le⟩
      · exact ⟨(0,1),small,ka'.le⟩
      · exact ⟨(1,0),small,le_rfl⟩
    have t : ∃ i : Cell, RetainedAfter p q i ∧ y 3+1≤val i := by
      rcases large with large | large | large
      · exact ⟨(0,2),large,le_rfl⟩
      · exact ⟨(1,2),large,tLt.le⟩
      · exact ⟨(2,2),large,(tLt.trans lm').le⟩
    obtain ⟨i,ki,ilo⟩ := f
    obtain ⟨j,kj,jhi⟩ := t
    obtain ⟨u,up,_,eu⟩ := fit i ki
    obtain ⟨v,vp,vW,ev⟩ := fit j kj
    change val i=b+s*u at eu
    change val j=b+s*v at ev
    have ybig : 3*y 0<2*(y 3+1) := by
      have lo := mul_le_mul_of_nonneg_left (show 17*a≤10*c from clo) hL.le
      have ap : 0<a := by omega
      rw [a₀,d₀]
      nlinarith only [lo,mul_pos hL ap,hL]
    have bound := mul_le_mul_of_nonneg_left (show v-u≤W by omega) hs.le
    have wide : 2*(val j-val i)≤2*s*W := by nlinarith only [bound,eu,ev]
    have gain := mul_le_mul_of_nonneg_right sl (vp.trans vW)
    have key : a*L<(18*W)*L := by
      rw [mul_comm a L,← a₀]
      nlinarith only [wide,gain,ybig,ilo,jhi]
    exact na.trans ((mul_lt_mul_iff_right₀ hL).mp (by nlinarith only [key]))

#print axioms pell_saturated_width

end OMA.SemiMagicCubes.WholeSquareSecantElimination
