import WholeSquareGapUpperEight
import WholeSquareRungeJointBudget

/-! The two Runge budgets with the missing root omitted from each strip gcd. -/
namespace OMA.SemiMagicCubes.WholeSquareRungeUpperEight

open ResearchClaims WholeSquareEightGapContent WholeSquareRungeJointBudget

abbrev I := Fin 3

def marked (y : Fin 8 → ℤ) : Grid ℤ :=
  ![![y 4,y 5,0],![y 0,y 1,y 6],![y 2,y 3,y 7]]

def flip (g : Grid ℤ) : Grid ℤ := fun i j => g j i

def strip (g : Grid ℤ) (j : I) : ℤ :=
  ((Finset.univ.filter (fun ij : I × I => ij.2 ≠ j)).gcd (fun ij => (g ij.1 ij.2).natAbs) : ℕ)

theorem strip_iff (g : Grid ℤ) (j : I) (d : ℤ) :
    d ∣ strip g j ↔ ∀ i l, l≠j → d∣g i l := by
  unfold strip
  rw [← Int.natAbs_dvd_natAbs (a:=d), Int.natAbs_natCast]
  simp only [Finset.dvd_gcd_iff, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.forall, Int.natAbs_dvd_natAbs]

private theorem strip_pos (g : Grid ℤ) (j i l : I) (keep : l≠j) (nz : g i l≠0) :
    0<strip g j := by
  have nonneg : 0 ≤ strip g j := by unfold strip; positivity
  have d := (strip_iff g j (strip g j)).mp dvd_rfl i l keep
  by_contra! h
  have e : strip g j=0 := le_antisymm h nonneg
  exact nz (by simpa [e] using d)

structure Ratio (x X : ℤ) where
  raw : ℤ
  M : ℤ
  N : ℤ
  raw_pos : 0<raw
  first_pos : 0<M
  order : M<N
  first_eq : x=raw*M
  outer_eq : X=raw*N
  reduced : IsCoprime M N

private theorem ratio_exists {x X : ℤ} (xp : 0<x) (xX : x<X) : Nonempty (Ratio x X) := by
  obtain ⟨d,M,N,dp,mp,_,he,hE,co⟩ := WholeSquareRunge.reduced xp (xp.trans xX)
  exact ⟨⟨d,M,N,dp,mp,(mul_lt_mul_iff_right₀ dp).mp (by rwa [←he,←hE]),he,hE,co⟩⟩

private theorem Ratio.dvd_raw {x X t : ℤ} (R : Ratio x X) (hx : t∣x) (hX : t∣X) : t∣R.raw := by
  obtain ⟨a,b,e⟩ := R.reduced
  have eq : R.raw=x*a+X*b := by linear_combination -R.raw*e-a*R.first_eq-b*R.outer_eq
  rw [eq]
  exact dvd_add (hx.mul_right a) (hX.mul_right b)

theorem Ratio.raw_gcd {x X : ℤ} (R : Ratio x X) : R.raw=(Int.gcd x X : ℤ) := by
  have xp : 0<x := by rw [R.first_eq]; exact mul_pos R.raw_pos R.first_pos
  have gp : (0:ℤ)<(Int.gcd x X : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left X xp.ne'
  exact le_antisymm (Int.le_of_dvd gp (Int.dvd_coe_gcd ⟨R.M,R.first_eq⟩ ⟨R.N,R.outer_eq⟩))
    (Int.le_of_dvd R.raw_pos (R.dvd_raw (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)))

private theorem ratios_coprime {y : Fin 8 → ℤ} (one : gapGcd y=1)
    (H : Ratio (gaps y 0) (gaps y 1)) (V : Ratio (gaps y 4) (gaps y 5)) :
    IsCoprime H.raw V.raw := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp h v
  have hh (j : Fin 6) (hj : j=0 ∨ j=1 ∨ j=2) : (p:ℤ) ∣ gaps y j := by
    have a : (p:ℤ)∣gaps y 0 := H.first_eq ▸ h.mul_right _
    have b : (p:ℤ)∣gaps y 1 := H.outer_eq ▸ h.mul_right _
    have c : (p:ℤ)∣gaps y 2 := by
      have eq : gaps y 2=gaps y 1-gaps y 0 := by simp [gaps]
      rw [eq]; exact dvd_sub b a
    rcases hj with rfl|rfl|rfl <;> assumption
  have vv (j : Fin 6) (hj : j=3 ∨ j=4 ∨ j=5) : (p:ℤ) ∣ gaps y j := by
    have a : (p:ℤ)∣gaps y 4 := V.first_eq ▸ v.mul_right _
    have b : (p:ℤ)∣gaps y 5 := V.outer_eq ▸ v.mul_right _
    have c : (p:ℤ)∣gaps y 3 := by
      have eq : gaps y 3=gaps y 5-gaps y 4 := by simp [gaps]
      rw [eq]; exact dvd_sub b a
    rcases hj with rfl|rfl|rfl <;> assumption
  apply hp.not_dvd_one
  rw [←one]
  apply Finset.dvd_gcd
  intro j _
  apply Int.ofNat_dvd_left.mp
  by_cases hj : j=0 ∨ j=1 ∨ j=2
  · exact hh j hj
  · exact vv j (by fin_cases j <;> simp_all)

private theorem divides_on_axis {g : Grid ℤ} {F : Grid ℤ} {x X : ℤ}
    (add : ∀ i j, F i j+F 0 0=F i 0+F 0 j)
    (marked_eq : ∀ i j, g i j≠0 → F i j=(g i j)^3)
    (line : ∀ j : I, ∃ l : I, l≠j ∧ ∀ i, g i l≠0)
    (R : Ratio x X) (hx : F 1 0-F 0 0=x) (hX : F 2 0-F 0 0=X) (j : I) :
    (strip g j)^3 ∣ R.raw := by
  obtain ⟨l,lj,ln⟩ := line j
  have eq (i : I) : F i 0-F 0 0=(g i l)^3-(g 0 l)^3 := by
    rw [←marked_eq i l (ln i),←marked_eq 0 l (ln 0)]
    linarith only [add i l]
  have div (i : I) : (strip g j)^3∣F i 0-F 0 0 := by
    rw [eq]
    exact dvd_sub
      (pow_dvd_pow_of_dvd ((strip_iff g j _).mp dvd_rfl i l lj) 3)
      (pow_dvd_pow_of_dvd ((strip_iff g j _).mp dvd_rfl 0 l lj) 3)
  exact R.dvd_raw (hx ▸ div 1) (hX ▸ div 2)

private theorem divides_edge {g : Grid ℤ} {F : Grid ℤ} {x X : ℤ}
    (marked_eq : ∀ i j, g i j≠0 → F i j=(g i j)^3)
    (i : I) (complete : ∀ j, g i j≠0)
    (R : Ratio x X) (hx : F i 1-F i 0=x) (hX : F i 2-F i 0=X)
    (cross : ∀ j : I, IsCoprime (strip g j) R.raw) (j : I) :
    (strip g j)^3∣WholeSquareRunge.axisEdge R.M R.N j := by
  have d (l : I) (ne : l≠j) : (strip g j)^3∣F i l := by
    rw [marked_eq i l (complete l)]
    exact pow_dvd_pow_of_dvd ((strip_iff g j _).mp dvd_rfl i l ne) 3
  apply ((cross j).pow_left (m:=3)).dvd_of_dvd_mul_left
  fin_cases j
  · change (strip g 0)^3∣R.raw*(R.N-R.M)
    rw [mul_sub,←R.first_eq,←R.outer_eq,←hx,←hX,sub_sub_sub_cancel_right]
    exact dvd_sub (d 2 (by decide)) (d 1 (by decide))
  · change (strip g 1)^3∣R.raw*R.N
    rw [←R.outer_eq,←hX]
    exact dvd_sub (d 2 (by decide)) (d 0 (by decide))
  · change (strip g 2)^3∣R.raw*R.M
    rw [←R.first_eq,←hx]
    exact dvd_sub (d 1 (by decide)) (d 0 (by decide))

private theorem strip_product {S : ℤ} (c : I → ℤ) (cp : ∀ j, 0<c j)
    (M N : ℤ) (mp : 0<M) (mn : M<N) (co : IsCoprime M N)
    (across : ∀ j : I, (c j)^3∣S)
    (edge : ∀ j : I, (c j)^3∣WholeSquareRunge.axisEdge M N j) :
    (stripProduct c)^3∣S ∧ (stripProduct c)^3≤N^3 := by
  have a : (c 0)^3∣N-M := edge 0
  have b : (c 1)^3∣N := edge 1
  have d : (c 2)^3∣M := edge 2
  have c0 : IsCoprime (N-M) N := by
    obtain ⟨u,v,e⟩ := co
    exact ⟨-u,u+v,by linear_combination e⟩
  have c2 : IsCoprime (N-M) M := by
    obtain ⟨u,v,e⟩ := co
    exact ⟨v,u+v,by linear_combination e⟩
  have cof {x y d e : ℤ} (cop : IsCoprime x y) (dx : d∣x) (ey : e∣y) : IsCoprime d e :=
    (cop.of_isCoprime_of_dvd_left dx).of_isCoprime_of_dvd_right ey
  unfold stripProduct
  rw [mul_pow,mul_pow]
  constructor
  · have ac := cof c0 a b
    have bc := (cof c2 a d).mul_left (cof co.symm b d)
    exact bc.mul_dvd (ac.mul_dvd (across 0) (across 1)) (across 2)
  · have np := mp.trans mn
    have A := (Int.le_of_dvd (sub_pos.mpr mn) a).trans (show N-M≤N by omega)
    have B := Int.le_of_dvd np b
    have D := (Int.le_of_dvd mp d).trans mn.le
    calc
      _ ≤ N*N*N := mul_le_mul (mul_le_mul A B (pow_nonneg (cp 1).le 3) np.le)
        D (pow_nonneg (cp 2).le 3) (mul_nonneg np.le np.le)
      _ = _ := by ring

def sortedValues (y : Fin 8 → ℤ) : Grid ℤ :=
  fun i j => values y ((![2,0,1] : I → I) i) j

private theorem marked_cell {y : Fin 8 → ℤ} (hc : Compatible y) (i j : I)
    (nz : marked y i j≠0) : sortedValues y i j=(marked y i j)^3 := by
  simp only [sortedValues,values_eq hc]
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (nz rfl)

private def ascending (y : Fin 8 → ℤ) : Fin 9 → ℤ :=
  ![y 4^3,y 5^3,y 0^3,y 1^3,y 2^3,y 3^3,y 4^3+y 6^3-y 0^3,y 6^3,y 7^3]

private def cellIndex : I → I → Fin 9 := ![![0,1,6],![2,3,7],![4,5,8]]

private theorem sorted_of_chain {y : Fin 8 → ℤ} (hc : Compatible y) (h : StrictMono (ascending y))
    (pos : 0<y 4) :
    (sortedValues y).Injective2 ∧ (∀ i j, 0<sortedValues y i j) ∧
      ∀ i j, sortedValues y i j≤(y 7)^3 := by
  have eq (i j : I) : sortedValues y i j=ascending y (cellIndex i j) := by
    simp only [sortedValues,values_eq hc]
    fin_cases i <;> fin_cases j <;> rfl
  have inj : cellIndex.Injective2 := by unfold Function.Injective2; decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro i j k l e
    rw [eq,eq] at e
    exact inj (h.injective e)
  · intro i j
    rw [eq]
    exact (show 0<ascending y 0 from pow_pos pos 3).trans_le (h.monotone (Fin.zero_le _))
  · intro i j
    rw [eq]
    exact h.monotone (Fin.le_last _)

private theorem pell_control (K : ℤ) :
    ∃ (y : Fin 8 → ℤ) (A : ℤ), 0<A ∧ K<A ∧ A≤y 7 ∧ Compatible y ∧ Primitive y ∧
      (∀ i, 0<y i) ∧ (sortedValues y).Injective2 ∧ (∀ i j, 0<sortedValues y i j) ∧
      (∀ i j, sortedValues y i j≤(y 7)^3) ∧ gapGcd y=1 ∧
      0<gaps y 0 ∧ gaps y 0<gaps y 1 ∧ 0<gaps y 4 ∧ gaps y 4<gaps y 5 ∧
      (y 7)^3≤512*gaps y 1 ∧ (y 7)^3≤512*gaps y 5 ∧ A*gaps y 0≤64*(y 7)^3 := by
  let n := 24*(K.toNat+336)
  have large : 336≤n := by dsimp [n]; omega
  let A : ℤ := WholeSquarePellRectangle.a n
  let B : ℤ := WholeSquarePellRectangle.c n
  have A0 := (WholeSquarePellRectangle.growth_and_units n).1
  have Abig : 336≤A := by dsimp [A]; omega
  have AK : K<A := by
    have hn : K<(n:ℤ) := by dsimp [n]; omega
    dsimp [A]
    omega
  have Aq : (336:ℚ)≤A := by exact_mod_cast Abig
  have ap : (0:ℚ)<A := by linarith only [Aq]
  obtain ⟨Bmin,Bmax⟩ := pell_ratio large
  have blo : (17:ℚ)*A≤10*B := by exact_mod_cast Bmin
  have bhi : (10:ℚ)*B≤18*A := by exact_mod_cast Bmax
  obtain ⟨u,v,up,uv,vmax,uvgap⟩ := WholeSquarePellStrip.third_rational_row n (by omega)
  obtain ⟨s,t,smin,st,tmax,stgap⟩ := third_rational_column n large
  have vA : v<(A:ℚ) := by
    change v≤3*(A:ℚ)/4+42 at vmax
    linarith only [vmax,Aq]
  have AB : (A:ℚ)+9<B := by linarith only [blo,Aq]
  have B3 : (B:ℚ)+3≤19*(A:ℚ)/10 := by linarith only [bhi,Aq]
  change 2*(A:ℚ)<s at smin
  change t≤8*(A:ℚ) at tmax
  let q : Fin 8 → ℚ := ![(A:ℚ),A+9,(B:ℚ),B+3,u,v,s,t]
  have rect : (A:ℚ)^3+((B:ℚ)+3)^3=((A:ℚ)+9)^3+(B:ℚ)^3 := by
    exact_mod_cast WholeSquarePellRectangle.cube_rectangle n
  have row : v^3-u^3=((A:ℚ)+9)^3-(A:ℚ)^3 := by
    simpa [WholeSquarePellRectangle.horizontal,A] using uvgap
  have col : t^3-s^3=(B:ℚ)^3-(A:ℚ)^3 := by
    simpa [WholeSquarePellRectangle.vertical,A,B] using stgap
  have qcomp : Compatible q := ⟨rect,row,col⟩
  obtain ⟨L,Lp,y,prim,scale⟩ := primitive_clear
    (show q 0=(A:ℚ) from rfl) (show q 1=((A+9:ℤ):ℚ) by norm_num [q])
    (WholeSquarePellRectangle.primitive n)
  have Lq : (0:ℚ)<L := by exact_mod_cast Lp
  have yz (i : Fin 8) : (y i:ℚ)^3=(L:ℚ)^3*(q i)^3 := by rw [scale,mul_pow]
  have hcomp := compatible_scale scale qcomp
  have qp (i : Fin 8) : 0<q i := by
    fin_cases i
    · exact ap
    · change 0<(A:ℚ)+9; linarith only [ap]
    · change 0<(B:ℚ); linarith only [ap,AB]
    · change 0<(B:ℚ)+3; linarith only [ap,AB]
    · exact up
    · exact up.trans uv
    · change 0<s; linarith only [ap,smin]
    · change 0<t; linarith only [ap,smin,st]
  have yp (i : Fin 8) : 0<y i := by
    apply (Int.cast_pos (R:=ℚ)).mp
    rw [scale]
    exact mul_pos Lq (qp i)
  let cube : StrictMono (fun x : ℚ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have boundCorner : ((B:ℚ)+3)^3 < u^3+s^3-(A:ℚ)^3 := by
    nlinarith only [cube.monotone B3,cube smin,pow_pos up 3,pow_pos ap 3]
  have mono : StrictMono (ascending y) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have cast (i : Fin 9) : (((ascending y i):ℤ):ℚ)=
        (L:ℚ)^3*(![u^3,v^3,(A:ℚ)^3,((A:ℚ)+9)^3,(B:ℚ)^3,((B:ℚ)+3)^3,
          u^3+s^3-(A:ℚ)^3,s^3,t^3] : Fin 9 → ℚ) i := by
      fin_cases i <;> simp [ascending,yz,q,Int.cast_add,Int.cast_sub,Int.cast_pow] <;> ring
    apply (Int.cast_lt (R:=ℚ)).mp
    rw [cast,cast]
    apply mul_lt_mul_of_pos_left _ (pow_pos Lq 3)
    fin_cases i
    · exact cube uv
    · exact cube vA
    · exact cube (by linarith)
    · exact cube AB
    · exact cube (by linarith)
    · exact boundCorner
    · change u^3+s^3-(A:ℚ)^3<s^3
      linarith only [cube (uv.trans vA)]
    · exact cube st
  obtain ⟨distinct,pos,max⟩ := sorted_of_chain hcomp mono (yp 4)
  have y0 : y 0=L*A := by
    exact_mod_cast (show (y 0:ℚ)=L*(A:ℚ) from scale 0)
  have y1 : y 1=L*(A+9) := by
    have e := scale 1
    simp [q] at e
    exact_mod_cast e
  have y2 : y 2=L*B := by
    exact_mod_cast (show (y 2:ℚ)=L*(B:ℚ) from scale 2)
  have one := pell_full_content_one (show 24∣n by exact dvd_mul_right _ _) hcomp prim y0 y1 y2
  have sc (j : Fin 6) : ((gaps y j:ℤ):ℚ)=(L:ℚ)^3*gaps q j := gaps_scale scale j
  have H0 : 0<gaps y 0 := by
    have e : (0:ℚ)<((gaps y 0:ℤ):ℚ) := by
      rw [sc]
      exact mul_pos (pow_pos Lq 3) (sub_pos.mpr (cube (show (A:ℚ)<(A:ℚ)+9 by linarith)))
    exact_mod_cast e
  have Hlt : gaps y 0<gaps y 1 := by
    have b : (A:ℚ)+9<s := by linarith only [smin,Aq]
    have e : ((gaps y 0:ℤ):ℚ)<((gaps y 1:ℤ):ℚ) := by
      rw [sc,sc]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (cube b) _) (pow_pos Lq 3)
    exact_mod_cast e
  have V0 : 0<gaps y 4 := by
    have e : (0:ℚ)<((gaps y 4:ℤ):ℚ) := by
      rw [sc]
      exact mul_pos (pow_pos Lq 3) (sub_pos.mpr (cube (uv.trans vA)))
    exact_mod_cast e
  have Vlt : gaps y 4<gaps y 5 := by
    have e : ((gaps y 4:ℤ):ℚ)<((gaps y 5:ℤ):ℚ) := by
      rw [sc,sc]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (cube (show (A:ℚ)<B by linarith only [AB])) _)
        (pow_pos Lq 3)
    exact_mod_cast e
  have lower : (L:ℚ)^3*(A:ℚ)^3≤(y 7:ℚ)^3 := by
    rw [yz]
    exact mul_le_mul_of_nonneg_left (cube.monotone (by change (A:ℚ)≤t; linarith only [ap,smin,st]))
      (pow_nonneg Lq.le 3)
  have upper : (y 7:ℚ)^3≤512*(L:ℚ)^3*(A:ℚ)^3 := by
    rw [yz]
    change (L:ℚ)^3*t^3≤512*(L:ℚ)^3*(A:ℚ)^3
    have e := mul_le_mul_of_nonneg_left (cube.monotone tmax) (pow_nonneg Lq.le 3)
    change (L:ℚ)^3*t^3≤(L:ℚ)^3*(8*(A:ℚ))^3 at e
    nlinarith only [e]
  have wide (j : Fin 6) (h : (A:ℚ)^3≤gaps q j) : (y 7)^3≤512*gaps y j := by
    have e : (y 7:ℚ)^3≤512*((gaps y j:ℤ):ℚ) := by
      rw [sc]
      nlinarith only [upper,mul_le_mul_of_nonneg_left h (pow_nonneg Lq.le 3)]
    exact_mod_cast e
  have widthH := wide 1 (by
    change (A:ℚ)^3 ≤ s^3-(A:ℚ)^3
    nlinarith only [cube smin,pow_pos ap 3])
  have widthV := wide 5 (by
    have Bwide : 3*(A:ℚ)/2≤B := by linarith only [blo,ap]
    change (A:ℚ)^3≤(B:ℚ)^3-u^3
    nlinarith only [cube.monotone Bwide,cube (uv.trans vA),pow_pos ap 3])
  have near : A*gaps y 0≤64*(y 7)^3 := by
    have e : (A:ℚ)*(gaps q 0)≤64*(A:ℚ)^3 := by
      change (A:ℚ)*(((A:ℚ)+9)^3-(A:ℚ)^3)≤64*(A:ℚ)^3
      nlinarith only [mul_nonneg (sq_nonneg (A:ℚ)) (show (0:ℚ)≤A-336 by linarith only [Aq]),
        mul_nonneg (show (0:ℚ)≤A-336 by linarith only [Aq]) ap.le,sq_nonneg (A:ℚ)]
    have a : (A:ℚ)*((gaps y 0:ℤ):ℚ)≤64*(y 7:ℚ)^3 := by
      rw [sc]
      nlinarith only [mul_le_mul_of_nonneg_left e (pow_nonneg Lq.le 3),lower]
    exact_mod_cast a
  have az : A≤y 7 := by
    have LP : (1:ℚ)≤L := by exact_mod_cast (show 1≤L by omega)
    have e : (A:ℚ)≤y 7 := by
      rw [scale]
      exact (show (A:ℚ)≤t by linarith only [smin,st,ap]).trans (by
        simpa [q] using mul_le_mul_of_nonneg_right LP (qp 7).le)
    exact_mod_cast e
  exact ⟨y,A,by omega,AK,az,hcomp,prim,yp,distinct,pos,max,one,H0,Hlt,V0,Vlt,widthH,widthV,near⟩

private theorem escape {A Z C D T : ℤ} (ap : 0<A) (zp : 0<Z) (cp : 0≤C)
    (floor : Z^3≤512*T) (weight : A*D^3≤64*Z^9) (large : 64*512^9*C^3<A) :
    C*D*Z^6<T^3 := by
  by_contra! cap
  have tp : 0<T := by nlinarith only [floor,pow_pos zp 3]
  have low := pow_le_pow_left₀ (pow_nonneg zp.le 3) floor 9
  have high := pow_le_pow_left₀ (pow_nonneg tp.le 3) cap 3
  rw [mul_pow,←pow_mul] at low
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at high
  change Z^27≤512^9*T^9 at low
  change T^9≤C^3*D^3*Z^18 at high
  have comp : A*Z^27≤(64*512^9*C^3)*Z^27 := by
    calc
      _ ≤ A*(512^9*T^9) := mul_le_mul_of_nonneg_left low ap.le
      _ ≤ A*(512^9*(C^3*D^3*Z^18)) := by gcongr
      _ = (A*D^3)*(512^9*C^3*Z^18) := by ring
      _ ≤ (64*Z^9)*(512^9*C^3*Z^18) := mul_le_mul_of_nonneg_right weight (by positivity)
      _ = _ := by ring
  exact (not_le_of_gt (mul_lt_mul_of_pos_right large (pow_pos zp 27))) comp

/-- Both quadratic Runge caps and both strip-weighted versions fail with
eight marked roots and their exact strip gcds. The two ratio contents are
coprime, so the common factor of the residuals is already absent. -/
theorem no_eight_runge_cap (C : ℤ) (cp : 0≤C) :
    ∃ (y : Fin 8 → ℤ) (H : Ratio (gaps y 0) (gaps y 1)) (V : Ratio (gaps y 4) (gaps y 5))
      (δv δh : ℤ), Compatible y ∧ Primitive y ∧ (∀ i, 0<y i) ∧
      (sortedValues y).Injective2 ∧ (∀ i j, 0<sortedValues y i j) ∧
      (∀ i j, sortedValues y i j≤(y 7)^3) ∧ gapGcd y=1 ∧
      IsCoprime H.raw V.raw ∧
      (let c := strip (marked y)
       let r := strip (flip (marked y))
       let Wc := stripProduct c
       let Wr := stripProduct r
       let Z := y 7
       let Tv := δv*V.N*H.N^3
       let Th := δh*H.N*V.N^3
       V.raw=δv*Wc^3 ∧ H.raw=δh*Wr^3 ∧
       C*Z^2 < min Tv Th ∧
       C*(c 0*Wc*Wr)*Z^6<Tv^3 ∧ C*(r 0*Wc*Wr)*Z^6<Th^3) := by
  let K := max (512*C) (64*512^9*C^3)
  obtain ⟨y,A,ap,large,az,compat,prim,pos,inj,vpos,zmax,one,h0,hh,v0,vv,wideH,wideV,near⟩ :=
    pell_control K
  obtain ⟨H⟩ := ratio_exists h0 hh
  obtain ⟨V⟩ := ratio_exists v0 vv
  let g := marked y
  let F := sortedValues y
  let c := strip g
  let r := strip (flip g)
  let Wc := stripProduct c
  let Wr := stripProduct r
  let Z := y 7
  have zp : 0<Z := pos 7
  have rawcop := ratios_coprime one H V
  have add (i j : I) : F i j+F 0 0=F i 0+F 0 j := by simp only [F,sortedValues,values]; ring
  have m (i j : I) (nz : g i j≠0) : F i j=(g i j)^3 := marked_cell compat i j nz
  have known (i j : I) (h : i≠0 ∨ j≠2) : g i j≠0 := by
    fin_cases i <;> fin_cases j <;> first | exact (pos _).ne' | simp at h
  have col (j : I) : ∃ l : I, l≠j ∧ ∀ i, g i l≠0 := by
    by_cases hj : j=0
    · exact ⟨1,by simp [hj],fun i => known i 1 (Or.inr (by decide))⟩
    · exact ⟨0,Ne.symm hj,fun i => known i 0 (Or.inr (by decide))⟩
  have row (j : I) : ∃ l : I, l≠j ∧ ∀ i, flip g i l≠0 := by
    by_cases hj : j=2
    · exact ⟨1,by simp [hj],fun i => known 1 i (Or.inl (by decide))⟩
    · exact ⟨2,Ne.symm hj,fun i => known 2 i (Or.inl (by decide))⟩
  have cpos (j : I) : 0<c j := by
    obtain ⟨l,lj,ln⟩ := col j
    exact strip_pos g j 0 l lj (ln 0)
  have rpos (j : I) : 0<r j := by
    obtain ⟨l,lj,ln⟩ := row j
    exact strip_pos (flip g) j 0 l lj (ln 0)
  have Hx : F 2 1-F 2 0=gaps y 0 := by simp [F,sortedValues,values,gaps] <;> ring
  have HX : F 2 2-F 2 0=gaps y 1 := by simp [F,sortedValues,values,gaps] <;> ring
  have Vx : F 1 0-F 0 0=gaps y 4 := by simp [F,sortedValues,values,gaps] <;> ring
  have VX : F 2 0-F 0 0=gaps y 5 := by simp [F,sortedValues,values,gaps] <;> ring
  have cd (j : I) : (c j)^3∣V.raw := divides_on_axis add m col V Vx VX j
  have rd (j : I) : (r j)^3∣H.raw := by
    have e (i : I) : (r j)^3∣F 2 i-F 2 0 := by
      obtain ⟨l,lj,ln⟩ := row j
      have eq : F 2 i-F 2 0=F l i-F l 0 := by linarith only [add 2 i,add l i]
      rw [eq,m l i (ln i),m l 0 (ln 0)]
      exact dvd_sub (pow_dvd_pow_of_dvd ((strip_iff (flip g) j _).mp dvd_rfl i l lj) 3)
        (pow_dvd_pow_of_dvd ((strip_iff (flip g) j _).mp dvd_rfl 0 l lj) 3)
    exact H.dvd_raw (Hx ▸ e 1) (HX ▸ e 2)
  have cc (j : I) : IsCoprime (c j) H.raw :=
    rawcop.symm.of_isCoprime_of_dvd_left ((dvd_pow_self _ (by decide : 3≠0)).trans (cd j))
  have rr (j : I) : IsCoprime (r j) V.raw :=
    rawcop.of_isCoprime_of_dvd_left ((dvd_pow_self _ (by decide : 3≠0)).trans (rd j))
  have ce (j : I) : (c j)^3∣WholeSquareRunge.axisEdge H.M H.N j :=
    divides_edge m 2 (fun i => known 2 i (Or.inl (by decide))) H Hx HX cc j
  have re (j : I) : (r j)^3∣WholeSquareRunge.axisEdge V.M V.N j := by
    exact divides_edge (F:=flip F) (fun i l nz => m l i nz) 0
      (fun i => known i 0 (Or.inr (by decide))) V Vx VX rr j
  obtain ⟨cv,cn⟩ := strip_product c cpos H.M H.N H.first_pos H.order H.reduced cd ce
  obtain ⟨rh,rn⟩ := strip_product r rpos V.M V.N V.first_pos V.order V.reduced rd re
  obtain ⟨δv,dev⟩ := cv
  obtain ⟨δh,deh⟩ := rh
  let Tv := δv*V.N*H.N^3
  let Th := δh*H.N*V.N^3
  have Wcp : 0<Wc := mul_pos (mul_pos (cpos 0) (cpos 1)) (cpos 2)
  have Wrp : 0<Wr := mul_pos (mul_pos (rpos 0) (rpos 1)) (rpos 2)
  have vp := v0.trans vv
  have hp := h0.trans hh
  have Vt : gaps y 5≤Tv := by
    apply (mul_le_mul_iff_right₀ (pow_pos Wcp 3)).mp
    have eq : Wc^3*Tv=gaps y 5*H.N^3 := by
      calc
        _ = (V.raw*V.N)*H.N^3 := by rw [dev]; dsimp [Tv,Wc]; ring
        _ = _ := congrArg (fun t : ℤ => t*H.N^3) V.outer_eq.symm
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_left cn vp.le]
  have Ht : gaps y 1≤Th := by
    apply (mul_le_mul_iff_right₀ (pow_pos Wrp 3)).mp
    have eq : Wr^3*Th=gaps y 1*V.N^3 := by
      calc
        _ = (H.raw*H.N)*V.N^3 := by rw [deh]; dsimp [Th,Wr]; ring
        _ = _ := congrArg (fun t : ℤ => t*V.N^3) H.outer_eq.symm
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_left rn hp.le]
  have ZTv : Z^3≤512*Tv := wideV.trans (mul_le_mul_of_nonneg_left Vt (by decide))
  have ZTh : Z^3≤512*Th := wideH.trans (mul_le_mul_of_nonneg_left Ht (by decide))
  have uc : Wc^3≤Z^3 := by
    have a := Int.le_of_dvd V.raw_pos (show Wc^3∣V.raw from ⟨δv,dev⟩)
    have b : V.raw≤gaps y 5 := Int.le_of_dvd vp ⟨V.N,V.outer_eq⟩
    have e : gaps y 5≤Z^3 := by nlinarith only [VX,vpos 0 0,zmax 2 0]
    exact a.trans (b.trans e)
  have ur : Wr^3≤gaps y 0 :=
    (Int.le_of_dvd H.raw_pos (show Wr^3∣H.raw from ⟨δh,deh⟩)).trans
      (Int.le_of_dvd h0 ⟨H.M,H.first_eq⟩)
  have wz : A*Wr^3≤64*Z^3 := (mul_le_mul_of_nonneg_left ur ap.le).trans near
  have c0 : (c 0)^3≤Z^3 := by
    have d : c 0 ∣ y 7 := (strip_iff g 0 _).mp dvd_rfl 2 2 (by decide)
    exact pow_le_pow_left₀ (cpos 0).le (Int.le_of_dvd zp d) 3
  have r0 : (r 0)^3≤Z^3 := by
    have d : r 0 ∣ y 7 := (strip_iff (flip g) 0 _).mp dvd_rfl 2 2 (by decide)
    exact pow_le_pow_left₀ (rpos 0).le (Int.le_of_dvd zp d) 3
  have wt (d : ℤ) (dz : d^3≤Z^3) : A*(d*Wc*Wr)^3≤64*Z^9 := by
    calc
      _ = d^3*Wc^3*(A*Wr^3) := by ring
      _ ≤ Z^3*Z^3*(64*Z^3) :=
        mul_le_mul (mul_le_mul dz uc (pow_nonneg Wcp.le 3) (pow_nonneg zp.le 3)) wz
          (mul_nonneg ap.le (pow_nonneg Wrp.le 3)) (mul_nonneg (pow_nonneg zp.le 3) (pow_nonneg zp.le 3))
      _ = _ := by ring
  have Kz : 512*C<Z := ((le_max_left _ _).trans_lt large).trans_le az
  have force (T : ℤ) (Zt : Z^3≤512*T) : C*Z^2<T := by
    nlinarith only [Zt,mul_lt_mul_of_pos_right Kz (pow_pos zp 2)]
  have kw : 64*512^9*C^3<A := (le_max_right _ _).trans_lt large
  refine ⟨y,H,V,δv,δh,compat,prim,pos,inj,vpos,zmax,one,rawcop,?_,?_,?_,?_,?_⟩
  · exact dev.trans (mul_comm _ _)
  · exact deh.trans (mul_comm _ _)
  · exact lt_min (force Tv ZTv) (force Th ZTh)
  · exact escape ap zp cp ZTv (wt _ c0) kw
  · exact escape ap zp cp ZTh (wt _ r0) kw

/-- Restoring an integral cube root in a single cell preserves the six
strip contents. A strip containing that cell uses a rectangle in the strip. -/
theorem strip_restore {g : Grid ℤ} (hg : SortedRootGrid g) (i₀ j₀ j : I) :
    strip (fun i l => if i=i₀ ∧ l=j₀ then 0 else g i l) j=strip g j := by
  let f : Grid ℤ := fun i l => if i=i₀ ∧ l=j₀ then 0 else g i l
  let d := strip f j
  have row : ∃ k : I, k≠i₀ := by fin_cases i₀ <;>
    first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩
  have col : ∃ l : I, l≠j ∧ l≠j₀ := by fin_cases j <;> fin_cases j₀ <;>
    first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ |
      exact ⟨2,by decide,by decide⟩
  obtain ⟨k,ki⟩ := row
  obtain ⟨l,lj,ll⟩ := col
  have keep (i l : I) (lj : l≠j) (other : ¬ (i=i₀ ∧ l=j₀)) : d∣g i l := by
    simpa only [f,if_neg other] using (strip_iff f j d).mp dvd_rfl i l lj
  have fw : d∣strip g j := by
    apply (strip_iff g j d).mpr
    intro i a aj
    by_cases h : i=i₀ ∧ a=j₀
    · obtain ⟨hi,ha⟩ := h
      subst i
      subst a
      have A := pow_dvd_pow_of_dvd (keep k j₀ aj (by simp [ki])) 3
      have B := pow_dvd_pow_of_dvd (keep i₀ l lj (by simp [ll])) 3
      have C := pow_dvd_pow_of_dvd (keep k l lj (by simp [ki])) 3
      have eq : (g i₀ j₀)^3=(g k j₀)^3+(g i₀ l)^3-(g k l)^3 := by
        linarith only [AxialSearch.rectangle hg i₀ k j₀ l]
      apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=3) (by decide)).mp
      rw [eq]
      exact dvd_sub (dvd_add A B) C
    · exact keep i a aj h
  have back : strip g j∣d := by
    apply (strip_iff f j (strip g j)).mpr
    intro i a aj
    by_cases h : i=i₀ ∧ a=j₀
    · simp [f,h]
    · simpa only [f,if_neg h] using (strip_iff g j (strip g j)).mp dvd_rfl i a aj
  have fkl : f k l=g k l := by simp [f,ki]
  exact le_antisymm (Int.le_of_dvd (strip_pos g j k l lj (hg.2.1 k l).ne') fw)
    (Int.le_of_dvd (strip_pos f j k l lj (fkl.symm ▸ (hg.2.1 k l).ne')) back)

/-- Both budgets after clearing the exact raw and strip gcds. Here X and
Y are the outer gaps, while the two first gaps specify the reduced ratios. -/
theorem joint_formula {x X y Y Wc Wr δv δh : ℤ} (H : Ratio x X) (V : Ratio y Y)
    (rawV : V.raw=δv*Wc^3) (rawH : H.raw=δh*Wr^3) :
    (δv*V.N*H.N^3)*(H.raw*Wc)^3=Y*X^3 ∧
    (δh*H.N*V.N^3)*(V.raw*Wr)^3=X*Y^3 := by
  constructor
  · calc
      _ = (V.raw*V.N)*(H.raw*H.N)^3 := by rw [rawV]; ring
      _ = _ := by rw [←V.outer_eq,←H.outer_eq]
  · calc
      _ = (H.raw*H.N)*(V.raw*V.N)^3 := by rw [rawH]; ring
      _ = _ := by rw [←V.outer_eq,←H.outer_eq]

def norm (z x : ℤ) := z^2+z*x+x^2

/-- At a corner with two integer roots, the raw gcd first cancels against
the ordinary step. All the remaining cancellation is in the quadratic norm. -/
theorem corner_norm_factor {x z u : ℤ} (xz : x<z) (R : Ratio u (z^3-x^3)) :
    ∃ G e s q : ℤ, 0<G ∧ R.raw=G*e ∧ z-x=G*s ∧ IsCoprime e s ∧
      norm z x=e*q ∧ R.N=s*q := by
  obtain ⟨G,e,s,Gp,ep,sp,raw,step,cop⟩ := WholeSquareRunge.reduced R.raw_pos (sub_pos.mpr xz)
  have f : z^3-x^3=(z-x)*norm z x := by unfold norm; ring
  have dv : R.raw∣(z-x)*norm z x := f ▸ (show R.raw∣z^3-x^3 from ⟨R.N,R.outer_eq⟩)
  rw [raw,step,mul_assoc] at dv
  have rem : e∣norm z x := cop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left Gp.ne').mp dv)
  obtain ⟨q,hq⟩ := rem
  refine ⟨G,e,s,q,Gp,raw,step,cop,hq,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero Gp.ne' ep.ne')
  nlinarith only [R.outer_eq,f,congrArg (fun t : ℤ => t*R.N) raw,
    congrArg (fun t : ℤ => t*norm z x) step,congrArg (fun t : ℤ => (G*s)*t) hq]

/-- At a common integral corner the two norms have this exact difference.
It controls their common factor through a product of two linear factors. -/
theorem common_corner_norm (z x y : ℤ) :
    (Int.gcd (norm z x) (norm z y) : ℤ)∣(x-y)*(z+x+y) := by
  have eq : (x-y)*(z+x+y)=norm z x-norm z y := by unfold norm; ring
  rw [eq]
  exact dvd_sub (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)

#print axioms strip_iff
#print axioms Ratio.raw_gcd
#print axioms strip_restore
#print axioms joint_formula
#print axioms corner_norm_factor
#print axioms common_corner_norm
#print axioms no_eight_runge_cap

end OMA.SemiMagicCubes.WholeSquareRungeUpperEight
