import ResearchClaims

/-! Exact real and integral partial controls for the bounded-step problem. -/
namespace OMA.SemiMagicCubes.WholeSquareParallelNoSpan

open ResearchClaims

private theorem cube_mono : StrictMono (fun x : ℝ => x^3) :=
  Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)

private theorem start {a H : ℝ} (ap : 0 < a) (ha : a^3 < H) :
    ∃ x : ℝ, 0 < x ∧ (x+a)^3-x^3=H := by
  let c := (4*H-a^3)/(3*a)
  let u := Real.sqrt c
  have a3 := pow_pos ap 3
  have cpos : 0 ≤ c := div_nonneg (by linarith only [ha,a3]) (by positivity)
  have ul : 0 ≤ u := Real.sqrt_nonneg _
  have sq : 3*a*u^2=4*H-a^3 := by
    dsimp only [u]
    rw [Real.sq_sqrt cpos]
    dsimp [c]
    field_simp [ap.ne']
  have au : a < u := by
    by_contra! h
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ul h 2)
      (show 0 ≤ 3*a by positivity)
    nlinarith only [d,sq,ha]
  refine ⟨(u-a)/2, by linarith only [au],?_⟩
  linear_combination sq/4

private theorem strict3 {f : Fin 3 → ℝ} (h : f 0 < f 1) (k : f 1 < f 2) :
    StrictMono f := by
  have cases : ∀ i j : Fin 3, i<j →
      (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by decide
  intro i j ij
  rcases cases i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.trans k
  · exact k

private noncomputable def root (x b : ℝ) : ℝ :=
  (x^3+(2*b)^3)^((1:ℝ)/3)

private theorem root_cube {x b : ℝ} (xp : 0 < x) (bp : 0 < b) :
    (root x b)^3=x^3+(2*b)^3 := by
  unfold root
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  norm_num

/-- All nine real cubes can satisfy exact additivity and strict
distinctness with fixed ordinary steps 43, 13 and 1 and unbounded far span. -/
theorem real_escape {b : ℝ} (big : 2000 ≤ b) :
    ∃ g : Grid ℝ, SortedRootGrid g ∧
      g 0 1-g 0 0=43 ∧ g 1 1-g 1 0=13 ∧ g 2 1-g 2 0=1 ∧ g 2 0=b ∧
      2*b < g 2 2 ∧ g 2 2 ≤ 3*b ∧ b < 60*(g 2 2-g 0 2) ∧
      (g 2 2)^4 < (g 0 1^3-g 0 0^3)^3 := by
  let H := (b+1)^3-b^3
  have bp : 0 < b := by linarith only [big]
  have b2 : (2000:ℝ)^2 ≤ b^2 := pow_le_pow_left₀ (by norm_num) big 2
  have hlo : 3*b^2 < H := by dsimp [H]; nlinarith only [bp]
  have hhi : H < (7/2)*b^2 := by
    dsimp [H]
    nlinarith only [big,mul_nonneg (show 0 ≤ b-10 by linarith only [big]) bp.le]
  have h43 : (43:ℝ)^3 < H := by nlinarith only [hlo,b2]
  have h13 : (13:ℝ)^3 < H := by nlinarith only [hlo,b2]
  obtain ⟨x,xp,hx⟩ := start (by norm_num) h43
  obtain ⟨y,yp,hy⟩ := start (by norm_num) h13
  have hb : (b+1)^3-b^3=H := rfl
  have xlo : 129*x^2 ≤ H := by nlinarith only [hx,xp]
  have ylo : 39*y^2 ≤ H := by nlinarith only [hy,yp]
  have yhi : H ≤ 39*(y+13)^2 := by nlinarith only [hy,yp]
  have x5 : x+43 < b/5 := by
    by_contra! h
    have x6 : b/6 ≤ x := by linarith only [h,big]
    have eq := pow_le_pow_left₀ (by positivity : 0 ≤ b/6) x6 2
    nlinarith only [eq,xlo,hhi]
  have y5 : b/5 < y := by
    by_contra! h
    have y4 : y+13 ≤ b/4 := by linarith only [h,big]
    have eq := pow_le_pow_left₀ (by positivity : 0 ≤ y+13) y4 2
    nlinarith only [eq,yhi,hlo]
  have y2 : y+13 < b/2 := by
    by_contra! h
    have y3 : b/3 ≤ y := by linarith only [h,big]
    have eq := pow_le_pow_left₀ (by positivity : 0 ≤ b/3) y3 2
    nlinarith only [eq,ylo,hhi]
  have xy : x < y := by linarith only [x5,y5]
  have yb : y < b := by linarith only [y2,bp]
  let r := root x b
  let s := root y b
  let z := root b b
  have rc : r^3=x^3+(2*b)^3 := root_cube xp bp
  have sc : s^3=y^3+(2*b)^3 := root_cube yp bp
  have zc : z^3=b^3+(2*b)^3 := root_cube bp bp
  have rlo : 2*b < r := cube_mono.lt_iff_lt.mp (by linarith only [rc,pow_pos xp 3])
  have rs : r < s := cube_mono.lt_iff_lt.mp (by linarith only [rc,sc,cube_mono xy])
  have sz : s < z := cube_mono.lt_iff_lt.mp (by linarith only [sc,zc,cube_mono yb])
  have zhi : z ≤ 3*b := cube_mono.le_iff_le.mp (by nlinarith only [zc,pow_pos bp 3])
  have kpos : 0 < z-r := sub_pos.mpr (rs.trans sz)
  have spread : b < 60*(z-r) := by
    have lo := pow_lt_pow_left₀ (show x < b/5 by linarith only [x5]) xp.le (show 3≠0 by decide)
    have znonneg : 0 ≤ z := by linarith only [rlo,rs,sz,bp]
    have zs := pow_le_pow_left₀ znonneg zhi 2
    have rp : 0 < r := by linarith only [rlo,bp]
    have rz := mul_le_mul_of_nonneg_left (rs.trans sz).le znonneg
    have rr := pow_le_pow_left₀ rp.le (rs.trans sz).le 2
    have q : z^2+z*r+r^2 ≤ 27*b^2 := by nlinarith only [rz,rr,zs]
    have upper := mul_le_mul_of_nonneg_left q kpos.le
    have cube : b^3 < (60*(z-r))*b^2 := by
      nlinarith only [upper,lo,rc,zc,mul_nonneg kpos.le (sq_nonneg b)]
    exact lt_of_mul_lt_mul_right (by nlinarith only [cube]) (sq_nonneg b)
  have critical : z^4 < H^3 := by
    have hz : 0 ≤ z := by linarith only [rlo,rs,sz,bp]
    have powZ := pow_le_pow_left₀ hz zhi 4
    have powH := pow_lt_pow_left₀ hlo (by positivity : 0 ≤ 3*b^2) (show 3≠0 by decide)
    have extra : 3 < b^2 := by linarith only [b2]
    have mult := mul_lt_mul_of_pos_right extra (pow_pos bp 4)
    nlinarith only [powZ,powH,mult]
  let g : Grid ℝ := ![![x,x+43,r],![y,y+13,s],![b,b+1,z]]
  have cross : b+1 < r := by linarith only [rlo,big]
  have order1 : x+43 < y := x5.trans y5
  have order2 : y+13 < b := y2.trans (by linarith only [bp])
  refine ⟨g,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j k l eq
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [g] at eq ⊢ <;> linarith only [eq,order1,order2,cross,rs,sz]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [g] <;> linarith only [xp,yp,bp,rlo,rs,sz]
  · intro i
    fin_cases i <;> apply strict3 <;> simp [g] <;>
      linarith only [order1,order2,cross,rs,sz]
  · intro j
    fin_cases j <;> apply strict3 <;> simp [g] <;>
      linarith only [order1,order2,rs,sz]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [g] <;> linarith only [hx,hy,hb,rc,sc,zc]
  · refine ⟨?_,?_,?_,rfl,?_,?_,?_,?_⟩
    · simp [g]
    · simp [g]
    · simp [g]
    · simpa [g] using (rlo.trans (rs.trans sz))
    · exact zhi
    · exact spread
    · change z^4 < ((x+43)^3-x^3)^3
      rwa [hx]

private def pell (u v : ℤ) : Prop :=
  0 < u ∧ 13 < v ∧ u^2-13*v^2=732 ∧ u%2=1 ∧ v%2=1

private theorem pell_step {u v : ℤ} (h : pell u v) :
    pell (649*u+2340*v) (180*u+649*v) := by
  obtain ⟨up,vp,eq,mu,mv⟩ := h
  refine ⟨by omega,by omega,?_,by omega,by omega⟩
  linear_combination eq

/-- Two fixed ordinary steps do admit arbitrarily tall positive integral
cube rectangles. The unused row and column of the grid are separate
conditions. -/
theorem integral_rectangle_escape (M : ℤ) :
    ∃ x y : ℤ, 0 < y ∧ y+13 < x ∧ M < x-y ∧
      (x+1)^3-x^3=(y+13)^3-y^3 := by
  have exists_pell (n : ℕ) : ∃ u v : ℤ, pell u v ∧ (n:ℤ)+14 ≤ v := by
    induction n with
    | zero => exact ⟨1237,343,by norm_num [pell],by decide⟩
    | succ n ih =>
      obtain ⟨u,v,h,hv⟩ := ih
      have hh := pell_step h
      exact ⟨_,_,hh,by obtain ⟨up,vp,_,_,_⟩ := h; omega⟩
  obtain ⟨u,v,h,hv⟩ := exists_pell M.toNat
  obtain ⟨up,vp,eq,mu,mv⟩ := h
  let x := (u-1)/2
  let y := (v-13)/2
  have rank : 3*v < u := by
    by_contra! d
    have b := pow_le_pow_left₀ up.le d 2
    nlinarith only [b,eq,sq_nonneg v]
  have ex : u=2*x+1 := by dsimp [x]; omega
  have ey : v=2*y+13 := by dsimp [y]; omega
  refine ⟨x,y,by omega,by omega,by omega,?_⟩
  rw [ex,ey] at eq
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  linear_combination 3*eq

#print axioms real_escape
#print axioms integral_rectangle_escape

end OMA.SemiMagicCubes.WholeSquareParallelNoSpan
