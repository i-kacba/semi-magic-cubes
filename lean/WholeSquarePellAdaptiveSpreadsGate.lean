import WholeSquarePellAdaptiveSpreads

/-! Apply the normalized approximation gate to any strip and read the
two outer contents in the shared corner minor. -/
namespace OMA.SemiMagicCubes.WholeSquarePellAdaptiveSpreads

open ResearchClaims WholeSquareMixedMinor
open WholeSquareSimultaneousPell (NearSquareInput error_from_squares)

def reducedStep (g : Grid ℤ) (j l i : Fin 3) : ℤ := step g j l i / content g j l

def gate (g : Grid ℤ) (j l : Fin 3) : Prop :=
  1089 * (normalizedSpread g j l)^15 ≤ reducedStep g j l 2

def squarePair (g : Grid ℤ) (j l : Fin 3) : Prop :=
  ∃ i k : Fin 3, i < k ∧ ∃ q : ℤ, q^2 = step g j l i * step g j l k

private theorem factor (g : Grid ℤ) (j l i : Fin 3) :
    step g j l i = content g j l * reducedStep g j l i :=
  (Int.mul_ediv_cancel' (content_dvd_step g j l i)).symm

private theorem reduced_pos {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3}
    (jl : j < l) (i : Fin 3) : 0 < reducedStep g j l i := by
  have p : 0 < step g j l i := sub_pos.mpr (hg.2.2.1 i jl)
  rw [factor] at p
  exact pos_of_mul_pos_right p (content_pos hg jl).le

private theorem reduced_strict {g : Grid ℤ} (hg : SortedRootGrid g) {j l i k : Fin 3}
    (jl : j < l) (ik : i < k) : reducedStep g j l k < reducedStep g j l i := by
  apply (mul_lt_mul_iff_right₀ (content_pos hg jl)).mp
  rw [← factor, ← factor]
  exact WholeSquareParallelNoSpan.parallel_strict hg ik jl

theorem reduced_gap {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l) :
    normalizedSpread g j l = reducedStep g j l 0 - reducedStep g j l 2 := by
  apply mul_left_cancel₀ (content_pos hg jl).ne'
  rw [← normalize, mul_sub, ← factor, ← factor]
  rfl

theorem square_pair_height {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3}
    (jl : j < l) (sq : squarePair g j l) : (g 2 2)^4 < (step g j l 0)^21 := by
  obtain ⟨i,k,ik,q,eq⟩ := sq
  apply WholeSquareParallelNoSpan.height_of_square_pair hg ik jl _ eq
  by_cases zero : i = 0
  · subst i
    exact le_rfl
  · exact (WholeSquareParallelNoSpan.parallel_strict hg (show (0 : Fin 3) < i by omega) jl).le

/-- Cancellation of the height of the common denominator in Bennett's inequality. -/
private theorem remove_denominator {q A B E : ℝ} (qp : 0 < q)
    (en : 0 ≤ E)
    (le : E*q^2 ≤ B) (large : 1 < A^4*q^7*E^4) :
    q < A^4*B^4 := calc
  _ < q*(A^4*q^7*E^4) := by simpa only [mul_one] using mul_lt_mul_of_pos_left large qp
  _ = A^4*(E*q^2)^4 := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 4) (by positivity)

/-- Any of the three column pairs admits the reduced Bennett gate. Transposing
selects any of the three row pairs. Only the approximation estimate is external. -/
theorem gate_height {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l)
    (wins : gate g j l) (external : NearSquareInput) :
    g 2 2 < 130^8*(content g j l)^17*(reducedStep g j l 0)^32*(normalizedSpread g j l)^32 := by
  let d := content g j l
  let a := reducedStep g j l 2
  let b := reducedStep g j l 1
  let c := reducedStep g j l 0
  let s := normalizedSpread g j l
  let u (i : Fin 3) := g i l + g i j
  let q := a*u 2
  let H := (g 0 l)^3 - (g 0 j)^3
  have dp : 0 < d := content_pos hg jl
  have ap : 0 < a := reduced_pos hg jl 2
  have sp : 0 < s := normalized_pos hg jl
  have ab : a < b := reduced_strict hg jl (by decide : (1:Fin 3)<2)
  have bc : b < c := reduced_strict hg jl (by decide : (0:Fin 3)<1)
  have ca := ab.trans bc
  have cp := ap.trans ca
  have sc : s = c-a := reduced_gap hg jl
  have up (i : Fin 3) : 0 < u i := add_pos (hg.2.1 i l) (hg.2.1 i j)
  have qp : 0 < q := mul_pos ap (up 2)
  have ar : (0:ℝ) < a := by exact_mod_cast ap
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have cr : (0:ℝ) < c := by exact_mod_cast cp
  have sr : (0:ℝ) < s := by exact_mod_cast sp
  have qr : (0:ℝ) < q := by exact_mod_cast qp
  have midpoint (i : Fin 3) : 4*H =
      3*d*reducedStep g j l i*(u i)^2 + (d*reducedStep g j l i)^3 := by
    have e := AxialSearch.rectangle hg 0 i j l
    calc
      _ = 3*(step g j l i)*(u i)^2 + (step g j l i)^3 := by
        dsimp [H,step,u]
        linear_combination -4*e
      _ = _ := by rw [factor]; ring
  let E (i : Fin 3) := |Real.sqrt ((reducedStep g j l i : ℝ) / a) -
    ((reducedStep g j l i*u i : ℤ) : ℝ) / (q : ℝ)|
  let N := (d:ℝ)^2*(c:ℝ)^3*(s:ℝ)
  have err (i : Fin 3) (lo : a ≤ reducedStep g j l i) (hi : reducedStep g j l i ≤ c) :
      E i*(q:ℝ)^2 ≤ N := by
    let r := reducedStep g j l i
    have rp : 0 < r := ap.trans_le lo
    have rr : (0:ℝ) < r := by exact_mod_cast rp
    have rs : (r:ℝ) ≤ c := by exact_mod_cast hi
    have ra : (a:ℝ) ≤ r := by exact_mod_cast lo
    have ru : (0:ℝ) < u i := by exact_mod_cast up i
    have one : (1:ℝ) ≤ (r:ℝ)/a := (le_div_iff₀ ar).mpr (by simpa using ra)
    have root : (1:ℝ) ≤ Real.sqrt ((r:ℝ)/a) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt one
    have normInt : 3*d*(a*(u 2)^2-r*(u i)^2) = d^3*(r^3-a^3) := by
      have ha := midpoint 2
      have hb := midpoint i
      change 4*H=3*d*a*(u 2)^2+(d*a)^3 at ha
      change 4*H=3*d*r*(u i)^2+(d*r)^3 at hb
      linear_combination hb-ha
    have normReal : 3*(d:ℝ)*((a:ℝ)*(u 2:ℝ)^2-(r:ℝ)*(u i:ℝ)^2) =
        (d:ℝ)^3*((r:ℝ)^3-(a:ℝ)^3) := by exact_mod_cast normInt
    have normReduced : (a:ℝ)*(u 2:ℝ)^2-(r:ℝ)*(u i:ℝ)^2 =
        (d:ℝ)^2*((r:ℝ)^3-(a:ℝ)^3)/3 := by
      apply (mul_left_cancel₀ dr.ne')
      linear_combination normReal / 3
    have eq : (Real.sqrt ((r:ℝ)/a))^2*(q:ℝ)^2-((r*u i:ℤ):ℝ)^2 =
        (d:ℝ)^2*(r:ℝ)*((r:ℝ)^3-(a:ℝ)^3)/3 := by
      rw [Real.sq_sqrt (div_nonneg rr.le ar.le)]
      dsimp only [q]
      push_cast
      field_simp [ar.ne']
      linear_combination 3*normReduced
    have diff : 0 ≤ (r:ℝ)-(a:ℝ) := sub_nonneg.mpr ra
    have rdiff : (r:ℝ)-(a:ℝ) ≤ s := by
      have eq' : (s:ℝ)=(c:ℝ)-(a:ℝ) := by exact_mod_cast sc
      linarith only [rs,eq']
    have rCube : (r:ℝ)^3-(a:ℝ)^3 ≤ 3*(r:ℝ)^2*s := by
      have cmp : (r:ℝ)^2+(r:ℝ)*(a:ℝ)+(a:ℝ)^2 ≤ 3*(r:ℝ)^2 := by
        nlinarith only [pow_le_pow_left₀ ar.le ra 2, mul_le_mul_of_nonneg_left ra rr.le]
      calc
        _ = ((r:ℝ)-(a:ℝ))*((r:ℝ)^2+(r:ℝ)*(a:ℝ)+(a:ℝ)^2) := by ring
        _ ≤ _ := by
          have h := mul_le_mul rdiff cmp (by positivity) sr.le
          nlinarith only [h]
    change |Real.sqrt ((r:ℝ)/a)-((r*u i:ℤ):ℝ)/(q:ℝ)| * (q:ℝ)^2 ≤ N
    apply error_from_squares root (by push_cast; positivity) qr
    · rw [eq]
      exact div_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ar.le ra 3))) (by norm_num)
    · rw [eq]
      have h := mul_le_mul_of_nonneg_left rCube (show 0≤(d:ℝ)^2*r by positivity)
      have p := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rr.le rs 3) sr.le)
        (sq_nonneg (d:ℝ))
      dsimp only [N]
      nlinarith only [h,p]
  let M := max (E 1) (E 0)
  let A := 130*(a:ℝ)*(s:ℝ)^3
  have mlim : M*(q:ℝ)^2 ≤ N := by
    dsimp only [M]
    rw [max_mul_of_nonneg _ _ (sq_nonneg (q:ℝ))]
    exact max_le (err 1 ab.le bc.le) (err 0 ca.le le_rfl)
  have g' : 1089*(c-a)^15≤a := by rw [← sc]; exact wins
  have estimate : 1 < A^4*(q:ℝ)^7*M^4 := by
    have e := external a b c (b*u 1) (c*u 0) q ap ab bc qp g'
    dsimp only at e
    have rs : (s:ℝ)=(c:ℝ)-(a:ℝ) := by exact_mod_cast sc
    simpa only [A,M,E,rs] using e
  have bound := remove_denominator qr
    (show 0≤M from (abs_nonneg _).trans (le_max_left _ _)) mlim estimate
  have amp : A ≤ 130*(c:ℝ)*(s:ℝ)^3 := by
    dsimp only [A]
    have ac : (a:ℝ) ≤ c := by exact_mod_cast ca.le
    gcongr
  have qbound : (q:ℝ) < 130^4*(d:ℝ)^8*(c:ℝ)^16*(s:ℝ)^16 := calc
    _ < A^4*N^4 := bound
    _ ≤ (130*(c:ℝ)*(s:ℝ)^3)^4*N^4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [A]; positivity) amp 4) (by positivity)
    _ = _ := by dsimp [N]; ring
  have qInt : q < 130^4*d^8*c^16*s^16 := by exact_mod_cast qbound
  have cap : d*q^2 < 130^8*d^17*c^32*s^32 := calc
    _ < d*(130^4*d^8*c^16*s^16)^2 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ qInt qp.le (by decide)) dp
    _ = _ := by ring
  have aunit : 1 ≤ a := ap
  have ustep : d*a ≤ u 2 := by
    rw [← factor]
    dsimp [step,u]
    linarith only [hg.2.1 2 j]
  have mid := midpoint 2
  change 4*H = 3*d*a*(u 2)^2 + (d*a)^3 at mid
  have sq := pow_le_pow_left₀ (show 0 ≤ d*a by positivity) ustep 2
  have add := mul_le_mul_of_nonneg_left sq (show 0≤d*a by positivity)
  have Hq : H ≤ d*q^2 := by
    have p := mul_le_mul_of_nonneg_left aunit (show 0 ≤ d*a*(u 2)^2 by positivity)
    dsimp only [q]
    nlinarith only [mid,add,p]
  have large := WholeSquarePrimitiveFiniteness.below_gap hg ⟨j,l,jl,Or.inl rfl⟩ 2 2
  exact (large.trans_le Hq).trans cap

theorem failed_gate {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l)
    (fails : ¬ gate g j l) :
    step g j l 2 < 1089*content g j l*(normalizedSpread g j l)^15 ∧
    step g j l 0 < 1090*content g j l*(normalizedSpread g j l)^15 := by
  let d := content g j l
  let S := normalizedSpread g j l
  have dp : 0 < d := content_pos hg jl
  have sp : 1 ≤ S := normalized_pos hg jl
  have f : reducedStep g j l 2 < 1089*S^15 := lt_of_not_ge fails
  have s : S ≤ S^15 := by simpa only [pow_one] using pow_le_pow_right₀ sp (show 1≤15 by decide)
  have e := reduced_gap hg jl
  rw [factor g j l 2, factor g j l 0]
  have lo : reducedStep g j l 0 < 1090*S^15 := by omega
  constructor
  · simpa only [mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_left f dp
  · simpa only [mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_left lo dp

/-- Each of the two perpendicular curvature differences is positive and has
a lower bound from its own perpendicular root width. -/
theorem curvature_floor {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l)
    (i : Fin 2) :
    let U := g i.succ j-g i.castSucc j
    let M := step g j l i.castSucc-step g j l i.succ
    6 ≤ M ∧ step g j l 2*U < 2*(g 2 2)*M := by
  let x := g i.castSucc j
  let y := g i.castSucc l
  let z := g i.succ j
  let w := g i.succ l
  let M := y+z-x-w
  let U := z-x
  have ij := i.castSucc_lt_succ
  have ms : 6 ≤ M := SpreadHeight.rectangle_mixed_at_least_six hg ij jl
  have r := WholeSquareMixedHeight.area_upper (hg.2.1 _ _) (hg.2.2.1 _ jl)
    (hg.2.2.2.1 _ ij) (hg.2.2.1 _ jl)
    (show x^3+w^3=y^3+z^3 from by
      dsimp [x,y,z,w]; linarith only [AxialSearch.rectangle hg i.castSucc i.succ j l])
  have wh (k n : Fin 3) : g k n ≤ g 2 2 :=
    ((hg.2.2.1 k).monotone (show n≤2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show k≤2 by omega))
  have e : y+z-x ≤ 2*g 2 2 := by
    have p : 0 < x := hg.2.1 _ _
    dsimp only [y,z] at *
    linarith only [p,wh i.castSucc l,wh i.succ j]
  have low : step g j l 2 ≤ y-x := by
    have last : i.succ ≤ (2 : Fin 3) := Fin.le_last i.succ
    exact (WholeSquareParallelNoSpan.parallel_strict hg (ij.trans_le last) jl).le
  have h := (mul_le_mul_of_nonneg_right low (show 0≤U from (sub_pos.mpr (hg.2.2.2.1 j ij)).le)).trans_lt r
  have cap := mul_le_mul_of_nonneg_left e (show 0≤M by omega)
  have id' : step g j l i.castSucc-step g j l i.succ=M := by dsimp [step,M,x,y,z,w]; ring
  dsimp only
  rw [id']
  exact ⟨ms,by nlinarith only [h,cap]⟩

/-- If all six gates fail, the two outside spreads simultaneously satisfy
explicit power lower bounds in the same height. -/
theorem two_outer_failures {g : Grid ℤ} (hg : SortedRootGrid g)
    (hf : ¬ gate g 0 2) (vf : ¬ gate (transpose g) 0 2) :
    3*g 2 2 < (1090*content g 0 2*(normalizedSpread g 0 2)^15)^3 ∧
      3*g 2 2 < (1090*content (transpose g) 0 2*(normalizedSpread (transpose g) 0 2)^15)^3 := by
  have horizontal {g : Grid ℤ} (hg : SortedRootGrid g) (f : ¬ gate g 0 2) :
      3*g 2 2 < (1090*content g 0 2*(normalizedSpread g 0 2)^15)^3 :=
    WholeSquareParallelNoSpan.height_of_early_outer_step hg (i:=0) (by decide)
      (failed_gate hg (by decide) f).2.le
  exact ⟨horizontal hg hf,horizontal (AxialSearch.transpose_grid hg) vf⟩

/-- The selected curvatures on the two axes read the same minor. -/
theorem corner_minor (g : Grid ℤ) :
    minor g = m g 1 1 * spread g 0 2 -
      spread g 1 2 * spread (transpose g) 1 2 := by
  simp only [minor,m,spread,step,transpose,show (0 : Fin 2).castSucc=0 from rfl,
    show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
    show (1 : Fin 2).succ=2 from rfl]
  ring

/-- The two outer step contents contribute simultaneously to the same
corner minor, retaining their product up to the exact outside spread. -/
theorem outer_minor_credit (g : Grid ℤ) :
    (Int.gcd (content g 0 2 * content (transpose g) 0 2) (spread g 0 2) : ℤ) ∣ minor g := by
  let d := content g 0 2
  let e := content (transpose g) 0 2
  let D : ℤ := Int.gcd (d*e) (spread g 0 2)
  have h : d ∣ spread (transpose g) 1 2 := by
    rw [show spread (transpose g) 1 2=step g 0 2 1-step g 0 2 2 by
      unfold spread step transpose; ring]
    exact dvd_sub (content_dvd_step g 0 2 1) (content_dvd_step g 0 2 2)
  have v : e ∣ spread g 1 2 := by
    rw [show spread g 1 2=step (transpose g) 0 2 1-step (transpose g) 0 2 2 by
      unfold spread step transpose; ring]
    exact dvd_sub (content_dvd_step (transpose g) 0 2 1) (content_dvd_step (transpose g) 0 2 2)
  have splits : d*e ∣ spread g 1 2 * spread (transpose g) 1 2 := by
    rw [mul_comm d e]
    exact mul_dvd_mul v h
  change D ∣ minor g
  rw [corner_minor]
  exact dvd_sub ((Int.gcd_dvd_right (d*e) (spread g 0 2)).mul_left _)
    ((Int.gcd_dvd_left (d*e) (spread g 0 2)).trans splits)

theorem ninth_minor_change (g : Grid ℤ) (z : ℤ) :
    minor (fun i j => if i=2 ∧ j=2 then z else g i j) =
      minor g - m g 0 0*(z-g 2 2) := by
  simp +decide only [minor,m,show (0 : Fin 2).castSucc=0 from rfl,
    show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
    show (1 : Fin 2).succ=2 from rfl,if_false,if_true]
  ring

#print axioms reduced_gap
#print axioms square_pair_height
#print axioms gate_height
#print axioms failed_gate
#print axioms curvature_floor
#print axioms two_outer_failures
#print axioms corner_minor
#print axioms outer_minor_credit
#print axioms ninth_minor_change

end OMA.SemiMagicCubes.WholeSquarePellAdaptiveSpreads
