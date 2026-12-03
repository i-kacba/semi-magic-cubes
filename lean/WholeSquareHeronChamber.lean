import WholeSquareHeronCoupling

/-! A boxed real profile detects all Heron discriminants simultaneously. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronCoupling

open ResearchClaims WholeSquareWideEndpoint

private def readings {R : Type} [CommRing R] (g : Grid R) (j l p : I)
    (e : R) : Fin 5 → R :=
  ![g 0 l-g 0 j+e,g 1 l-g 1 j+e,g 2 l-g 2 j+e,g 2 p-g 1 p+e,g 1 p-g 0 p+e]

private def cords {R : Type*} [CommRing R] (x : Fin 5 → R) : Fin 3 → R :=
  ![x 3^2*(x 1*x 2)^3,(x 3+x 4)^2*(x 0*x 2)^3,x 4^2*(x 0*x 1)^3]

private def decision {R : Type*} [CommRing R] [LinearOrder R] (l h : Fin 3 → R) : Prop :=
  let L := l 2-h 0-h 1
  let U := h 2-l 0-l 1
  (max |L| |U|)^2+1 ≤ 4*l 0*l 1

private instance {R : Type*} [CommRing R] [LinearOrder R] (l h : Fin 3 → R) :
    Decidable (decision l h) := by unfold decision; infer_instance

private theorem cords_mono {l x : Fin 5 → ℝ} (l0 : ∀ i, 0 ≤ l i) (lx : ∀ i, l i ≤ x i) :
    ∀ i, cords l i ≤ cords x i := by
  have hl0 := l0 0
  have hl1 := l0 1
  have hl2 := l0 2
  have hl3 := l0 3
  have hl4 := l0 4
  intro i
  fin_cases i <;> simp [cords,Matrix.cons_val_two] <;> gcongr <;>
    first | exact lx _ | exact (l0 _).trans (lx _)

private theorem cords_nonneg {l : Fin 5 → ℝ} (l0 : ∀ i, 0 ≤ l i) :
    ∀ i, 0 ≤ cords l i := by
  intro i
  fin_cases i <;> simp [cords,Matrix.cons_val_two] <;>
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg (l0 _) (l0 _)) _)

private theorem boxed_heron {l x h : Fin 3 → ℝ} (l0 : ∀ i, 0 ≤ l i)
    (lx : ∀ i, l i ≤ x i) (xh : ∀ i, x i ≤ h i) (dc : decision l h) :
    WholeSquareCriticalHeronNonzero.heron (x 0) (x 1) (x 2) ≤ -1 := by
  let L := l 2-h 0-h 1
  let U := h 2-l 0-l 1
  let Y := x 2-x 0-x 1
  have lo : L ≤ Y := by dsimp [L,Y]; linarith only [lx 2,xh 0,xh 1]
  have hi : Y ≤ U := by dsimp [U,Y]; linarith only [xh 2,lx 0,lx 1]
  have low := mul_le_mul (lx 0) (lx 1) (l0 1) ((l0 0).trans (lx 0))
  change (max |L| |U|)^2+1 ≤ 4*l 0*l 1 at dc
  change Y^2-4*x 0*x 1 ≤ -1
  have s : |Y| ≤ max |L| |U| := abs_le.mpr ⟨
    (neg_le_neg (le_max_left |L| |U|)).trans ((neg_abs_le L).trans lo),
    hi.trans ((le_abs_self U).trans (le_max_right |L| |U|))⟩
  have q := pow_le_pow_left₀ (abs_nonneg Y) s 2
  rw [sq_abs] at q
  linarith only [q,dc,low]

private def certificate (f : Grid ℤ) (j l p : I) : Prop :=
  (∀ i, 0 ≤ readings f j l p (-1) i) ∧
  decision (cords (readings f j l p (-1))) (cords (readings f j l p 1))

private instance (f : Grid ℤ) (j l p : I) : Decidable (certificate f j l p) := by
  unfold certificate
  infer_instance

set_option maxHeartbeats 600000 in
private theorem boxed_axis {g : Grid ℝ} {f : Grid ℤ} {j l p : I}
    (b : ∀ i j, (f i j:ℝ) ≤ g i j ∧ g i j ≤ (f i j:ℝ)+1)
    (c : certificate f j l p) : axisDisc g j l p ≤ -1 := by
  let F : Grid ℝ := fun i j => f i j
  let a := readings F j l p ((-1:ℤ):ℝ)
  let d := readings F j l p ((1:ℤ):ℝ)
  let y := readings g j l p 0
  have ca (e : ℤ) (i : Fin 5) : readings F j l p (e:ℝ) i = ((readings f j l p e i:ℤ):ℝ) := by
    fin_cases i <;> simp [F,readings,Matrix.cons_val_two]
  have cb (e : ℤ) (i : I) :
      cords (readings F j l p (e:ℝ)) i = ((cords (readings f j l p e) i:ℤ):ℝ) := by
    fin_cases i <;> simp [cords,ca,Matrix.cons_val_two]
  have a0 : ∀ i, 0 ≤ a i := by
    intro i
    change 0 ≤ readings F j l p ((-1:ℤ):ℝ) i
    rw [ca]
    exact_mod_cast c.1 i
  have bound : ∀ i, a i ≤ y i ∧ y i ≤ d i := by
    intro i
    fin_cases i <;> simp [a,y,d,readings,F,Matrix.cons_val_two] <;> constructor <;>
      linarith only [(b 0 l).1,(b 0 l).2,(b 0 j).1,(b 0 j).2,(b 1 l).1,(b 1 l).2,
        (b 1 j).1,(b 1 j).2,(b 2 l).1,(b 2 l).2,(b 2 j).1,(b 2 j).2,
        (b 2 p).1,(b 2 p).2,(b 1 p).1,(b 1 p).2,(b 0 p).1,(b 0 p).2]
  have dc : decision (cords a) (cords d) := by
    have cert := c.2
    change decision (cords (readings F j l p ((-1:ℤ):ℝ))) (cords (readings F j l p ((1:ℤ):ℝ)))
    unfold decision at cert ⊢
    simp only [cb]
    exact_mod_cast cert
  have z := boxed_heron (cords_nonneg a0) (cords_mono a0 (fun i => (bound i).1))
    (cords_mono (fun i => (a0 i).trans (bound i).1) (fun i => (bound i).2)) dc
  simpa [axisDisc,disc,y,cords,readings,Matrix.cons_val_two] using z

private noncomputable def sample : Profile := ![7/64,11/64,17/64,13/64]
private def cubeTable : Grid ℤ := ![![7,20,36],![18,31,47],![35,48,64]]
private def floorTable : Grid ℤ := ![![478232795,678604404,825481812],![655185348,785345163,902206520],
  ![817766577,908560296,1000000000]]
private def denom : ℤ := 1000000000

private theorem sample_table (i j : I) : cubeValue sample i j = (cubeTable i j:ℝ)/64 := by
  have p0 : sample 0 = (7:ℝ)/64 := rfl
  have p1 : sample 1 = (11:ℝ)/64 := rfl
  have p2 : sample 2 = (17:ℝ)/64 := rfl
  have p3 : sample 3 = (13:ℝ)/64 := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [cubeValue,rowOffset,colOffset,lastGap,p0,p1,p2,p3,cubeTable,Matrix.cons_val_two]

private theorem sample_chamber : sample ∈ chamber := by
  have p0 : sample 0 = (7:ℝ)/64 := rfl
  have p1 : sample 1 = (11:ℝ)/64 := rfl
  have p2 : sample 2 = (17:ℝ)/64 := rfl
  have p3 : sample 3 = (13:ℝ)/64 := rfl
  refine ⟨by rw [p0]; norm_num, by rw [p0]; norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [gaps,lastGap,p0,p1,p2,p3,Matrix.cons_val_two]
  · have tab : Function.Injective2 cubeTable := by unfold Function.Injective2; decide +kernel
    intro i j k l h
    apply tab
    rw [sample_table,sample_table] at h
    have e : (cubeTable i k:ℝ) = (cubeTable j l:ℝ) := by linarith only [h]
    exact_mod_cast e

private theorem floor_bounds (i j : I) :
    (floorTable i j:ℝ) ≤ realGrid sample denom i j ∧
      realGrid sample denom i j ≤ (floorTable i j:ℝ)+1 := by
  have b : ∀ i j : I, 64*floorTable i j^3 ≤ denom^3*cubeTable i j ∧
      denom^3*cubeTable i j ≤ 64*(floorTable i j+1)^3 := by decide +kernel
  obtain ⟨a,c⟩ := b i j
  have a' : 64*(floorTable i j:ℝ)^3 ≤ (denom:ℝ)^3*(cubeTable i j:ℝ) := by exact_mod_cast a
  have c' : (denom:ℝ)^3*(cubeTable i j:ℝ) ≤ 64*((floorTable i j:ℝ)+1)^3 := by exact_mod_cast c
  have mono : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  constructor <;> apply mono.le_iff_le.mp <;>
    rw [realGrid_cube sample_chamber, sample_table] <;> linarith only [a',c']

private theorem sample_signs (j l p : I) (jl : j < l) :
    axisDisc (realGrid sample denom) j l p ≤ -1 ∧
    axisDisc (fun i j => realGrid sample denom j i) j l p ≤ -1 := by
  have a : ∀ j l p : I, j < l → certificate floorTable j l p := by decide +kernel
  have b : ∀ j l p : I, j < l → certificate (fun i j => floorTable j i) j l p := by decide +kernel
  exact ⟨boxed_axis floor_bounds (a j l p jl), boxed_axis (fun i j => floor_bounds j i) (b j l p jl)⟩

private theorem sample_gaps (j l : I) (jl : j < l) :
    (11:ℝ)/64 ≤ cubeValue sample 0 l-cubeValue sample 0 j ∧
    (11:ℝ)/64 ≤ cubeValue sample l 0-cubeValue sample j 0 := by
  have a : ∀ j l : I, j < l → (11:ℤ) ≤ cubeTable 0 l-cubeTable 0 j ∧
      (11:ℤ) ≤ cubeTable l 0-cubeTable j 0 := by decide +kernel
  obtain ⟨h,v⟩ := a j l jl
  have h' : (11:ℝ) ≤ (cubeTable 0 l:ℝ)-(cubeTable 0 j:ℝ) := by exact_mod_cast h
  have v' : (11:ℝ) ≤ (cubeTable l 0:ℝ)-(cubeTable j 0:ℝ) := by exact_mod_cast v
  constructor <;> rw [sample_table,sample_table] <;> linarith only [h',v']

/-- A fixed real cube shape gives large gaps and the same strictly negative
    sign in every chart, at every height. The lower power of each absolute
    discriminant is its full homogeneous degree. -/
theorem wide_all_negative {Z : ℝ} (Zp : 0 < Z) :
    ∃ g : Grid ℝ, SortedRootGrid g ∧ g 2 2 = Z ∧ 2*g 0 0 < Z ∧
      ∀ j l p : I, j < l →
        (11:ℝ)/64*Z^3 ≤ g 0 l^3-g 0 j^3 ∧ (11:ℝ)/64*Z^3 ≤ g l 0^3-g j 0^3 ∧
        axisDisc g j l p ≤ -(Z/(1000000000:ℝ))^16 ∧
        axisDisc (fun i j => g j i) j l p ≤ -(Z/(1000000000:ℝ))^16 := by
  let g := realGrid sample Z
  let m := realGrid sample denom
  let d : ℝ := denom
  have dp : 0 < d := by norm_num [d,denom]
  have cg (i j : I) : g i j = (Z/d)*m i j := by
    change Z * _ = (Z/d)*(d*_)
    rw [← mul_assoc,div_mul_cancel₀ _ dp.ne']
  refine ⟨g,realGrid_sorted sample_chamber Zp,realGrid_top sample_chamber,?_,?_⟩
  · have mono : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
    apply mono.lt_iff_lt.mp
    change (2*g 0 0)^3 < Z^3
    rw [mul_pow,realGrid_cube sample_chamber,sample_table]
    have cp : 0 < Z^3 := pow_pos Zp 3
    norm_num [cubeTable] at ⊢
    linarith only [cp]
  · intro j l p jl
    obtain ⟨h,v⟩ := sample_gaps j l jl
    have z := sample_signs j l p jl
    refine ⟨?_,?_,?_,?_⟩
    · change _ ≤ (realGrid sample Z 0 l)^3-(realGrid sample Z 0 j)^3
      rw [realGrid_cube sample_chamber,realGrid_cube sample_chamber,←mul_sub,mul_comm (Z^3)]
      exact mul_le_mul_of_nonneg_right h (pow_nonneg Zp.le _)
    · change _ ≤ (realGrid sample Z l 0)^3-(realGrid sample Z j 0)^3
      rw [realGrid_cube sample_chamber,realGrid_cube sample_chamber,←mul_sub,mul_comm (Z^3)]
      exact mul_le_mul_of_nonneg_right v (pow_nonneg Zp.le _)
    · rw [show g=(fun i j => (Z/d)*m i j) from funext (fun i => funext (cg i)),axis_scale]
      simpa [mul_neg,m,d,denom] using
        mul_le_mul_of_nonneg_left z.1 (by positivity : 0 ≤ (Z/d)^16)
    · rw [show (fun i j => g j i)=(fun i j => (Z/d)*m j i) from
        funext (fun i => funext (fun j => cg j i))]
      rw [axis_scale (fun i j => m j i)]
      simpa [mul_neg,m,d,denom] using
        mul_le_mul_of_nonneg_left z.2 (by positivity : 0 ≤ (Z/d)^16)

#print axioms wide_all_negative
end OMA.SemiMagicCubes.WholeSquareHeronCoupling
