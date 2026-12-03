import WholeSquareMixedMinor
import AxialGapSearch
import CubeRectangle

/-! The mixed order-(2,2) divided difference with primitive gap weights. -/
namespace OMA.SemiMagicCubes.WholeSquareTensorCurvature

open ResearchClaims RootDeterminantUpper WholeSquareMixedMinor Set

def weighted {R : Type} [CommRing R] (g : Grid R) (a b c d : R) : R :=
  b*d*m g 0 0 - a*d*m g 0 1 - b*c*m g 1 0 + a*c*m g 1 1

private theorem clear_dd2 (f : ℝ → ℝ) {x y z : ℝ} (xy : x < y) (yz : y < z) :
    (y-x)*(z-y)*(z-x)*dd2 f x y z =
      (z-y)*(f x-f y)+(y-x)*(f z-f y) := by
  unfold dd2 dd1
  field_simp [(sub_pos.mpr xy).ne', (sub_pos.mpr yz).ne', (sub_pos.mpr (xy.trans yz)).ne']
  ring

private theorem newton_identity (A B : Fin 3 → ℝ) (ha : StrictMono A) (hb : StrictMono B) :
    weighted (fun i j => Φ 0 (A i+B j)) (B 1-B 0) (B 2-B 1) (A 1-A 0) (A 2-A 1) =
      -(delta A*delta B)*E A B 2 2 := by
  let f := RootDeterminantUpper.inner 2 0 B
  have ra := clear_dd2 f
    (ha (show (0:Fin 3)<1 by decide)) (ha (show (1:Fin 3)<2 by decide))
  change delta A * E A B 2 2 = (A 2-A 1)*(f (A 0)-f (A 1))+(A 1-A 0)*(f (A 2)-f (A 1)) at ra
  have cb (i : Fin 3) := clear_dd2 (fun v => Φ 0 (A i+v))
    (hb (show (0:Fin 3)<1 by decide)) (hb (show (1:Fin 3)<2 by decide))
  change ∀ i, delta B * f (A i) =
    (B 2-B 1)*(Φ 0 (A i+B 0)-Φ 0 (A i+B 1))+
    (B 1-B 0)*(Φ 0 (A i+B 2)-Φ 0 (A i+B 1)) at cb
  rw [show -(delta A*delta B)*E A B 2 2= -(delta B*(delta A*E A B 2 2)) by ring,ra]
  simp only [weighted,m,
    show (0 : Fin 2).castSucc=0 from rfl,show (1 : Fin 2).castSucc=1 from rfl,
    show (0 : Fin 2).succ=1 from rfl,show (1 : Fin 2).succ=2 from rfl]
  linear_combination (A 2-A 1)*(cb 0-cb 1)+(A 1-A 0)*(cb 2-cb 1)

private theorem entry22_bounds {A B : Fin 3 → ℝ} (ha : StrictMono A) (hb : StrictMono B)
    (hp : 0 < A 0+B 0) {lo hi : ℝ}
    (bounds : ∀ s ∈ Icc (A 0+B 0) (A 2+B 2), lo ≤ Φ 4 s ∧ Φ 4 s ≤ hi) :
    lo/2/2 ≤ E A B 2 2 ∧ E A B 2 2 ≤ hi/2/2 := by
  have ha01 := ha (show (0:Fin 3)<1 by decide)
  have ha12 := ha (show (1:Fin 3)<2 by decide)
  have hb01 := hb (show (0:Fin 3)<1 by decide)
  have hb12 := hb (show (1:Fin 3)<2 by decide)
  have ineq := dd2_bounds (h := RootDeterminantUpper.inner 2 0 B)
    (h' := RootDeterminantUpper.inner 2 1 B) (h'' := RootDeterminantUpper.inner 2 2 B)
    (lo := lo/2) (hi := hi/2) ha01 ha12
    (fun u hu => hasDerivAt_inner 2 0 B (posu hb01 hb12 hp u hu))
    (fun u hu => hasDerivAt_inner 2 1 B (posu hb01 hb12 hp u hu))
    (fun u hu => by
      have inside := inner_bounds 2 2 hb01 hb12 (posu hb01 hb12 hp u hu 0) (lo := lo) (hi := hi)
        (fun v hv => bounds (u+v) ⟨add_le_add hu.1 hv.1,add_le_add hu.2 hv.2⟩)
      exact inside)
  exact ineq

/-- Two-sided bounds for the same signed combination of all four rectangles.
The four weights are the adjacent gaps divided by the two positive contents. -/
theorem real_bounds {g : Grid ℝ} (hg : SortedRootGrid g) {s t a b c d : ℝ}
    (sp : 0 < s) (tp : 0 < t)
    (ea : g 0 1^3-g 0 0^3=s*a) (eb : g 0 2^3-g 0 1^3=s*b)
    (ec : g 1 0^3-g 0 0^3=t*c) (ed : g 2 0^3-g 1 0^3=t*d) :
    0 < weighted g a b c d ∧
      20*sixGaps g ≤ 81*s*t*(g 2 2)^11*weighted g a b c d ∧
      81*s*t*(g 0 0)^11*weighted g a b c d ≤ 20*sixGaps g := by
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3-g 0 0^3
  let D := sixGaps g
  let J := weighted g a b c d
  let u := g 0 0
  let Z := g 2 2
  have up : 0<u := hg.2.1 0 0
  have zp : 0<Z := hg.2.1 2 2
  have cube : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have ha : StrictMono A := fun _ _ h => cube (hg.2.2.2.1 0 h)
  have hb : StrictMono B := fun _ _ h => sub_lt_sub_right (cube (hg.2.2.1 0 h)) _
  have coord (i j : Fin 3) : A i+B j = g i j^3 := by
    dsimp [A,B]; linarith only [hg.2.2.2.2 i j]
  have h0 : 0 < A 0+B 0 := (coord 0 0) ▸ pow_pos up 3
  have eq : g = fun i j => Φ 0 (A i+B j) := by
    funext i j; rw [coord, cube_root_eq (hg.2.1 i j)]
  have ds : delta A*delta B = D := by unfold D sixGaps delta; dsimp [A,B]; ring
  have dp : 0 < D := by
    rw [← ds]
    have pos (X : Fin 3 → ℝ) (hX : StrictMono X) : 0 < delta X := by
      unfold delta
      exact mul_pos (mul_pos (sub_pos.mpr (hX (by decide))) (sub_pos.mpr (hX (by decide))))
        (sub_pos.mpr (hX (by decide)))
    exact mul_pos (pos A ha) (pos B hb)
  have i1 : B 1-B 0=s*a := by dsimp [B]; linarith only [ea]
  have i2 : B 2-B 1=s*b := by dsimp [B]; linarith only [eb]
  have i3 : A 1-A 0=t*c := ec
  have i4 : A 2-A 1=t*d := ed
  have id : s*t*J = -(D*E A B 2 2) := by
    have h := newton_identity A B ha hb
    rw [← eq, i1,i2,i3,i4,ds] at h
    calc
      _ = weighted g (s*a) (s*b) (t*c) (t*d) := by dsimp [J,weighted]; ring
      _ = _ := by simpa only [neg_mul] using h
  have limits : ∀ x ∈ Icc (A 0+B 0) (A 2+B 2),
      -(80/81)*(u^11)⁻¹ ≤ Φ 4 x ∧ Φ 4 x ≤ -(80/81)*(Z^11)⁻¹ := by
    intro x hx
    have xp := h0.trans_le hx.1
    have lo := (Φ_scale h0 hx.1 3).2
    have hi := (Φ_scale xp hx.2 3).2
    rw [coord 0 0, cube_rpow up 3] at lo
    rw [coord 2 2, cube_rpow zp 3] at hi
    change x ^ ((1:ℝ)/3-(4:ℕ)) ≤ (u^11)⁻¹ at lo
    rw [Φ, P_values.2.2.2]
    rw [show (-(80/81):ℝ) = -80/81 by norm_num]
    have n : (-80/81:ℝ) ≤ 0 := by norm_num
    exact ⟨mul_le_mul_of_nonpos_left lo n,mul_le_mul_of_nonpos_left hi n⟩
  have ebnd := entry22_bounds ha hb h0 limits
  have low : (20/81)*(Z^11)⁻¹*D ≤ s*t*J := by
    rw [id,show -(D*E A B 2 2)=(-E A B 2 2)*D by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [ebnd.2]) dp.le
  have high : s*t*J ≤ (20/81)*(u^11)⁻¹*D := by
    rw [id,show -(D*E A B 2 2)=(-E A B 2 2)*D by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [ebnd.1]) dp.le
  have jp : 0 < J := pos_of_mul_pos_right ((by positivity :
    0 < (20/81:ℝ)*(Z^11)⁻¹*D).trans_le low) (by positivity)
  refine ⟨jp,?_,?_⟩
  · change 20*D ≤ 81*s*t*Z^11*J
    calc
      _ = (81*Z^11)*((20/81)*(Z^11)⁻¹*D) := by field_simp [zp.ne']
      _ ≤ (81*Z^11)*(s*t*J) := mul_le_mul_of_nonneg_left low (by positivity)
      _ = _ := by ring
  · change 81*s*t*u^11*J ≤ 20*D
    calc
      _ = (81*u^11)*(s*t*J) := by ring
      _ ≤ (81*u^11)*((20/81)*(u^11)⁻¹*D) := mul_le_mul_of_nonneg_left high (by positivity)
      _ = _ := by field_simp [up.ne']

private theorem sorted_cast {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp only; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp only; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp only; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp only; exact_mod_cast hg.2.2.2.2 i j

/-- The signed weighted difference is a positive multiple of six. -/
theorem integer_floor {g : Grid ℤ} (hg : SortedRootGrid g) {s t a b c d : ℤ}
    (sp : 0 < s) (tp : 0 < t)
    (ea : g 0 1^3-g 0 0^3=s*a) (eb : g 0 2^3-g 0 1^3=s*b)
    (ec : g 1 0^3-g 0 0^3=t*c) (ed : g 2 0^3-g 1 0^3=t*d) :
    6 ≤ weighted g a b c d ∧ 243*s*t*(g 0 0)^11 ≤ 10*sixGaps g := by
  have h := real_bounds (sorted_cast hg) (s := (s:ℝ)) (t := (t:ℝ))
    (a := (a:ℝ)) (b := (b:ℝ)) (c := (c:ℝ)) (d := (d:ℝ))
    (by exact_mod_cast sp) (by exact_mod_cast tp)
    (by exact_mod_cast ea) (by exact_mod_cast eb)
    (by exact_mod_cast ec) (by exact_mod_cast ed)
  unfold weighted m sixGaps delta at h
  dsimp only at h
  have jp : 0 < weighted g a b c d := by
    unfold weighted m
    exact_mod_cast h.1
  have md (i j : Fin 2) : (6:ℤ) ∣ m g i j := by
    exact six_dvd_mixed_difference _ _ _ _
      ((AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ).trans (add_comm _ _))
  have dvd : (6:ℤ) ∣ weighted g a b c d :=
    dvd_add (dvd_sub (dvd_sub (dvd_mul_of_dvd_right (md 0 0) _)
      (dvd_mul_of_dvd_right (md 0 1) _)) (dvd_mul_of_dvd_right (md 1 0) _))
      (dvd_mul_of_dvd_right (md 1 1) _)
  have j6 := Int.le_of_dvd jp dvd
  have ub : 81*s*t*(g 0 0)^11*weighted g a b c d ≤ 20*sixGaps g := by
    unfold weighted m sixGaps delta
    exact_mod_cast h.2.2
  refine ⟨j6,?_⟩
  have xp : 0 < g 0 0 := hg.2.1 0 0
  have m := mul_le_mul_of_nonneg_left j6 (show 0 ≤ 81*s*t*(g 0 0)^11 by positivity)
  linarith only [m.trans ub]

#print axioms real_bounds
#print axioms integer_floor

end OMA.SemiMagicCubes.WholeSquareTensorCurvature
