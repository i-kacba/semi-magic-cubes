import ShapeTranslate

/-! Four pairs of oriented rectangle product tests at a common rational base. -/

namespace OMA.SemiMagicCubes.FourRectangles

open ShapeTranslate RectangleQuotient

def Cube (q : ℚ) : Prop := ∃ r : ℚ, r^3 = q

private theorem mul_cube {x y : ℚ} (h : Cube x) (k : Cube y) : Cube (x*y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := k
  exact ⟨r*s, mul_pow ..⟩

private theorem div_cube {x y : ℚ} (h : Cube x) (k : Cube y) : Cube (x/y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := k
  exact ⟨r/s, div_pow ..⟩

private theorem cube_of_square {x : ℚ} (hx : 0 < x) (h : Cube (x^2)) : Cube x := by
  obtain ⟨r, hr⟩ := h
  refine ⟨x/r, ?_⟩
  rw [div_pow,hr]
  field_simp

private theorem pair_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    Cube (x*y) ∧ Cube (x/y) ↔ Cube x ∧ Cube y := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · apply cube_of_square hx
      convert mul_cube h k using 1
      field_simp
    · apply cube_of_square hy
      convert div_cube h k using 1
      field_simp
  · rintro ⟨h,k⟩
    exact ⟨mul_cube h k, div_cube h k⟩

abbrev Grid := Fin 3 → Fin 3 → ℚ

/-- Root-product ratios, first across the rows, then across the columns. -/
def Both (a b c d : ℚ) : Prop := Cube (a*b/(c*d)) ∧ Cube (a*c/(b*d))

theorem diagonal_iff {a b c d : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Both a b c d ↔ Cube (a/d) ∧ Cube (b/c) := by
  unfold Both
  rw [← pair_iff (div_pos ha hd) (div_pos hb hc)]
  have e : a*b/(c*d) = (a/d)*(b/c) := by field_simp
  have f : a*c/(b*d) = (a/d)/(b/c) := by field_simp
  rw [e,f]

def face (g : Grid) (i k j l : Fin 3) : Prop := Both (g i j) (g i l) (g k j) (g k l)

def FourFaces (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop) : Prop :=
  F 0 1 0 1 ∧ F 0 1 0 2 ∧ F 0 2 0 1 ∧ F 0 2 1 2

def Four (g : Grid) : Prop := FourFaces (face g)

private theorem flip {a b : ℚ} (h : Cube (a/b)) : Cube (b/a) := by
  obtain ⟨r,e⟩ := h
  exact ⟨r⁻¹, by rw [inv_pow,e,inv_div]⟩

private theorem join {a b c : ℚ} (hb : 0 < b) (h : Cube (a/b)) (k : Cube (b/c)) :
    Cube (a/c) := by
  convert mul_cube h k using 1
  field_simp

/-- The eight diagonals of the four specified rectangles form a tree on the nine cells. -/
theorem four_iff {g : Grid} (pos : ∀ i j, 0 < g i j) :
    Four g ↔ ∀ i j, Cube (g i j/g 0 0) := by
  have diag (i k j l : Fin 3) : face g i k j l ↔
      Cube (g i j/g k l) ∧ Cube (g i l/g k j) :=
    diagonal_iff (pos _ _) (pos _ _) (pos _ _) (pos _ _)
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    obtain ⟨a,b⟩ := (diag ..).mp h₁
    obtain ⟨c,d⟩ := (diag ..).mp h₂
    obtain ⟨e,f⟩ := (diag ..).mp h₃
    obtain ⟨h,k⟩ := (diag ..).mp h₄
    have q₀₂ := join (pos _ _) k (flip e)
    have q₁₀ := join (pos _ _) (flip d) q₀₂
    have q₀₁ := join (pos _ _) b q₁₀
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp [(pos 0 0).ne']⟩
    · exact q₀₁
    · exact q₀₂
    · exact q₁₀
    · exact flip a
    · exact flip c
    · exact join (pos _ _) (flip f) q₀₁
    · exact flip e
    · exact join (pos _ _) (flip h) q₀₁
  · intro h
    have all (i k j l : Fin 3) : Cube (g i j/g k l) :=
      join (pos 0 0) (h i j) (flip (h k l))
    have anyFace (i k j l : Fin 3) : face g i k j l := (diag ..).mpr ⟨all .., all ..⟩
    exact ⟨anyFace .., anyFace .., anyFace .., anyFace ..⟩

/-- Exact positive rational realization criterion for the offsets at arbitrary common scale. -/
theorem realizable_four_iff {d : Grid} (zero : d 0 0 = 0) (nonneg : ∀ i j, 0 ≤ d i j) :
    Realizable (Set.range (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2)) ↔
      ∃ T : ℚ, 0 < T ∧ Four (fun i j => T+d i j) := by
  have h0 : 0 ∈ Set.range (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2) := ⟨(0,0),zero⟩
  rw [realizable_iff h0]
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,(four_iff (g := fun i j => T+d i j)
      (fun i j => add_pos_of_pos_of_nonneg hT (nonneg i j))).mpr ?_⟩
    intro i j
    obtain ⟨y,_,ey⟩ := h _ ⟨(i,j),rfl⟩
    exact ⟨y,by simpa only [zero,add_zero] using ey⟩
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,?_⟩
    rintro q ⟨⟨i,j⟩,rfl⟩
    obtain ⟨y,ey⟩ := (four_iff (g := fun i j => T+d i j)
      (fun i j => add_pos_of_pos_of_nonneg hT (nonneg i j))).mp h i j
    simp only [zero,add_zero] at ey
    refine ⟨y,?_,ey⟩
    apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [ey,zero_pow (by decide : 3 ≠ 0)]
    exact div_pos (add_pos_of_pos_of_nonneg hT (nonneg i j)) hT

/-- The point on the elliptic curve in a chosen orientation must recover this corner t. -/
def PointAt (m n t : ℚ) : Prop :=
  ∃ x y : ℚ, 0 < x ∧ y^2 = x^3+(3*n*x+4*n*m^2)^2 ∧ CompatibleBase m n x t

theorem point_at_iff {m n t : ℚ} (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) :
    PointAt m n t ↔ Cube (t*(t+n)/((t+m)*(t+m+n))) := by
  have hp : 0 < (t+m)*(t+m+n) := by positivity
  constructor
  · rintro ⟨_,_,_,_,_,r,_,_,_,eq⟩
    exact ⟨r,(eq_div_iff hp.ne').mpr (by linarith only [eq])⟩
  · rintro ⟨r,er⟩
    have eq := (eq_div_iff hp.ne').mp er
    have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
    have hr : 0 < r := mono.lt_iff_lt.mp (by rw [er]; norm_num; positivity)
    have hr1 : r < 1 := mono.lt_iff_lt.mp (by
      rw [er,one_pow]
      apply (div_lt_one hp).mpr
      nlinarith only [mul_pos hm (show 0 < 2*t+m+n by positivity)])
    have hmark : IsMark m n r := by
      apply from_products (t := t/n) hm hn hr hr1
      field_simp
      linear_combination eq
    obtain ⟨_,_,y,ey⟩ := hmark
    exact ⟨abscissa m r,y,div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1.ne)),
      ey,ht,r,hr,hr1,rfl,by linarith only [eq]⟩

def BothPoints (u v : Fin 3 → ℚ) (T : ℚ) (i k j l : Fin 3) : Prop :=
  let t := T+(u i+v j)
  let m := u k-u i
  let n := v l-v j
  PointAt m n t ∧ PointAt n m t

/-- Four named rectangles, with two elliptic points at their prescribed bases
each, are equivalent to realization of the entire positive rational shape. -/
theorem eight_points_iff {u v : Fin 3 → ℚ} (hu : StrictMono u) (hv : StrictMono v)
    (u0 : u 0 = 0) (v0 : v 0 = 0) :
    Realizable (Set.range (fun ij : Fin 3 × Fin 3 => u ij.1 + v ij.2)) ↔
      ∃ T : ℚ, 0 < T ∧ FourFaces (BothPoints u v T) := by
  have pos (i j : Fin 3) : 0 ≤ u i+v j := by
    have a := hu.monotone (Fin.zero_le i)
    have b := hv.monotone (Fin.zero_le j)
    linarith only [a,b,u0,v0]
  rw [realizable_four_iff (d := fun i j => u i+v j) (by simp [u0,v0]) pos]
  apply exists_congr
  intro T
  apply and_congr_right
  intro hT
  have E (i k j l : Fin 3) (hik : i < k) (hjl : j < l) :
      face (fun i j => T+(u i+v j)) i k j l ↔ BothPoints u v T i k j l := by
    have hm := sub_pos.mpr (hu hik)
    have hn := sub_pos.mpr (hv hjl)
    have ht := add_pos_of_pos_of_nonneg hT (pos i j)
    dsimp only [face,Both,BothPoints]
    rw [point_at_iff hm hn ht,point_at_iff hn hm ht]
    rw [show T+(u i+v j)+(u k-u i)+(v l-v j) = T+(u k+v l) by ring,
      show T+(u i+v j)+(v l-v j)+(u k-u i) = T+(u k+v l) by ring,
      show T+(u i+v j)+(v l-v j) = T+(u i+v l) by ring,
      show T+(u i+v j)+(u k-u i) = T+(u k+v j) by ring]
  unfold Four FourFaces
  rw [E 0 1 0 1 (by decide) (by decide),E 0 1 0 2 (by decide) (by decide),
    E 0 2 0 1 (by decide) (by decide),E 0 2 1 2 (by decide) (by decide)]

#print axioms point_at_iff
#print axioms eight_points_iff
#print axioms diagonal_iff
#print axioms four_iff
#print axioms realizable_four_iff

end OMA.SemiMagicCubes.FourRectangles
