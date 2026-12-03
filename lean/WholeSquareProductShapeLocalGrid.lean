import WholeSquareProductShapeLocalSample

/-! At the rational scales used for the finite local test, all nine actual
reconstructed values are positive and pairwise distinct, and are local cubes. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape.Local.Sample

def rows (h : ℚ) : Fin 3 → ℚ := ![1,1/(1-k/h),1/(1-1/h)]
def offsets (h : ℚ) : Fin 3 → ℚ := ![0,1/(1-h*v)-1,1/(1-h*w)-1]
def value (h : ℚ) (i j : Fin 3) : ℚ := rows h i+offsets h j

theorem rectangles (h : ℚ) (i j : Fin 3) :
    value h i j+value h 0 0=value h i 0+value h 0 j := by unfold value; ring

private theorem separated (b c L M : ℚ) (b₁ : 1<b) (b₂ : b<730) (c₁ : 1000000<c)
    (l₁ : 998<L) (l₂ : L<1002) (m₁ : 10000<M) (m₂ : M<30000) :
    let G (i j : Fin 3) := ![1,b,c] i+![0,L,M] j
    (∀ i j, 0<G i j) ∧ Function.Injective2 G := by
  dsimp only
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num <;> linarith
  · intro i k j l e
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      norm_num at e ⊢ <;> linarith

theorem positive_distinct {t : ℚ} (tp : 0<t) (small : t<1/100) (range : InRange v w (scale t)) :
    (∀ i j, 0<value (scale t) i j) ∧ Function.Injective2 (value (scale t)) := by
  let h := scale t
  change InRange v w h at range
  have hh := range.1
  have hp : 0<h := by linarith
  have ts : t^3<(1/100:ℚ)^3 := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) small
  have cap : h<1000000/999999 := by
    calc 1/(1-t^3) < 1/(1-(1/100:ℚ)^3) := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      _ = _ := by norm_num
  have kp := ordered.1
  have ku := ordered.2.1
  have vp := ordered.2.2.1
  have wp := vp.trans ordered.2.2.2.1
  have kh := div_lt_self kp hh
  have bd : 0<1-k/h := by linarith
  have vd : 0<1-h*v := sub_pos.mpr ((lt_div_iff₀ vp).mp (lt_min_iff.mp range.2).1)
  have wd : 0<1-h*w := sub_pos.mpr ((lt_div_iff₀ wp).mp (lt_min_iff.mp range.2).2)
  apply separated (1/(1-k/h)) (1/(1-1/h)) (1/(1-h*v)-1) (1/(1-h*w)-1)
  · exact (one_lt_div bd).mpr (sub_lt_self _ (div_pos kp hp))
  · apply (div_lt_iff₀ bd).mpr
    have e : k=728/729 := by norm_num [k]
    rw [e] at kh ⊢
    linarith
  · rw [show 1-1/h=t^3 by simp [h,scale],lt_div_iff₀ (pow_pos tp 3)]
    norm_num at ts
    linarith
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ vd]
    norm_num [v]; linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ vd]
    norm_num [v]; linarith
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ wd]
    norm_num [w]; linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ wd]
    norm_num [w]; linarith

private theorem local_cell {p : ℕ} [Fact p.Prime] {a b : ℚ} (an : 1-a≠0) (bn : 1-b≠0)
    (ca : Cube p (1-a)) (cb : Cube p (1-b)) (cc : Cube p (1-a*b)) :
    Cube p (1/(1-a)+(1/(1-b)-1)) := by
  obtain ⟨x,xe⟩ := ca
  obtain ⟨y,ye⟩ := cb
  obtain ⟨z,ze⟩ := cc
  have eq : (1-a*b)/((1-a)*(1-b))=1/(1-a)+(1/(1-b)-1) := by
    field_simp [an,bn]; ring
  exact ⟨z/(x*y),by rw [div_pow,mul_pow,ze,xe,ye,←Rat.cast_mul,←Rat.cast_div,eq]⟩

private theorem from_rat {p : ℕ} [Fact p.Prime] {q : ℚ} (c : CubeProgressions.CubeValue q) :
    Cube p q := by
  obtain ⟨r,rfl⟩ := c
  exact ⟨(r:ℚ_[p]),by push_cast; rfl⟩

theorem local_values {p : ℕ} [Fact p.Prime] {h : ℚ} (range : InRange v w h) (bd : BoundaryAt p k v w h) :
    ∀ i j, Cube p (value h i j) := by
  let U : Fin 3 → ℚ := ![0,k/h,1/h]
  let V : Fin 3 → ℚ := ![0,h*v,h*w]
  have ident (i j : Fin 3) : value h i j=1/(1-U i)+(1/(1-V j)-1) := by
    fin_cases i <;> fin_cases j <;> simp [value,rows,offsets,U,V]
  have c1 : Cube p 1 := ⟨1,by simp⟩
  have unpack {q : ℚ} (hq : NonzeroCube p q) : Cube p q ∧ q≠0 := by
    obtain ⟨r,rn,eq⟩ := hq
    refine ⟨⟨r,eq⟩,?_⟩
    rintro rfl
    exact (pow_ne_zero 3 rn) (eq.trans (by simp))
  obtain ⟨cA,cB,cC,cD⟩ := bd
  have au : ∀ i, Cube p (1-U i) ∧ 1-U i≠0 := by
    intro i; fin_cases i
    · simpa [U] using And.intro c1 (one_ne_zero : (1:ℚ)≠0)
    · exact unpack cB
    · exact unpack cA
  have av : ∀ i, Cube p (1-V i) ∧ 1-V i≠0 := by
    intro i; fin_cases i
    · simpa [V] using And.intro c1 (one_ne_zero : (1:ℚ)≠0)
    · exact unpack cC
    · exact unpack cD
  have hn : h≠0 := by have := range.1; linarith
  have cross (i j : Fin 3) : Cube p (1-U i*V j) := by
    have left (a : ℚ) : Cube p (1-0*a) := by simpa using c1
    have right (a : ℚ) : Cube p (1-a*0) := by simpa using c1
    fin_cases i <;> fin_cases j
    · exact left 0
    · exact left (h*v)
    · exact left (h*w)
    · exact right (k/h)
    · change Cube p (1-(k/h)*(h*v)); rw [show (k/h)*(h*v)=k*v by field_simp]; exact from_rat interior.2.2.1
    · change Cube p (1-(k/h)*(h*w)); rw [show (k/h)*(h*w)=k*w by field_simp]; exact from_rat interior.2.2.2
    · exact right (1/h)
    · change Cube p (1-(1/h)*(h*v)); rw [show (1/h)*(h*v)=v by field_simp]; exact from_rat interior.1
    · change Cube p (1-(1/h)*(h*w)); rw [show (1/h)*(h*w)=w by field_simp]; exact from_rat interior.2.1
  intro i j
  rw [ident]
  exact local_cell (au i).2 (av j).2 (au i).1 (av j).1 (cross i j)

/-- Even requiring nine distinct positive rational cube values locally, using
the same entire rational array at all primes in S, cannot exclude this shape. -/
theorem finite_grids (S : Finset Nat.Primes) :
    ∃ h : ℚ, InRange v w h ∧ Passes S k v w h ∧
      (∀ i j, 0<value h i j) ∧ Function.Injective2 (value h) ∧
      ∀ p ∈ S, ∀ i j, @NonzeroCube p.val ⟨p.property⟩ (value h i j) := by
  obtain ⟨t,tp,small,range,ok⟩ := finite_parameters S
  obtain ⟨pos,inj⟩ := positive_distinct tp small range
  refine ⟨scale t,range,ok,pos,inj,?_⟩
  intro p mem i j
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨x,eq⟩ := local_values range (ok p mem) i j
  refine ⟨x,?_,eq⟩
  intro e
  have bad : ((value (scale t) i j:ℚ):ℚ_[p.val])=0 := by simp [←eq,e]
  exact (pos i j).ne' (by exact_mod_cast bad)

#print axioms rectangles
#print axioms separated
#print axioms positive_distinct
#print axioms local_cell
#print axioms from_rat
#print axioms local_values
#print axioms finite_grids
end OMA.SemiMagicCubes.WholeSquareProductShape.Local.Sample
