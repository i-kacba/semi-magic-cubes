import WholeSquareIntegralTwistNinth

/-! Simultaneous application of the four-twist corner residual at every cell. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerDescent

open WholeSquareIntegralTwistNinth
abbrev Cell := Fin 3 × Fin 3
abbrev Roots := Cell → ℕ

def neighbors (v : Cell) : Fin 4 → Cell :=
  ![(v.1,v.2+1),(v.1,v.2+2),(v.1+1,v.2),(v.1+2,v.2)]

def Adj (v w : Cell) : Prop := v ≠ w ∧ (v.1=w.1 ∨ v.2=w.2)
instance (v w : Cell) : Decidable (Adj v w) := inferInstanceAs (Decidable (_ ∧ _))

private theorem adjacent_iff : ∀ v w : Cell, Adj v w ↔ ∃ k, neighbors v k=w := by decide
private theorem adj_symm : ∀ v w : Cell, Adj v w → Adj w v := by decide

def content (z : Roots) (v : Cell) := Nat.gcd (join fun k => z (neighbors v k)) (z v)
def reduce (z : Roots) (v : Cell) := z v / content z v

theorem four_twists {z : Roots} (pos : ∀ v, 0<z v) (v : Cell) {m d : Fin 4 → ℕ}
    (mp : ∀ k, 0 < m k) (dp : ∀ k, 0 < d k)
    (free : ∀ k, ThreeRationalTranslates.CubeFree (d k))
    (gap : ∀ k, ((z v:ℤ)^3-(z (neighbors v k):ℤ)^3).natAbs=d k*(m k)^3) :
    join (fun k => Nat.gcd (m k) (z (neighbors v k)))=content z v :=
  joint_root_content (pos v) (fun k => pos (neighbors v k)) mp dp free gap

theorem factor (z : Roots) (v : Cell) : reduce z v * content z v=z v :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem reduced_dvd (z : Roots) (v : Cell) : reduce z v ∣ z v :=
  ⟨content z v,(factor z v).symm⟩

theorem reduced_pos {z : Roots} (pos : ∀ v, 0<z v) (v : Cell) : 0<reduce z v :=
  Nat.pos_of_mul_pos_right (show 0<reduce z v*content z v by rw [factor]; exact pos v)

private theorem component_dvd (z : Roots) {v w : Cell} (vw : Adj v w) :
    Nat.gcd (z v) (z w) ∣ content z v := by
  obtain ⟨k,rfl⟩ := (adjacent_iff v w).mp vw
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_left _ _)
  apply (Nat.gcd_dvd_right _ _).trans
  unfold join
  fin_cases k
  · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)

theorem adjacent_coprime {z : Roots} (pos : ∀ v, 0<z v) {v w : Cell} (vw : Adj v w) :
    (reduce z v).Coprime (reduce z w) := by
  have cop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (z w) (pos v))
  have a := Nat.div_dvd_div_left (Nat.gcd_dvd_right _ (z v)) (component_dvd z vw)
  have b := Nat.div_dvd_div_left (Nat.gcd_dvd_right _ (z w)) (component_dvd z (adj_symm _ _ vw))
  rw [Nat.gcd_comm (z w) (z v)] at b
  exact (cop.coprime_dvd_left a).coprime_dvd_right b

private theorem fixed_cell {z : Roots} {v : Cell} (cop : ∀ w, Adj v w → (z v).Coprime (z w)) :
    content z v=1 := by
  have each (k) := cop (neighbors v k) ((adjacent_iff v _).mpr ⟨k,rfl⟩)
  have lc {a b c : ℕ} (a0 : a.Coprime b) (b0 : a.Coprime c) : a.Coprime (Nat.lcm b c) :=
    (a0.mul_right b0).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  exact (lc (lc (each 0) (each 1)) (lc (each 2) (each 3))).symm

theorem unchanged_iff {z : Roots} (pos : ∀ v, 0<z v) :
    reduce z=z ↔ ∀ v w, Adj v w → (z v).Coprime (z w) := by
  constructor
  · intro eq v w vw; simpa only [eq] using (adjacent_coprime pos vw)
  · intro h; funext v; simp [reduce,fixed_cell (h v)]

theorem idempotent {z : Roots} (pos : ∀ v, 0<z v) : reduce (reduce z)=reduce z :=
  (unchanged_iff (reduced_pos pos)).mpr fun _ _ h => adjacent_coprime pos h

theorem strict_height_iff {z : Roots} (pos : ∀ v, 0<z v) {top : Cell}
    (largest : ∀ v, v≠top → z v<z top) :
    (∀ v, reduce z v<z top) ↔ ∃ w, Adj top w ∧ ¬(z top).Coprime (z w) := by
  classical
  constructor
  · intro lt
    by_contra! h
    have e := fixed_cell (v:=top) (fun w hw => h w hw)
    simpa [reduce,e] using lt top
  · rintro ⟨w,hw,hn⟩ v
    by_cases eq : v=top
    · subst v
      have ne : content z top ≠ 1 := fun e => hn ((Nat.dvd_one.mp (e ▸ component_dvd z hw)) : _)
      have cp : 0<content z top := Nat.gcd_pos_of_pos_right _ (pos top)
      exact Nat.div_lt_self (pos top) (by omega)
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (largest v eq)

#print axioms four_twists
#print axioms factor
#print axioms reduced_dvd
#print axioms reduced_pos
#print axioms adjacent_coprime
#print axioms unchanged_iff
#print axioms idempotent
#print axioms strict_height_iff

end OMA.SemiMagicCubes.WholeSquareCornerDescent
