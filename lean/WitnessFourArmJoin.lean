import WitnessBandCosetArithmetic
import AdditiveGrid

/-! Reconstruction at a crossed set of four arms, with the pivot still free. -/

namespace OMA.WitnessFourArmJoin

open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

structure Trial where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  pivot : ℚ

def Trial.atCell (t : Trial) : Fin 3 → Fin 3 → ℚ :=
  ![![t.pivot,t.a^3,t.b^3],
    ![t.c^3,t.a^3+t.c^3-t.pivot,t.b^3+t.c^3-t.pivot],
    ![t.d^3,t.a^3+t.d^3-t.pivot,t.b^3+t.d^3-t.pivot]]

theorem reconstruct (t : Trial) (g : Fin 3 → Fin 3 → ℚ)
    (hg : ∀ i j, g i j+g 0 0=g i 0+g 0 j)
    (hp : g 0 0=t.pivot) (ha : g 0 1=t.a^3) (hb : g 0 2=t.b^3)
    (hc : g 1 0=t.c^3) (hd : g 2 0=t.d^3) :
    g=t.atCell := by
  funext i j
  fin_cases i <;> fin_cases j
  · exact hp
  · exact ha
  · exact hb
  · exact hc
  · change g 1 1 = t.a^3+t.c^3-t.pivot
    linarith only [hg 1 1,hp,ha,hc]
  · change g 1 2 = t.b^3+t.c^3-t.pivot
    linarith only [hg 1 2,hp,hb,hc]
  · exact hd
  · change g 2 1 = t.a^3+t.d^3-t.pivot
    linarith only [hg 2 1,hp,ha,hd]
  · change g 2 2 = t.b^3+t.d^3-t.pivot
    linarith only [hg 2 2,hp,hb,hd]

theorem scale_unique (a a' s : ℚ) (ha : a'≠0) (h : a=s*a') : s=a/a' := by
  apply (eq_div_iff ha).mpr
  exact h.symm

theorem donor_forces_pivot (a b c d s z : ℚ) (h : z^3-s^3=d^3-c^3) :
    let t : Trial := ⟨a,b,c,d,a^3+c^3-s^3⟩
    t.atCell 1 1=s^3 ∧ t.atCell 2 1=z^3 := by
  simp [Trial.atCell]
  linarith

def Trial.asSquare (t : Trial) : Fin 3 → Fin 3 → ℚ :=
  ![![t.atCell 1 2,t.atCell 0 1,t.atCell 2 0],
    ![t.atCell 0 0,t.atCell 2 2,t.atCell 1 1],
    ![t.atCell 2 1,t.atCell 1 0,t.atCell 0 2]]

theorem six_sums (t : Trial) :
    (∀ i, ∑ j, t.asSquare i j=∑ j, t.asSquare 0 j) ∧
    (∀ j, ∑ i, t.asSquare i j=∑ i, t.asSquare 0 i) := by
  constructor <;> intro i <;> fin_cases i <;>
    simp [Trial.asSquare,Trial.atCell,Fin.sum_univ_three] <;> ring

def Trial.values (t : Trial) : List ℚ :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map (t.atCell i)

def Trial.positiveDistinct (t : Trial) : Bool :=
  t.values.all (fun v => decide (0 < v)) && decide t.values.Nodup

end OMA.WitnessFourArmJoin

#print axioms OMA.WitnessFourArmJoin.reconstruct
#print axioms OMA.WitnessFourArmJoin.donor_forces_pivot
#print axioms OMA.WitnessFourArmJoin.six_sums
