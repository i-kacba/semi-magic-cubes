import Mathlib.Data.Nat.Prime.Basic

/-! Any two columns with coprime normalized roots across columns supply a
translate of three unit cubes locally, even at primes dividing their scale. -/

namespace OMA.SemiMagicCubes.SeedUnitRows

def cubeResidues (p m : ℕ) : List ℕ :=
  (((List.range m).filter (fun r => r % p != 0)).map (fun r => r^3 % m)).eraseDups

def fits (C : List ℕ) (m H K : ℕ) : Bool :=
  C.any fun t => C.contains ((t+H)%m) && C.contains ((t+K)%m)

def Row (g H K : ℕ) (x : Fin 3 → ℕ) : Prop :=
  (g*x 1)^3=(g*x 0)^3+H ∧ (g*x 2)^3=(g*x 0)^3+K

private theorem residue_mem {p m r : ℕ} (hm : 0<m) (pm : p∣m) (unit : ¬p∣r) :
    r^3 % m ∈ cubeResidues p m := by
  apply List.mem_eraseDups.mpr
  apply List.mem_map.mpr
  refine ⟨r%m,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩,(Nat.pow_mod ..).symm⟩
  have nz : r%p ≠ 0 := fun h => unit (Nat.dvd_of_mod_eq_zero h)
  simpa [Nat.mod_mod_of_dvd _ pm] using nz

private theorem row_fits {p m g H K : ℕ} {x : Fin 3 → ℕ} (hm : 0<m) (pm : p∣m)
    (hx : Row g H K x) (unit : ∀ i, ¬p∣g*x i) : fits (cubeResidues p m) m H K=true := by
  apply List.any_eq_true.mpr
  refine ⟨(g*x 0)^3%m,residue_mem hm pm (unit 0),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply List.contains_iff_mem.mpr
    rw [Nat.mod_add_mod,←hx.1]
    exact residue_mem hm pm (unit 1)
  · apply List.contains_iff_mem.mpr
    rw [Nat.mod_add_mod,←hx.2]
    exact residue_mem hm pm (unit 2)

/-- A necessary local test for arbitrary positive common rescaling. Coprimality
within one column is unnecessary: cross-column coprimality alone suffices. -/
theorem necessary {p m g H K : ℕ} (hp : p.Prime) (pm : p∣m) (mp : m∣p^3)
    {x y : Fin 3 → ℕ} (hx : Row g H K x) (hy : Row g H K y)
    (cross : ∀ i j, (x i).Coprime (y j)) : fits (cubeResidues p m) m H K=true := by
  have hm := Nat.pos_of_dvd_of_pos mp (Nat.pow_pos hp.pos)
  by_cases pg : p∣g
  · have all (i : Fin 3) : m∣(g*x i)^3 :=
      mp.trans (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left pg _) 3)
    have hH : m∣H := (Nat.dvd_add_right (all 0)).mp (hx.1 ▸ all 1)
    have hK : m∣K := (Nat.dvd_add_right (all 0)).mp (hx.2 ▸ all 2)
    have one : 1^3 % m ∈ cubeResidues p m := residue_mem hm pm hp.not_dvd_one
    apply List.any_eq_true.mpr
    refine ⟨_,one,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · apply List.contains_iff_mem.mpr
      simpa [Nat.add_mod _ H, Nat.mod_eq_zero_of_dvd hH] using one
    · apply List.contains_iff_mem.mpr
      simpa [Nat.add_mod _ K, Nat.mod_eq_zero_of_dvd hK] using one
  · by_cases xu : ∀ i, ¬p∣x i
    · exact row_fits hm pm hx (fun i h => (hp.dvd_mul.mp h).elim pg (xu i))
    · push Not at xu
      obtain ⟨i,hi⟩ := xu
      apply row_fits hm pm hy
      intro j h
      have py := (hp.dvd_mul.mp h).resolve_left pg
      exact hp.not_dvd_one ((cross i j).gcd_eq_one ▸ Nat.dvd_gcd hi py)

#print axioms necessary

end OMA.SemiMagicCubes.SeedUnitRows
