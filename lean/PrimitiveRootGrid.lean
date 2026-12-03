import SortedRootGrid

/-! Reduction of the semi-magic cube problem to primitive integer root grids. -/

namespace OMA.SemiMagicCubes.PrimitiveRoots

open ResearchClaims

/-- No prime divides every entry of the integer root array. -/
def Primitive (g : Grid ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ∀ i j, (p : ℤ) ∣ g i j

theorem sorted_scale_iff {d : ℤ} (hd : 0 < d) {g : Grid ℤ} :
    SortedRootGrid (fun i j => d * g i j) ↔ SortedRootGrid g := by
  simp [SortedRootGrid, Function.Injective2, StrictMono, mul_pow, ← mul_add,
    hd.ne', mul_lt_mul_iff_right₀ hd, mul_pos_iff_of_pos_left hd]

theorem divide_grid {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℤ} (hd : 0 < d)
    (hdiv : ∀ i j, d ∣ g i j) : SortedRootGrid (fun i j => g i j / d) := by
  apply (sorted_scale_iff hd).mp
  have h (i j) : d * (g i j / d) = g i j := by
    rw [mul_comm, Int.ediv_mul_cancel (hdiv i j)]
  simpa only [h] using hg

/-- Every sorted integer solution is a positive integral multiple of a primitive one. -/
theorem primitive_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ (d : ℤ) (u : Grid ℤ), 0 < d ∧ SortedRootGrid u ∧ Primitive u ∧
      ∀ i j, g i j = d * u i j := by
  classical
  let P (n : ℕ) := ∃ (d : ℤ) (u : Grid ℤ), 0 < d ∧ SortedRootGrid u ∧
    (∀ i j, g i j = d * u i j) ∧ (u 0 0).toNat = n
  have hex : ∃ n, P n :=
    ⟨_, 1, g, by decide, hg, fun _ _ => (one_mul _).symm, rfl⟩
  obtain ⟨d, u, hd, hu, hdu, hn⟩ := Nat.find_spec hex
  refine ⟨d, u, hd, hu, ?_, hdu⟩
  intro p hp hdiv
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℤ) < p := by omega
  let v (i j : Fin 3) := u i j / (p : ℤ)
  have hv : SortedRootGrid v := divide_grid hu hp0 hdiv
  have hfactor (i j) : u i j = (p : ℤ) * v i j := by
    dsimp [v]
    rw [mul_comm, Int.ediv_mul_cancel (hdiv i j)]
  have hvP : P (v 0 0).toNat :=
    ⟨d * p, v, mul_pos hd hp0, hv,
      fun i j => by rw [hdu, mul_assoc, ← hfactor], rfl⟩
  have hmin := Nat.find_min' hex hvP
  have hv0 := hv.2.1 0 0
  have hu0 := hu.2.1 0 0
  have hlt : v 0 0 < u 0 0 := by
    calc v 0 0 = 1 * v 0 0 := (one_mul _).symm
         _ < (p : ℤ) * v 0 0 := mul_lt_mul_of_pos_right hp1 hv0
         _ = u 0 0 := (hfactor 0 0).symm
  omega

theorem semiMagic_iff_primitive :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ g : Grid ℤ, SortedRootGrid g ∧ Primitive g := by
  rw [semiMagic_iff_sortedRootGrid]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨_, u, _, hu, hp, _⟩ := primitive_factor hg
    exact ⟨u, hu, hp⟩
  · rintro ⟨g, hg, _⟩
    exact ⟨g, hg⟩

/-- If both axis offsets vanish modulo a prime, divisibility of one root propagates
to every entry, even when cubing on the nonzero residues is not injective. -/
theorem common_prime_of_gap_content {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime)
    (hr : ∀ i, (p : ℤ) ∣ g i 0 ^ 3 - g 0 0 ^ 3)
    (hc : ∀ j, (p : ℤ) ∣ g 0 j ^ 3 - g 0 0 ^ 3)
    {r c : Fin 3} (hx : (p : ℤ) ∣ g r c) : ∀ i j, (p : ℤ) ∣ g i j := by
  have h (i j : Fin 3) : (p : ℤ) ∣ g i j ^ 3 - g 0 0 ^ 3 := by
    have eq : g i j ^ 3 - g 0 0 ^ 3 =
        (g i 0 ^ 3 - g 0 0 ^ 3) + (g 0 j ^ 3 - g 0 0 ^ 3) := by
      linarith only [hg.2.2.2.2 i j]
    rw [eq]
    exact dvd_add (hr i) (hc j)
  have hbase := dvd_sub (dvd_pow hx (by decide : 3 ≠ 0)) (h r c)
  have h00 : (p : ℤ) ∣ g 0 0 ^ 3 := by simpa using hbase
  intro i j
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 3)
  simpa using dvd_add (h i j) h00

theorem primitive_units_of_gap_content {g : Grid ℤ} (hg : SortedRootGrid g)
    (hu : Primitive g) {p : ℕ} (hp : p.Prime)
    (hr : ∀ i, (p : ℤ) ∣ g i 0 ^ 3 - g 0 0 ^ 3)
    (hc : ∀ j, (p : ℤ) ∣ g 0 j ^ 3 - g 0 0 ^ 3) :
    ∀ i j, ¬ (p : ℤ) ∣ g i j :=
  fun _ _ hx => hu p hp (common_prime_of_gap_content hg hp hr hc hx)

#print axioms common_prime_of_gap_content
#print axioms primitive_units_of_gap_content
#print axioms sorted_scale_iff
#print axioms divide_grid
#print axioms primitive_factor
#print axioms semiMagic_iff_primitive

end OMA.SemiMagicCubes.PrimitiveRoots
