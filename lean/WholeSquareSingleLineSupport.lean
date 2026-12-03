import WholeSquareSingleLinePhases
import ResidualGapProduct

/-! Four occupied nontrivial residue patterns require four different split primes. -/
namespace OMA.SemiMagicCubes.WholeSquareSingleLineHeight
open ResearchClaims PrimitiveRoots WholeSquareRunge

def splitSupport (w : ℕ) : Finset ℕ := w.primeFactors.filter (fun p => p%3=1)

private theorem split_when_unequal (t : Data) (xu : IsCoprime t.x t.d)
    {p : ℕ} (hp : p.Prime) (pd : (p:ℤ)∣t.d) {j A : ℤ}
    (eq : j^3-t.x^3=A*t.d^3) (neq : ¬(p:ℤ)∣j-t.x) : p%3=1 := by
  have cub : (p:ℤ)∣j^3-t.x^3 := eq ▸ dvd_mul_of_dvd_right (dvd_pow pd (by decide)) _
  by_contra ns
  apply neq
  by_cases three : p=3
  · subst p
    have v := dvd_add (dvd_sub cub (RootDeterminant.three_dvd_cube_sub j))
      (RootDeterminant.three_dvd_cube_sub t.x)
    rwa [show j^3-t.x^3-(j^3-j)+(t.x^3-t.x)=j-t.x by ring] at v
  · have nz : p%3≠0 := by
      intro z
      have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero z)
      omega
    let : Fact p.Prime := ⟨hp⟩
    exact ResidualGapProduct.cube_inj_inert (by omega)
      (fun px => (Nat.prime_iff_prime_int.mp hp).not_isUnit (xu.isUnit_of_dvd' px pd)) cub

theorem four_split_of_all_phases (t : Data) {w : ℕ} (hd : t.d=w) (xu : IsCoprime t.x t.d)
    (full : ¬PhaseMissing t.x t.y t.z t.d) : 4≤(splitSupport w).card := by
  unfold PhaseMissing at full
  push Not at full
  obtain ⟨⟨a,pa,da,ay,az⟩,⟨b,pb,db,bz,by'⟩,⟨c,pc,dc,cyz,cz⟩,d,pd,dd,dy,dz,dyz⟩ := full
  have of_two {p : ℕ} (y : (p:ℤ)∣t.y-t.x) (z : (p:ℤ)∣t.z-t.y) :
      (p:ℤ)∣t.z-t.x := by
    rw [show t.z-t.x=(t.y-t.x)+(t.z-t.y) by ring]
    exact dvd_add y z
  have ac : a≠c := by rintro rfl; exact az (of_two ay cyz)
  have ab : a≠b := by rintro rfl; exact az bz
  have ad : a≠d := by rintro rfl; exact dy ay
  have bc : b≠c := by rintro rfl; exact cz bz
  have bd : b≠d := by rintro rfl; exact dz bz
  have cd : c≠d := by rintro rfl; exact dyz cyz
  have mem {p : ℕ} (pr : p.Prime) (dv : (p:ℤ)∣t.d) (sp : p%3=1) : p∈splitSupport w := by
    have wn : w≠0 := by have := t.dp; omega
    rw [hd] at dv
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,by exact_mod_cast dv,wn⟩,sp⟩
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ splitSupport w := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact mem pa da (split_when_unequal t xu pa da t.b az)
    · exact mem pb db (split_when_unequal t xu pb db t.a by')
    · exact mem pc dc (split_when_unequal t xu pc dc t.b cz)
    · exact mem pd dd (split_when_unequal t xu pd dd t.a dy)
  simpa [ab,ac,ad,bc,bd,cd] using Finset.card_le_card sub

theorem three_split_height {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) (prim : Primitive g)
    (few : ∀ i, i≠L.r → (splitSupport (width g L.d i)).card ≤ 3) :
    g 2 2 ≤ 729*(L.a 2)^19 := by
  apply phase_missing_height hg L prim
  intro i hi
  obtain ⟨t,hx,hy,hz,hd,_,_⟩ := chart hg L i
  have xu : IsCoprime t.x t.d := by
    rw [hx,hd]
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa [width] using (root g L.d i 0).reduced
  by_contra fail
  have full : ¬PhaseMissing t.x t.y t.z t.d := by rw [hx,hy,hz,hd]; exact fail
  have := four_split_of_all_phases t hd xu full
  have := few i hi
  omega

#print axioms four_split_of_all_phases
#print axioms three_split_height

/-- In either orientation, the available interval is explicit once a
normalized line of bounded height has been found. -/
theorem height_of_one_of_six {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {K : ℤ} (line : ∃ G ∈ ({g,fun i j => g j i} : Set (Grid ℤ)), ∃ L : Line G,
      L.a 2≤K ∧ ∀ i, i≠L.r → (splitSupport (width G L.d i)).card≤3) :
    g 2 2 ≤ 729*K^19 := by
  obtain ⟨G,orientation,L,cap,few⟩ := line
  have phys (hG : SortedRootGrid G) (pG : Primitive G) : G 2 2 ≤ 729*K^19 := by
    have powcap := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 19)).monotone cap
    exact (three_split_height hG L pG few).trans (mul_le_mul_of_nonneg_left powcap (by decide))
  rcases orientation with a|b
  · subst G; exact phys hg prim
  · change G=(fun i j => g j i) at b
    subst G
    exact phys (AxialSearch.transpose_grid hg) (fun p hp all => prim p hp (fun i j => all j i))

#print axioms height_of_one_of_six
end OMA.SemiMagicCubes.WholeSquareSingleLineHeight
