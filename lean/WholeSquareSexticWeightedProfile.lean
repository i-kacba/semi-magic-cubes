import WholeSquareSexticWeightedLocal
import SlopeExcessScale

/-! Recover the exact active prime profiles from the marked sextic widths. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticWeightedProfile

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight WholeSquareSexticCrossOverlap
open WholeSquareSexticWeightedLocal
open WholeSquareCyclicContent (strip strip_iff strip_pos strip_dvd_content)
open WholeSquareCanonicalFibres (content)

theorem power_iff {p n : ℕ} (hp : p.Prime) {z : ℤ} (hz : z≠0) :
    (p:ℤ)^n ∣ z ↔ n ≤ z.natAbs.factorization p := by
  rw [←Int.natCast_pow,Int.ofNat_dvd_left]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)

private theorem depth_width {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {p : ℕ} (hp : p.Prime) (i j : I) :
    (width g L.d i).factorization p = L.d.natAbs.factorization p-(g i j).natAbs.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have n : (g i j:ℚ)≠0 := by exact_mod_cast (hg.2.1 i j).ne'
  have m : (L.d:ℚ)≠0 := by exact_mod_cast L.pos.ne'
  have h := SlopeExcessScale.den_order (p:=p) (root g L.d i j)
  rw [same_width hg L i j] at h
  unfold root at h
  rw [padicValRat.div n m,padicValRat.of_int,padicValRat.of_int] at h
  simp only [padicValInt,←Nat.factorization_def _ hp] at h
  omega

private theorem from_order {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (L : Line g)
    {p k f : ℕ} (hp : p.Prime) (kn : 0<k) (u v : I)
    (ru : L.r≠u) (rv : L.r≠v) (uv : u≠v)
    (d : L.d.natAbs.factorization p=k+f)
    (a : (width g L.d u).factorization p=k+f) (b : (width g L.d v).factorization p=k) :
    ∃ _Q : Profile g p L.r k f, (content g).factorization p=f := by
  have au (j : I) : (g u j).natAbs.factorization p=0 := by
    have e := depth_width hg L hp u j
    rw [a,d] at e
    omega
  have bv (j : I) : (g v j).natAbs.factorization p=f := by
    have e := depth_width hg L hp v j
    rw [b,d] at e
    omega
  have low (j : I) : (p:ℤ)^f ∣ g v j :=
    (power_iff hp (hg.2.1 _ _).ne').mpr (bv j).ge
  choose B hB using low
  have bunit (j : I) : ¬ (p:ℤ) ∣ B j := by
    intro h
    have dp : (p:ℤ)^(f+1) ∣ g v j := by rw [hB j,pow_succ]; exact mul_dvd_mul dvd_rfl h
    have vj := (power_iff hp (hg.2.1 _ _).ne').mp dp
    rw [bv j] at vj
    exact (Nat.not_succ_le_self f) vj
  have mp (j : I) : (p:ℤ)^(k+f)∣g L.r j := by
    have dd := (power_iff hp L.pos.ne').mpr d.ge
    rw [L.eq]; exact dd.mul_right _
  have un (j : I) : ¬ (p:ℤ) ∣ g u j := by
    intro h
    have e := (power_iff (n:=1) hp (hg.2.1 u j).ne').mp (by simpa using h)
    rw [au j] at e
    exact (by decide : ¬ (1:ℕ)≤0) e
  refine ⟨⟨u,v,ru,rv,uv,g u,B,fun _ => rfl,hB,mp,un,bunit⟩,?_⟩
  have wp : 0<content g := by
    have h := (WholeSquareCanonicalFibres.computed_budget ⟨hg,prim⟩).1
    exact_mod_cast h
  have lower : (p:ℤ)^f ∣ (content g:ℤ) := by
    apply dvd_trans _ (strip_dvd_content g u)
    apply (strip_iff g u _).mpr
    intro i j ne
    have cases3 (r u v i : I) (ru : r≠u) (rv : r≠v) (uv : u≠v) (ne : i≠u) :
        i=r ∨ i=v := by
      fin_cases i <;> fin_cases u <;> fin_cases v <;> fin_cases r <;> simp_all
    have options := cases3 L.r u v i ru rv uv ne
    rcases options with rfl | rfl
    · exact (pow_dvd_pow _ (by omega : f≤k+f)).trans (mp j)
    · exact ⟨B j,hB j⟩
  have upper (prim : PrimitiveRoots.Primitive g) :
      ¬ (p:ℤ)^(f+1) ∣ (content g:ℤ) := by
    intro d
    rcases (WholeSquareCyclicContent.prime_power_iff hg prim hp (by omega)).mp d with
      ⟨i,hi⟩ | ⟨j,hj⟩
    · have h := (strip_iff g i _).mp hi
      by_cases e : i=u
      · subst i
        have hh := (power_iff hp (hg.2.1 v 0).ne').mp (h v 0 uv.symm)
        rw [bv 0] at hh
        exact (Nat.not_succ_le_self f) hh
      · exact un 0 ((dvd_pow_self _ (by omega : f+1≠0)).trans (h u 0 (Ne.symm e)))
    · obtain ⟨i,ij⟩ := exists_ne j
      have h := (strip_iff (WholeSquareCyclicContent.flip g) j _).mp hj i u ij
      exact un i ((dvd_pow_self _ (by omega : f+1≠0)).trans h)
  have l := (power_iff hp (by exact_mod_cast wp.ne' : (content g:ℤ)≠0)).mp lower
  have hi : (p:ℤ)^(f+1) ∣ (content g:ℤ) ↔ f+1 ≤ (content g).factorization p := by
    simpa only [Int.natAbs_natCast] using
      (power_iff (n:=f+1) hp (by exact_mod_cast wp.ne' : (content g:ℤ)≠0))
  simp only [Int.natAbs_natCast] at l
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => upper prim (hi.mpr (Nat.succ_le_of_lt h))) l

/-- At every prime of a real overlap, the two complementary rows have
constant depths 0 and f. The f in the profile is the actual global strip depth. -/
theorem exists_profile {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) {p : ℕ} (hp : p.Prime) (pd : p∣overlap L) :
    Nonempty (Profile g p L.r ((overlap L).factorization p) ((content g).factorization p)) := by
  let u := leftCol L.r
  let v := rightCol L.r
  let a := width g L.d u
  let b := width g L.d v
  let k := (overlap L).factorization p
  let e := L.d.natAbs.factorization p
  have un : L.r≠u := by dsimp [u]; generalize L.r = r; fin_cases r <;> decide
  have vn : L.r≠v := by dsimp [v]; generalize L.r = r; fin_cases r <;> decide
  have uv : u≠v := by dsimp [u,v]; generalize L.r = r; fin_cases r <;> decide
  have ap : a≠0 := (root g L.d u 0).den_ne_zero
  have bp : b≠0 := (root g L.d v 0).den_ne_zero
  have ab : overlap L=Nat.gcd a b := rfl
  have kn : 0<k := hp.factorization_pos_of_dvd
    (by rw [ab]; exact (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ap)).ne') pd
  have ke : k=min (a.factorization p) (b.factorization p) := by
    dsimp [k]; rw [ab,Nat.factorization_gcd ap bp,Finsupp.inf_apply]
  have ee : e=max (a.factorization p) (b.factorization p) := by
    have eq := scale_eq_lcm hg L prim
    change L.d=(Nat.lcm a b:ℤ) at eq
    dsimp [e]
    rw [eq,Int.natAbs_natCast,Nat.factorization_lcm ap bp,Finsupp.sup_apply]
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · have kl : k=a.factorization p := by omega
    have et : e=b.factorization p := by omega
    obtain ⟨Q,hQ⟩ := from_order hg prim L hp kn v u vn un uv.symm
      (show e=k+(e-k) by omega) (show b.factorization p=k+(e-k) by omega) kl.symm
    rw [hQ]
    exact ⟨Q⟩
  · have kl : k=b.factorization p := by omega
    have et : e=a.factorization p := by omega
    obtain ⟨Q,hQ⟩ := from_order hg prim L hp kn u v un vn uv
      (show e=k+(e-k) by omega) (show a.factorization p=k+(e-k) by omega) kl.symm
    rw [hQ]
    exact ⟨Q⟩

#print axioms power_iff
#print axioms exists_profile

end OMA.SemiMagicCubes.WholeSquareSexticWeightedProfile
