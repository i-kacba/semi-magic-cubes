import WholeSquareThreeMixed
import ThreeUnitDeterminant

/-! Fully colliding 3-adic models distinguish exact deficiency five from a smaller deficiency. -/
namespace OMA.SemiMagicCubes.WholeSquareThreeMixed

open ResearchClaims WholeSquareMixedMinor
open scoped Matrix

private abbrev Local := ℤ_[3]
private noncomputable abbrev red : Local →+* ZMod 3 := PadicInt.toZModPow 1

private theorem eq_red {u v : Local} : (3 : Local) ∣ u-v ↔ red u=red v := by
  rw [← sub_eq_zero, ← map_sub]
  change _ ↔ u-v ∈ RingHom.ker (PadicInt.toZModPow (p := 3) 1)
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
  simp only [Nat.cast_ofNat]

private theorem unit_of_red {v : Local} (nz : red v ≠ 0) : IsUnit v := by
  by_contra absent
  have dv := (PadicInt.norm_lt_one_iff_dvd v).mp (PadicInt.not_isUnit_iff.mp absent)
  exact nz (by simpa using (eq_red (u := v) (v := 0)).mp (by simpa using dv))

private theorem cast_pow_dvd (n : ℕ) (z : ℤ) :
    (3 : Local)^n ∣ (z : Local) ↔ (3 : ℤ)^n ∣ z := by
  simpa only [Nat.cast_ofNat] using PadicInt.pow_p_dvd_int_iff (p := 3) n z

private theorem cube_precision {u r : Local} {n : ℕ} (ur : IsUnit r)
    (close : (3 : Local)^(n+1) ∣ u^3-r^3) :
    (3 : Local)^n ∣ u-r := by
  have close3 := (pow_dvd_pow (3 : Local) (show 1 ≤ n+1 by omega)).trans close
  have e := eq_red.mp (show (3 : Local) ∣ u^3-r^3 by simpa only [pow_one] using close3)
  have f (x : ZMod 3) : x^3=x := by revert x; decide
  rw [map_pow,map_pow,f,f] at e
  obtain ⟨k,hk⟩ := eq_red.mpr e
  let q := r^2+3*r*k+3*k^2
  have id : u^3-r^3=3*((u-r)*q) := by
    have hu : u=r+3*k := by linear_combination hk
    rw [hu]
    dsimp [q]
    ring
  have rq : red q=(red r)^2 := by
    have z : red 3 = 0 := by rw [map_ofNat]; decide
    simp [q,z]
  have uq : IsUnit q := by
    apply unit_of_red
    rw [rq]
    exact pow_ne_zero 2 (ur.map red).ne_zero
  rw [pow_succ,mul_comm ((3 : Local)^n),id,
    mul_dvd_mul_iff_left (by norm_num : (3 : Local) ≠ 0)] at close
  exact uq.dvd_mul_right.mp close

private theorem minor_dvd_sub {d : Local} {G F : Grid Local}
    (h : ∀ i j, d ∣ G i j-F i j) : d ∣ minor G-minor F := by
  let I := Ideal.span {d}
  let f := Ideal.Quotient.mk I
  have eq : (fun i j => f (G i j)) = fun i j => f (F i j) := by
    funext i j
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr (h i j))
  have mapMinor (T : Grid Local) : f (minor T)=minor (fun i j => f (T i j)) := by
    simp only [minor,m,map_add,map_sub,map_mul]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
  change f (minor G)=f (minor F)
  rw [mapMinor,mapMinor,eq]

/-- A finite residue table certifies the mixed minor on an actual 3-adic grid. -/
private theorem certify (V R : Grid ℤ) (add : SixGapSharpness.IsAdditive V)
    (r1 : ∀ i j, 3 ∣ R i j-1)
    (cong : ∀ i j, (3 : ℤ)^10 ∣ V i j-(R i j)^3) :
    ∃ G : Grid Local, (∀ i j, 3 ∣ G i j-1) ∧
      (∀ i j, (G i j)^3 + (G 0 0)^3 = (G i 0)^3 + (G 0 j)^3) ∧
      ThreeUnitDeterminant.delta (Matrix.of G) = (SixGapSharpness.gapProduct V : Local) ∧
      (3 : Local)^9 ∣ minor G-((minor R : ℤ) : Local) := by
  have roots (i j : Fin 3) : ∃ u : Local, u^3=(V i j : Local) := by
    apply SixGapSharpness.cube_of_mod_27 (a := R i j)
    · have h := r1 i j
      omega
    · have d : (3 : ℤ)^3 ∣ V i j-(R i j)^3 :=
        (pow_dvd_pow 3 (by decide : 3 ≤ 10)).trans (cong i j)
      have hd := dvd_neg.mpr d
      have e : -(V i j-(R i j)^3)=(R i j)^3-V i j := by ring
      rw [e] at hd
      exact hd
  choose G cubes using roots
  have rResidue (i j : Fin 3) : (3 : Local) ∣ (R i j : Local)-1 := by
    have rr := (cast_pow_dvd 1 (R i j-1)).2 (by simpa only [pow_one] using r1 i j)
    simpa only [pow_one,Int.cast_sub,Int.cast_one] using rr
  have near (i j : Fin 3) : (3 : Local)^9 ∣ G i j-(R i j : Local) := by
    apply cube_precision
    · apply unit_of_red
      rw [eq_red.mp (rResidue i j),map_one]
      exact one_ne_zero
    · rw [cubes i j]
      have h := (cast_pow_dvd 10 (V i j-(R i j)^3)).2 (cong i j)
      simpa only [Int.cast_sub,Int.cast_pow] using h
  have allSame (i j : Fin 3) : (3 : Local) ∣ G i j-1 := by
    have first := (pow_dvd_pow (3 : Local) (by decide : 1 ≤ 9)).trans (near i j)
    have h := dvd_add first (rResidue i j)
    rw [pow_one,show G i j-(R i j : Local)+((R i j : Local)-1)=G i j-1 by ring] at h
    exact h
  have cubeAdd (i j : Fin 3) : (G i j)^3 + (G 0 0)^3 = (G i 0)^3 + (G 0 j)^3 := by
    simp only [cubes]
    exact_mod_cast add i j
  have Δ : ThreeUnitDeterminant.delta (Matrix.of G) = (SixGapSharpness.gapProduct V : Local) := by
    unfold ThreeUnitDeterminant.delta ThreeUnitDeterminant.vand SixGapSharpness.gapProduct
    rw [Fin.prod_univ_three,Fin.prod_univ_three]
    simp only [Matrix.of_apply,cubes,SixGapSharpness.indexPair,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,Int.cast_mul,Int.cast_sub]
  have nearK := minor_dvd_sub (F := fun i j => (R i j : Local)) near
  have castK : ((minor R : ℤ) : Local)=minor (fun i j => (R i j : Local)) := by
    simp only [minor,m,Int.cast_add,Int.cast_sub,Int.cast_mul]
  rw [← castK] at nearK
  exact ⟨G,allSame,cubeAdd,Δ,nearK⟩

private def valuesFive : Grid ℤ := !![1,46,91; 19,64,109; 28,73,118]
private def rootsFive : Grid ℤ := !![1,529,121; 3382,4,8704; 18640,16225,7609]
private def valuesSmaller : Grid ℤ := !![1,46,91; 10,55,100; 28,73,118]
private def rootsSmaller : Grid ℤ := !![1,529,121; 16780,13789,3085; 18640,16225,7609]

/-- Exact defect five is attained in a fully colliding 3-adic grid. -/
theorem full_collision_five_local :
    ∃ G : Grid Local, (∀ i j, 3 ∣ G i j-1) ∧
      (∀ i j, (G i j)^3+(G 0 0)^3=(G i 0)^3+(G 0 j)^3) ∧
      (3 : Local)^13 ∣ ThreeUnitDeterminant.delta (Matrix.of G) ∧
      ¬ (3 : Local)^14 ∣ ThreeUnitDeterminant.delta (Matrix.of G) ∧
      (3 : Local)^8 ∣ minor G ∧ ¬ (3 : Local)^9 ∣ minor G := by
  obtain ⟨G,hUnit,add,Δ,hK⟩ := certify valuesFive rootsFive
    (by unfold SixGapSharpness.IsAdditive; decide +kernel) (by decide +kernel) (by decide +kernel)
  have k8 : (3 : Local)^8 ∣ ((minor rootsFive : ℤ) : Local) :=
    (cast_pow_dvd 8 _).2 (by decide +kernel)
  have k9 : ¬ (3 : Local)^9 ∣ ((minor rootsFive : ℤ) : Local) :=
    fun h => (by decide +kernel : ¬ (3 : ℤ)^9 ∣ minor rootsFive) ((cast_pow_dvd 9 _).1 h)
  refine ⟨G,hUnit,add,?_ ,?_ ,?_ ,?_⟩
  · rw [Δ]
    exact (cast_pow_dvd 13 _).2 (by decide +kernel)
  · rw [Δ,cast_pow_dvd]
    decide +kernel
  · exact (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow (3 : Local) (by decide : 8 ≤ 9)).trans hK)).2 k8
  · exact fun h => k9 ((dvd_iff_dvd_of_dvd_sub hK).1 h)

/-- The same six-gap valuation and full root collision can give a smaller defect. -/
theorem full_collision_smaller_local :
    ∃ G : Grid Local, (∀ i j, 3 ∣ G i j-1) ∧
      (∀ i j, (G i j)^3+(G 0 0)^3=(G i 0)^3+(G 0 j)^3) ∧
      (3 : Local)^13 ∣ ThreeUnitDeterminant.delta (Matrix.of G) ∧
      ¬ (3 : Local)^14 ∣ ThreeUnitDeterminant.delta (Matrix.of G) ∧
      (3 : Local)^9 ∣ minor G := by
  obtain ⟨G,hUnit,add,Δ,hK⟩ := certify valuesSmaller rootsSmaller
    (by unfold SixGapSharpness.IsAdditive; decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨G,hUnit,add,?_ ,?_ ,?_⟩
  · rw [Δ]
    exact (cast_pow_dvd 13 _).2 (by decide +kernel)
  · rw [Δ,cast_pow_dvd]
    decide +kernel
  · exact (dvd_iff_dvd_of_dvd_sub hK).2 ((cast_pow_dvd 9 _).2 (by decide +kernel))

#print axioms full_collision_five_local
#print axioms full_collision_smaller_local

end OMA.SemiMagicCubes.WholeSquareThreeMixed
