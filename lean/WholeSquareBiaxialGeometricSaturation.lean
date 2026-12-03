import WholeSquareBiaxialMarkedIndex

/-! Integral saturation transfer from cycles isolating the three rows or
columns. The construction of the cycles on the actual root cover is in
WholeSquareBiaxialMarkedIndex.md. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialGeometricSaturation
open scoped BigOperators
abbrev I := Fin 3

/-- An index-nine subgroup of rank-four homology cannot be contained in
the prime multiples: inclusion would imply the impossible divisibility below. -/
theorem nine_not_multiple (p : ℕ) (hp : p.Prime) : ¬ p^4 ∣ 9 := by
  intro h
  have large : 2^4 ≤ p^4 := Nat.pow_le_pow_left hp.two_le 4
  have small := Nat.le_of_dvd (by decide : 0<9) h
  omega

variable {G : Type*} [AddCommGroup G]
def marked (P : I → G) (a : I → ℤ) := ∑ i,a i • P i
def InMarks (P : I → G) (Q : G) := ∃ a : I → ℤ, Q=marked P a

/-- Evaluation on a closed cycle followed by a homology coordinate modulo
p gives the detector. It kills the other marks in the chosen triple. -/
theorem isolated_coefficients (p : ℕ) [Fact p.Prime] (P : I → G)
    (test : ∀ i, ∃ d : G →+ ZMod p, d (P i)≠0 ∧ ∀ j, j≠i → d (P j)=0)
    (a : I → ℤ) (Q : G) (rel : marked P a=p • Q) : ∀ i,(p:ℤ)∣a i := by
  intro i
  obtain ⟨d,h,onOthers⟩ := test i
  have eq := congrArg d rel
  simp only [marked,map_sum,map_zsmul,map_nsmul,zsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_self,zero_mul] at eq
  rw [Finset.sum_eq_single i] at eq
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp eq).resolve_right h)
  · intro j _ ji
    rw [onOthers j ji,mul_zero]
  · simp

theorem isolated_saturated (P : I → G)
    (cancel : ∀ p : ℕ, p.Prime → Function.Injective (fun Q : G => p • Q))
    (cycles : ∀ p : ℕ, p.Prime → ∀ i, ∃ d : G →+ ZMod p,
      d (P i)≠0 ∧ ∀ j, j≠i → d (P j)=0)
    (n : ℕ) (pos : 0<n) (Q : G) (mem : InMarks P (n • Q)) : InMarks P Q := by
  induction n using Nat.recOnMul generalizing Q with
  | zero => omega
  | one => simpa using mem
  | prime p hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,ha⟩ := mem
    have coeff := isolated_coefficients p P (cycles p hp) a Q ha.symm
    choose b hb using coeff
    refine ⟨b,cancel p hp ?_⟩
    change p • Q=p • marked P b
    rw [ha]
    simp only [marked,hb,mul_smul,natCast_zsmul,Finset.smul_sum]
  | mul u v hu hv =>
    apply hv (Nat.pos_of_mul_pos_left pos)
    apply hu (Nat.pos_of_mul_pos_right pos)
    simpa [mul_smul] using mem

/-- Exact specialization test at a prime in the rational free quotient.
For a possibly dependent triple one must remove reductions of integral
relations. k is any torsion translation in the unreduced application. -/
theorem new_division (P : I → G) (p : ℕ)
    (cancel : Function.Injective (fun Q : G => p • Q)) :
    (∃ Q, ¬InMarks P Q ∧ InMarks P (p • Q)) ↔
    ∃ (a : I → ℤ) (Q : G), marked P a=p • Q ∧
      ¬∃ b : I → ℤ, marked P a=p • marked P b := by
  constructor
  · rintro ⟨Q,h,⟨a,ha⟩⟩
    refine ⟨a,Q,ha.symm,?_⟩
    rintro ⟨b,hb⟩
    exact h ⟨b,cancel (ha.trans hb)⟩
  · rintro ⟨a,Q,eq,h⟩
    refine ⟨Q,?_,⟨a,eq.symm⟩⟩
    rintro ⟨b,hb⟩
    exact h ⟨b,by rw [eq,hb]⟩

/-- The extra cubic monodromy on Y is the simultaneous contraction of
the same two-by-two matrix in its row and column directions. -/
theorem contraction_image {F : Type*} [Field F] {a b e f x y : Fin 2 → F}
    (unitA : ∑ i,a i*e i=1) (unitB : ∑ j,f j*b j=1) :
    (∃ m : Fin 2 → Fin 2 → F, (∀ j, ∑ i,a i*m i j=x j) ∧
      (∀ i, ∑ j,m i j*b j=y i)) ↔ (∑ j,x j*b j)=(∑ i,a i*y i) := by
  constructor
  · rintro ⟨m,h,k⟩
    simp only [←h,←k,Fin.sum_univ_two]
    ring
  · intro compat
    let d := ∑ i,a i*y i
    refine ⟨fun i j => e i*x j + (y i-e i*d)*f j,?_,?_⟩
    · intro j
      calc
        _ = (∑ i,a i*e i)*x j + ((∑ i,a i*y i)-(∑ i,a i*e i)*d)*f j := by
          simp only [Fin.sum_univ_two]; ring
        _ = _ := by rw [unitA]; simp [d]
    · intro i
      calc
        _ = e i*(∑ j,x j*b j) + (y i-e i*d)*(∑ j,f j*b j) := by
          simp only [Fin.sum_univ_two]; ring
        _ = _ := by rw [compat,unitB]; dsimp [d]; ring

/-- On the nine-root cover each isolated summand is reached with
coefficient a_i. Bézout combines those cycles for a primitive triple. -/
theorem combine_cycles {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    (a b : I → ℤ) (bez : ∑ i,b i*a i=1) (z : G)
    (hit : ∀ i,a i • z∈L) : z∈L := by
  have h := L.sum_mem (t:=Finset.univ) (fun i _ => L.zsmul_mem (hit i) (b i))
  simpa only [smul_smul,←Finset.sum_smul,bez,one_smul] using h

/-- Rational division in a quotient by torsion allows a rational torsion
translation in the actual point group. -/
theorem division_mod_torsion (T : AddSubgroup G) (x : G) (p : ℕ) :
    (∃ q : G ⧸ T, QuotientAddGroup.mk x=p • q) ↔
      ∃ (y t : G), t∈T ∧ x+t=p • y := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective T q
    change (QuotientAddGroup.mk' T) x=p • (QuotientAddGroup.mk' T) y at h
    rw [←map_nsmul] at h
    refine ⟨y,p • y-x,?_,by abel⟩
    exact QuotientAddGroup.eq_iff_sub_mem.mp h.symm
  · rintro ⟨y,t,ht,h⟩
    refine ⟨QuotientAddGroup.mk y,?_⟩
    change (QuotientAddGroup.mk' T) x=p • (QuotientAddGroup.mk' T) y
    have tz : (QuotientAddGroup.mk' T) t=0 := by
      change QuotientAddGroup.mk t=0
      rwa [QuotientAddGroup.eq_zero_iff]
    rw [←map_nsmul,←h,map_add,tz,add_zero]

/-- The homology images are exactly the separate single-line lattices,
provided one can lift each individual cycle with zero projections elsewhere. -/
theorem six_image {A : Type*} [AddCommGroup A] {J : Fin 6 → Type*}
    [∀ i, AddCommGroup (J i)] (f : ∀ i,A →+ J i) (L : ∀ i,AddSubgroup (J i))
    (inside : ∀ i x,f i x∈L i) (isolates : ∀ i z, z∈L i →
      ∃ x, f i x=z ∧ ∀ j, j≠i → f j x=0) (z : ∀ i,J i) :
    (∃ x, ∀ i,f i x=z i) ↔ ∀ i,z i∈L i := by
  constructor
  · rintro ⟨x,h⟩ i
    rw [←h]
    exact inside i x
  · intro h
    choose x eq off using fun i => isolates i (z i) (h i)
    refine ⟨∑ j,x j,fun i => ?_⟩
    rw [map_sum,Finset.sum_eq_single i,eq]
    · intro j _ ji
      exact off j i ji.symm
    · simp

/-- The residual four-dimensional deck group after choosing the third
denominator on both axes. Both zero-character conditions are integral. -/
def rotations {F : Type*} [AddCommMonoid F] :
    {m : I → I → F // (∀ i,m i 2=m i 0+m i 1) ∧ (∀ j,m 2 j=m 0 j+m 1 j)}
       ≃ ((F×F)×(F×F)) where
  toFun m := ((m.val 0 0,m.val 0 1),(m.val 1 0,m.val 1 1))
  invFun z := ⟨![![z.1.1,z.1.2,z.1.1+z.1.2],
                    ![z.2.1,z.2.2,z.2.1+z.2.2],
                    ![z.1.1+z.2.1,z.1.2+z.2.2,(z.1.1+z.1.2)+(z.2.1+z.2.2)]],
                by
                  constructor <;> intro i <;> fin_cases i <;>
                    first | rfl | change (z.1.1+z.1.2)+(z.2.1+z.2.2)=
                      (z.1.1+z.2.1)+(z.1.2+z.2.2); abel⟩
  left_inv m := by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (m.property.1 _).symm | exact (m.property.2 _).symm
            | change (m.val 0 0+m.val 0 1)+(m.val 1 0+m.val 1 1)=m.val 2 2
              rw [m.property.2 2,m.property.1 0,m.property.1 1]
  right_inv _ := rfl

#print axioms rotations
#print axioms six_image
#print axioms division_mod_torsion
#print axioms combine_cycles
#print axioms contraction_image
#print axioms nine_not_multiple
#print axioms isolated_coefficients
#print axioms isolated_saturated
#print axioms new_division
end OMA.SemiMagicCubes.WholeSquareBiaxialGeometricSaturation
