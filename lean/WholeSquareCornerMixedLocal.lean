import WholeSquareCornerMixedClass
import RowPrimePatternControl
import WholeSquareBlackboard

/-! No local bound on cross-cancellation primes, even with the ninth cube. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerMixedLocal

open scoped BigOperators

def corner (a b c e : ℤ) : Fin 2 → Fin 2 → ℤ := ![![a,b],![c,e]]

def seeds (a b c e : ℤ) (i j : Fin 2) : Fin 5 → ℤ :=
  ![corner a b c e i 0,corner a b c e i 1,corner a b c e 0 j,
    corner a b c e 1 j,corner a b c e i j]

def exterior (A H V X U : ℤ) : Fin 5 → ℤ := ![X,X+H,U,U+V,X+U-A]

private theorem seed_values {a b c e : ℤ} (rect : a^3+e^3=b^3+c^3)
    (i j : Fin 2) (l : Fin 5) :
    (seeds a b c e i j l)^3 =
      exterior (a^3) (b^3-a^3) (c^3-a^3) ((corner a b c e i 0)^3)
        ((corner a b c e 0 j)^3) l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [corner,seeds,exterior,Matrix.cons_val_two] <;> linarith only [rect]

private theorem unit_of_residue {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)
  exact h (by rw [hy,map_mul,map_natCast,ZMod.natCast_self,zero_mul])

/-- For either orientation on either axis and every good prime, the
two selected gap factors have respective orders one and two. The
five exterior roots, including the ninth, are all local units. -/
theorem local_cross {p : ℕ} [Fact p.Prime] {a b c e d : ℤ}
    (rect : a^3+e^3=b^3+c^3)
    (good3 : (3:ZMod p)≠0)
    (good : ∀ i j, (corner a b c e i j : ZMod p)≠0)
    (ud : (d:ZMod p)≠0) (i j : Fin 2) :
    let B := (corner a b c e i 0)^3
    let C := (corner a b c e 0 j)^3
    let X := B+(p:ℤ)
    let U := C+d*(p:ℤ)^2
    ∃ roots : Fin 5 → ℤ_[p],
      (∀ l, (roots l)^3=(exterior (a^3) (b^3-a^3) (c^3-a^3) X U l : ℤ)) ∧
      (∀ l, IsUnit (roots l)) ∧ (X-B)*(U-C)=d*(p:ℤ)^3 ∧
      padicValInt p (X-B)=1 ∧ padicValInt p (U-C)=2 := by
  dsimp only
  let B := (corner a b c e i 0)^3
  let C := (corner a b c e 0 j)^3
  let X := B+(p:ℤ)
  let U := C+d*(p:ℤ)^2
  let T := exterior (a^3) (b^3-a^3) (c^3-a^3) X U
  have residue (l : Fin 5) : (T l:ZMod p)=(seeds a b c e i j l:ZMod p)^3 := by
    have e0 := congrArg (fun z : ℤ => (z:ZMod p)) (seed_values rect i j l)
    rw [Int.cast_pow] at e0
    rw [e0]
    fin_cases l <;> simp [T,exterior,X,U,B,C,Matrix.cons_val_two]
  have un (l : Fin 5) : (seeds a b c e i j l:ZMod p)≠0 := by
    fin_cases l
    · exact good i 0
    · exact good i 1
    · exact good 0 j
    · exact good 1 j
    · exact good i j
  have lift (l : Fin 5) : ∃ t : ℤ_[p], t^3=(T l:ℤ) ∧ IsUnit t := by
    have deriv : ((3*(seeds a b c e i j l)^2:ℤ):ZMod p)≠0 := by
      push_cast
      exact mul_ne_zero good3 (pow_ne_zero _ (un l))
    have ev : (((seeds a b c e i j l)^3-T l:ℤ):ZMod p)=0 := by
      push_cast
      rw [residue,sub_self]
    obtain ⟨t,ct,rt⟩ := RowPrimePatternControl.root_near deriv ev
    exact ⟨t,ct,unit_of_residue (rt ▸ un l)⟩
  choose z hz zu using lift
  refine ⟨z,hz,zu,?_,?_,?_⟩
  · change (X-B)*(U-C)=d*(p:ℤ)^3
    dsimp [X,U]
    ring
  · change padicValInt p (X-B)=1
    rw [show X-B=(p:ℤ) by dsimp [X]; ring,padicValInt_self]
  · change padicValInt p (U-C)=2
    have d0 : d≠0 := by
      intro h
      exact ud (by simp [h])
    have pd : ¬ (p:ℤ)∣d := fun e => ud ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr e)
    have pp : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [show U-C=d*(p:ℤ)^2 by dsimp [U]; ring,
      padicValInt.mul d0 (pow_ne_zero _ pp),padicValInt.eq_zero_of_not_dvd pd,
      WholeSquareBlackboard.padicValInt_pow pp,padicValInt_self]

/-- Arithmetic Kummer independence from six separating simple divisors.
Each column is detected by one valuation, so a cube relation has all
six coefficients zero modulo three. -/
theorem independent_orders {K : Type*} [Field K]
    (ord : Fin 6 → Kˣ →* Multiplicative ℤ) (v : Fin 6 → Kˣ)
    (separation : ∀ i j, Multiplicative.toAdd (ord i (v j)) = if i=j then 1 else 0)
    (n : Fin 6 → ℕ) {z : Kˣ} (eq : (∏ j, (v j)^(n j)) = z^3) :
    ∀ i, (3:ℤ) ∣ (n i:ℤ) := by
  intro i
  have e := congrArg (fun f => Multiplicative.toAdd (ord i f)) eq
  rw [map_prod,map_pow] at e
  have sum : Multiplicative.toAdd (∏ j, ord i ((v j)^(n j))) = (n i:ℤ) := by
    rw [toAdd_prod,Finset.sum_eq_single i]
    · simp [separation,toAdd_pow,nsmul_eq_mul]
    · intro j _ hj
      simp [separation,toAdd_pow,Ne.symm hj]
    · simp
  rw [sum,toAdd_pow] at e
  exact ⟨_,by simpa [nsmul_eq_mul] using e⟩

#print axioms local_cross
#print axioms independent_orders

end OMA.SemiMagicCubes.WholeSquareCornerMixedLocal
