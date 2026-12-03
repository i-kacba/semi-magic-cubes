import WholeSquareXiaoEightGap
import WholeSquareUnequalAxisMinor

/-! A full local lift in which only the two nonunit rows decide the third depth. -/
namespace OMA.SemiMagicCubes.WholeSquareUnequalAxisLocal

open ResearchClaims WholeSquareMixedDistortion
open WholeSquareXiaoEightGap (knownRoots)

abbrev I := Fin 3

def area {A : Type*} [CommRing A] (x y : I → A) :=
  (x 1-x 0)*(y 2-y 1)-(x 2-x 1)*(y 1-y 0)

private def grid {A : Type} [CommRing A] (P : A) (x y t : I → A) : Grid A :=
  ![fun j => 1+P^3*t j,fun j => P*x j,fun j => P*y j]

private theorem mixed_grid {A : Type} [CommRing A] (P : A) (x y t : I → A) :
    mixedDet (grid P x y t)=P^2*(area x y+P^2*(area t x-area t y)) := by
  change
    (1+P^3*t 1+P*x 0-(1+P^3*t 0)-P*x 1)*(P*x 2+P*y 1-P*x 1-P*y 2)-
    (1+P^3*t 2+P*x 1-(1+P^3*t 1)-P*x 2)*(P*x 1+P*y 0-P*x 0-P*y 1)=_
  unfold area
  ring

private theorem row_two_cube_offsets (n : ℤ) (j : I) :
    (knownRoots n 0 j)^3-(knownRoots n 0 0)^3 =
    (knownRoots n 1 j)^3-(knownRoots n 1 0)^3 := by
  have h := WholeSquarePivotDenominatorEscape.additive n 1 j
  fin_cases j <;> simp [knownRoots,WholeSquarePivotDenominatorEscape.ellipse] at h ⊢ <;>
    linarith only [h]

private theorem high_root {p : ℕ} [pr : Fact p.Prime] (h3 : p≠3)
    {r : ℕ} (rp : 0<r) (A : ℤ) :
    ∃ t : ℤ_[p], (1+(p:ℤ_[p])^(3*r)*t)^3=1+(p:ℤ_[p])^(3*r)*(A:ℤ_[p]) := by
  have three : (3:ZMod p)≠0 := by
    intro d
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp d
    exact h3 ((Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_three).mp hd)
  obtain ⟨z,hz,hr⟩ := RowPrimePatternControl.root_near (p:=p) (u:=1+(p:ℤ)^(3*r)*A) (A:=1)
    (by simpa using three) (by
      push_cast
      rw [ZMod.natCast_self,zero_pow (by omega : 3*r≠0)]
      ring)
  have unit : ¬ (p:ℤ_[p])∣z^2+z+1 := by
    rintro ⟨u,hu⟩
    have e := congrArg PadicInt.toZMod hu
    rw [map_add,map_add,map_pow,hr,Int.cast_one,map_one,map_mul,map_natCast,
      ZMod.natCast_self,zero_mul] at e
    exact three (by linear_combination e)
  have fact : (z-1)*(z^2+z+1)=(p:ℤ_[p])^(3*r)*(A:ℤ_[p]) := by
    push_cast at hz
    linear_combination hz
  have d : (p:ℤ_[p])^(3*r)∣(z-1)*(z^2+z+1) := ⟨_,fact⟩
  obtain ⟨t,ht⟩ := (PadicInt.prime_p.coprime_iff_not_dvd.mpr unit).pow_left.dvd_of_dvd_mul_right d
  have e : z=1+(p:ℤ_[p])^(3*r)*t := by linear_combination ht
  refine ⟨t,?_⟩
  rw [←e]
  push_cast at hz
  exact hz

/-- The nonunit rows come from the same rational eight-root ellipse. When
their normalized area is a unit the mixed determinant has exact depth `2*r`. -/
theorem exact_double_row_lift {p : ℕ} [pr : Fact p.Prime] (h3 : p≠3)
    {r : ℕ} (rp : 0<r) {n : ℤ}
    (unit : (area (A:=ℤ) (knownRoots n 0) (knownRoots n 1):ZMod p)≠0) :
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧
      (∀ i j k, (p:ℤ_[p])^r∣g i k-g i j) ∧
      PadicInt.toZMod (g 1 0-g 0 0)≠0 ∧
      ∃ D : ℤ_[p], mixedDet g=(p:ℤ_[p])^(2*r)*D ∧ PadicInt.toZMod D≠0 := by
  let P := (p:ℤ_[p])^r
  let a := knownRoots n 0
  let b := knownRoots n 1
  let x (j : I) : ℤ_[p] := a j
  let y (j : I) : ℤ_[p] := b j
  choose t ht using fun j : I => high_root h3 rp (a j^3-a 0^3)
  let g := grid P x y t
  have h (j : I) : (1+P^3*t j)^3=1+P^3*(x j^3-x 0^3) := by
    have e := ht j
    push_cast at e
    simpa only [P,x,pow_mul,Nat.mul_comm] using e
  have offsets (j : I) : x j^3-x 0^3=y j^3-y 0^3 := by
    dsimp only [x,y,a,b]
    exact_mod_cast row_two_cube_offsets n j
  have pp : PadicInt.toZMod P=0 := by
    dsimp only [P]
    rw [map_pow,map_natCast,ZMod.natCast_self,zero_pow rp.ne']
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i
    · change (1+P^3*t j)^3+(1+P^3*t 0)^3=(1+P^3*t 0)^3+(1+P^3*t j)^3
      ring
    · change (P*x j)^3+(1+P^3*t 0)^3=(P*x 0)^3+(1+P^3*t j)^3
      rw [h j,h 0]
      ring
    · change (P*y j)^3+(1+P^3*t 0)^3=(P*y 0)^3+(1+P^3*t j)^3
      rw [h 0,h j,offsets j]
      ring
  · intro i j k
    change P∣g i k-g i j
    fin_cases i
    · change P∣1+P^3*t k-(1+P^3*t j)
      exact ⟨P^2*(t k-t j),by ring⟩
    · change P∣P*x k-P*x j
      exact ⟨x k-x j,by ring⟩
    · change P∣P*y k-P*y j
      exact ⟨y k-y j,by ring⟩
  · change PadicInt.toZMod (P*x 0-(1+P^3*t 0))≠0
    simp [pp]
  · refine ⟨area x y+P^2*(area t x-area t y),?_,?_⟩
    · have e := mixed_grid P x y t
      simpa only [g,P,←pow_mul,Nat.mul_comm] using e
    · rw [map_add,map_mul,map_pow,pp,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero]
      dsimp only [area] at unit
      push_cast at unit
      simpa only [area,x,y,a,b,map_mul,map_sub,map_intCast] using unit

/-- Both a split prime and an inert prime occur on the same ellipse point.
The prime 11 provides another inert example at a different point. -/
theorem ellipse_units :
    (area (A:=ℤ) (knownRoots 154 0) (knownRoots 154 1):ZMod 7)≠0 ∧
    (area (A:=ℤ) (knownRoots 154 0) (knownRoots 154 1):ZMod 5)≠0 ∧
    (area (A:=ℤ) (knownRoots 278 0) (knownRoots 278 1):ZMod 11)≠0 := by decide +kernel

#print axioms exact_double_row_lift
#print axioms ellipse_units

end OMA.SemiMagicCubes.WholeSquareUnequalAxisLocal
