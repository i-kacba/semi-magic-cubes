import WholeSquarePrymCharacters
import SlopeQuarticReverseModuli
import WholeSquareSelmerNorms

/-! Rational two-descent character on both axes, and the shared middle ordinate. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerCross
open ResearchClaims RowSlopeSquare SlopeQuarticFibers SlopeQuarticReverse WholeSquarePrymCharacters

theorem all_pair_characters {g : Grid ℚ} (hg : SortedRootGrid g) :
    ∃ (l : ℚ) (z : Fin 3 → ℚ), l=1/ratio g ∧
      (∀ i, z i≠0 ∧ pencil (slope g i) l= -3*(z i)^2) ∧
      ∀ i j, pencil (slope g i) l*pencil (slope g j) l=(3*z i*z j)^2 := by
  obtain ⟨y,d,hy,_,_⟩ := nine_cell_lifts hg
  have kp : 0<ratio g := div_pos (gap_pos hg (by decide : (0:Fin 3)<2))
    (gap_pos hg (by decide : (0:Fin 3)<1))
  let l := 1/ratio g
  have lp : 0<l := one_div_pos.mpr kp
  let z := fun i => l*y i/3
  have each (i) : z i≠0 ∧ pencil (slope g i) l= -3*(z i)^2 := by
    obtain ⟨_,_,_,_,yp,ys,_⟩ := (hy i).1
    have e := inverse_disc (q:=slope g i) lp.ne'
    have rev : 1/l=ratio g := by simp [l]
    rw [rev,←disc_eq,←ys] at e
    exact ⟨(div_pos (mul_pos lp yp) (by norm_num)).ne',by dsimp [z]; linarith only [e]⟩
  refine ⟨l,z,rfl,each,fun i j => ?_⟩
  rw [(each i).2,(each j).2]; ring

theorem transposed_characters {g : Grid ℚ} (hg : SortedRootGrid g) :
    ∃ z : Fin 3 → ℚ, ∀ j, z j≠0 ∧
      pencil (slope (fun i j => g j i) j) (1/ratio (fun i j => g j i))= -3*(z j)^2 := by
  let t := fun i j => g j i
  have ht : SortedRootGrid t := ⟨fun _ _ _ _ h => (hg.1 h).symm,fun i j => hg.2.1 j i,
    hg.2.2.2.1,hg.2.2.1,fun i j => (hg.2.2.2.2 j i).trans (add_comm _ _)⟩
  obtain ⟨_,z,rfl,h,_⟩ := all_pair_characters ht
  exact ⟨z,h⟩

theorem middle_ordinate {F : Type*} [Field F] {a b c k l s u y : F}
    (ks : l*k=1) (span : s*(c-a)=b-a) (start : u*(c-a)=a)
    (ord : y=6*(k*s-1)*u+3*(k*s^2-1)) :
    l*(c-a)^2*y=3*((b^2-a^2)-l*(c^2-a^2)) := by
  rw [ord]
  linear_combination 6*(c-a)*l*(k*s-1)*start +
    3*l*k*(s*(c-a)+b-a+2*a)*span+3*(b^2-a^2)*ks

theorem shared_middle_square {F : Type*} [Field F] (e a b c d l v x y m : F)
    (h : x=3*((e^2-a^2)-l*(b^2-a^2)))
    (j : y=3*((e^2-c^2)-v*(d^2-c^2))) (cube : e^3=m) :
    x-y=3*(c^2-a^2+v*(d^2-c^2)-l*(b^2-a^2)) ∧
    (x+3*(a^2+l*(b^2-a^2)))^3=27*m^2 := by
  rw [h,j,←cube]; constructor <;> ring

/-- A rational recovered square and rational cube reconstruct the actual center. -/
theorem square_and_cube {F : Type*} [Field F] {r m : F} (nz : r≠0) (h : r^3=m^2) :
    (m/r)^2=r ∧ (m/r)^3=m := by
  rw [div_pow,div_pow,div_eq_iff (pow_ne_zero 2 nz),div_eq_iff (pow_ne_zero 3 nz)]
  constructor
  · linear_combination -h
  · linear_combination -m*h

#print axioms all_pair_characters
#print axioms transposed_characters
#print axioms middle_ordinate
#print axioms shared_middle_square
#print axioms square_and_cube
end OMA.SemiMagicCubes.WholeSquareSelmerCross
