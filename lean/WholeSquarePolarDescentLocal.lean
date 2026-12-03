import WholeSquarePolarDescent
import RowPrimePatternControl

/-! All nine cube equations allow different polar cube classes on both axes
over a local field, even with nine distinct integral unit roots. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseRowConjugate

open ResearchClaims

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "F" => ℚ_[7]
local notation "red" => PadicInt.toZMod

def phase : Grid ℤ := ![![2,1,1],![1,4,1],![1,1,2]]

def AdditiveCubes {R : Type} [Ring R] (g : Grid R) : Prop :=
  ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3

def SameAxisClass {R : Type} [Field R] (g : Grid R) : Prop :=
  ∃ J : R, J≠0 ∧ ∀ i, ∃ r : R, r≠0 ∧ rowJ g i=J*r^3

private theorem residue_data :
    (∀ i j, (phase i j : ZMod 7)≠0 ∧ (phase i j : ZMod 7)^3=1) ∧
    (∀ i, rowJ (fun i j => (phase i j : ZMod 7)) i=if i=1 then 5 else 4) ∧
    (∀ j, rowJ (fun j i => (phase i j : ZMod 7)) j=if j=1 then 5 else 4) ∧
    (∀ s : ZMod 7, (5 : ZMod 7)≠4*s^3) := by
  decide +kernel

private theorem dvd_red (x : O) : ((7 : ℕ) : O) ∣ x ↔ red x=0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem unit_red {x : O} (h : red x≠0) : IsUnit x := by
  by_contra hn
  exact h ((dvd_red x).mp ((PadicInt.norm_lt_one_iff_dvd x).mp
    (PadicInt.not_isUnit_iff.mp hn)))

private theorem lift_phase (u : O) (i j : Fin 3) (hu : red u=1) :
    ∃ r : O, r^3=u ∧ red r=(phase i j : ZMod 7) := by
  let a : O := phase i j
  have ra : red a=(phase i j : ZMod 7) := by simp [a]
  have aa : red a≠0 := ra ▸ (residue_data.1 i j).1
  have a3 : (red a)^3=1 := ra ▸ (residue_data.1 i j).2
  have hd : ‖3*a^2‖=1 := by
    apply PadicInt.isUnit_iff.mp (unit_red _)
    simpa only [map_mul,map_pow,map_ofNat] using
      mul_ne_zero (show (3:ZMod 7)≠0 by decide) (pow_ne_zero 2 aa)
  obtain ⟨r,r3,near⟩ := RowPrimePatternControl.hensel_cube_near (a:=a) (u:=u) (by
    rw [hd,one_pow,PadicInt.norm_lt_one_iff_dvd,dvd_red,map_sub,map_pow,a3,hu,sub_self])
  rw [hd,PadicInt.norm_lt_one_iff_dvd,dvd_red,map_sub,sub_eq_zero] at near
  exact ⟨r,r3,near.trans ra⟩

private theorem different_class (u v : O) (ru : red u=4) (rv : red v=5) :
    ¬ ∃ s : F, (v:F)=(u:F)*s^3 := by
  rintro ⟨s,es⟩
  have hu : ‖u‖=1 := PadicInt.isUnit_iff.mp (unit_red (by rw [ru]; decide))
  have hv : ‖v‖=1 := PadicInt.isUnit_iff.mp (unit_red (by rw [rv]; decide))
  have n := congrArg norm es
  rw [norm_mul,norm_pow] at n
  change ‖v‖=‖u‖*‖s‖^3 at n
  rw [hu,hv,one_mul] at n
  have sn : ‖s‖≤1 := (pow_eq_one_iff_of_nonneg (norm_nonneg s) (by decide)).mp n.symm |>.le
  let t : O := ⟨s,sn⟩
  have eq : v=u*t^3 := by
    apply Subtype.ext
    simpa only [PadicInt.coe_mul,PadicInt.coe_pow] using es
  have rd := congrArg red eq
  simp only [map_mul,map_pow,ru,rv] at rd
  exact residue_data.2.2.2 (red t) rd

private theorem no_common {g : Grid O} (hr : red (rowJ g 0)=4) (hs : red (rowJ g 1)=5) :
    ¬ SameAxisClass (fun i j => (g i j : F)) := by
  rintro ⟨J,_,e⟩
  obtain ⟨r,rn,er⟩ := e 0
  obtain ⟨s,_,es⟩ := e 1
  have cJ (i : Fin 3) : ((rowJ (R:=O) g i):F)=rowJ (fun i j => (g i j:F)) i := by
    change PadicInt.Coe.ringHom (rowJ g i)=_
    simp only [rowJ,conjugateNorm,map_add,map_mul,map_pow,map_ofNat,map_sub] <;> rfl
  rw [←cJ 0] at er
  rw [←cJ 1] at es
  apply different_class (rowJ g 0) (rowJ g 1) hr hs
  refine ⟨s/r,?_⟩
  rw [er,es,div_pow]
  field_simp [rn] <;> ring

/-- Every additive value array congruent to 1 in each of its nine cells
has an exact local cube-root array with unequal row and column classes. -/
theorem local_open_failure (v : Grid O)
    (add : ∀ i j, v i j+v 0 0=v i 0+v 0 j)
    (res : ∀ i j, red (v i j)=1) :
    ∃ g : Grid O, (∀ i j, g i j^3=v i j) ∧ AdditiveCubes g ∧
      (∀ i, IsUnit (rowJ g i)) ∧ (∀ j, IsUnit (rowJ (fun i j => g j i) j)) ∧
      ¬ (SameAxisClass (fun i j => (g i j:F)) ∨ SameAxisClass (fun i j => (g j i:F))) := by
  choose g cub branch using fun i j => lift_phase (v i j) i j (res i j)
  have reduced (h : Grid O) (i : Fin 3) :
      red (rowJ h i)= rowJ (fun i j => red (h i j)) i := by
    simp only [rowJ,conjugateNorm,map_add,map_mul,map_pow,map_ofNat,map_sub]
  have rr (i : Fin 3) : red (rowJ g i)=if i=1 then 5 else 4 := by
    rw [reduced]
    simpa only [branch] using residue_data.2.1 i
  have rc (j : Fin 3) : red (rowJ (fun i j => g j i) j)=if j=1 then 5 else 4 := by
    rw [reduced]
    simpa only [branch] using residue_data.2.2.1 j
  have nr : ¬ SameAxisClass (fun i j => (g i j:F)) :=
    no_common (by simpa using rr 0) (by simpa using rr 1)
  have nc : ¬ SameAxisClass (fun i j => (g j i:F)) :=
    no_common (g:=fun i j => g j i) (by simpa using rc 0) (by simpa using rc 1)
  refine ⟨g,cub,?_,?_,?_,not_or.mpr ⟨nr,nc⟩⟩
  · intro i j
    rw [cub,cub,cub,cub]
    exact add i j
  · intro i
    apply unit_red
    rw [rr]
    split <;> decide
  · intro j
    apply unit_red
    rw [rc]
    split <;> decide

noncomputable def localValues (i j : Fin 3) : O := ((1+7*(3*i.val+j.val):ℕ):O)

theorem exact_local_failure :
    ∃ g : Grid O, (∀ i j, g i j^3=localValues i j) ∧ g.Injective2 ∧ AdditiveCubes g ∧
      ¬ (SameAxisClass (fun i j => (g i j:F)) ∨ SameAxisClass (fun i j => (g j i:F))) := by
  have a (i j : Fin 3) : localValues i j+localValues 0 0=localValues i 0+localValues 0 j := by
    unfold localValues
    simp only [Nat.cast_add,Nat.cast_mul]
    norm_num
    ring
  have b (i j : Fin 3) : red (localValues i j)=1 := by
    have seven : red (7:O)=0 := (map_ofNat _ _).trans (by decide : (7:ZMod 7)=0)
    simp [localValues,Nat.cast_add,Nat.cast_mul,seven]
  obtain ⟨g,cub,shape,_,_,fail⟩ := local_open_failure localValues a b
  refine ⟨g,cub,?_,shape,fail⟩
  intro i k j l eq
  have e := congrArg (fun x : O => x^3) eq
  rw [cub,cub] at e
  have n : 1+7*(3*i.val+j.val)=1+7*(3*k.val+l.val) := Nat.cast_inj.mp e
  have hi := i.isLt
  have hk := k.isLt
  have hj := j.isLt
  have hl := l.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

#print axioms local_open_failure
#print axioms exact_local_failure

end OMA.SemiMagicCubes.WholeSquareReverseRowConjugate
