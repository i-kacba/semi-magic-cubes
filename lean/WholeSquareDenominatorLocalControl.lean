import SixGapSharpness
import ResearchClaims

/-! Exact local cubes sharing an ordered table of positive integer values.
The maximum has arbitrary positive valuation and every other root is a unit. -/
namespace OMA.SemiMagicCubes.WholeSquareDenominatorLocalControl

open ResearchClaims

def height (p s : ℕ) : ℤ := (p:ℤ)^(s+1)
private def spacing (p s : ℕ) : ℤ := (p:ℤ)^(3*s+1)
private def tag (i : Fin 3) : ℤ := if i=2 then 0 else 1

def values (p s : ℕ) (i j : Fin 3) : ℤ :=
  height p s ^ 3-(8-3*(i.val:ℤ)-(j.val:ℤ))*spacing p s+tag i+tag j

theorem additive (p s : ℕ) : SixGapSharpness.IsAdditive (values p s) := by
  intro i j
  unfold values
  ring

theorem top_value (p s : ℕ) : values p s 2 2=height p s ^ 3 := by
  norm_num [values,tag]

private theorem underlying_height (p s : ℕ) : height p s ^ 3=(p:ℤ)^2*spacing p s := by
  unfold height spacing
  rw [←pow_mul,←pow_add,show (s+1)*3=2+(3*s+1) by omega]

private theorem spacing_large {p s : ℕ} (big : 5≤p) : 5 ≤ spacing p s := by
  have h : (5:ℤ)≤p := by exact_mod_cast big
  exact h.trans (by
    unfold spacing
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℤ)≤p by omega) (show 1≤3*s+1 by omega))

private theorem tag_bounds (i : Fin 3) : 0≤tag i ∧ tag i≤1 := by
  unfold tag
  split <;> decide

private def label (i j : Fin 3) : ℤ := 3*(i.val:ℤ)+(j.val:ℤ)

private theorem label_inj : label.Injective2 := by
  intro i k j l eq
  unfold label at eq
  have r : i.val=k.val ∧ j.val=l.val := by omega
  exact ⟨Fin.ext r.1, Fin.ext r.2⟩

private theorem label_order {p s : ℕ} (big : 5≤p) {i j k l : Fin 3}
    (lt : label i j<label k l) : values p s i j < values p s k l := by
  have u := mul_le_mul_of_nonneg_right (show 1≤label k l-label i j by omega) (show 0 ≤ spacing p s by
    have := spacing_large (s:=s) big; omega)
  have sl := spacing_large (s:=s) big
  have ei := tag_bounds i
  have ej := tag_bounds j
  have ek := tag_bounds k
  have el := tag_bounds l
  unfold values
  dsimp [label] at u
  linarith only [u,sl,ei.2,ej.2,ek.1,el.1]

theorem value_shape {p s : ℕ} (big : 5≤p) :
    (values p s).Injective2 ∧ (∀ i j, 0<values p s i j) ∧
      (∀ i, StrictMono (values p s i)) ∧ (∀ j, StrictMono (fun i => values p s i j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i k j l eq
    rcases lt_trichotomy (label i j) (label k l) with lt|equ|gt
    · exact False.elim ((label_order big lt).ne eq)
    · exact label_inj equ
    · exact False.elim ((label_order big gt).ne eq.symm)
  · intro i j
    have h : (5:ℤ)≤p := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) h 2
    have sp : 0<spacing p s := (by decide : (0:ℤ)<5).trans_le (spacing_large big)
    have low : (8:ℤ) < (p:ℤ)^2 := by omega
    have mul := mul_pos (sub_pos.mpr low) sp
    have add := add_nonneg (tag_bounds i).1 (tag_bounds j).1
    have IP : (0:ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
    have JP : (0:ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
    unfold values
    rw [underlying_height]
    nlinarith only [mul, add, mul_nonneg IP sp.le, mul_nonneg JP sp.le]
  · intro i j k jk
    apply label_order big
    have q : (j.val:ℤ)<k.val := by exact_mod_cast jk
    unfold label
    omega
  · intro j i k ik
    apply label_order big
    have q : (i.val:ℤ)<k.val := by exact_mod_cast ik
    unfold label
    omega

private theorem value_red {p s : ℕ} (i j : Fin 3) :
    (values p s i j : ZMod p) = (tag i+tag j : ℤ) := by
  unfold values height spacing
  push_cast
  simp

private theorem far_unit_value {p s : ℕ} [pr : Fact p.Prime] (i j : Fin 3)
    (a : (i,j)≠(2,2)) : (values p s i j : ZMod p)=1 ∨ (values p s i j : ZMod p)=2 := by
  rw [value_red]
  by_cases i2 : i=2 <;> by_cases j2 : j=2
  · exact False.elim (a (Prod.ext i2 j2))
  · left; simp [tag,i2,j2]
  · left; simp [tag,i2,j2]
  · right; simp [tag,i2,j2]

private theorem unit_cube_lift {p : ℕ} [pr : Fact p.Prime] (big : 5≤p)
    {a v : ℤ} (h : (a : ZMod p)^3=(v : ZMod p)) (nz : (v : ZMod p)≠0) :
    ∃ x : ℤ_[p], x^3=v ∧ PadicInt.toZMod x ≠ 0 := by
  have nz_a : (a : ZMod p)≠0 := by
    intro az
    simp [az] at h
    exact nz h.symm
  have nz3 : (3 : ZMod p)≠0 := by
    have hp : ¬ p∣(3:ℕ) := fun d => (show ¬ p≤3 by omega) (Nat.le_of_dvd (by decide) d)
    exact fun h => hp ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have adj : ¬ (p : ℤ) ∣ 3*a^2 := by
    intro d
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
    push_cast at z
    exact (mul_ne_zero nz3 (pow_ne_zero _ nz_a)) z
  have d : (p:ℤ) ∣ a^3-v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [h,sub_self]
  obtain ⟨x,hx⟩ := SixGapSharpness.cube_of_mod_p adj d
  refine ⟨x,hx,?_⟩
  intro z
  apply nz
  have eq := congrArg PadicInt.toZMod hx
  simp only [map_pow,map_intCast,z,zero_pow (by decide : (3:ℕ)≠0)] at eq
  exact eq.symm

/-- The eight nonpivot roots have full relative denominator depth at the
chosen prime, at every pivot depth. The cube table is positive and ordered
already over the integers. -/
theorem arbitrary_local_depth {p : ℕ} [pr : Fact p.Prime] (big : 5≤p)
    {a : ℤ} (two_cube : (a : ZMod p)^3=2) (s : ℕ) :
    ∃ g : Grid ℤ_[p], g 2 2=(p:ℤ_[p])^(s+1) ∧
      (∀ i j, g i j^3=(values p s i j : ℤ_[p])) ∧
      (∀ i j, (i,j)≠(2,2) → PadicInt.toZMod (g i j) ≠ 0) := by
  have two_nz : (2 : ZMod p)≠0 := by
    have hp : ¬ p∣(2:ℕ) := fun d => (show ¬ p≤2 by omega) (Nat.le_of_dvd (by decide) d)
    exact fun h => hp ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have every (i j : Fin 3) : ∃ x : ℤ_[p], x^3=(values p s i j : ℤ_[p]) ∧
      ((i,j)=(2,2) → x=(p:ℤ_[p])^(s+1)) ∧ ((i,j)≠(2,2) → PadicInt.toZMod x≠0) := by
    by_cases h : (i,j)=(2,2)
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change i=2 at h₁
      change j=2 at h₂
      subst i
      subst j
      refine ⟨_, ?_, fun _ => rfl, fun hn => False.elim (hn rfl)⟩
      rw [top_value, height]
      push_cast <;> rfl
    · rcases far_unit_value (p:=p) (s:=s) i j h with v|v
      · have d : ((1:ℤ) : ZMod p)^3=(values p s i j : ZMod p) := by rw [v]; norm_num
        obtain ⟨x,hx,un⟩ := unit_cube_lift big d (v ▸ one_ne_zero)
        exact ⟨x,hx,fun a => False.elim (h a),fun _ => un⟩
      · obtain ⟨x,hx,un⟩ := unit_cube_lift big (two_cube.trans v.symm) (v ▸ two_nz)
        exact ⟨x,hx,fun a => False.elim (h a),fun _ => un⟩
  choose g h using every
  exact ⟨g,(h 2 2).2.1 rfl,fun i j => (h i j).1,fun i j => (h i j).2.2⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem inert_five (s : ℕ) : ∃ g : Grid ℤ_[5], g 2 2=(5:ℤ_[5])^(s+1) ∧
    (∀ i j, g i j^3=(values 5 s i j : ℤ_[5])) ∧
    (∀ i j, (i,j)≠(2,2) → PadicInt.toZMod (g i j) ≠ 0) :=
  arbitrary_local_depth (p:=5) (a:=3) (by decide) (by decide +kernel) s

theorem split_thirty_one (s : ℕ) : ∃ g : Grid ℤ_[31], g 2 2=(31:ℤ_[31])^(s+1) ∧
    (∀ i j, g i j^3=(values 31 s i j : ℤ_[31])) ∧
    (∀ i j, (i,j)≠(2,2) → PadicInt.toZMod (g i j) ≠ 0) :=
  arbitrary_local_depth (p:=31) (a:=4) (by decide) (by decide +kernel) s

#print axioms additive
#print axioms value_shape
#print axioms arbitrary_local_depth
#print axioms inert_five
#print axioms split_thirty_one

end OMA.SemiMagicCubes.WholeSquareDenominatorLocalControl
