import WholeSquarePolarHeight
import WholeSquareTwistCouplingBounds

/-! A bounded polar coordinate on any one line gives an explicit menu of
projective lines. Shift finiteness then bounds the set of entire grids. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarMenu
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
open WholeSquareTwistCouplingBounds WholeSquarePolarHeight WholeSquareReverseRowConjugate

/-- Apply the inverse polar map to the signed integer triple and make its
first coordinate one. -/
def keyFromPolar (a b c : ℤ) : Fin 3 → ℚ :=
  ![1, ((polar b c a : ℤ):ℚ)/(polar a b c : ℤ), ((polar c a b : ℤ):ℚ)/(polar a b c : ℤ)]

def keys (M : ℤ) : Set (Fin 3 → ℚ) :=
  {k | ∃ a b c : ℤ, 0 < c ∧ c ≤ M ∧ -2*c < a ∧ a < 0 ∧ a < b ∧ b < c ∧
     k=keyFromPolar a b c}

/-- Enumerate the finite menu without computing rational points on a curve. -/
def keyTable (M : ℤ) : Finset (Fin 3 → ℚ) :=
  let I := Finset.Icc (-2*M) M
  ((I ×ˢ (I ×ˢ I)).filter (fun p : ℤ × ℤ × ℤ =>
    0 < p.2.2 ∧ p.2.2 ≤ M ∧ -2*p.2.2 < p.1 ∧ p.1 < 0 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2)).image
      (fun p => keyFromPolar p.1 p.2.1 p.2.2)

theorem table_exact (M : ℤ) (k : Fin 3 → ℚ) : k ∈ keyTable M ↔ k ∈ keys M := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,cp,cm,al,an,ab,bc⟩ := Finset.mem_filter.mp hp
    exact ⟨a,b,c,cp,cm,al,an,ab,bc,rfl⟩
  · rintro ⟨a,b,c,cp,cm,al,an,ab,bc,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(a,b,c),Finset.mem_filter.mpr ⟨?_,cp,cm,al,an,ab,bc⟩,rfl⟩
    have aI : a ∈ Finset.Icc (-2*M) M := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have bI : b ∈ Finset.Icc (-2*M) M := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have cI : c ∈ Finset.Icc (-2*M) M := Finset.mem_Icc.mpr ⟨by omega,cm⟩
    exact Finset.mem_product.mpr ⟨aI,Finset.mem_product.mpr ⟨bI,cI⟩⟩


theorem finite_keys (M : ℤ) : (keys M).Finite := by
  exact (keyTable M).finite_toSet.subset (fun k h => (table_exact M k).mpr h)

theorem line_in_menu {x y z M : ℤ} (xp : 0 < x) (xy : x < y) (yz : y < z)
    (bound : polarLast x y z ≤ M) :
    (![1,(y:ℚ)/x,(z:ℚ)/x] : Fin 3 → ℚ) ∈ keys M := by
  let k := polarContent x y z
  let a := polar x y z/k
  let b := polar y z x/k
  let c := polarLast x y z
  have yp := xp.trans xy
  have xz := xy.trans yz
  have zp := xp.trans xz
  have sp : 0 < x+y+z := by positivity
  have neg : polar x y z < 0 := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_left xy xp,mul_lt_mul_of_pos_left xz yp]
  have kp : 0 < k := by
    dsimp [k,polarContent,content]
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr neg.ne)
  have divs : k ∣ polar x y z ∧ k ∣ polar y z x ∧ k ∣ polar z x y := by
    simp only [k,polarContent,content,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact ⟨Nat.gcd_dvd_left ..,(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..),
      (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)⟩
  have ea : k*a=polar x y z := Int.mul_ediv_cancel' divs.1
  have eb : k*b=polar y z x := Int.mul_ediv_cancel' divs.2.1
  have ec : k*c=polar z x y := Int.mul_ediv_cancel' divs.2.2
  have cp : 0 < c := (inverse_height xp xy yz).1
  have lower : -2*c < a := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    rw [show k*(-2*c)= -2*(k*c) by ring,ec,ea]
    dsimp [polar]
    nlinarith only [sq_nonneg (z-x),mul_pos (sub_pos.mpr yz) (show 0 < 2*x+z by positivity)]
  have an : a < 0 := by apply (mul_lt_mul_iff_right₀ kp).mp; rwa [mul_zero,ea]
  have ab : a < b := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    rw [ea,eb]; dsimp [polar]
    nlinarith only [mul_pos (sub_pos.mpr xy) sp]
  have bc : b < c := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    rw [eb,ec]; dsimp [polar]
    nlinarith only [mul_pos (sub_pos.mpr yz) sp]
  refine ⟨a,b,c,cp,bound,lower,an,ab,bc,?_⟩
  let J := conjugateNorm x y z
  have jp : 0 < J := by
    have e : 2*J=(x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) := by dsimp [J,conjugateNorm]; ring
    have sq := sq_pos_of_pos (sub_pos.mpr xz)
    nlinarith only [e,mul_pos sp (show 0 < (x-y)^2+(y-z)^2+(z-x)^2 by positivity)]
  have ax : k^2*polar a b c = x*J := by
    rw [show k^2*polar a b c=polar (k*a) (k*b) (k*c) by unfold polar; ring,ea,eb,ec]
    exact polar_involution x y z
  have ay : k^2*polar b c a = y*J := by
    rw [show k^2*polar b c a=polar (k*b) (k*c) (k*a) by unfold polar; ring,eb,ec,ea]
    dsimp [J,polar,conjugateNorm]; ring
  have az : k^2*polar c a b = z*J := by
    rw [show k^2*polar c a b=polar (k*c) (k*a) (k*b) by unfold polar; ring,ec,ea,eb]
    dsimp [J,polar,conjugateNorm]; ring
  have p := pos_of_mul_pos_right (ax ▸ mul_pos xp jp) (sq_nonneg k)
  have ratio {u v : ℤ} (q : k^2*v=u*J) : (u:ℚ)/x=(v:ℚ)/(polar a b c : ℤ) := by
    apply (div_eq_div_iff (by exact_mod_cast xp.ne') (by exact_mod_cast p.ne')).mpr
    exact_mod_cast (show u*polar a b c=v*x by
      apply mul_left_cancel₀ (pow_ne_zero 2 kp.ne')
      linear_combination u*ax-x*q)
  funext j
  fin_cases j
  · rfl
  · exact ratio ay
  · exact ratio az

def smallLines (M : ℤ) : Set (Grid ℤ) := {g ∈ candidates | ∃ i : Fin 3,
    lineLast g i ≤ M ∨ lineLast (fun a b => g b a) i ≤ M}

private theorem row_key {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) {M : ℤ}
    (cap : lineLast g i ≤ M) : colKey i (tr (normalize g)) ∈ keys M := by
  have key := line_in_menu (hg.2.1 i 0) (hg.2.2.1 i (by decide : (0:Fin 3)<1))
    (hg.2.2.1 i (by decide : (1:Fin 3)<2)) cap
  have e : colKey i (tr (normalize g)) = ![1,(g i 1:ℚ)/g i 0,(g i 2:ℚ)/g i 0] := by
    funext j
    have nz : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.2.1 0 0).ne'
    have nx : (g i 0:ℚ)≠0 := by exact_mod_cast (hg.2.1 i 0).ne'
    fin_cases j <;> simp [colKey,tr,WholeSquareProjectiveUniform.normalize,div_div_div_cancel_right₀,nz,nx]
  rwa [e]

/-- Finiteness for the union over all six lines, for every fixed M.
The genus-two rational-point input is explicit. -/
theorem one_line_finite (sh : ShiftFiniteness) (M : ℤ) : (smallLines M).Finite := by
  let S := ⋃ k ∈ keys M, ⋃ i : Fin 3, {h ∈ normalized | colKey i h=k}
  have sf : S.Finite := (finite_keys M).biUnion fun k _ =>
    Set.finite_iUnion fun i => finite_key_fiber sh i k
  apply Set.Finite.of_finite_image _ (normalize_inj.mono (fun _ h => h.1))
  apply ((sf.image tr).union sf).subset
  rintro h ⟨g,⟨hg,i,hrow|hcol⟩,rfl⟩
  · have key := row_key hg.1 i hrow
    exact Or.inl ⟨tr (normalize g),Set.mem_iUnion₂.mpr ⟨_,key,Set.mem_iUnion.mpr
      ⟨i,tr_normalized (normalize_mem hg),rfl⟩⟩,rfl⟩
  · have key := row_key (AxialSearch.transpose_grid hg.1) i hcol
    change colKey i (normalize g) ∈ keys M at key
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,key,Set.mem_iUnion.mpr ⟨i,normalize_mem hg,rfl⟩⟩)

/-- An infinite primitive family must eventually escape any prescribed
bound on all six coordinates simultaneously, in the cofinite sense. -/
theorem all_large_outside_finite (sh : ShiftFiniteness) (M : ℤ) :
    ∃ S : Set (Grid ℤ), S.Finite ∧ ∀ g ∈ candidates, g ∉ S → ∀ i : Fin 3,
      M < lineLast g i ∧ M < lineLast (fun a b => g b a) i := by
  refine ⟨smallLines M,one_line_finite sh M,?_⟩
  intro g hg outside i
  exact ⟨lt_of_not_ge (fun h => outside ⟨hg,i,Or.inl h⟩),
    lt_of_not_ge (fun h => outside ⟨hg,i,Or.inr h⟩)⟩

#print axioms table_exact
#print axioms finite_keys
#print axioms line_in_menu
#print axioms one_line_finite
#print axioms all_large_outside_finite
end OMA.SemiMagicCubes.WholeSquarePolarMenu
