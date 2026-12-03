import WholeSquareRectangleProductRigidity
import WholeSquareShiftCurve

/-! Signed shift quotients and quantitative transfer to coupled rectangles. -/
namespace OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity

open WholeSquareRectangleProductRigidity WholeSquareShiftCurve

/-- The sextic and its derivative have no common zero for distinct nonzero gaps,
including on any characteristic-zero extension. -/
theorem sextic_simple_roots {F : Type*} [Field F] [CharZero F] {h k u : F}
    (hh : h ≠ 0) (hk : k ≠ 0) (hne : h ≠ k)
    (zero : u^6+(4*k-2*h)*u^3+h^2=0)
    (slope : 6*u^5+3*(4*k-2*h)*u^2=0) : False := by
  have hu : u ≠ 0 := by
    intro eq
    exact hh ((pow_eq_zero_iff two_ne_zero).mp (by simpa [eq] using zero))
  have fac : (3*u^2)*(2*u^3+(4*k-2*h))=0 := by linear_combination slope
  have root := (mul_eq_zero.mp fac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))
  have res : 4*k*(h-k)=0 := by
    linear_combination zero-(u^3/2+(4*k-2*h)/4)*root
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hk) (sub_ne_zero.mpr hne)) res

/-- Simultaneous scaling of the gaps gives the geometric cubic twist. -/
theorem sextic_twist {F : Type*} [Field F] {r h k u v : F} (hr : r ≠ 0) :
    (r^3*v)^2 = (r*u)^6+(4*(r^3*k)-2*(r^3*h))*(r*u)^3+(r^3*h)^2 ↔
      v^2 = u^6+(4*k-2*h)*u^3+h^2 := by
  have eq :
      (r*u)^6+(4*(r^3*k)-2*(r^3*h))*(r*u)^3+(r^3*h)^2 =
        r^6*(u^6+(4*k-2*h)*u^3+h^2) := by ring
  rw [eq, mul_pow, ← pow_mul]
  exact mul_right_inj' (pow_ne_zero _ hr)

def sexticPoints (h k : ℚ) : Set (ℚ × ℚ) :=
  {p | Sextic h k p.1 p.2}

def regularRoots (a b : ℚ) : Set ℚ :=
  {x | x ∈ twoShiftRoots a b ∧ x^3+b^3-1 ≠ 0}

/-- The signed quotient retains the start in its two affine coordinates. -/
theorem transfer_to_sextic {a b : ℚ}
    (geom : (sexticPoints (a^3-1) (b^3-1)).Finite) :
    (regularRoots a b).Finite ∧
      (regularRoots a b).ncard ≤ (sexticPoints (a^3-1) (b^3-1)).ncard := by
  classical
  have lifts (x : ℚ) :
      ∃ y z : ℚ, x ∈ regularRoots a b →
        y^3=x^3+a^3-1 ∧ z^3=x^3+b^3-1 ∧ z ≠ 0 := by
    by_cases hx : x ∈ regularRoots a b
    · obtain ⟨⟨⟨y, hy⟩, ⟨z, hz⟩⟩, hn⟩ := hx
      refine ⟨y, z, fun _ => ⟨hy, hz, ?_⟩⟩
      intro hz0
      apply hn
      simpa [hz0] using hz.symm
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  choose y z eqs using lifts
  let mark (x : ℚ) := x*y x/z x
  let f (x : ℚ) := (mark x, 2*x^3+(a^3-1)-(mark x)^3)
  have maps : Set.MapsTo f (regularRoots a b) (sexticPoints (a^3-1) (b^3-1)) := by
    intro x hx
    obtain ⟨hy, hz, hzn⟩ := eqs x hx
    change Sextic (a^3-1) (b^3-1) (mark x) (2*x^3+(a^3-1)-(mark x)^3)
    apply sextic_iff.mpr
    unfold QuotientAt mark
    rw [show x^3+(a^3-1)=y x^3 by linarith,
      show x^3+(b^3-1)=z x^3 by linarith, div_pow, mul_pow]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hzn)).symm
  have inj : Set.InjOn f (regularRoots a b) := by
    intro x _ x' _ eq
    have h₁ : mark x = mark x' := congrArg Prod.fst eq
    have h₂ : 2*x^3+(a^3-1)-(mark x)^3 = 2*x'^3+(a^3-1)-(mark x')^3 :=
      congrArg Prod.snd eq
    rw [h₁] at h₂
    exact (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective (by linarith)
  exact ⟨Set.Finite.of_injOn maps inj geom, Set.ncard_le_ncard_of_injOn f maps inj geom⟩

/-- A uniform sextic point count would give a uniform codegree bound. The
projection to the second arm takes values in the first shift curve. Over
each such value the first arm takes values in a second shift curve. -/
theorem codegree_bound {M : ℕ}
    (G : ∀ h k : ℚ, h ≠ 0 → k ≠ 0 → h ≠ k →
      (sexticPoints h k).Finite ∧ (sexticPoints h k).ncard ≤ M)
    {a a' b : ℚ} (ha : a ≠ 1) (ha' : a' ≠ 1) (haa' : a ≠ a') (hb : b ≠ 1)
    {R : Set (ℚ × ℚ)} (cross : ∀ p ∈ R, p.2 ∈ regularRoots a a')
    (own_cross : ∀ p ∈ R, p.2 ≠ 1 ∧ b ≠ p.2 ∧ p.1 ∈ regularRoots b p.2) :
    R.Finite ∧ R.ncard ≤ M^2 := by
  classical
  have cube : Function.Injective (fun x : ℚ => x^3) :=
    (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
  have shifts {x y : ℚ} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
      (regularRoots x y).Finite ∧ (regularRoots x y).ncard ≤ M := by
    have x0 : x^3-1 ≠ 0 := by
      intro he
      exact hx (cube (by simpa using sub_eq_zero.mp he))
    have y0 : y^3-1 ≠ 0 := by
      intro he
      exact hy (cube (by simpa using sub_eq_zero.mp he))
    obtain ⟨fin, cap⟩ := G _ _ x0 y0 (fun he => hxy (cube (sub_left_inj.mp he)))
    obtain ⟨hs, hc⟩ := transfer_to_sextic fin
    exact ⟨hs, hc.trans cap⟩
  let D : Set ℚ := {d | d ∈ regularRoots a a' ∧ d ≠ 1 ∧ b ≠ d}
  have subD : D ⊆ regularRoots a a' := fun _ h => h.1
  obtain ⟨f0, c0⟩ := shifts ha ha' haa'
  have hf : D.Finite := f0.subset subD
  let T (d : ℚ) : Set (ℚ × ℚ) := (regularRoots b d) ×ˢ ({d} : Set ℚ)
  have sub : R ⊆ ⋃ d ∈ hf.toFinset, T d := by
    intro p hp
    obtain ⟨hd, hbd, hc⟩ := own_cross p hp
    exact Set.mem_iUnion₂.mpr ⟨p.2, hf.mem_toFinset.mpr ⟨cross p hp, hd, hbd⟩, hc, rfl⟩
  have bound (d : ℚ) (hd : d ∈ hf.toFinset) : (T d).Finite ∧ (T d).ncard ≤ M := by
    have hd' := hf.mem_toFinset.mp hd
    obtain ⟨f, c⟩ := shifts hb hd'.2.1 hd'.2.2
    exact ⟨f.prod (Set.finite_singleton d), by simpa [T, Set.ncard_prod] using c⟩
  have finite : (⋃ d ∈ hf.toFinset, T d).Finite :=
    hf.toFinset.finite_toSet.biUnion fun d hd => (bound d hd).1
  have coeD : (↑hf.toFinset : Set ℚ) = D := by
    ext d
    exact hf.mem_toFinset
  have cardD : hf.toFinset.card = D.ncard := by
    rw [← Set.ncard_coe_finset, coeD]
  refine ⟨finite.subset sub, (Set.ncard_le_ncard sub finite).trans ?_⟩
  calc
    _ ≤ ∑ d ∈ hf.toFinset, (T d).ncard := hf.toFinset.set_ncard_biUnion_le T
    _ ≤ ∑ _ ∈ hf.toFinset, M := Finset.sum_le_sum fun d hd => (bound d hd).2
    _ = D.ncard*M := by simp [cardD]
    _ ≤ M^2 := by rw [pow_two]; exact Nat.mul_le_mul_right M ((Set.ncard_le_ncard subD f0).trans c0)

/-- On a curve where effective degree-two divisors are unique in their
linear equivalence classes, the Abel difference identifies the ordered
pair away from the diagonal. Riemann--Roch and the absence of a g¹₂
provide the hypothesis on sums. -/
theorem difference_pair_inj {C G : Type*} [AddCommGroup G] (f : C → G)
    (sums : ∀ a b c d, f a+f b=f c+f d → (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    {p q p' q' : C} (ne : p ≠ q) (e : f p-f q=f p'-f q') :
    p=p' ∧ q=q' := by
  have sum : f p+f q'=f p'+f q := by
    calc
      _ = (f p-f q)+(f q+f q') := by abel
      _ = _ := by rw [e]; abel
  rcases sums p q' p' q sum with ⟨hp,hq⟩ | ⟨hp,_⟩
  · exact ⟨hp,hq.symm⟩
  · exact (ne hp).elim

/-- The abstract infinite matching has empty common neighborhoods for all
distinct vertices on either side. Its edges are indexed injectively. -/
theorem matching_codegree_zero :
    (∀ i j : ℕ, i ≠ j → {k : ℕ | k = i ∧ k = j} = ∅) ∧
      Function.Injective (fun i : ℕ => (i, i)) := by
  refine ⟨?_, fun _ _ h => congrArg Prod.fst h⟩
  intro i j ne
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro k ⟨hi, hj⟩
  exact ne (hi.symm.trans hj)

end OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity

#print axioms OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity.sextic_simple_roots
#print axioms OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity.sextic_twist
#print axioms OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity.transfer_to_sextic
#print axioms OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity.codegree_bound
#print axioms OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity.difference_pair_inj
#print axioms OMA.SemiMagicCubes.WholeSquareCoupledRectangleUniformity.matching_codegree_zero
