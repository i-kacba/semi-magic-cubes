import WholeSquareSumsetAmplification

/-! Bounded-height grid counting through a rectangle and two gap divisors. -/
namespace OMA.SemiMagicCubes.WholeSquareDeterminantCount

open ResearchClaims AxialSearch

abbrev Rectangle := Fin 2 → Fin 2 → ℤ

def anchor (g : Grid ℤ) : Rectangle :=
  fun i j => g (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)

def horizontal (r : Rectangle) : ℤ := (r 0 1)^3-(r 0 0)^3
def vertical (r : Rectangle) : ℤ := (r 1 0)^3-(r 0 0)^3

def farHorizontal (g : Grid ℤ) : ℤ := g 2 1-g 2 0
def farVertical (g : Grid ℤ) : ℤ := g 1 2-g 0 2

def Box (B : ℕ) := {g : Grid ℤ // SortedRootGrid g ∧ g 2 2 ≤ (B : ℤ)}

def RectangleBox (B : ℕ) : Set Rectangle :=
  {r | (∀ i j, 0 < r i j ∧ r i j ≤ (B : ℤ)) ∧ r.Injective2 ∧
    (r 0 0)^3+(r 1 1)^3=(r 0 1)^3+(r 1 0)^3}

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

theorem anchor_in_box (B : ℕ) (G : Box B) : anchor G.val ∈ RectangleBox B := by
  have hg := G.property.1
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine ⟨hg.2.1 _ _,?_⟩
    apply le_trans _ G.property.2
    exact ((hg.2.2.1 _).monotone (show Fin.castLE (by decide : 2 ≤ 3) j ≤ 2 by omega)).trans
      ((hg.2.2.2.1 _).monotone (show Fin.castLE (by decide : 2 ≤ 3) i ≤ 2 by omega))
  · intro i k j l e
    obtain ⟨ei, ej⟩ := hg.1 e
    exact ⟨Fin.castLE_injective _ ei, Fin.castLE_injective _ ej⟩
  · change G.val 0 0^3+G.val 1 1^3=G.val 0 1^3+G.val 1 0^3
    rw [add_comm (G.val 0 1^3)]
    exact rectangle hg 0 1 0 1

theorem far_gaps {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 1^3-g 2 0^3=horizontal (anchor g) ∧
    g 1 2^3-g 0 2^3=vertical (anchor g) := by
  constructor
  · change g 2 1^3-g 2 0^3=g 0 1^3-g 0 0^3
    linarith only [rectangle hg 0 2 0 1]
  · change g 1 2^3-g 0 2^3=g 1 0^3-g 0 0^3
    linarith only [rectangle hg 0 1 0 2]

private theorem pair_of_step {a b c d : ℤ} (ap : 0 < a) (cp : 0 < c) (ab : a < b)
    (sd : b-a=d-c) (gap : b^3-a^3=d^3-c^3) : a=c ∧ b=d := by
  have left : a+(b-a)=b := by omega
  have right : c+(b-a)=d := by omega
  have fix := (WholeSquareSumsetAmplification.gap_step_injective ap cp (sub_pos.mpr ab)
    (by rw [left, right]; exact gap)).2
  exact ⟨fix, by omega⟩

/-- The two far steps and the full anchor rectangle determine all nine roots. -/
theorem reconstruct {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (same : anchor g=anchor h) (sh : farHorizontal g=farHorizontal h)
    (sv : farVertical g=farVertical h) : g=h := by
  have gapg := far_gaps hg
  have gaph := far_gaps hh
  rw [same] at gapg
  obtain ⟨e20, e21⟩ := pair_of_step (hg.2.1 2 0) (hh.2.1 2 0)
    (hg.2.2.1 2 (by decide)) sh (gapg.1.trans gaph.1.symm)
  obtain ⟨e02, e12⟩ := pair_of_step (hg.2.1 0 2) (hh.2.1 0 2)
    (hg.2.2.2.1 2 (by decide)) sv (gapg.2.trans gaph.2.symm)
  have e00 : g 0 0=h 0 0 := congrFun (congrFun same 0) 0
  have e01 : g 0 1=h 0 1 := congrFun (congrFun same 0) 1
  have e10 : g 1 0=h 1 0 := congrFun (congrFun same 1) 0
  have e11 : g 1 1=h 1 1 := congrFun (congrFun same 1) 1
  have e22 : g 2 2=h 2 2 := by
    apply cube_mono.injective
    have a := hg.2.2.2.2 2 2
    rw [e00, e20, e02] at a
    linarith only [a, hh.2.2.2.2 2 2]
  funext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem step_mem {a b k : ℤ} (ap : 0 < a) (ab : a < b)
    (gap : b^3-a^3=k) : (b-a).toNat ∈ k.toNat.divisors := by
  have pp := sub_pos.mpr ab
  have kp := gap ▸ sub_pos.mpr (cube_mono ab)
  have step : a+(b-a)=b := by omega
  have dv := (WholeSquareSumsetAmplification.gap_step_injective ap ap pp rfl).1
  rw [step, gap] at dv
  have cast : ((b-a).toNat : ℤ) ∣ (k.toNat : ℤ) := by
    rwa [Int.toNat_of_nonneg pp.le, Int.toNat_of_nonneg kp.le]
  exact Nat.mem_divisors.mpr ⟨by exact_mod_cast cast, by omega⟩

private theorem farHorizontal_mem {g : Grid ℤ} (hg : SortedRootGrid g) :
    (farHorizontal g).toNat ∈ (horizontal (anchor g)).toNat.divisors :=
  step_mem (hg.2.1 2 0) (hg.2.2.1 2 (by decide)) (far_gaps hg).1

private theorem farVertical_mem {g : Grid ℤ} (hg : SortedRootGrid g) :
    (farVertical g).toNat ∈ (vertical (anchor g)).toNat.divisors :=
  step_mem (hg.2.1 0 2) (hg.2.2.2.1 2 (by decide)) (far_gaps hg).2

/-- A cover of the anchors gives a weighted bound for the whole grid.
The weights are the two divisor counts, with every ninth cube enforced. -/
theorem rectangle_count_transfer (B : ℕ) (R : Finset Rectangle)
    (cover : ∀ G : Box B, anchor G.val ∈ R) :
    Nat.card (Box B) ≤ ∑ r ∈ R,
      (horizontal r).toNat.divisors.card * (vertical r).toNat.divisors.card := by
  classical
  let C := Σ r : ↥R, ↥((horizontal r.val).toNat.divisors) × ↥((vertical r.val).toNat.divisors)
  let encode (G : Box B) : C :=
    ⟨⟨anchor G.val, cover G⟩, ⟨_, farHorizontal_mem G.property.1⟩,
      ⟨_, farVertical_mem G.property.1⟩⟩
  have inj : Function.Injective encode := by
    intro G H eq
    have same := congrArg (fun z : C => z.1.val) eq
    have eh := congrArg (fun z : C => z.2.1.val) eq
    have ev := congrArg (fun z : C => z.2.2.val) eq
    change (farHorizontal G.val).toNat=(farHorizontal H.val).toNat at eh
    change (farVertical G.val).toNat=(farVertical H.val).toNat at ev
    have hG : 0 < farHorizontal G.val := sub_pos.mpr (G.property.1.2.2.1 2 (by decide))
    have hH : 0 < farHorizontal H.val := sub_pos.mpr (H.property.1.2.2.1 2 (by decide))
    have vG : 0 < farVertical G.val := sub_pos.mpr (G.property.1.2.2.2.1 2 (by decide))
    have vH : 0 < farVertical H.val := sub_pos.mpr (H.property.1.2.2.2.1 2 (by decide))
    exact Subtype.ext (reconstruct G.property.1 H.property.1 same (by omega) (by omega))
  calc
    Nat.card (Box B) ≤ Nat.card C := Nat.card_le_card_of_injective encode inj
    _ = _ := by
      change Nat.card (Σ r : ↥R, ↥((horizontal r.val).toNat.divisors) ×
        ↥((vertical r.val).toNat.divisors)) = _
      rw [Nat.card_sigma]
      simp only [Nat.card_prod, Nat.card_eq_finsetCard]
      exact Finset.sum_coe_sort R (fun r =>
        (horizontal r).toNat.divisors.card * (vertical r).toNat.divisors.card)

theorem rectangleBox_finite (B : ℕ) : (RectangleBox B).Finite := by
  have f : {r : Rectangle | ∀ i j, r i j ∈ Set.Icc (1:ℤ) (B:ℤ)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply f.subset
  intro r hr i j
  exact ⟨hr.1 i j |>.1, hr.1 i j |>.2⟩

theorem rectangle_box_bound (B : ℕ) :
    Nat.card (Box B) ≤ ∑ r ∈ (rectangleBox_finite B).toFinset,
      (horizontal r).toNat.divisors.card * (vertical r).toNat.divisors.card :=
  rectangle_count_transfer B _ (fun G => (rectangleBox_finite B).mem_toFinset.mpr (anchor_in_box B G))

/-- A geometric line of the diagonal cubic pairs two signed coordinates
whose cubes cancel. Such a line cannot contain a physical rectangle point. -/
theorem signed_pairs_nonzero {r : Rectangle} (h : ∀ i j, 0 < r i j)
    (distinct : r.Injective2) {i j k l : Fin 2} (ne : (i,j) ≠ (k,l)) (sgn : ℤ)
    (sign : sgn=1 ∨ sgn= -1) : (r i j)^3+sgn*(r k l)^3 ≠ 0 := by
  intro eq
  rcases sign with rfl | rfl
  · have a := pow_pos (h i j) 3
    have b := pow_pos (h k l) 3
    linarith
  · have e := cube_mono.injective (show r i j^3=r k l^3 by linarith)
    obtain ⟨a,b⟩ := distinct e
    exact ne (Prod.ext a b)

/-- The repeated-column plane exhibits the large-width, unit-difference
regime on the cubic variety. The distinctness hypothesis removes it. -/
theorem plane_control (N : ℤ) (large : 2 < N) :
    let g : Grid ℤ := fun i _ => (![1,2,N] : Fin 3 → ℤ) i
    (∀ i j, 0 < g i j) ∧ PrimitiveRoots.Primitive g ∧
    (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧
    (∀ D : ℤ, 0 < D → (∀ i j, D ∣ g i j-g 0 0) → D=1) ∧
    g 2 2=N ∧ g 2 2-g 0 0=N-1 ∧ ¬ g.Injective2 := by
  dsimp only
  refine ⟨?_, ?_, fun _ _ => rfl, ?_, rfl, rfl, ?_⟩
  · intro i j
    fin_cases i
    · norm_num
    · norm_num
    · simpa using (show 0 < N by omega)
  · intro p pp all
    have one : (p:ℤ) ∣ (1:ℤ) := all 0 0
    exact pp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp one))
  · intro D dp hd
    have one : D ∣ (1:ℤ) := hd 1 0
    exact le_antisymm (Int.le_of_dvd (by decide) one) (by omega)
  · intro inj
    exact (by decide : (0:Fin 3) ≠ 1) (inj (a₁ := 0) (a₂ := 0) (b₁ := 0) (b₂ := 1) rfl).2

/-- In a fixed finite-dimensional space of restrictions, a nonzero
auxiliary form for every height box gives one form for all the boxes. -/
theorem uniform_auxiliary {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (vanishing : ℕ → Submodule K V)
    (anti : Antitone vanishing) (nonzero : ∀ n, vanishing n ≠ ⊥) :
    ∃ v : V, v ≠ 0 ∧ ∀ n, v ∈ vanishing n := by
  let f : ℕ →o (Submodule K V)ᵒᵈ := ⟨fun n => OrderDual.toDual (vanishing n),
    fun _ _ h => anti h⟩
  obtain ⟨N, fixed⟩ := IsArtinian.monotone_stabilizes f
  have ex : ∃ v : V, v ∈ vanishing N ∧ v ≠ 0 := by
    by_contra! h
    exact nonzero N ((vanishing N).eq_bot_iff.mpr h)
  obtain ⟨v, hv, vn⟩ := ex
  refine ⟨v, vn, fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact anti hn hv
  · have eq : vanishing N = vanishing n := congrArg OrderDual.ofDual (fixed n hn)
    exact eq ▸ hv

#print axioms anchor_in_box
#print axioms far_gaps
#print axioms reconstruct
#print axioms rectangle_count_transfer
#print axioms rectangleBox_finite
#print axioms rectangle_box_bound
#print axioms signed_pairs_nonzero
#print axioms plane_control
#print axioms uniform_auxiliary

end OMA.SemiMagicCubes.WholeSquareDeterminantCount
