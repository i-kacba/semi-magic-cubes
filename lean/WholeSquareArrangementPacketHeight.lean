import AxialGapSearch
import PrimitiveRootGrid

/-! Reconstruction and height from two disjoint four-cell groups. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementPacketHeight

open ResearchClaims

abbrev I := Fin 3
abbrev Cell := I × I

def Additive (g : Cell → ℤ) : Prop :=
  ∀ i k j l : I, g (i,j) + g (k,l) = g (i,l) + g (k,j)

private def low : I → I := ![0,0,1]
private def high : I → I := ![1,2,2]

/-- Diagonal cells occur first, followed by the other diagonal. -/
def corners (r : Cell) : Fin 4 → Cell :=
  ![(low r.1,low r.2),(high r.1,high r.2),(low r.1,high r.2),(high r.1,low r.2)]

private def hits (B : Finset Cell) (r : Cell) : ℕ :=
  (if corners r 0 ∈ B then 1 else 0) + (if corners r 1 ∈ B then 1 else 0) +
  (if corners r 2 ∈ B then 1 else 0) + (if corners r 3 ∈ B then 1 else 0)

private def goodCycle (m : Cell) (B : Finset Cell) (r : Cell) : Prop :=
  (∀ i, corners r i ≠ m) ∧ (hits B r = 1 ∨ hits B r = 2)

private instance (m : Cell) (B : Finset Cell) (r : Cell) : Decidable (goodCycle m B r) := by
  unfold goodCycle
  infer_instance

private def allOmissions (B : Finset Cell) : Prop :=
  ∀ m : Cell, m ∉ B → ∃ r : Cell, goodCycle m B r

private instance (B : Finset Cell) : Decidable (allOmissions B) := by
  unfold allOmissions
  infer_instance

private theorem cycle_mask : ∀ B : Finset Cell, B.card = 4 → allOmissions B := by
  decide +kernel

private def supported (S : Finset Cell) (w : Cell → ℤ) (e : Cell) : ℤ :=
  if e ∈ S then w e else 0

def coefficient (S : Finset Cell) (w : Cell → ℤ) (r : Cell) : ℤ :=
  supported S w (corners r 0) + supported S w (corners r 1) -
  supported S w (corners r 2) - supported S w (corners r 3)

private theorem corners_ne (r : Cell) :
    corners r 0 ≠ corners r 2 ∧ corners r 0 ≠ corners r 3 ∧
    corners r 1 ≠ corners r 2 ∧ corners r 1 ≠ corners r 3 := by
  revert r
  decide +kernel

private theorem coefficient_ne {B : Finset Cell} {v : Cell → ℤ} {r : Cell}
    (h : hits B r = 1 ∨ hits B r = 2)
    (pos : ∀ e ∈ B, 0 < v e) (inj : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → v e ≠ v f) :
    coefficient B v r ≠ 0 := by
  obtain ⟨n02,n03,n12,n13⟩ := corners_ne r
  by_cases h0 : corners r 0 ∈ B <;> by_cases h1 : corners r 1 ∈ B <;>
    by_cases h2 : corners r 2 ∈ B <;> by_cases h3 : corners r 3 ∈ B <;>
    simp [hits, coefficient, supported, h0,h1,h2,h3] at h ⊢
  all_goals
    try have p0 := pos _ h0
    try have p1 := pos _ h1
    try have p2 := pos _ h2
    try have p3 := pos _ h3
    try have d02 := inj _ h0 _ h2 n02
    try have d03 := inj _ h0 _ h3 n03
    try have d12 := inj _ h1 _ h2 n12
    try have d13 := inj _ h1 _ h3 n13
    omega

private theorem coefficient_bound {S : Finset Cell} {w : Cell → ℤ} {M : ℤ}
    (Mn : 0 ≤ M) (h : ∀ e ∈ S, 0 < w e ∧ w e ≤ M) (r : Cell) :
    |coefficient S w r| ≤ 2*M := by
  have b (e) : 0 ≤ supported S w e ∧ supported S w e ≤ M := by
    by_cases he : e ∈ S
    · simpa [supported, he] using ⟨(h e he).1.le, (h e he).2⟩
    · simp [supported, he, Mn]
  obtain ⟨a0,b0⟩ := b (corners r 0)
  obtain ⟨a1,b1⟩ := b (corners r 1)
  obtain ⟨a2,b2⟩ := b (corners r 2)
  obtain ⟨a3,b3⟩ := b (corners r 3)
  apply abs_le.mpr
  unfold coefficient
  constructor <;> omega

private theorem covering {A B : Finset Cell} (disj : Disjoint A B)
    (a4 : A.card = 4) (b4 : B.card = 4) :
    ∃ m : Cell, m ∉ A ∪ B ∧ ∀ e : Cell, e ≠ m → e ∈ A ∪ B := by
  have c : (A ∪ B).card = 8 := by rw [Finset.card_union_of_disjoint disj, a4, b4]
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := A ∪ B) (t := Finset.univ) (by rw [c]; decide)
  have eq : insert m (A ∪ B) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hm, c]
    decide
  exact ⟨m, hm, fun e en => by
    have he : e ∈ insert m (A ∪ B) := by rw [eq]; exact Finset.mem_univ e
    simpa [en] using he⟩

/-- Some rectangle avoiding the omitted cell recovers the relative scale. -/
theorem recover_scale {g u v : Cell → ℤ} {A B : Finset Cell} {a b : ℚ}
    (add : Additive g) (inj : Function.Injective g)
    (disj : Disjoint A B) (a4 : A.card = 4) (b4 : B.card = 4)
    (ap : 0 < a) (vp : ∀ e ∈ B, 0 < v e)
    (ga : ∀ e ∈ A, (g e : ℚ) = a * (u e : ℚ))
    (gb : ∀ e ∈ B, (g e : ℚ) = b * (v e : ℚ)) :
    ∃ r : Cell, (∀ k, corners r k ∈ A ∪ B) ∧ coefficient B v r ≠ 0 ∧
      b / a = -(coefficient A u r : ℚ) / (coefficient B v r : ℚ) := by
  obtain ⟨m, hm, known⟩ := covering disj a4 b4
  obtain ⟨r, avoids, hits_r⟩ := cycle_mask B b4 m (fun h => hm (Finset.mem_union_right A h))
  have bn := coefficient_ne hits_r vp (by
    intro e he f hf ef eq
    apply inj.ne ef
    apply Int.cast_injective (α := ℚ)
    rw [gb e he, gb f hf, eq])
  have piece (e) (he : e ∈ A ∪ B) :
      (g e : ℚ) = a * (supported A u e : ℚ) + b * (supported B v e : ℚ) := by
    rcases Finset.mem_union.mp he with ha | hb
    · have hbn : e ∉ B := fun h => Finset.disjoint_left.mp disj ha h
      simpa [supported, ha, hbn] using ga e ha
    · have han : e ∉ A := fun h => Finset.disjoint_left.mp disj h hb
      simpa [supported, han, hb] using gb e hb
  have kr (k : Fin 4) := known _ (avoids k)
  have rect : (g (corners r 0) : ℚ) + g (corners r 1) =
      (g (corners r 2) : ℚ) + g (corners r 3) := by
    exact_mod_cast add (low r.1) (high r.1) (low r.2) (high r.2)
  rw [piece _ (kr 0), piece _ (kr 1), piece _ (kr 2), piece _ (kr 3)] at rect
  have scale : a * (coefficient A u r : ℚ) + b * (coefficient B v r : ℚ) = 0 := by
    unfold coefficient
    push_cast
    linear_combination rect
  refine ⟨r, kr, bn, ?_⟩
  have bn' : (coefficient B v r : ℚ) ≠ 0 := by exact_mod_cast bn
  apply (div_eq_div_iff ap.ne' bn').mpr
  linarith only [scale]

private theorem next_ne : ∀ i : I, i+1 ≠ i := by decide

private theorem missing_frame {A B : Finset Cell} {m : Cell}
    (known : ∀ e : Cell, e ≠ m → e ∈ A ∪ B) :
    ∃ x y z : Cell, x ∈ A ∪ B ∧ y ∈ A ∪ B ∧ z ∈ A ∪ B ∧
      ∀ g, Additive g → g m + g z = g x + g y := by
  obtain ⟨i,j⟩ := m
  have hi := next_ne i
  have hj := next_ne j
  refine ⟨(i,j+1),(i+1,j),(i+1,j+1),known _ ?_,known _ ?_,known _ ?_,?_⟩
  · intro h
    exact hj (congrArg Prod.snd h)
  · intro h
    exact hi (congrArg Prod.fst h)
  · intro h
    exact hi (congrArg Prod.fst h)
  · exact fun g add => add i (i+1) j (j+1)

/-- Primitivity makes any rational multiplier yielding integral values integral. -/
private theorem integral_multiplier {g : Cell → ℤ} {t : ℚ}
    (pos : ∀ e, 0 < g e) (prim : PrimitiveRoots.Primitive (fun i j => g (i,j)))
    (whole : ∀ e, ∃ n : ℤ, (n : ℚ) = t * (g e : ℚ)) :
    (t.num : ℚ) = t := by
  have dvd (e) : (t.den : ℤ) ∣ g e := by
    obtain ⟨n, hn⟩ := whole e
    have en : (g e : ℚ) ≠ 0 := by exact_mod_cast (pos e).ne'
    have eq : t = (n : ℚ) / (g e : ℚ) := (eq_div_iff en).mpr hn.symm
    rw [eq, ← Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have one : t.den = 1 := by
    by_contra h
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
    exact prim p hp (fun i j => (Int.natCast_dvd.mpr pd).trans (dvd (i,j)))
  exact Rat.coe_int_num_of_den_eq_one one

/-- The product of two bounds for integral representatives controls the
primitive full table, including the omitted cell. -/
theorem primitive_representatives {g u v : Cell → ℤ} {A B : Finset Cell}
    {a b : ℚ} {M N : ℤ}
    (add : Additive g) (inj : Function.Injective g) (pos : ∀ e, 0 < g e)
    (prim : PrimitiveRoots.Primitive (fun i j => g (i,j)))
    (disj : Disjoint A B) (a4 : A.card = 4) (b4 : B.card = 4)
    (ap : 0 < a) (Mp : 0 ≤ M) (Np : 0 ≤ N)
    (ua : ∀ e ∈ A, 0 < u e ∧ u e ≤ M) (vb : ∀ e ∈ B, 0 < v e ∧ v e ≤ N)
    (ga : ∀ e ∈ A, (g e : ℚ) = a * (u e : ℚ))
    (gb : ∀ e ∈ B, (g e : ℚ) = b * (v e : ℚ)) :
    ∀ e, g e ≤ 4*M*N := by
  obtain ⟨r, _, bn, scale⟩ := recover_scale add inj disj a4 b4 ap
    (fun e he => (vb e he).1) ga gb
  let α := coefficient A u r
  let β := coefficient B v r
  let t : ℚ := (β : ℚ) / a
  have ta : t*a = (β : ℚ) := div_mul_cancel₀ _ ap.ne'
  have tb : t*b = -(α : ℚ) := by
    calc
      t*b = (b/a)*(β : ℚ) := by dsimp [t]; ring
      _ = -(α : ℚ) := by rw [scale]; exact div_mul_cancel₀ _ (by exact_mod_cast bn)
  have tn : t ≠ 0 := div_ne_zero (by exact_mod_cast bn) ap.ne'
  have ra (e) (he : e ∈ A) : t*(g e : ℚ) = (β*u e : ℤ) := by
    rw [ga e he, ← mul_assoc, ta, Int.cast_mul]
  have rb (e) (he : e ∈ B) : t*(g e : ℚ) = (-α*v e : ℤ) := by
    rw [gb e he, ← mul_assoc, tb, Int.cast_mul, Int.cast_neg]
  have lifts (e) (he : e ∈ A ∪ B) : ∃ n : ℤ, (n : ℚ) = t*(g e : ℚ) :=
    (Finset.mem_union.mp he).elim (fun h => ⟨_,(ra e h).symm⟩) (fun h => ⟨_,(rb e h).symm⟩)
  obtain ⟨m, _, known⟩ := covering disj a4 b4
  obtain ⟨x,y,z,hx,hy,hz,frame⟩ := missing_frame known
  have eframe : g m + g z = g x + g y := frame g add
  have whole (e) : ∃ n : ℤ, (n : ℚ) = t*(g e : ℚ) := by
    by_cases en : e = m
    · subst e
      obtain ⟨X,hX⟩ := lifts x hx
      obtain ⟨Y,hY⟩ := lifts y hy
      obtain ⟨Z,hZ⟩ := lifts z hz
      have eq : (g m : ℚ) + g z = (g x : ℚ) + g y := by exact_mod_cast eframe
      refine ⟨X+Y-Z, ?_⟩
      push_cast
      rw [hX,hY,hZ]
      linear_combination -t*eq
    · exact lifts e (known _ en)
  have num := integral_multiplier pos prim whole
  have kn : t.num ≠ 0 := by
    intro h
    exact tn (by simpa [h] using num.symm)
  have k1 : (1:ℤ) ≤ |t.num| := by exact (Int.add_one_le_iff).mpr (abs_pos.mpr kn)
  have ki (e) : g e ≤ |t.num*g e| := by
    rw [abs_mul, abs_of_pos (pos e)]
    simpa using mul_le_mul_of_nonneg_right k1 (pos e).le
  have cap (e) (he : e ∈ A ∪ B) : g e ≤ 2*M*N := by
    rcases Finset.mem_union.mp he with ha | hb
    · have eq : t.num*g e = β*u e := by
        apply Int.cast_injective (α := ℚ)
        simpa only [Int.cast_mul, num] using ra e ha
      have h := ki e
      rw [eq, abs_mul, abs_of_pos (ua e ha).1] at h
      have lim := mul_le_mul (coefficient_bound Np vb r) (ua e ha).2
        (ua e ha).1.le (by positivity : 0 ≤ 2*N)
      exact h.trans (by simpa [mul_assoc, mul_comm N M] using lim)
    · have eq : t.num*g e = -α*v e := by
        apply Int.cast_injective (α := ℚ)
        simpa only [Int.cast_mul, Int.cast_neg, num] using rb e hb
      have h := ki e
      rw [eq, abs_mul, abs_neg, abs_of_pos (vb e hb).1] at h
      exact h.trans (mul_le_mul (coefficient_bound Mp ua r) (vb e hb).2
        (vb e hb).1.le (by positivity : 0 ≤ 2*M))
  intro e
  by_cases en : e = m
  · subst e
    linarith only [eframe,cap x hx,cap y hy,pos z]
  · have mn := mul_nonneg Mp Np
    linarith only [cap e (known e en),mn]

def ratioHeight (q : ℚ) : ℕ := max q.num.natAbs q.den

def pivotProduct (g : Cell → ℤ) (S : Finset Cell) (p : Cell) : ℕ :=
  ∏ e ∈ S.erase p, ratioHeight ((g e : ℚ) / (g p : ℚ))

private theorem packet_lift {g : Cell → ℤ} {S : Finset Cell} {p : Cell}
    (pos : ∀ e, 0 < g e) (hp : p ∈ S) :
    ∃ a : ℚ, 0 < a ∧ ∃ w : Cell → ℤ,
      (∀ e ∈ S, 0 < w e ∧ w e ≤ (pivotProduct g S p : ℤ)) ∧
      ∀ e ∈ S, (g e : ℚ) = a * (w e : ℚ) := by
  let q (e) : ℚ := (g e : ℚ)/(g p : ℚ)
  let d (e) : ℕ := (q e).den
  let D : ℕ := ∏ e ∈ S, d e
  let w (e) : ℤ := (q e).num * (∏ x ∈ S.erase e, d x : ℕ)
  have gp : (0 : ℚ) < g p := by exact_mod_cast pos p
  have dp (e) : 0 < d e := (q e).den_pos
  have Dp : 0 < D := Finset.prod_pos (fun e _ => dp e)
  have qpos (e) : 0 < q e := div_pos (by exact_mod_cast pos e) gp
  have np (e) : 0 < (q e).num := by
    have h := (div_pos_iff_of_pos_right (show (0 : ℚ) < d e by exact_mod_cast dp e)).mp
      (show 0 < ((q e).num : ℚ) / (d e : ℚ) by rw [Rat.num_div_den]; exact qpos e)
    exact_mod_cast h
  have eqP : (∏ e ∈ S, ratioHeight (q e)) = pivotProduct g S p := by
    have qp : q p = 1 := div_self gp.ne'
    rw [← Finset.mul_prod_erase S (fun e => ratioHeight (q e)) hp, qp]
    simp [ratioHeight, pivotProduct, q]
  refine ⟨(g p : ℚ)/D, div_pos gp (by exact_mod_cast Dp), w, ?_, ?_⟩
  · intro e he
    have D'e : 0 < ∏ x ∈ S.erase e, d x := Finset.prod_pos (fun x _ => dp x)
    refine ⟨mul_pos (np e) (by exact_mod_cast D'e), ?_⟩
    have leD : (∏ x ∈ S.erase e, d x) ≤ ∏ x ∈ S.erase e, ratioHeight (q x) :=
      Finset.prod_le_prod' (fun x _ => le_max_right _ _)
    have leN : (q e).num.natAbs ≤ ratioHeight (q e) := le_max_left _ _
    have h := Nat.mul_le_mul leN leD
    rw [Finset.mul_prod_erase S (fun x => ratioHeight (q x)) he, eqP] at h
    have en : (q e).num = ((q e).num.natAbs : ℤ) := (Int.natAbs_of_nonneg (np e).le).symm
    dsimp [w]
    rw [en]
    exact_mod_cast h
  · intro e he
    have De : d e * (∏ x ∈ S.erase e, d x) = D := Finset.mul_prod_erase S d he
    have dr : (d e : ℚ) ≠ 0 := by exact_mod_cast (dp e).ne'
    have D' : (D : ℚ) ≠ 0 := by exact_mod_cast Dp.ne'
    have eQ : (q e).num = q e * (d e : ℚ) := by
      exact (div_eq_iff dr).mp (Rat.num_div_den (q e))
    have cleared : (w e : ℚ) = q e * (D : ℚ) := by
      simp only [w, Int.cast_mul, Int.cast_natCast, eQ]
      rw [mul_assoc, ← Nat.cast_mul, De]
    rw [cleared]
    dsimp only [q]
    field_simp

theorem pivot_product_bound {g : Cell → ℤ} {S : Finset Cell} {p : Cell} {R : ℕ}
    (h4 : S.card = 4) (hp : p ∈ S)
    (h : ∀ e ∈ S.erase p, ratioHeight ((g e : ℚ)/(g p : ℚ)) ≤ R) :
    pivotProduct g S p ≤ R^3 := by
  have hc : (S.erase p).card = 3 := by rw [Finset.card_erase_of_mem hp, h4]
  unfold pivotProduct
  calc
    _ ≤ ∏ _e ∈ S.erase p, R := Finset.prod_le_prod' h
    _ = R^3 := by rw [Finset.prod_const, hc]

/-- A weighted two-group estimate from the six non-pivot raw ratios. -/
theorem primitive_ratio_product {g : Cell → ℤ} {A B : Finset Cell} {p q : Cell}
    (add : Additive g) (inj : Function.Injective g) (pos : ∀ e, 0 < g e)
    (prim : PrimitiveRoots.Primitive (fun i j => g (i,j)))
    (disj : Disjoint A B) (a4 : A.card = 4) (b4 : B.card = 4) (hp : p ∈ A) (hq : q ∈ B) :
    ∀ e, g e ≤ 4*(pivotProduct g A p : ℤ)*(pivotProduct g B q : ℤ) := by
  obtain ⟨a, ap, u, ua, ga⟩ := packet_lift pos hp
  obtain ⟨b, _, v, vb, gb⟩ := packet_lift pos hq
  exact primitive_representatives add inj pos prim disj a4 b4 ap (by positivity)
    (by positivity) ua vb ga gb

def values (g : Grid ℤ) (e : Cell) : ℤ := g e.1 e.2 ^ 3

/-- For every pair of disjoint four-cell groups in a whole primitive grid,
a common ratio-height cap gives the bound on every cube, hence also the maximum. -/
theorem cube_grid_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {A B : Finset Cell} {p q : Cell} {R : ℕ}
    (disj : Disjoint A B) (a4 : A.card = 4) (b4 : B.card = 4) (hp : p ∈ A) (hq : q ∈ B)
    (ha : ∀ e ∈ A.erase p, ratioHeight ((values g e : ℚ)/(values g p : ℚ)) ≤ R)
    (hb : ∀ e ∈ B.erase q, ratioHeight ((values g e : ℚ)/(values g q : ℚ)) ≤ R) :
    ∀ e, values g e ≤ 4*(R : ℤ)^6 := by
  have add : Additive (values g) := by
    intro i k j l
    simpa only [values, add_comm (g k j ^ 3)] using AxialSearch.rectangle hg i k j l
  have inj : Function.Injective (values g) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have eq : g i j = g k l :=
      (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun x : ℤ => x ^ 3)).injective h
    obtain ⟨r,s⟩ := hg.1 eq
    subst k
    subst l
    rfl
  have vp (e : Cell) : 0 < values g e := pow_pos (hg.2.1 e.1 e.2) _
  have pr : PrimitiveRoots.Primitive (fun i j => values g (i,j)) := by
    intro l hl all
    exact prim l hl (fun i j => (Nat.prime_iff_prime_int.mp hl).dvd_of_dvd_pow (n := 3) (all i j))
  have cap := primitive_ratio_product add inj vp pr disj a4 b4 hp hq
  have ba : (pivotProduct (values g) A p : ℤ) ≤ (R : ℤ)^3 := by
    exact_mod_cast pivot_product_bound a4 hp ha
  have bb : (pivotProduct (values g) B q : ℤ) ≤ (R : ℤ)^3 := by
    exact_mod_cast pivot_product_bound b4 hq hb
  intro e
  refine (cap e).trans ?_
  calc
    _ ≤ (4*(R : ℤ)^3)*(R : ℤ)^3 := by gcongr
    _ = 4*(R : ℤ)^6 := by ring

private def slope (e : Cell) : ℤ := 10 + 3*(e.1.val : ℤ) + (e.2.val : ℤ)

private def offset (e : Cell) : ℤ := ((e.1.val : ℤ) + 1)^3

/-- An additive family whose nontrivial raw ratios are all large in height. -/
def affineTable (t : ℤ) (e : Cell) : ℤ := slope e*t + offset e

theorem affine_additive (t : ℤ) : Additive (affineTable t) := by
  intro i k j l
  unfold affineTable slope offset
  ring

private theorem affine_coefficients : ∀ e : Cell, 1 ≤ slope e ∧ 0 < offset e := by
  decide +kernel

private theorem affine_determinants : ∀ e f : Cell, e ≠ f →
    let d := slope f*offset e-slope e*offset f
    d ≠ 0 ∧ |d| ≤ 500 := by
  decide +kernel

/-- No pivot choice in this family has a small nontrivial ratio. The
assertion uses value heights and makes no global cube assumption. -/
theorem affine_ratio_lower {t : ℤ} (ht : 0 < t) {e f : Cell} (ef : e ≠ f) :
    t ≤ 500 * (ratioHeight ((affineTable t e : ℚ)/(affineTable t f : ℚ)) : ℤ) := by
  let x := affineTable t e
  let y := affineTable t f
  let q : ℚ := (x : ℚ)/(y : ℚ)
  let d := slope f*offset e-slope e*offset f
  let k := slope f*q.num-slope e*(q.den : ℤ)
  obtain ⟨dn, dcap⟩ := affine_determinants e f ef
  obtain ⟨sf, ofp⟩ := affine_coefficients f
  have lt : t ≤ y := by
    have le := mul_le_mul_of_nonneg_right sf ht.le
    dsimp [y, affineTable]
    linarith only [le, ofp]
  have yp : 0 < y := ht.trans_le lt
  have y0 : (y : ℚ) ≠ 0 := by exact_mod_cast yp.ne'
  have dp : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have d0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have cross : q.num*y = (q.den : ℤ)*x := by
    have qq : ((q.num : ℚ)/(q.den : ℚ)) = (x : ℚ)/(y : ℚ) := Rat.num_div_den q
    have qq' := (div_eq_div_iff d0 y0).mp qq
    rw [mul_comm (x : ℚ)] at qq'
    exact_mod_cast qq'
  have lin : slope f*x - slope e*y = d := by
    dsimp [x,y,affineTable,d]
    ring
  have eq : y*k = (q.den : ℤ)*d := by
    dsimp only [k]
    linear_combination slope f*cross + (q.den : ℤ)*lin
  have kn : k ≠ 0 := by
    intro z
    rw [z,mul_zero] at eq
    exact (mul_ne_zero dp.ne' dn) eq.symm
  have ab := congrArg abs eq
  rw [abs_mul, abs_mul, abs_of_pos yp, abs_of_pos dp] at ab
  have kle : (1 : ℤ) ≤ |k| := by
    have := abs_pos.mpr kn
    omega
  have yk : y ≤ y * |k| := by simpa using mul_le_mul_of_nonneg_left kle yp.le
  have dh : (q.den : ℤ) ≤ (ratioHeight q : ℤ) := by
    exact_mod_cast (le_max_right q.num.natAbs q.den)
  calc
    t ≤ y := lt
    _ ≤ y*|k| := yk
    _ = (q.den : ℤ)*|d| := ab
    _ ≤ (ratioHeight q : ℤ)*500 := mul_le_mul dh dcap (abs_nonneg _) (by positivity)
    _ = _ := mul_comm _ _

#print axioms cycle_mask
#print axioms recover_scale
#print axioms primitive_representatives
#print axioms pivot_product_bound
#print axioms primitive_ratio_product
#print axioms cube_grid_bound
#print axioms affine_additive
#print axioms affine_ratio_lower

end OMA.SemiMagicCubes.WholeSquareArrangementPacketHeight
