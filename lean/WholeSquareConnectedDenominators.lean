import WholeSquareTwistMenuDescentStripHeight

/-! A connected set of normalized cells determines the common denominator
of a primitive cube grid. Rows and columns are the two classes of vertices. -/
namespace OMA.SemiMagicCubes.WholeSquareConnectedDenominators

open ResearchClaims PrimitiveRoots

abbrev Cell := Fin 3 × Fin 3

/-- Every two-colouring constant across the selected edges is constant everywhere. -/
def Connects (E : Finset Cell) : Prop :=
  ∀ r c : Fin 3 → Bool, (∀ a ∈ E, r a.1 = c a.2) → ∀ i j, r i = c j

private theorem agrees {α : Type*} [DecidableEq α] {E : Finset Cell} (conn : Connects E)
    {r c : Fin 3 → α} (eq : ∀ a ∈ E, r a.1 = c a.2) (i j : Fin 3) : r i = c j := by
  let f (z : α) := decide (r i = z)
  have h := conn (fun k => f (r k)) (fun l => f (c l))
    (fun a ha => congrArg f (eq a ha)) i j
  simpa [f] using h

/-- A common prime on a spanning connected set forces divisibility everywhere. -/
theorem connected_primitive {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {E : Finset Cell} (conn : Connects E) {p : ℕ} (hp : p.Prime) :
    ¬∀ a ∈ E, (p:ℤ) ∣ g a.1 a.2 := by
  intro all
  let v (i j : Fin 3) : ZMod p := ((g i j ^ 3 : ℤ) : ZMod p)
  have eq (i j : Fin 3) : v i 0 - (v 0 0 - v 0 j) = v i j := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (hg.2.2.2.2 i j)
    dsimp [v]; push_cast at h ⊢; linear_combination -h
  have marks (a : Cell) (ha : a ∈ E) : v a.1 0 = v 0 0 - v 0 a.2 := by
    apply sub_eq_zero.mp
    rw [eq]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_pow (all a ha) (by decide : 3 ≠ 0))
  apply prim p hp
  intro i j
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change v i j = 0
  rw [←eq, sub_eq_zero]
  exact agrees conn (r:=fun k => v k 0) (c:=fun l => v 0 0 - v 0 l) marks i j

def denAt (g : Grid ℤ) (D : ℤ) (a : Cell) : ℕ := ((g a.1 a.2 : ℚ)/(D : ℚ)).den

abbrev den (g : Grid ℤ) := denAt g (g 2 2)

/-- Any positive scaling integer is recovered on any connected set. -/
theorem connected_lcm_at {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {D : ℤ} (zpos : 0 < D) {E : Finset Cell} (conn : Connects E) :
    ((E.lcm (denAt g D) : ℕ) : ℤ) = D := by
  let N := E.lcm ((denAt g D))
  have zn : (D : ℚ) ≠ 0 := by exact_mod_cast zpos.ne'
  have nd : N ∣ D.natAbs := by
    apply Finset.lcm_dvd; intro a _
    apply Int.ofNat_dvd_left.mp
    simpa [denAt,Rat.divInt_eq_div] using Rat.den_dvd (g a.1 a.2) D
  have np : 0 < N := Nat.pos_of_dvd_of_pos nd (Int.natAbs_pos.mpr zpos.ne')
  let q : ℚ := N / (D : ℚ)
  have clears (a : Cell) (ha : a ∈ E) : (q.den : ℤ) ∣ g a.1 a.2 := by
    let x : ℚ := (g a.1 a.2 : ℚ)/(D : ℚ)
    obtain ⟨k,hk⟩ : x.den ∣ N := Finset.dvd_lcm ha
    have h : q*(g a.1 a.2 : ℚ) = (x.num*k : ℤ) := by
      calc q*(g a.1 a.2 : ℚ) = x*N := by dsimp [q,x]; ring
           _ = _ := by rw [hk]; push_cast; rw [←mul_assoc,Rat.mul_den_eq_num]
    have gn : (g a.1 a.2 : ℚ) ≠ 0 := by exact_mod_cast (hg.2.1 _ _).ne'
    rw [show q = ((x.num*k : ℤ) : ℚ)/(g a.1 a.2 : ℚ) from (eq_div_iff gn).mpr h,
      ←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have one : q.den=1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    exact connected_primitive hg prim conn hp (fun a ha =>
      (show (p:ℤ) ∣ q.den by exact_mod_cast pd).trans (clears a ha))
  have h := Rat.mul_den_eq_num q
  rw [one] at h; simp only [Nat.cast_one,mul_one] at h
  have zdiv : D ∣ (N:ℤ) := by
    refine ⟨q.num,?_⟩
    apply Int.cast_injective (α:=ℚ); push_cast
    rw [←h]; dsimp [q]; field_simp
  have ndiv : (N:ℤ) ∣ D := Int.ofNat_dvd_left.mpr nd
  exact le_antisymm (Int.le_of_dvd zpos ndiv) (Int.le_of_dvd (by exact_mod_cast np) zdiv)

/-- The lcm is exact for every connected selection, including any spanning tree. -/
theorem connected_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {E : Finset Cell} (conn : Connects E) : ((E.lcm (den g) : ℕ) : ℤ) = g 2 2 :=
  connected_lcm_at hg prim (hg.2.1 2 2) conn

def cross (i j : Fin 3) : Finset Cell := Finset.univ.filter (fun a => a.1=i ∨ a.2=j)

theorem cross_connects (i j : Fin 3) : Connects (cross i j) := by
  intro r c h k l
  have row (m : Fin 3) : r i = c m := h (i,m) (by simp [cross])
  have col (m : Fin 3) : r m = c j := h (m,j) (by simp [cross])
  exact (col k).trans ((row j).symm.trans (row l))

/-- If the cells whose reduced denominator divides L connect all six vertices,
the largest root divides L. This allows a different spanning tree for every grid. -/
theorem height_dvd_of_connected {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : ℕ) (conn : Connects (Finset.univ.filter (fun a => den g a ∣ L))) :
    g 2 2 ∣ (L : ℤ) := by
  rw [←connected_lcm hg prim conn]
  exact_mod_cast (Finset.lcm_dvd (fun a ha => (Finset.mem_filter.mp ha).2) :
    (Finset.univ.filter (fun a => den g a ∣ L)).lcm (den g) ∣ L)

/-- Four reduced denominators bounded by K suffice when their cells, together
with the maximum, connect the six vertices. No other denominator is bounded
in the hypotheses. -/
theorem four_denominator_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (a : Fin 4 → Cell) (conn : Connects (insert (2,2) (Finset.univ.image a)))
    {K : ℕ} (bound : ∀ i, den g (a i) ≤ K) : g 2 2 ≤ (K : ℤ)^4 := by
  let P := ∏ i, den g (a i)
  have pd (i : Fin 4) : den g (a i) ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have pivot : den g (2,2) = 1 := by
    have nz : (g 2 2 : ℚ) ≠ 0 := by exact_mod_cast (hg.2.1 2 2).ne'
    simp [den,denAt,nz]
  have h : (insert (2,2) (Finset.univ.image a)).lcm (den g) ∣ P := by
    apply Finset.lcm_dvd; intro c hc
    rcases Finset.mem_insert.mp hc with rfl | m
    · simp [pivot]
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      exact pd i
  have pp : 0 < P := Finset.prod_pos (fun i _ =>
    ((g (a i).1 (a i).2 : ℚ)/(g 2 2 : ℚ)).den_pos)
  have d : g 2 2 ∣ (P : ℤ) := by
    rw [←connected_lcm hg prim conn]
    exact_mod_cast h
  have budget : P ≤ K^4 := by
    simpa using (Finset.prod_le_prod' (s:=Finset.univ) (g:=fun _ : Fin 4 => K) (fun i _ => bound i))
  exact (Int.le_of_dvd (by exact_mod_cast pp) d).trans (by exact_mod_cast budget)

#print axioms four_denominator_bound
#print axioms connected_primitive
#print axioms connected_lcm_at
#print axioms connected_lcm
#print axioms cross_connects
#print axioms height_dvd_of_connected

end OMA.SemiMagicCubes.WholeSquareConnectedDenominators
