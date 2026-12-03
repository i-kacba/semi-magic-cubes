import WholeSquareTwistCouplingBounds

/-! The two axis products, modulo cubes, on complete grids. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistCouplingProducts
open ResearchClaims WholeSquareProjectiveUniform WholeSquareTwistCouplingBounds
open WholeSquareTwistCouplingEscape (supported rat_cube_of_digits)

theorem support_partition {a b : ℚ} (an : a≠0) (bn : b≠0) (sum : a+b=1)
    (S : Finset ℕ) (h : supported S (a*b)) : supported S a ∧ supported S b := by
  have both (p : ℕ) (pr : p.Prime) (out : p ∉ S) : padicValRat p a%3=0 ∧ padicValRat p b%3=0 := by
    have : Fact p.Prime := ⟨pr⟩
    have hv := h p pr out; rw [padicValRat.mul an bn] at hv
    by_cases e : padicValRat p a=padicValRat p b
    · omega
    · have ha : a+b ≠ 0 := sum ▸ one_ne_zero
      have m := padicValRat.add_eq_min ha an bn e
      rw [sum,padicValRat.one] at m
      omega
  exact ⟨fun p pr out => (both p pr out).1,fun p pr out => (both p pr out).2⟩

theorem finite_classes (S : Finset ℕ) : ∃ T : Set ℚ, T.Finite ∧
    ∀ x : ℚ, x≠0 → supported S x → ∃ c ∈ T, raw c x := by
  classical
  let code (x : ℚ) : S → Fin 3 := fun p => ⟨((padicValRat p.val x)%3).toNat,by omega⟩
  let D := {x : ℚ | x≠0 ∧ supported S x}
  let V := code '' D
  choose rep hrep using (show ∀ v : V, ∃ x ∈ D, code x=v.val from fun v => v.property)
  refine ⟨Set.range rep,Set.finite_range rep,?_⟩
  intro x xn hx
  let v : V := ⟨code x,x,⟨xn,hx⟩,rfl⟩
  let c := rep v
  obtain ⟨cm,ce⟩ := hrep v
  change c ∈ D at cm
  have eq : code c=code x := ce
  have ne := div_ne_zero xn cm.1
  obtain ⟨u,eu⟩ := rat_cube_of_digits ne (by
    intro p pp
    have : Fact p.Prime := ⟨pp⟩
    rw [padicValRat.div xn cm.1]
    by_cases ps : p∈S
    · have e := congrArg Fin.val (congrFun eq ⟨p,ps⟩)
      change ((padicValRat p c)%3).toNat=((padicValRat p x)%3).toNat at e
      omega
    · have a := cm.2 p pp ps; have b := hx p pp ps; omega)
  refine ⟨c,⟨v,rfl⟩,u,fun h => ne (by simpa [h] using eu),?_⟩
  simpa [mul_comm] using (div_eq_iff cm.1).mp eu

def axis (g : Grid ℚ) := gap 0 1 g/gap 0 2 g
def prodGap (g : Grid ℚ) := gap 0 1 g*gap 1 2 g*gap 0 2 g

theorem axis_data {g : Grid ℚ} (hg : g ∈ normalized) : 0<axis g ∧ axis g<1 ∧
    axis g*(1-axis g) = prodGap g/(gap 0 2 g)^3 ∧
    ∀ i, (1-axis g)*g i 0^3 + axis g*g i 2^3 = g i 1^3 := by
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have a := mono (hg.1.2.2.1 0 (show (0:Fin 3)<1 by decide))
  have b := mono (hg.1.2.2.1 0 (show (1:Fin 3)<2 by decide))
  have hp : 0<gap 0 2 g := sub_pos.mpr (a.trans b)
  refine ⟨div_pos (sub_pos.mpr a) hp,(div_lt_one hp).2 (by dsimp [gap]; linarith),?_,?_⟩
  · dsimp [axis,prodGap]; field_simp [hp.ne']; dsimp [gap]; ring
  · intro i
    dsimp [axis]; field_simp [hp.ne']; unfold gap
    have e1 := hg.1.2.2.2.2 i 1
    have e2 := hg.1.2.2.2.2 i 2
    linear_combination (g 0 1^3-g 0 0^3)*e2 - (g 0 2^3-g 0 0^3)*e1

def diag (c d : ℚ) (P : Triple) := ∀ i, c*(P i).1^3+d*(P i).2^3=1
def leftKey (P : Triple) (i : Fin 3) := (P 0).1/(P i).1
def rightKey (Q : Triple) : Fin 3 → ℚ :=
  ![1,(Q 0).1/(Q 1).1,((Q 0).1/(Q 1).1)*((Q 1).2/(Q 0).2)]
def mixed (g : Grid ℚ) (i : Fin 3) := g 0 0*g i 1/(g i 0*g 0 1)

def scaled (g : Grid ℚ) (u v : ℚ) : Triple :=
  fun i => (u*(g i 0/g i 1),v*(g i 2/g i 1))

theorem embedding {g : Grid ℚ} (hg : g ∈ normalized) {c d u v : ℚ}
    (eu : 1-axis g=c*u^3) (ev : axis g=d*v^3) :
    diag c d (scaled g u v) := by
  intro i
  have en := (hg.1.2.1 i 1).ne'
  dsimp [scaled]; field_simp [en]
  linear_combination (axis_data hg).2.2.2 i - (g i 0)^3*eu - (g i 2)^3*ev

theorem two_keys {g : Grid ℚ} (hg : g ∈ normalized) {u v s t : ℚ}
    (un : u≠0) (sn : s≠0) (tn : t≠0) :
    leftKey (scaled g u v)=mixed g ∧ rightKey (scaled (tr g) s t)=mixed g := by
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  constructor
  · funext i; dsimp [leftKey,scaled,mixed]; field_simp [un,nz]
  · funext i; fin_cases i <;> simp [rightKey,scaled,mixed,tr,nz] <;> field_simp [sn,tn,nz]

/-- Faltings on the cyclic cover of the t-line with branch points 0, w³, 1, ∞. -/
def CrossFiniteness : Prop := ∀ w : ℚ, 0<w → w<1 →
    {t : ℚ | ∃ y : ℚ, y^3*(1-t)=t*(w^3-t)}.Finite

theorem corner_fiber (F : CrossFiniteness) {w : ℚ} (wp : 0<w) (wu : w<1) :
    {r : ℚ | ∃ s : ℚ, w^3=r^3+s^3-(r*s)^3}.Finite := by
  apply Set.Finite.of_injOn (f := fun r : ℚ => r^3) (ht := F w wp wu)
  · rintro r ⟨s,e⟩; exact ⟨r*s,by linear_combination -r^3*e⟩
  · exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.injOn

theorem corner {g : Grid ℚ} (hg : g ∈ normalized) (i : Fin 3) (ip : 0 < i) :
    0 < mixed g i ∧ mixed g i<1 ∧
    (mixed g i)^3=(g i 0)⁻¹^3+(g 0 1)⁻¹^3-((g i 0)⁻¹*(g 0 1)⁻¹)^3 := by
  have z (i j : Fin 3) := hg.1.2.1 i j
  have nz (i j : Fin 3) := (z i j).ne'
  have e := hg.1.2.2.2.2 i 1
  have pos := mul_pos (z i 0) (z 0 1)
  have a := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (hg.1.2.2.2.1 0 ip)
  have b := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (hg.1.2.2.1 0 (show (0:Fin 3)<1 by decide))
  refine ⟨div_pos (mul_pos (z 0 0) (z i 1)) pos,(div_lt_one pos).2 ?_,?_⟩
  · apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    change (g 0 0*g i 1)^3<(g i 0*g 0 1)^3
    have id := WholeSquareTwistCoupling.mixed_gap (a:=g 0 0) (b:=g i 0) (c:=g 0 1)
      (d:=g i 1) (by linarith only [e])
    linarith only [id,mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]
  · rw [hg.2] at e
    unfold mixed; rw [hg.2]; field_simp [nz]; linarith

theorem mixed_finite (F : CrossFiniteness) (sh : ShiftFiniteness) (k : Fin 3 → ℚ) :
    {g ∈ normalized | mixed g=k}.Finite := by
  by_cases has : ∃ g ∈ normalized, mixed g=k
  · obtain ⟨g0,h0,eq0⟩ := has
    have good (i : Fin 3) (hi : 0 < i) : 0<k i ∧ k i<1 := by
      rw [←eq0]; exact ⟨(corner h0 i hi).1,(corner h0 i hi).2.1⟩
    let vals (i : Fin 3) := {r : ℚ | ∃ s : ℚ, (k i)^3=r^3+s^3-(r*s)^3}
    have fin (i : Fin 3) (ip : 0 < i) : (vals i).Finite :=
      corner_fiber F (good i ip).1 (good i ip).2
    let box (i : Fin 3) : Set ℚ := if i=0 then {1} else (fun r : ℚ => r⁻¹) '' vals i
    have fb : {v : Fin 3 → ℚ | ∀ i, v i∈box i}.Finite := by
      apply Set.Finite.pi'; intro i; by_cases h : i=0
      · simp [box,h]
      · simpa [box,h] using (fin i (by omega)).image (fun r : ℚ => r⁻¹)
    apply (fb.biUnion fun v _ => finite_key_fiber sh 0 v).subset
    rintro g ⟨hg,eg⟩
    refine Set.mem_iUnion₂.mpr ⟨colKey 0 g,?_,hg,rfl⟩
    intro i; by_cases h : i=0
    · simp [box,h,colKey,hg.2]
    · simp only [box,h,if_false,colKey,hg.2,div_one]
      refine ⟨(g i 0)⁻¹,⟨(g 0 1)⁻¹,?_⟩,inv_inv _⟩
      rw [←eg]; exact (corner hg i (by omega)).2.2
  · apply Set.finite_empty.subset; rintro g ⟨hg,eg⟩; exact (has ⟨g,hg,eg⟩).elim

def chart (c d : ℚ) (P : Triple) := diag c d P ∧ ∀ i, (P i).1≠0 ∧ (P i).2≠0
def joint (c d a b : ℚ) : Set (Triple × Triple) :=
  {z | chart c d z.1 ∧ chart a b z.2 ∧ leftKey z.1=rightKey z.2}

/-- Mordell–Lang and splitting of the Q-nonisogenous diagonal Jacobians. -/
def DiagonalCover : Prop := ∀ c d a b : ℚ, c*d≠0 → a*b≠0 → Inequivalent (c*d) (a*b) →
  ∃ boxes : Set (Set Triple × Set Triple), boxes.Finite ∧
    joint c d a b = ⋃ B ∈ boxes, B.1 ×ˢ B.2

def hasCoefficients (g : Grid ℚ) (c d : ℚ) := raw c (1-axis g) ∧ raw d (axis g)

theorem realize {g : Grid ℚ} (hg : g ∈ normalized) {c d : ℚ} (info : hasCoefficients g c d) :
    ∃ u v, u≠0 ∧ v≠0 ∧ chart c d (scaled g u v) ∧ raw (c*d) (prodGap g) ∧ c*d≠0 := by
  obtain ⟨⟨u,un,eu⟩,v,vn,ev⟩ := info
  obtain ⟨ap,small,formula,_⟩ := axis_data hg
  have lpos : 0<gap 0 2 g := sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
    (hg.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have cn : c≠0 := by intro e; rw [e,zero_mul] at eu; linarith
  have dn : d≠0 := by intro e; rw [e,zero_mul] at ev; linarith
  have z (i j : Fin 3) := (hg.1.2.1 i j).ne'
  refine ⟨u,v,un,vn,⟨embedding hg eu ev,fun i => ⟨mul_ne_zero un (div_ne_zero (z _ _) (z _ _)),
    mul_ne_zero vn (div_ne_zero (z _ _) (z _ _))⟩⟩,⟨u*v*gap 0 2 g,by positivity,?_⟩,mul_ne_zero cn dn⟩
  have fp := (eq_div_iff (pow_ne_zero 3 lpos.ne')).mp formula
  rw [←fp,eu,ev]; ring

theorem fixed_layer (cover : DiagonalCover) (F : CrossFiniteness) (sh : ShiftFiniteness)
    (c d a b : ℚ) :
    {g ∈ normalized | hasCoefficients g c d ∧ hasCoefficients (tr g) a b ∧ Inequivalent (prodGap g) (prodGap (tr g))}.Finite := by
  let L := {g ∈ normalized | hasCoefficients g c d ∧ hasCoefficients (tr g) a b ∧ Inequivalent (prodGap g) (prodGap (tr g))}
  by_cases used : L.Nonempty
  · obtain ⟨g0,hg,hr,hv,neq⟩ := used
    obtain ⟨_,_,_,_,_,⟨u,un,eu⟩,cdn⟩ := realize hg hr
    obtain ⟨_,_,_,_,_,⟨v,vn,ev⟩,abn⟩ := realize (tr_normalized hg) hv
    have nd : Inequivalent (c*d) (a*b) := by
      rintro ⟨q,eq⟩; apply neq; refine ⟨q*u/v,?_⟩; rw [eu,ev,eq]; field_simp [vn]
    obtain ⟨boxes,fb,eq⟩ := cover c d a b cdn abn nd
    have fin := finite_keys_of_boxes (fP:=leftKey) (fQ:=rightKey) fb eq (fun _ h => h.2.2)
    apply (fin.biUnion fun k _ => mixed_finite F sh k).subset
    rintro g ⟨hn,r,h,_⟩
    obtain ⟨u,v,un,_,p,_,_⟩ := realize hn r
    obtain ⟨s,t,sn,tn,q,_,_⟩ := realize (tr_normalized hn) h
    obtain ⟨e1,e2⟩ := two_keys (v:=v) hn un sn tn
    exact Set.mem_iUnion₂.mpr ⟨mixed g,⟨(_, _),⟨p,q,e1.trans e2.symm⟩,e1⟩,hn,rfl⟩
  · change L.Finite; rw [Set.not_nonempty_iff_eq_empty.mp used]; exact Set.finite_empty

theorem supported_coefficients {g : Grid ℚ} (hg : g ∈ normalized) (S : Finset ℕ) {T : Set ℚ}
    (menu : ∀ x : ℚ, x≠0 → supported S x → ∃ c ∈ T, raw c x) (h : supported S (prodGap g)) :
    ∃ c ∈ T, ∃ d ∈ T, hasCoefficients g c d := by
  obtain ⟨ap,sm,eq,_⟩ := axis_data hg
  have lp : 0<gap 0 2 g := sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
    (hg.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have nz : prodGap g≠0 := by
    intro e; rw [e,zero_div] at eq
    exact (mul_pos ap (sub_pos.mpr sm)).ne' eq
  have good : supported S (axis g*(1-axis g)) := by
    intro p pp out; have : Fact p.Prime := ⟨pp⟩
    rw [eq,padicValRat.div nz (pow_ne_zero 3 lp.ne'),padicValRat.pow]
    have := h p pp out; push_cast; omega
  have both := support_partition ap.ne' (sub_pos.mpr sm).ne' (by ring) S good
  obtain ⟨c,hc,cx⟩ := menu _ (sub_pos.mpr sm).ne' both.2
  obtain ⟨d,hd,dx⟩ := menu _ ap.ne' both.1
  exact ⟨c,hc,d,hd,cx,dx⟩

/-- Two distinct axis-product classes supported in any fixed finite prime
set have finitely many complete grids, even with unbounded common gap contents. -/
theorem finite_distinct_products (cover : DiagonalCover) (F : CrossFiniteness)
    (sh : ShiftFiniteness) (S : Finset ℕ) :
    {g ∈ normalized | supported S (prodGap g) ∧ supported S (prodGap (tr g)) ∧
      Inequivalent (prodGap g) (prodGap (tr g))}.Finite := by
  obtain ⟨T,ft,menu⟩ := finite_classes S
  apply (ft.biUnion fun c _ => ft.biUnion fun d _ => ft.biUnion fun a _ => ft.biUnion fun b _ =>
    fixed_layer cover F sh c d a b).subset
  rintro g ⟨hg,h,v,ne⟩
  obtain ⟨c,hc,d,hd,cd⟩ := supported_coefficients hg S menu h
  obtain ⟨a,ha,b,hb,ab⟩ := supported_coefficients (tr_normalized hg) S menu v
  exact Set.mem_iUnion₂.mpr ⟨c,hc,Set.mem_iUnion₂.mpr ⟨d,hd,Set.mem_iUnion₂.mpr ⟨a,ha,
    Set.mem_iUnion₂.mpr ⟨b,hb,hg,cd,ab,ne⟩⟩⟩⟩


/-- A height inequality for primitive integral grids. One fixed number works
for every complete grid in these two finite-support regimes. -/
theorem height_cap (D : DiagonalCover) (P : ProductCover) (F : CrossFiniteness)
    (sh : ShiftFiniteness) (S : Finset ℕ) {T : Set ℚ} (ft : T.Finite) (nz : ∀ c ∈ T, c≠0) :
    ∃ B : ℤ, ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates,
      let r := normalize g
      (paired T r ∨ paired T (tr r) ∨ (supported S (prodGap r) ∧ supported S (prodGap (tr r)) ∧
        Inequivalent (prodGap r) (prodGap (tr r)))) → g 2 2 ≤ B := by
  let G := {g ∈ WholeSquarePrimitiveFiniteness.candidates |
    paired T (normalize g) ∨ paired T (tr (normalize g)) ∨
    (supported S (prodGap (normalize g)) ∧ supported S (prodGap (tr (normalize g))) ∧
        Inequivalent (prodGap (normalize g)) (prodGap (tr (normalize g))))}
  have fp := finite_paired P sh ft nz
  have K := (fp.union (fp.image tr)).union (finite_distinct_products D F sh S)
  have fG : G.Finite := by
    apply Set.Finite.of_injOn (f:=normalize) (ht:=K)
    · rintro g ⟨hg,h|h|h⟩
      · exact Or.inl (Or.inl ⟨normalize_mem hg,h⟩)
      · exact Or.inl (Or.inr ⟨tr (normalize g),⟨tr_normalized (normalize_mem hg),h⟩,rfl⟩)
      · exact Or.inr ⟨normalize_mem hg,h⟩
    · exact normalize_inj.mono (fun _ hg => hg.1)
  obtain ⟨B,hB⟩ := (fG.image (fun g => g 2 2)).bddAbove
  exact ⟨B,fun g hg h => hB ⟨g,⟨hg,h⟩,rfl⟩⟩

#print axioms height_cap

#print axioms realize
#print axioms fixed_layer
#print axioms supported_coefficients
#print axioms finite_distinct_products

#print axioms support_partition
#print axioms finite_classes
#print axioms axis_data
#print axioms embedding
#print axioms two_keys
#print axioms corner_fiber
#print axioms corner
#print axioms mixed_finite

end OMA.SemiMagicCubes.WholeSquareTwistCouplingProducts
