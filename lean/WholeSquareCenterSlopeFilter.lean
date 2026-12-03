import WholeSquareOuterSlopeFibers
import WholeSquareRungeGrid
import WholeSquareInertSpacing

/-! The two open step-ratio intervals and the two cubic congruences for the
missing center of a positive additive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareCenterSlopeFilter

open ResearchClaims PrimitiveRoots
open WholeSquareOuterSlopeFibers (blend ordered_slopes)
open WholeSquareInertSpacing (InertSupported root_dvd_of_cube_dvd)

abbrev I := Fin 3

private theorem cast_of_cube {x : ℚ} {n : ℤ} (h : x^3=(n:ℚ)) :
    ∃ z : ℤ, x=(z:ℚ) := by
  have e := congrArg Rat.den h
  simp only [Rat.den_pow,Rat.den_intCast] at e
  have d : x.den∣1 := by rw [←e]; exact dvd_pow_self _ (by decide)
  exact ⟨x.num,(Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.mp d)).symm⟩

private theorem scale_den {x : ℚ} {L : ℕ} (p : 0<L) {z : ℤ} (h : (L:ℚ)*x=z) :
    x.den∣L := by
  have Lnz : (L:ℚ)≠0 := by exact_mod_cast p.ne'
  have eq : x=(z:ℚ)/L := (eq_div_iff Lnz).mpr (by simpa only [mul_comm] using h)
  rw [eq]
  have dvd := Rat.den_dvd z (L:ℤ)
  exact_mod_cast (show ((((z:ℚ)/(L:ℚ)).den):ℤ) ∣ (L:ℤ) by
    simpa only [Rat.divInt_eq_div,Int.cast_natCast] using dvd)

/-- Two rational roots whose cubes differ by an integer have the same reduced denominator. -/
theorem equal_den_of_cube_gap {x y : ℚ} {n : ℤ} (h : y^3-x^3=(n:ℚ)) :
    y.den=x.den := by
  have one {s t : ℚ} {m : ℤ} (e : t^3-s^3=(m:ℚ)) : t.den∣s.den := by
    have sc : (s.den:ℚ)*s=(s.num:ℚ) := by
      simpa only [mul_comm] using Rat.mul_den_eq_num s
    have scaled : ((s.den:ℚ)*t)^3=((s.num^3+(s.den:ℤ)^3*m:ℤ):ℚ) := by
      have c := congrArg (fun q : ℚ => q^3) sc
      push_cast
      simp only [mul_pow] at c ⊢
      linear_combination c+(s.den:ℚ)^3*e
    obtain ⟨z,hz⟩ := cast_of_cube scaled
    exact scale_den s.den_pos (z:=z) hz
  exact Nat.dvd_antisymm (one h) (one (m:=-n) (by push_cast; linear_combination -h))

/-- Once a scale clears the marked roots, it clears every rational center.
Conversely a cube after this clearing supplies the unique rational center. -/
theorem center_clear {a b d : ℚ} {L : ℕ} (Lp : 0<L) {A B D : ℤ}
    (aL : (L:ℚ)*a=A) (bL : (L:ℚ)*b=B) (dL : (L:ℚ)*d=D) :
    (∃ e : ℚ, e^3=b^3+d^3-a^3) ↔ ∃ z : ℤ, z^3=B^3+D^3-A^3 := by
  have c (x : ℚ) (X : ℤ) (e : (L:ℚ)*x=X) : (L:ℚ)^3*x^3=(X:ℚ)^3 := by
    rw [←mul_pow,e]
  have data : (L:ℚ)^3*(b^3+d^3-a^3)=((B^3+D^3-A^3:ℤ):ℚ) := by
    push_cast
    linear_combination c b B bL+c d D dL-c a A aL
  constructor
  · intro ⟨e,he⟩
    have ec : ((L:ℚ)*e)^3=((B^3+D^3-A^3:ℤ):ℚ) := by rw [mul_pow,he,data]
    obtain ⟨z,zL⟩ := cast_of_cube ec
    rw [zL] at ec
    exact ⟨z,by exact_mod_cast ec⟩
  · intro ⟨z,hz⟩
    have Ln : (L:ℚ)≠0 := by exact_mod_cast Lp.ne'
    refine ⟨(z:ℚ)/L,?_⟩
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 3 Ln)).mpr
    rw [mul_comm,data]
    exact_mod_cast hz

def clears (L : ℕ) (q : ℚ) : Prop := ∃ n : ℤ, (L:ℚ)*q=n

private theorem clears_iff {L : ℕ} (Lp : 0<L) (q : ℚ) :
    clears L q ↔ q.den∣L := by
  constructor
  · intro ⟨n,h⟩
    exact scale_den Lp h
  · intro ⟨k,eq⟩
    refine ⟨(k:ℤ)*q.num,?_⟩
    have e : (q.den:ℚ)*q=(q.num:ℚ) := by simpa only [mul_comm] using Rat.mul_den_eq_num q
    rw [eq,Nat.cast_mul,mul_comm (q.den:ℚ),mul_assoc,e]
    simp only [Int.cast_mul,Int.cast_natCast]

/-- With integral corners the two parallel pairs have equal denominators.
Only the lcm of one denominator per axis has to be cleared. -/
theorem boundary_scale {b d f h : ℚ} {m n : ℤ}
    (rows : h^3-b^3=(m:ℚ)) (cols : f^3-d^3=(n:ℚ)) {L : ℕ} (Lp : 0<L) :
    (clears L b ∧ clears L h ∧ clears L d ∧ clears L f) ↔ Nat.lcm b.den d.den∣L := by
  simp only [clears_iff Lp,equal_den_of_cube_gap rows,equal_den_of_cube_gap cols,Nat.lcm_dvd_iff]
  tauto

/-- The denominator of a side root before clearing and its content after
clearing exactly partition the scale. -/
theorem scale_content {L : ℕ} (Lp : 0<L) {q : ℚ} {z : ℤ} (h : (L:ℚ)*q=z) :
    q.den*Int.gcd (L:ℤ) z=L := by
  have Ln : (L:ℚ)≠0 := by exact_mod_cast Lp.ne'
  have e : q=(z:ℚ)/L := (eq_div_iff Ln).mpr (by simpa only [mul_comm] using h)
  have f : q.den=L/Int.gcd (L:ℤ) z := by
    rw [e]
    have eq : (z:ℚ)/(L:ℚ)=Rat.divInt z (L:ℤ) := by rw [Rat.divInt_eq_div,Int.cast_natCast]
    rw [eq,Rat.den_divInt,if_neg (by exact_mod_cast Lp.ne'),Int.natAbs_natCast]
  rw [f]
  have dvd : Int.gcd (L:ℤ) z∣L := by
    exact_mod_cast (Int.gcd_dvd_left (L:ℤ) z)
  exact Nat.div_mul_cancel dvd

/-- A reduced edge-slope denominator cancels exactly against the integral
corner width when it is converted to the side root's denominator. -/
theorem blend_content (a c p : ℤ) {q : ℕ} (qp : 0<q) (reduced : Int.gcd (q:ℤ) p=1) :
    (blend ((p:ℚ)/q) (a:ℚ) (c:ℚ)).den*Int.gcd (q:ℤ) (c-a)=q := by
  let s : ℚ := (p:ℚ)/q
  have qn : (q:ℚ)≠0 := by exact_mod_cast qp.ne'
  have sq : (q:ℚ)*s=(p:ℚ) := by
    dsimp [s]
    rw [mul_comm,div_mul_cancel₀ _ qn]
  have co : (q:ℚ)*blend s (a:ℚ) (c:ℚ)=(((q:ℤ)*a+p*(c-a):ℤ):ℚ) := by
    unfold blend
    push_cast
    linear_combination ((c:ℚ)-(a:ℚ))*sq
  have d := scale_content qp co
  rw [Int.gcd_mul_left_add_right,Int.gcd_mul_right_right_of_gcd_eq_one reduced] at d
  exact d

/-- The shared part of the perpendicular denominators is precisely the
factor lost from the product of the two opposite-strip moduli before cubing. -/
theorem overlap_cost {L P Q u v : ℕ} (Lp : 0<L) (lc : L=Nat.lcm P Q)
    (hu : P*u=L) (hv : Q*v=L) :
    Nat.gcd P Q*(u*v)=L := by
  have e : Nat.gcd P Q*(u*v)*L=L*L := calc
    _ = (Nat.gcd P Q*Nat.lcm P Q)*(u*v) := by rw [←lc]; ring
    _ = (P*u)*(Q*v) := by rw [Nat.gcd_mul_lcm]; ring
    _ = _ := by rw [hu,hv]
  exact Nat.eq_of_mul_eq_mul_right Lp e

def horizontal (g : Grid ℤ) (i : I) : ℚ :=
  ((g i 1:ℚ)-g i 0)/((g i 2:ℚ)-g i 0)

def vertical (g : Grid ℤ) (j : I) : ℚ :=
  ((g 1 j:ℚ)-g 0 j)/((g 2 j:ℚ)-g 0 j)

def lower (g : Grid ℤ) : ℚ :=
  max (blend (horizontal g 2) (g 1 0:ℚ) (g 1 2:ℚ))
    (blend (vertical g 2) (g 0 1:ℚ) (g 2 1:ℚ))

def upper (g : Grid ℤ) : ℚ :=
  min (blend (horizontal g 0) (g 1 0:ℚ) (g 1 2:ℚ))
    (blend (vertical g 0) (g 0 1:ℚ) (g 2 1:ℚ))

private theorem horizontal_lt {g : Grid ℤ} (hg : SortedRootGrid g) {i j : I} (ij : i<j) :
    horizontal g j<horizontal g i := by
  let V := (g j 0)^3-(g i 0)^3
  have Vp : 0<V := sub_pos.mpr
    (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3) (hg.2.2.2.1 0 ij))
  have eq (k : I) : (g j k)^3=(g i k)^3+V := by
    dsimp [V]
    linarith only [AxialSearch.rectangle hg i j 0 k]
  exact ordered_slopes (hg.2.2.1 i) (hg.2.2.1 j) (hg.2.1 i 0) (hg.2.1 j 0) Vp eq

private theorem span_pos {a b : ℤ} (ab : a<b) : 0<(b:ℚ)-a :=
  sub_pos.mpr (by exact_mod_cast ab)

private theorem open_blend {s t : ℚ} (st : s<t) {a b : ℤ} (ab : a<b) :
    blend s (a:ℚ) b<blend t (a:ℚ) b := by
  unfold blend
  nlinarith only [mul_pos (sub_pos.mpr st) (span_pos ab)]

/-- Both pairs of outside slopes constrain the same center, from opposite sides. -/
theorem center_window {g : Grid ℤ} (hg : SortedRootGrid g) :
    lower g < (g 1 1:ℚ) ∧ (g 1 1:ℚ) < upper g := by
  have hspan : g 1 0<g 1 2 := hg.2.2.1 1 (by decide)
  have vspan : g 0 1<g 2 1 := hg.2.2.2.1 1 (by decide)
  have hmid : blend (horizontal g 1) (g 1 0:ℚ) (g 1 2:ℚ)=(g 1 1:ℚ) :=
    WholeSquareOuterSlopeFibers.on_segment (by exact_mod_cast hspan.ne')
  have vmid : blend (vertical g 1) (g 0 1:ℚ) (g 2 1:ℚ)=(g 1 1:ℚ) :=
    WholeSquareOuterSlopeFibers.on_segment (by exact_mod_cast vspan.ne')
  have ht := AxialSearch.transpose_grid hg
  refine ⟨max_lt ?_ ?_,lt_min ?_ ?_⟩
  · rw [←hmid]
    exact open_blend (horizontal_lt hg (show (1:I)<2 by decide)) hspan
  · rw [←vmid]
    exact open_blend (horizontal_lt ht (show (1:I)<2 by decide)) vspan
  · rw [←hmid]
    exact open_blend (horizontal_lt hg (show (0:I)<1 by decide)) hspan
  · rw [←vmid]
    exact open_blend (horizontal_lt ht (show (0:I)<1 by decide)) vspan

/-- An integral step strictly between two rational slopes has this minimum
width. Fractions with determinant one give the usual Farey obstruction. -/
theorem farey_width {b B a A j w : ℤ} (Bp : 0<B) (Ap : 0<A) (wp : 0<w)
    (lo : (b:ℚ)/B<(j:ℚ)/w) (hi : (j:ℚ)/w<(a:ℚ)/A) :
    A+B≤(a*B-b*A)*w := by
  have pq (q : ℤ) (h : 0<q) : (0:ℚ)<q := by exact_mod_cast h
  have d0q := (div_lt_div_iff₀ (pq _ Bp) (pq _ wp)).mp lo
  have d1q := (div_lt_div_iff₀ (pq _ wp) (pq _ Ap)).mp hi
  have d0 : b*w<j*B := by exact_mod_cast d0q
  have d1 : j*A<a*w := by exact_mod_cast d1q
  nlinarith only [mul_le_mul_of_nonneg_right (show 1≤j*B-b*w by omega) Ap.le,
    mul_le_mul_of_nonneg_right (show 1≤a*w-j*A by omega) Bp.le]

/-- Row and column contents both constrain the center. Each modulus is used
once, and the two are coprime by primitivity. -/
theorem center_cubic_congruences {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {u v : ℤ} (rows : ∀ i j : I, i≠1 → u∣g i j) (cols : ∀ i j : I, j≠1 → v∣g i j) :
    IsCoprime u v ∧ u^3∣(g 1 1)^3-(g 1 0)^3 ∧ v^3∣(g 1 1)^3-(g 0 1)^3 := by
  have co : IsCoprime u v :=
    WholeSquareTwistMenuDescentStrip.strip_contents_coprime (a:=.inl 1) (b:=.inr 1)
      hg prim (by decide) rows cols
  have rect : (g 1 1)^3+(g 0 0)^3=(g 0 1)^3+(g 1 0)^3 :=
    by linarith only [hg.2.2.2.2 1 1]
  refine ⟨co,?_,?_⟩
  · rw [show (g 1 1)^3-(g 1 0)^3=(g 0 1)^3-(g 0 0)^3 by linarith only [rect]]
    exact dvd_sub (pow_dvd_pow_of_dvd (rows 0 1 (by decide)) 3)
      (pow_dvd_pow_of_dvd (rows 0 0 (by decide)) 3)
  · rw [show (g 1 1)^3-(g 0 1)^3=(g 1 0)^3-(g 0 0)^3 by linarith only [rect]]
    exact dvd_sub (pow_dvd_pow_of_dvd (cols 1 0 (by decide)) 3)
      (pow_dvd_pow_of_dvd (cols 0 0 (by decide)) 3)

private theorem linear_congr {q x y : ℤ} (s : InertSupported q) (cx : IsCoprime x q)
    (cy : IsCoprime y q) (h : q^3∣x^3-y^3) : q^3∣x-y := by
  have sp (p : ℕ) (hp : p.Prime) (pd : (p:ℤ)∣q^3) : (p:ℤ)∣q :=
    (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow pd
  have unit {z : ℤ} (c : IsCoprime z q) (p : ℕ) (hp : p.Prime) (pd : (p:ℤ)∣q^3) :
      ¬ (p:ℤ)∣z := fun hz =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (c.isUnit_of_dvd' hz (sp p hp pd))
  exact root_dvd_of_cube_dvd (fun p hp pd => s p hp (sp p hp pd)) (unit cx) (unit cy) h

theorem combined_residue {M N b d : ℤ} (cop : IsCoprime M N) :
    ∃ r : ℤ, ∀ e : ℤ, (M∣e-d ∧ N∣e-b) ↔ M*N∣e-r := by
  obtain ⟨A,B,eq⟩ := cop
  let r := d*B*N+b*A*M
  have rd : M∣r-d := ⟨(b-d)*A,by dsimp [r]; linear_combination d*eq⟩
  have rb : N∣r-b := ⟨(d-b)*B,by dsimp [r]; linear_combination b*eq⟩
  refine ⟨r,fun e => ⟨?_,?_⟩⟩
  · intro h
    exact (show IsCoprime M N from ⟨A,B,eq⟩).mul_dvd
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub h.1 rd)
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub h.2 rb)
  · intro h
    exact ⟨by simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_right M N).trans h) rd,
      by simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_of_dvd_right (dvd_refl N) M).trans h) rb⟩

/-- For inert contents of the opposite strips the center lies on a single
integer progression, inside the intersection of the two slope intervals. -/
theorem inert_center_filter {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {u v : ℤ} (rows : ∀ i j : I, i≠1 → u∣g i j) (cols : ∀ i j : I, j≠1 → v∣g i j)
    (us : InertSupported u) (vs : InertSupported v) :
    ∃ r : ℤ, u^3∣r-g 1 0 ∧ v^3∣r-g 0 1 ∧ u^3*v^3∣g 1 1-r ∧
      lower g < (g 1 1:ℚ) ∧ (g 1 1:ℚ) < upper g := by
  obtain ⟨co,h,vh⟩ := center_cubic_congruences hg prim rows cols
  have ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => prim p hp (fun i j => all j i)
  have uc (j : I) : IsCoprime (g 1 j) u :=
    WholeSquareRunge.omitted_coprime (j:=1) ht pt (fun i l => rows l i) j
  have vc (i : I) : IsCoprime (g i 1) v :=
    WholeSquareRunge.omitted_coprime (j:=1) hg prim cols i
  have du := linear_congr us (uc 1) (uc 0) h
  have dv := linear_congr vs (vc 1) (vc 0) vh
  obtain ⟨r,hr⟩ := combined_residue (b:=g 0 1) (d:=g 1 0)
    (show IsCoprime (u^3) (v^3) from co.pow)
  obtain ⟨r₁,r₂⟩ := (hr r).mpr (by simp)
  exact ⟨r,r₁,r₂,(hr (g 1 1)).mp ⟨du,dv⟩,center_window hg⟩

/-- When the progression spacing exceeds the open interval width, there
is at most one candidate for the subsequent cube check. -/
theorem unique_candidate {L U : ℚ} {M r x y : ℤ} (width : U-L≤(M:ℚ))
    (xL : L<(x:ℚ)) (xU : (x:ℚ)<U) (yL : L<(y:ℚ)) (yU : (y:ℚ)<U)
    (dx : M∣x-r) (dy : M∣y-r) : x=y := by
  have cmp (a b : ℤ) (ab : a<b) (ha : L<(a:ℚ)) (hb : (b:ℚ)<U)
      (da : M∣a-r) (db : M∣b-r) : False := by
    have dv : M∣b-a := by simpa only [sub_sub_sub_cancel_right] using dvd_sub db da
    have cmp : M≤b-a := Int.le_of_dvd (sub_pos.mpr ab) dv
    have c : (M:ℚ)≤(b:ℚ)-a := by exact_mod_cast cmp
    linarith only [c,ha,hb,width]
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (cmp x y h xL yU dx dy)
  · exact h
  · exact False.elim (cmp y x h yL xU dy dx)

/-- In the entirely inert branch the product of the two opposite-strip
contents is bounded by the two integral steps out of the center. -/
theorem inert_strip_product_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {u v : ℤ} (vp : 0<v)
    (rows : ∀ i j : I, i≠1 → u∣g i j) (cols : ∀ i j : I, j≠1 → v∣g i j)
    (us : InertSupported u) (vs : InertSupported v) :
    (u*v)^3<(g 2 2)^2 := by
  obtain ⟨r,ru,rv,cr,_,_⟩ := inert_center_filter hg prim rows cols us vs
  have du : u^3∣g 1 1-g 1 0 := by
    simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_right _ _).trans cr) ru
  have dv : v^3∣g 1 1-g 0 1 := by
    simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_of_dvd_right (dvd_refl _) _).trans cr) rv
  have eu : g 1 0<g 1 1 := hg.2.2.1 1 (by decide)
  have ev : g 0 1<g 1 1 := hg.2.2.2.1 1 (by decide)
  have top : g 1 1<g 2 2 :=
    (hg.2.2.1 1 (show (1:I)<2 by decide)).trans (hg.2.2.2.1 2 (by decide))
  have U := (Int.le_of_dvd (sub_pos.mpr eu) du).trans_lt
    (show g 1 1-g 1 0<g 2 2 by linarith only [top,hg.2.1 1 0])
  have V := (Int.le_of_dvd (sub_pos.mpr ev) dv).trans_lt
    (show g 1 1-g 0 1<g 2 2 by linarith only [top,hg.2.1 0 1])
  rw [mul_pow,pow_two]
  exact (mul_lt_mul_of_pos_right U (pow_pos vp 3)).trans
    (mul_lt_mul_of_pos_left V (hg.2.1 2 2))

/-- The arithmetic conversion from a product bound for the strip contents
to a bound for the common clearing scale. -/
theorem clearing_scale_bound {u v G L Z B C : ℤ} (gp : 0<G) (lp : 0<L)
    (partition : G*(u*v)=L) (height : Z=L*B)
    (cap : (u*v)^3<C*Z^2) :
    L<C*G^3*B^2 := by
  have a := mul_lt_mul_of_pos_right cap (pow_pos gp 3)
  have b := congrArg (fun x : ℤ => x^3) partition
  have c := congrArg (fun x : ℤ => C*G^3*x^2) height
  apply (mul_lt_mul_iff_right₀ (pow_pos lp 2)).mp
  nlinarith only [a,b,c]

/-- In a short interval the progression parameter is fixed explicitly
by the lower endpoint. -/
theorem candidate_formula {L U : ℚ} {M r x : ℤ} (Mp : 0<M) (width : U-L≤(M:ℚ))
    (xL : L<(x:ℚ)) (xU : (x:ℚ)<U) (dx : M∣x-r) :
    x=r+M*(⌊(L-(r:ℚ))/(M:ℚ)⌋+1) := by
  obtain ⟨k,hk⟩ := dx
  have mq : (0:ℚ)<M := by exact_mod_cast Mp
  have eq : (x:ℚ)-(r:ℚ)=(M:ℚ)*(k:ℚ) := by exact_mod_cast hk
  let a := (L-(r:ℚ))/(M:ℚ)
  have lo : a<(k:ℚ) := (div_lt_iff₀ mq).mpr (by nlinarith only [eq,xL])
  have hi : ((k-1:ℤ):ℚ)≤a := by
    apply (le_div_iff₀ mq).mpr
    push_cast
    nlinarith only [eq,xU,width]
  have low : ⌊a⌋<k := Int.floor_lt.mpr lo
  have high : k-1≤⌊a⌋ := Int.le_floor.mpr hi
  have kf : k=⌊a⌋+1 := by omega
  change x=r+M*(⌊a⌋+1)
  rw [←kf]
  omega

#print axioms equal_den_of_cube_gap
#print axioms center_clear
#print axioms boundary_scale
#print axioms scale_content
#print axioms overlap_cost
#print axioms blend_content
#print axioms center_window
#print axioms farey_width
#print axioms center_cubic_congruences
#print axioms combined_residue
#print axioms inert_center_filter
#print axioms unique_candidate
#print axioms inert_strip_product_bound
#print axioms clearing_scale_bound
#print axioms candidate_formula

/-- Three distinct residue classes modulo the underlying prime lift
separately to its full prescribed power in a split cubic congruence. -/
theorem three_linear_classes {p a b c x : ℤ} {k : ℕ} (hp : Prime p) (kp : k≠0)
    (ab : ¬p∣a-b) (ac : ¬p∣a-c) (bc : ¬p∣b-c)
    (dv : p^k∣(x-a)*(x-b)*(x-c)) :
    p^k∣x-a ∨ p^k∣x-b ∨ p^k∣x-c := by
  have neg_dvd {s t : ℤ} (h : ¬p∣s-t) : ¬p∣t-s := by
    intro e
    apply h
    simpa only [neg_sub] using dvd_neg.mpr e
  have separate {s t : ℤ} (h : p∣x-s) (d : ¬p∣s-t) : ¬p∣x-t := fun ht =>
    d (by simpa only [sub_sub_sub_cancel_left] using dvd_sub ht h)
  have cut {s t u : ℤ} (h : p∣x-s) (st : ¬p∣s-t) (su : ¬p∣s-u)
      (D : p^k∣(x-s)*((x-t)*(x-u))) : p^k∣x-s := by
    have ct : IsCoprime (p^k) (x-t) := (hp.coprime_iff_not_dvd.mpr (separate h st)).pow_left
    have cu : IsCoprime (p^k) (x-u) := (hp.coprime_iff_not_dvd.mpr (separate h su)).pow_left
    exact (ct.mul_right cu).dvd_of_dvd_mul_right D
  rcases hp.dvd_or_dvd ((dvd_pow_self p kp).trans dv) with h|h
  · rcases hp.dvd_or_dvd h with ha|hb
    · exact Or.inl (cut ha ab ac (by simpa only [mul_assoc] using dv))
    · exact Or.inr (Or.inl (cut hb (neg_dvd ab) bc (by simpa [mul_assoc,mul_comm,mul_left_comm] using dv)))
  · exact Or.inr (Or.inr (cut h (neg_dvd ac) (neg_dvd bc)
      (by simpa [mul_assoc,mul_comm,mul_left_comm] using dv)))

private theorem split_center_factors {p d f z : ℤ} {k : ℕ} (hp : Prime p) (kp : k≠0)
    (away : ¬p∣3)
    (du : ¬p∣d) (fu : ¬p∣f) (diff : ¬p∣f-d)
    (outer : p^k∣f^3-d^3) (middle : p^k∣z^3-d^3) :
    p^k∣z-d ∨ p^k∣z-f ∨ p^k∣z-(-d-f) := by
  let Q := d^2+d*f+f^2
  have co : IsCoprime (p^k) (f-d) := (hp.coprime_iff_not_dvd.mpr diff).pow_left
  have q : p^k∣Q := by
    apply co.dvd_of_dvd_mul_left
    rwa [show (f-d)*Q=f^3-d^3 by dsimp [Q]; ring]
  have pQ := (dvd_pow_self p kp).trans q
  have d₁ : ¬p∣d-f := by
    intro h
    exact diff (by simpa only [neg_sub] using dvd_neg.mpr h)
  have d₂ : ¬p∣d-(-d-f) := by
    intro h
    have eq : 3*d^2=Q-(d-(-d-f))*(f-d) := by dsimp [Q]; ring
    have h' : p∣3*d^2 := eq.symm ▸ dvd_sub pQ (h.mul_right _)
    exact du (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h').resolve_left away))
  have d₃ : ¬p∣f-(-d-f) := by
    intro h
    have eq : 3*f^2=Q-(f-(-d-f))*(d-f) := by dsimp [Q]; ring
    have h' : p∣3*f^2 := eq.symm ▸ dvd_sub pQ (h.mul_right _)
    exact fu (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h').resolve_left away))
  have product : p^k∣(z-d)*(z-f)*(z-(-d-f)) := by
    rw [show (z-d)*(z-f)*(z-(-d-f))=z^3-d^3-Q*(z-d) by dsimp [Q]; ring]
    exact dvd_sub middle (q.mul_right _)
  exact three_linear_classes hp kp d₁ d₂ d₃ product

/-- If the two outer roots use distinct branches, a positive middle root
on the same cube residue forces the entire prime power below a linear bound. -/
theorem split_center_bound {p d f z : ℤ} {k : ℕ} (hp : Prime p) (kp : k≠0)
    (away : ¬p∣3) (dp : 0<d) (dz : d<z) (zf : z<f)
    (du : ¬p∣d) (fu : ¬p∣f) (diff : ¬p∣f-d)
    (outer : p^k∣f^3-d^3) (middle : p^k∣z^3-d^3) :
    p^k<d+2*f := by
  rcases split_center_factors hp kp away du fu diff outer middle with h|h|h
  · exact (Int.le_of_dvd (sub_pos.mpr dz) h).trans_lt (by linarith)
  · have e : p^k∣f-z := by simpa only [neg_sub] using dvd_neg.mpr h
    exact (Int.le_of_dvd (sub_pos.mpr zf) e).trans_lt (by linarith)
  · exact (Int.le_of_dvd (show 0<z-(-d-f) by linarith) h).trans_lt (by linarith)

/-- All the specified prime powers at least as large as the middle-line
width must divide the same sum of three roots. -/
theorem large_split_product {ι : Type*} (S : Finset ι) (p : ι → ℤ) (k : ι → ℕ)
    {d z f : ℤ} (dp : 0<d) (dz : d<z) (zf : z<f)
    (cop : ∀ i∈S, ∀ j∈S, i≠j → IsCoprime ((p i)^(k i)) ((p j)^(k j)))
    (input : ∀ i∈S, Prime (p i) ∧ k i≠0 ∧ ¬p i∣3 ∧ ¬p i∣d ∧ ¬p i∣f ∧
      ¬p i∣f-d ∧ (p i)^(k i)∣f^3-d^3 ∧ (p i)^(k i)∣z^3-d^3 ∧ f-d≤(p i)^(k i)) :
    (∏ i∈S, (p i)^(k i))∣d+z+f ∧ (∏ i∈S, (p i)^(k i))<d+2*f := by
  have div : (∏ i∈S, (p i)^(k i))∣d+z+f := by
    apply Finset.prod_dvd_of_coprime cop
    intro i hi
    obtain ⟨hp,kp,away,du,fu,diff,outer,middle,width⟩ := input i hi
    rcases split_center_factors hp kp away du fu diff outer middle with h|h|h
    · have large := Int.le_of_dvd (sub_pos.mpr dz) h
      omega
    · have e : (p i)^(k i)∣f-z := by simpa only [neg_sub] using dvd_neg.mpr h
      have large := Int.le_of_dvd (sub_pos.mpr zf) e
      omega
    · rwa [show z-(-d-f)=d+z+f by ring] at h
  exact ⟨div,(Int.le_of_dvd (by linarith) div).trans_lt (by linarith)⟩

def boundaryEquations (g : Grid ℤ) : Prop :=
  (g 0 2)^3+(g 2 0)^3=(g 0 0)^3+(g 2 2)^3 ∧
  (g 0 1)^3+(g 2 0)^3=(g 0 0)^3+(g 2 1)^3 ∧
  (g 0 2)^3+(g 1 0)^3=(g 0 0)^3+(g 1 2)^3

def values (g : Grid ℤ) : Grid ℤ :=
  fun i j => (g i 0)^3+(g 0 j)^3-(g 0 0)^3

/-- A condition on the marked chart alone rules out an integral center
in the required middle-row interval. Apply also to the transpose. -/
theorem boundary_split_obstruction {g : Grid ℤ} (boundary : boundaryEquations g)
    {p : ℤ} {k : ℕ} (hp : Prime p) (kp : k≠0) (away : ¬p∣3)
    (dp : 0<g 1 0) (du : ¬p∣g 1 0) (fu : ¬p∣g 1 2)
    (diff : ¬p∣g 1 2-g 1 0) (large : g 1 0+2*g 1 2≤p^k)
    (ou : p^k∣(g 0 2)^3-(g 0 0)^3) (me : p^k∣(g 0 1)^3-(g 0 0)^3)
    {z : ℤ} (dz : g 1 0<z) (zf : z<g 1 2) :
    z^3≠values g 1 1 := by
  intro hz
  have ho : p^k∣(g 1 2)^3-(g 1 0)^3 := by
    rw [show (g 1 2)^3-(g 1 0)^3=(g 0 2)^3-(g 0 0)^3 by
      linarith only [boundary.2.2]]
    exact ou
  have hm : p^k∣z^3-(g 1 0)^3 := by
    rw [hz,values,show (g 1 0)^3+(g 0 1)^3-(g 0 0)^3-(g 1 0)^3=
      (g 0 1)^3-(g 0 0)^3 by ring]
    exact me
  exact (not_lt_of_ge large) (split_center_bound hp kp away dp dz zf du fu diff ho hm)

theorem marked_values {g : Grid ℤ} (b : boundaryEquations g) (i j : I)
    (mark : i≠1 ∨ j≠1) : values g i j=(g i j)^3 := by
  obtain ⟨eq₁,eq₂,eq₃⟩ := b
  by_cases hi : i=0
  · subst i; unfold values; ring
  by_cases hj : j=0
  · subst j; unfold values; ring
  have hi' : i=1 ∨ i=2 := by fin_cases i <;> simp_all
  have hj' : j=1 ∨ j=2 := by fin_cases j <;> simp_all
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl <;>
    unfold values <;> first | linarith only [eq₁,eq₂,eq₃] | simp at mark

def control : Grid ℤ :=
  ![![863231460,8336793920,8632314600],
    ![2882533581,0,8735341581],
    ![7769083140,10156579160,10358777520]]

/-- A strictly ordered eight-cube chart, with the missing cell at the center.
The largest common denominator of its normalized sides is paid once. -/
theorem control_verified :
    boundaryEquations control ∧ (values control).Injective2 ∧
    (∀ i j, 0<values control i j) ∧ (∀ i, StrictMono (values control i)) ∧
    (∀ j, StrictMono (fun i => values control i j)) ∧
    horizontal control 0=961/999 ∧ horizontal control 2=307/333 ∧
    vertical control 0=18191911/62214880 ∧ vertical control 2=928171/15553720 := by
  unfold boundaryEquations Function.Injective2 StrictMono
  decide +kernel

theorem control_denominators :
    ((control 0 1:ℚ)/863231460).den=111 ∧ ((control 2 1:ℚ)/863231460).den=111 ∧
    ((control 1 0:ℚ)/863231460).den=7776860 ∧ ((control 1 2:ℚ)/863231460).den=7776860 := by
  decide +kernel

theorem control_real_window :
    (lower control)^3 < ((values control 1 1:ℤ):ℚ) ∧ ((values control 1 1:ℤ):ℚ) < (upper control)^3 := by
  decide +kernel

theorem control_primitive : Primitive control := by
  intro p hp h
  have ha := h 0 0
  have hb := h 0 1
  have hd := h 1 0
  have hu := Int.dvd_gcd ha hb
  have hv := Int.dvd_gcd ha hd
  change p∣Int.gcd (863231460:ℤ) 8336793920 at hu
  change p∣Int.gcd (863231460:ℤ) 2882533581 at hv
  change p∣7776860 at hu
  change p∣111 at hv
  have e : Nat.gcd 7776860 111=1 := by decide
  exact hp.not_dvd_one (e ▸ Nat.dvd_gcd hu hv)

/-- The residue test applies to a whole projective congruence class of
primitive marked integer charts. -/
theorem residue_obstruction {S : ℤ} {r : ZMod 73} (unit : r≠0)
    (hs : (S:ZMod 73)=r^3*34) (z : ℤ) : z^3≠S := by
  letI : Fact (Nat.Prime 73) := ⟨by decide⟩
  intro h
  have check : ∀ t : ZMod 73, t^3≠34 := by decide +kernel
  have e : (z:ZMod 73)^3=r^3*34 := by
    rw [←hs,←Int.cast_pow,h]
  apply check ((z:ZMod 73)/r)
  rw [div_pow]
  exact (div_eq_iff (pow_ne_zero 3 unit)).mpr (by simpa only [mul_comm] using e)

theorem control_no_cube (z : ℤ) : z^3≠values control 1 1 :=
  residue_obstruction (r:=1) (by decide) (by decide +kernel) z

/-- The factor 4273 of the two outer rows' exact content yields a split
congruence whose three residues miss the strict middle-row interval. -/
theorem control_strip_rejection {z : ℤ} (dz : control 1 0<z) (zf : z<control 1 2) :
    ¬ (4273:ℤ)^3∣z^3-(control 1 0)^3 := by
  intro h
  have hp : Prime (4273:ℤ) := Nat.prime_iff_prime_int.mp (show Nat.Prime 4273 by norm_num)
  have bound := split_center_bound hp (by decide : 3≠0) (by decide) (by decide) dz zf
    (by decide) (by decide) (by decide) (by decide) h
  exact (by decide : ¬ (4273:ℤ)^3<control 1 0+2*control 1 2) bound

theorem control_strip_divisor : ∀ i j : I, i≠1 → (4273:ℤ)∣control i j := by
  decide +kernel

#print axioms three_linear_classes
#print axioms split_center_bound
#print axioms large_split_product
#print axioms marked_values
#print axioms boundary_split_obstruction
#print axioms control_verified
#print axioms control_denominators
#print axioms control_real_window
#print axioms control_primitive
#print axioms residue_obstruction
#print axioms control_no_cube
#print axioms control_strip_rejection
#print axioms control_strip_divisor

end OMA.SemiMagicCubes.WholeSquareCenterSlopeFilter
