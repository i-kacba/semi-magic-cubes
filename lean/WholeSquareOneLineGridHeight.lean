import WholeSquareOneLineHeight
import WholeSquareSingleLineHeight

/-! Canonical split factors, followed by the height and transverse bounds.
No assumption on the number of split primes or the phases occurs. -/
namespace OMA.SemiMagicCubes.WholeSquareOneLineHeight

open ResearchClaims WholeSquareSingleLineHeight WholeSquareRunge

private noncomputable def part (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  (n.factorization.filter P).prod (· ^ ·)

private theorem filter_le (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    n.factorization.filter P ≤ n.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> simp

private theorem factorization_part (P : ℕ → Prop) [DecidablePred P] (n p : ℕ) :
    (part P n).factorization p = if P p then n.factorization p else 0 := by
  unfold part
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (filter_le P n),Finsupp.filter_apply]

private theorem part_pos (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : 0 < part P n := by
  apply Nat.pos_of_ne_zero
  unfold part
  exact Finsupp.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mono (filter_le P n) hp)).ne_zero

noncomputable def splitPart (n : ℕ) : ℕ := part (fun p => p % 3 = 1) n
noncomputable def otherPart (n : ℕ) : ℕ := part (fun p => p % 3 ≠ 1) n

theorem split_pos (n : ℕ) : 0 < splitPart n := part_pos _ _
theorem other_pos (n : ℕ) : 0 < otherPart n := part_pos _ _

theorem parts_product {n : ℕ} (np : 0 < n) :
    n = otherPart n * splitPart n := by
  apply Nat.factorization_inj np.ne' (mul_ne_zero (other_pos n).ne' (split_pos n).ne')
  rw [Nat.factorization_mul (other_pos n).ne' (split_pos n).ne']
  ext p
  simp only [Finsupp.add_apply, otherPart, splitPart, factorization_part]
  by_cases h : p % 3 = 1 <;> simp [h]

theorem other_support (n p : ℕ) (pr : p.Prime) (d : p ∣ otherPart n) : p % 3 ≠ 1 := by
  intro e
  have pos := pr.factorization_pos_of_dvd (other_pos n).ne' d
  simp [otherPart,factorization_part,e] at pos

theorem split_support (n p : ℕ) (pr : p.Prime) (d : p ∣ splitPart n) : p % 3 = 1 := by
  by_contra e
  have pos := pr.factorization_pos_of_dvd (split_pos n).ne' d
  simp [splitPart,factorization_part,e] at pos

theorem split_dvd {n : ℕ} (np : 0 < n) : splitPart n ∣ n := by
  calc splitPart n ∣ otherPart n*splitPart n := dvd_mul_left _ _
       _ = n := (parts_product np).symm

private theorem val_lcm {a b : ℕ} (ap : 0 < a) (bp : 0 < b) (p : ℕ) :
    (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_lcm ap.ne' bp.ne']
  rfl

private theorem val_gcd {a b : ℕ} (ap : 0 < a) (bp : 0 < b) (p : ℕ) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_gcd ap.ne' bp.ne']
  rfl

theorem split_lcm {w v : ℕ} (wp : 0 < w) (vp : 0 < v) :
    splitPart (Nat.lcm w v) = Nat.lcm (splitPart w) (splitPart v) := by
  apply Nat.factorization_inj (split_pos _).ne' (Nat.lcm_pos (split_pos w) (split_pos v)).ne'
  ext p
  rw [val_lcm (split_pos w) (split_pos v)]
  simp only [splitPart,factorization_part,val_lcm wp vp]
  by_cases h : p % 3 = 1 <;> simp [h]

/-- The factor retained in the scaled height is exactly the common
non-split part of the two reduced denominators. -/
theorem retained_exact {w v : ℕ} (wp : 0 < w) (vp : 0 < v) :
    retainedGcd w v (splitPart w) (splitPart v) = Nat.gcd (otherPart w) (otherPart v) := by
  let G := Nat.gcd (otherPart w) (otherPart v)
  let E := Nat.gcd (splitPart w) (splitPart v)
  have Gp : 0 < G := Nat.gcd_pos_of_pos_left _ (other_pos w)
  have Ep : 0 < E := Nat.gcd_pos_of_pos_left _ (split_pos w)
  have eq : Nat.gcd w v=G*E := by
    apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left v wp).ne' (mul_ne_zero Gp.ne' Ep.ne')
    rw [Nat.factorization_mul Gp.ne' Ep.ne']
    ext p
    change (Nat.gcd w v).factorization p =
      (Nat.gcd (otherPart w) (otherPart v)).factorization p +
      (Nat.gcd (splitPart w) (splitPart v)).factorization p
    rw [val_gcd wp vp,val_gcd (other_pos w) (other_pos v),val_gcd (split_pos w) (split_pos v)]
    simp only [splitPart,otherPart,factorization_part]
    by_cases h : p % 3 = 1 <;> simp [h]
  unfold retainedGcd
  change Nat.gcd w v/E = G
  rw [eq,mul_comm]
  exact Nat.mul_div_cancel_left _ Ep

/-- Two arbitrary positive rational pairs with the same integral gap,
put together at their least common denominator. -/
theorem two_shifts_height {x y u v : ℚ} {H X Z : ℤ}
    (xp : 0 < x) (xy : x < y) (up : 0 < u) (uv : u < v)
    (Xp : 0 < X) (Zp : 0 < Z) (cap : H ≤ X^3)
    (gap0 : y^3-x^3=(H:ℚ)) (gap1 : v^3-u^3=(H:ℚ))
    (scale : Z ≤ rebuilt x.den u.den X y.num v.num) :
    let J := splitPart (Nat.lcm x.den u.den)
    let E := Nat.gcd (splitPart x.den) (splitPart u.den)
    let Q := Nat.gcd (otherPart x.den) (otherPart u.den)
    ((Q:ℤ)*Z)^2 < 9*X^4*(J:ℤ)^3*(E:ℤ) ∧ Z < 3*X^2*(J:ℤ)^2 := by
  have t := rational_pair xp xy Xp cap gap0 (parts_product x.den_pos) (other_support _)
  have s := rational_pair up uv Xp cap gap1 (parts_product u.den_pos) (other_support _)
  have z := t.2.2.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cap (by decide : (0:ℤ) ≤ 3)) (by positivity : 0 ≤ (splitPart x.den:ℤ)^3))
  have vv := s.2.2.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cap (by decide : (0:ℤ) ≤ 3)) (by positivity : 0 ≤ (splitPart u.den:ℤ)^3))
  have h := cancelled_height x.den_pos u.den_pos (split_dvd x.den_pos) (split_dvd u.den_pos)
    Xp (Rat.num_pos.mpr (xp.trans xy)) (Rat.num_pos.mpr (up.trans uv)) Zp t.2.1 s.2.1 z vv scale
  rw [retained_exact x.den_pos u.den_pos,←split_lcm x.den_pos u.den_pos] at h
  exact h

private theorem endpoint_scale {x : ℚ} {d : ℕ} (dvd : x.den ∣ d) :
    (d:ℚ)*x = (d/x.den:ℕ)*(x.num:ℚ) := by
  have de : d/x.den*x.den=d := Nat.div_mul_cancel dvd
  have q : ((d/x.den:ℕ):ℚ)*(x.den:ℚ) = (d:ℚ) := by exact_mod_cast de
  calc
    _ = (((d/x.den:ℕ):ℚ)*(x.den:ℚ))*x := by rw [q]
    _ = _ := by rw [mul_assoc,mul_comm (x.den:ℚ) x,Rat.mul_den_eq_num]

noncomputable def splitOverlap {g : Grid ℤ} (L : Line g) : ℕ :=
  Nat.gcd (splitPart (width g L.d (leftCol L.r))) (splitPart (width g L.d (rightCol L.r)))

noncomputable def otherOverlap {g : Grid ℤ} (L : Line g) : ℕ :=
  Nat.gcd (otherPart (width g L.d (leftCol L.r))) (otherPart (width g L.d (rightCol L.r)))

theorem width_gcd {g : Grid ℤ} (L : Line g) (i : Fin 3) :
    width g L.d i = L.d.natAbs / Int.gcd (g i 0) L.d := by
  unfold width root
  rw [←Rat.divInt_eq_div,Rat.den_divInt] <;> simp [L.pos.ne',Int.gcd_comm]

theorem width_exponent {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) (i : Fin 3) (p : ℕ) :
    (width g L.d i).factorization p =
      L.d.natAbs.factorization p - (g i 0).natAbs.factorization p := by
  have gp := Int.natAbs_pos.mpr (hg.2.1 i 0).ne'
  have dp := Int.natAbs_pos.mpr L.pos.ne'
  rw [width_gcd,Int.gcd,Nat.factorization_div (Nat.gcd_dvd_right _ _),
    Finsupp.tsub_apply,val_gcd gp dp]
  omega

/-- At every split prime, only the part of the selected line depth
strictly above both other lines is charged to their overlap. -/
theorem split_overlap_exponent {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    {p : ℕ} (sp : p % 3 = 1) :
    (splitOverlap L).factorization p = L.d.natAbs.factorization p -
      max ((g (leftCol L.r) 0).natAbs.factorization p) ((g (rightCol L.r) 0).natAbs.factorization p) := by
  unfold splitOverlap
  rw [val_gcd (split_pos _) (split_pos _)]
  simp only [splitPart,factorization_part,if_pos sp,width_exponent hg L]
  omega

/-- The selected line can be any row of any sorted primitive grid. -/
theorem line_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) :
    let J := splitPart L.d.toNat
    ((otherOverlap L:ℤ)*g 2 2)^2 < 9*(L.a 2)^4*(J:ℤ)^3*(splitOverlap L:ℤ) ∧
    g 2 2 < 3*(L.a 2)^2*(J:ℤ)^2 := by
  let d := L.d.toNat
  let j := leftCol L.r
  let k := rightCol L.r
  let f := root g L.d
  let w := width g L.d j
  let v := width g L.d k
  have dc : (d:ℤ)=L.d := Int.toNat_of_nonneg L.pos.le
  have dcq : (d:ℚ)=(L.d:ℚ) := by exact_mod_cast dc
  have dl : Nat.lcm w v=d := by
    have e := scale_eq_lcm hg L prim
    exact Int.ofNat_inj.mp (e.symm.trans dc.symm)
  have dpq : 0 < (L.d:ℚ) := by exact_mod_cast L.pos
  have pos (i t : Fin 3) : 0 < f i t := div_pos (by exact_mod_cast hg.2.1 i t) dpq
  have ord (i : Fin 3) : f i 0 < f i 2 :=
    div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.1 i (by decide : (0:Fin 3)<2)) dpq
  have natp (t : Fin 3) : 0<L.a t := by
    have h := pos L.r t
    change 0<root g L.d L.r t at h
    rw [normalized_at L] at h
    exact_mod_cast h
  have cap : L.a 2^3-L.a 0^3 ≤ L.a 2^3 := by linarith only [pow_pos (natp 0) 3]
  have endpoint (i : Fin 3) (di : width g L.d i ∣ d) :
      g i 2 = ((d/width g L.d i:ℕ):ℤ)*(f i 2).num := by
    have dw : (f i 2).den ∣ d := by
      change (root g L.d i 2).den ∣ d
      rwa [same_width hg L]
    have esc := endpoint_scale dw
    change (d:ℚ)*f i 2 = ((d/(root g L.d i 2).den:ℕ):ℚ)*((f i 2).num:ℚ) at esc
    rw [same_width hg L] at esc
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_natCast,←esc,dcq]
    change (g i 2:ℚ) = (L.d:ℚ)*((g i 2:ℚ)/(L.d:ℚ))
    field_simp
  have ej := endpoint j (dl ▸ Nat.dvd_lcm_left w v)
  have ek := endpoint k (dl ▸ Nat.dvd_lcm_right w v)
  have cover (s : Fin 3) : s=L.r ∨ s=j ∨ s=k := by
    dsimp [j,k]
    have e : ∀ r s : Fin 3, s=r ∨ s=leftCol r ∨ s=rightCol r := by decide
    exact e _ _
  have s : g 2 2 ≤ rebuilt w v (L.a 2) (f j 2).num (f k 2).num := by
    unfold rebuilt
    rw [dl,dc,←L.eq,←ej,←ek]
    rcases cover 2 with e|e|e
    · rw [e]; exact le_max_left _ _
    · rw [e]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [e]; exact (le_max_right _ _).trans (le_max_right _ _)
  have h := two_shifts_height (pos j 0) (ord j) (pos k 0) (ord k)
    (natp 2) (hg.2.1 2 2) cap (cubed_gap hg L j 2) (cubed_gap hg L k 2) s
  change ((otherOverlap L:ℤ)*g 2 2)^2 < 9*(L.a 2)^4*(splitPart (Nat.lcm w v):ℤ)^3*(splitOverlap L:ℤ) ∧
    g 2 2 < 3*(L.a 2)^2*(splitPart (Nat.lcm w v):ℤ)^2 at h
  rwa [dl] at h

/-- Any transverse marked line contents are coprime in a primitive grid.
This applies to their full products, including all split primes. -/
theorem transverse_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {r c : Fin 3} {d e : ℕ} (row : ∀ j, (d:ℤ) ∣ g r j) (col : ∀ i, (e:ℤ) ∣ g i c) :
    d.Coprime e := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd d e ≠ 1 from h)
  have pd' : (p:ℤ) ∣ (d:ℤ) := by exact_mod_cast pd.trans (Nat.gcd_dvd_left d e)
  have pe' : (p:ℤ) ∣ (e:ℤ) := by exact_mod_cast pd.trans (Nat.gcd_dvd_right d e)
  have rr (j) := dvd_pow (pd'.trans (row j)) (by decide : (3:ℕ) ≠ 0)
  have cc (i) := dvd_pow (pe'.trans (col i)) (by decide : (3:ℕ) ≠ 0)
  apply prim p hp
  intro i j
  apply RationalGapDenominator.prime_dvd_of_dvd_cube hp
  rw [show g i j^3=g i c^3+g r j^3-g r c^3 by linarith only [AxialSearch.rectangle hg i r j c]]
  exact dvd_sub (dvd_add (cc i) (rr j)) (rr c)

theorem transverse_content_product {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {r c : Fin 3} {d e : ℕ}
    (row : ∀ j, (d:ℤ) ∣ g r j) (col : ∀ i, (e:ℤ) ∣ g i c) :
    (d:ℤ)*(e:ℤ) ≤ g 2 2 := by
  have co : IsCoprime (d:ℤ) (e:ℤ) := (transverse_coprime hg prim row col).isCoprime
  exact (Int.le_of_dvd (hg.2.1 r c) (co.mul_dvd (row c) (col r))).trans
    (((hg.2.2.1 r).monotone (Fin.le_last c)).trans ((hg.2.2.2.1 2).monotone (Fin.le_last r)))

/-- When two selected lines meet, their full contents are charged to
the intersection. The private split powers cancel, while the nonsplit
part of each content gives a further cubic saving. -/
theorem transverse_height {Z X Y J K E F Q R N : ℤ} (Zp : 0 < Z) (Np : 0 < N)
    (jp : 0 ≤ J*K) (ep : 0 ≤ E*F) (prod : (J*K)*N ≤ Z)
    (row : (Q*Z)^2 < 9*X^4*J^3*E) (col : (R*Z)^2 < 9*Y^4*K^3*F) :
    (Q*R)^2*N^3*Z < 81*(X*Y)^4*E*F := by
  have step := mul_lt_mul'' row col (sq_nonneg _) (sq_nonneg _)
  have power := pow_le_pow_left₀ (mul_nonneg jp Np.le) prod 3
  apply lt_of_mul_lt_mul_right (a:=Z^3) _ (pow_nonneg Zp.le _)
  calc
    _ = ((Q*Z)^2*(R*Z)^2)*N^3 := by ring
    _ < ((9*X^4*J^3*E)*(9*Y^4*K^3*F))*N^3 := mul_lt_mul_of_pos_right step (pow_pos Np _)
    _ = (81*(X*Y)^4*(E*F))*((J*K)*N)^3 := by ring
    _ ≤ (81*(X*Y)^4*(E*F))*Z^3 := mul_le_mul_of_nonneg_left power (by positivity)
    _ = _ := by ring

/-- The selected lines can be at arbitrary transverse indices. -/
theorem crossed_lines {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (row : Line g) (col : Line (fun i j => g j i)) :
    ((otherOverlap row:ℤ)*(otherOverlap col:ℤ))^2 *
      ((otherPart row.d.toNat:ℤ)*(otherPart col.d.toNat:ℤ))^3 * g 2 2 <
      81*(row.a 2*col.a 2)^4*(splitOverlap row:ℤ)*(splitOverlap col:ℤ) := by
  have ht := AxialSearch.transpose_grid hg
  have pt : PrimitiveRoots.Primitive (fun i j => g j i) := by
    intro p hp h
    exact prim p hp (fun i j => h j i)
  have dr : ((row.d.toNat:ℕ):ℤ)=row.d := Int.toNat_of_nonneg row.pos.le
  have dc : ((col.d.toNat:ℕ):ℤ)=col.d := Int.toNat_of_nonneg col.pos.le
  have rr (j) : (row.d.toNat:ℤ) ∣ g row.r j := dr.symm ▸ ⟨row.a j,row.eq j⟩
  have cc (i) : (col.d.toNat:ℤ) ∣ g i col.r := dc.symm ▸ ⟨col.a i,col.eq i⟩
  have rp : 0 < row.d.toNat := by zify; rw [dr]; exact row.pos
  have cp : 0 < col.d.toNat := by zify; rw [dc]; exact col.pos
  have er : (row.d.toNat:ℤ) = (otherPart row.d.toNat:ℤ)*(splitPart row.d.toNat:ℤ) := by
    exact_mod_cast parts_product rp
  have ec : (col.d.toNat:ℤ) = (otherPart col.d.toNat:ℤ)*(splitPart col.d.toNat:ℤ) := by
    exact_mod_cast parts_product cp
  let N := (otherPart row.d.toNat:ℤ)*(otherPart col.d.toNat:ℤ)
  have np : 0 < N := by
    unfold N
    exact mul_pos (by exact_mod_cast other_pos _) (by exact_mod_cast other_pos _)
  have prod : ((splitPart row.d.toNat:ℤ)*(splitPart col.d.toNat:ℤ))*N ≤ g 2 2 := by
    calc
      _ = (row.d.toNat:ℤ)*(col.d.toNat:ℤ) := by
        conv_rhs => rw [er,ec]
        unfold N
        ring
      _ ≤ _ := transverse_content_product hg prim rr cc
  exact transverse_height (hg.2.1 2 2) np (by positivity) (by positivity) prod
    (line_height hg prim row).1 (line_height ht pt col).1

#print axioms parts_product
#print axioms other_support
#print axioms split_support
#print axioms split_lcm
#print axioms retained_exact
#print axioms two_shifts_height
#print axioms width_gcd
#print axioms width_exponent
#print axioms split_overlap_exponent
#print axioms line_height
#print axioms transverse_coprime
#print axioms transverse_content_product
#print axioms transverse_height
#print axioms crossed_lines

end OMA.SemiMagicCubes.WholeSquareOneLineHeight
