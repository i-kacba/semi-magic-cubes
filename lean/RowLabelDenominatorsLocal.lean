import RowThreeSplitLines

/-! Prime-power divisibility of the four linear forms of a primitive rational cube row. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators

open RowThreeSplitLines RowTwoSplitBound OneGapDenominator RationalGapDenominator

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
  H : ℕ
  K : ℕ
  ha : 0 < a
  ab : a < b
  bc : b < c
  hw : 0 < w
  cop : a.Coprime w
  hb : b^3=a^3+H*w^3
  hc : c^3=a^3+K*w^3

namespace Row

def L (r : Row) := form r.a r.b r.c

def other (r : Row) : Fin 4 → ℕ :=
  ![r.L 1*r.L 2*r.L 3,r.L 0*r.L 2*r.L 3,r.L 0*r.L 1*r.L 3,r.L 0*r.L 1*r.L 2]

def label (r : Row) (i : Fin 4) : ℚ := mkRat (3*r.other i : ℕ) (r.w^3)

/-- The prime divides exactly the omitted form. -/
def Only (r : Row) (p : ℕ) (i : Fin 4) : Prop := p∣r.L i ∧ ∀ j, j≠i → ¬p∣r.L j

theorem form_pos (r : Row) (i : Fin 4) : 0<r.L i := by
  have := r.ha; have := r.ab; have := r.bc
  fin_cases i <;> simp [L,form] <;> omega

theorem other_pos (r : Row) (i : Fin 4) : 0<r.other i := by
  have h := r.form_pos
  fin_cases i <;> dsimp [other] <;> apply mul_pos (mul_pos (h _) (h _)) (h _)

theorem form_dvd_other (r : Row) {i j : Fin 4} (ne : j≠i) : r.L j∣r.other i := by
  fin_cases i <;> fin_cases j <;> simp_all [other]
  all_goals first | exact dvd_mul_of_dvd_left (dvd_mul_right ..) _ | exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

theorem dvd_other_iff (r : Row) {p : ℕ} (hp : p.Prime) (i : Fin 4) :
    p∣r.other i ↔ ∃ j, j≠i ∧ p∣r.L j := by
  constructor
  · intro h
    fin_cases i <;> dsimp [other] at h <;> simp only [hp.dvd_mul] at h <;> rcases h with (h|h)|h
    all_goals first | exact ⟨0,by decide,h⟩ | exact ⟨1,by decide,h⟩ |
      exact ⟨2,by decide,h⟩ | exact ⟨3,by decide,h⟩
  · rintro ⟨j,ne,h⟩
    exact h.trans (r.form_dvd_other ne)

theorem label_eq (r : Row) (i : Fin 4) : r.label i=3*(r.other i:ℚ)/(r.w:ℚ)^3 := by
  simp [label,Rat.mkRat_eq_div]

theorem label_pos (r : Row) (i : Fin 4) : 0<r.label i := by
  rw [label_eq]; have h := r.other_pos i; have w := r.hw; positivity

private theorem unitA (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) : ¬p∣r.a :=
  fun d => hp.not_dvd_one (r.cop.gcd_eq_one ▸ Nat.dvd_gcd d pw)

theorem marks_split (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) (sp : p%3=1) :
    ∃ i : Fin 4, (p^(r.w.factorization p))^3∣r.L i := by
  have mark := (row_marks (one_dvd r.w) (by intro q hq qd; exact (hq.not_dvd_one qd).elim)
    r.cop r.ab r.bc r.hb r.hc).1 _ (Or.inr ⟨p,_,hp,sp,hp.factorization_pos_of_dvd r.hw.ne' pw,rfl⟩)
    (Nat.ordProj_dvd r.w p)
  rcases mark with s|⟨d,m,e⟩
  · exact ⟨3,s⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  · exact ⟨2,e⟩

private theorem cube_gap (r : Row) {p : ℕ} (i : Fin 3) :
    ((p:ℤ)^r.w.factorization p)^3 ∣
      (![r.b,r.c,r.c] i:ℤ)^3-(![r.a,r.b,r.a] i:ℤ)^3 := by
  have pw : ((p:ℤ)^r.w.factorization p)^3∣(r.w:ℤ)^3 := by
    exact_mod_cast pow_dvd_pow_of_dvd (Nat.ordProj_dvd r.w p) 3
  apply pw.trans
  have hb : (r.b:ℤ)^3=r.a^3+(r.H:ℤ)*r.w^3 := by exact_mod_cast r.hb
  have hc : (r.c:ℤ)^3=r.a^3+(r.K:ℤ)*r.w^3 := by exact_mod_cast r.hc
  fin_cases i <;> dsimp
  · exact ⟨r.H,by linear_combination hb⟩
  · exact ⟨(r.K:ℤ)-r.H,by linear_combination hc-hb⟩
  · exact ⟨r.K,by linear_combination hc⟩

private theorem lift_diff {p u v e : ℕ} (hp : p.Prime) (h3 : p≠3) (le : v≤u)
    (vu : ¬p∣v) (small : p∣u-v) (gap : ((p:ℤ)^e)^3∣(u:ℤ)^3-(v:ℤ)^3) :
    (p^e)^3∣u-v := by
  have s : (p:ℤ)∣(v:ℤ)-u := by
    rw [←neg_sub (u:ℤ) v,dvd_neg,←Int.natCast_sub le]; exact_mod_cast small
  have cop := ((Nat.prime_iff_prime_int.mp hp).irreducible.isCoprime_or_dvd (Q v u)).resolve_right
    (Q_not_dvd hp h3 (fun h => vu (by exact_mod_cast h)) s)
  rw [show (u:ℤ)^3-(v:ℤ)^3=((u:ℤ)-v)*Q v u by unfold Q; ring] at gap
  have div := (cop.pow_left.pow_left : IsCoprime (((p:ℤ)^e)^3) (Q v u)).dvd_of_dvd_mul_right gap
  rw [←Int.natCast_sub le] at div
  exact_mod_cast div

private theorem units_mod (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) :
    (r.a:ZMod p)≠0 ∧ (r.b:ZMod p)^3=(r.a:ZMod p)^3 ∧ (r.c:ZMod p)^3=(r.a:ZMod p)^3 := by
  have zw := (ZMod.natCast_eq_zero_iff r.w p).mpr pw
  refine ⟨fun e => r.unitA hp pw ((ZMod.natCast_eq_zero_iff ..).mp e),?_,?_⟩
  · simpa [zw] using congrArg (fun t : ℕ => (t:ZMod p)) r.hb
  · simpa [zw] using congrArg (fun t : ℕ => (t:ZMod p)) r.hc

theorem lift_differences (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) (h3 : p≠3)
    {i : Fin 4} (idx : i≠3) (h : p∣r.L i) : (p^r.w.factorization p)^3∣r.L i := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨au,bu,_⟩ := r.units_mod hp pw
  have ub : ¬p∣r.b := by
    intro e
    rw [(ZMod.natCast_eq_zero_iff ..).mpr e,zero_pow (by decide : 3≠0)] at bu
    exact (pow_ne_zero 3 au) bu.symm
  fin_cases i
  · exact lift_diff hp h3 r.ab.le (r.unitA hp pw) h (r.cube_gap 0)
  · exact lift_diff hp h3 r.bc.le ub h (r.cube_gap 1)
  · exact lift_diff hp h3 (r.ab.trans r.bc).le (r.unitA hp pw) h (r.cube_gap 2)
  · exact (idx rfl).elim

/-- At a split denominator prime the sum vanishes precisely when all three
root differences are units modulo the prime. -/
theorem sum_iff_distinct (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) (sp : p%3=1) :
    p∣r.L 3 ↔ ¬p∣r.L 0 ∧ ¬p∣r.L 1 ∧ ¬p∣r.L 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨au,bc,cc⟩ := r.units_mod hp pw
  have n3 : (3:ZMod p)≠0 := by
    intro e
    have pe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp e)
    omega
  have impossible {x y z : ZMod p} (unit : x≠0) (xy : x=y) (cubes : z^3=x^3) (sum : x+y+z=0) : False := by
    have zz : z= -2*x := by linear_combination sum+xy
    rw [zz] at cubes
    apply (mul_ne_zero (pow_ne_zero 2 n3) (pow_ne_zero 3 unit))
    linear_combination -cubes
  have diff {u v : ℕ} (le : u≤v) (d : p∣v-u) : (u:ZMod p)=v := by
    have h := (ZMod.natCast_eq_zero_iff (v-u) p).mpr d
    rw [Nat.cast_sub le] at h
    exact (sub_eq_zero.mp h).symm
  constructor
  · intro sum
    have z := (ZMod.natCast_eq_zero_iff (r.a+r.b+r.c) p).mpr sum
    push_cast at z
    have bu : (r.b:ZMod p)≠0 := fun e => (pow_ne_zero 3 au) (by simpa [e] using bc.symm)
    refine ⟨fun t => impossible au (diff r.ab.le t) cc z,?_,?_⟩
    · exact fun t => impossible bu (diff r.bc.le t) bc.symm (by linear_combination z)
    · exact fun t => impossible au (diff (r.ab.trans r.bc).le t) bc (by linear_combination z)
  · rintro ⟨z,o,t⟩
    obtain ⟨i,d⟩ := r.marks_split hp pw sp
    have sm : p∣r.L i := ((dvd_pow_self p (hp.factorization_pos_of_dvd r.hw.ne' pw).ne').trans
      (dvd_pow_self _ (by decide : 3≠0))).trans d
    fin_cases i
    · exact (z sm).elim
    · exact (o sm).elim
    · exact (t sm).elim
    · exact sm

/-- Every divisibility mark at a split prime lifts to the full cubed prime power. -/
theorem lift_form (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) (sp : p%3=1)
    {i : Fin 4} (h : p∣r.L i) : (p^r.w.factorization p)^3∣r.L i := by
  by_cases ne : i=3
  · subst i
    obtain ⟨j,d⟩ := r.marks_split hp pw sp
    have sm : p∣r.L j := ((dvd_pow_self p (hp.factorization_pos_of_dvd r.hw.ne' pw).ne').trans
      (dvd_pow_self _ (by decide : 3≠0))).trans d
    obtain ⟨a,b,c⟩ := (r.sum_iff_distinct hp pw sp).mp h
    fin_cases j
    · exact (a sm).elim
    · exact (b sm).elim
    · exact (c sm).elim
    · exact d
  · exact r.lift_differences hp pw (by omega) ne h

/-- At inert primes and 3 the prefactor clears any loss in a root difference. -/
theorem nonsplit_clears (r : Row) {p : ℕ} (hp : p.Prime) (ns : p%3≠1) (i : Fin 4) :
    (p^r.w.factorization p)^3∣3*r.other i := by
  let P := p^r.w.factorization p
  have hns (q : ℕ) (hq : q.Prime) (d : q∣P) : q%3≠1 := by
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)]
  have ds := (row_marks (Nat.ordProj_dvd r.w p) hns r.cop r.ab r.bc r.hb r.hc).2
  have h3 : cN P∣3 := by unfold cN; split <;> decide
  by_cases z : i=0
  · exact (ds (r.L 1) (by simp [L,form])).trans (Nat.mul_dvd_mul h3 (r.form_dvd_other (by omega : (1:Fin 4)≠i)))
  · exact (ds (r.L 0) (by simp [L,form])).trans (Nat.mul_dvd_mul h3 (r.form_dvd_other (Ne.symm z)))

/-- At three even the product without the prefactor clears the entire cubed
prime power: at least two of the three root differences survive every omission. -/
theorem three_clears_other (r : Row) (i : Fin 4) :
    (3^r.w.factorization 3)^3∣r.other i := by
  let e := r.w.factorization 3
  by_cases z : e=0
  · change (3^e)^3 ∣ _
    simp [z]
  have sub : 3^e∣r.w := Nat.ordProj_dvd r.w 3
  have ds := (row_marks sub (fun q hq d => by
    have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow d)
    omega) r.cop r.ab r.bc r.hb r.hc).2
  have ram : cN (3^e)=3 := by
    exact if_pos (Nat.mod_eq_zero_of_dvd (dvd_pow_self _ z))
  rw [ram] at ds
  have nine : 3*3 ∣ (3^e)^3 := by
    rw [←pow_mul]; exact Nat.pow_dvd_pow 3 (by omega : 2≤e*3)
  have pair {x y : ℕ} (dx : (3^e)^3∣3*x) (dy : (3^e)^3∣3*y) : (3^e)^3∣x*y := by
    have sy : 3∣y := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (nine.trans dy)
    exact dx.trans (by simpa [mul_comm] using Nat.mul_dvd_mul_left x sy)
  have d0 := ds (r.L 0) (by simp [L,form])
  have d1 := ds (r.L 1) (by simp [L,form])
  have d2 := ds (r.L 2) (by simp [L,form])
  fin_cases i
  · exact dvd_mul_of_dvd_left (pair d1 d2) _
  · exact dvd_mul_of_dvd_left (pair d0 d2) _
  · exact dvd_mul_of_dvd_left (pair d0 d1) _
  · exact dvd_mul_of_dvd_left (pair d0 d1) _

#print axioms three_clears_other
#print axioms marks_split
#print axioms lift_differences
#print axioms sum_iff_distinct
#print axioms lift_form
#print axioms nonsplit_clears

end Row
end OMA.SemiMagicCubes.RowLabelDenominators
