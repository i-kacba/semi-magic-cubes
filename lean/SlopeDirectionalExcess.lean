import SlopeThreeParts

/-! Excess orders for each of the three slope directions, including primes dividing a shape gap. -/

namespace OMA.SemiMagicCubes.SlopeDirectionalExcess

open RowSlopeSquare SlopeThreeParts

variable {p : ℕ} [Fact p.Prime]

/-- At a prime other than three, an excess in the ratio of two root differences
determines the order of the associated cube gap modulo three. -/
theorem oriented_excess (hp3 : p ≠ 3) {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hyx : y≠x) (hzx : z≠x)
    (pos : 0 < padicValRat p ((z-x)/(y-x)))
    (ex : padicValRat p ((z^3-x^3)/(y^3-x^3)) < padicValRat p ((z-x)/(y-x))) :
    padicValRat p ((z-x)/(y-x)) % 3 = padicValRat p (z^3-x^3) % 3 := by
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  rw [padicValRat.div (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hyx)] at pos ex ⊢
  rw [padicValRat.div (sub_ne_zero.mpr (inj.ne hzx)) (sub_ne_zero.mpr (inj.ne hyx))] at ex
  have f := oriented_profile hp3 hx hy hyx
  have g := oriented_profile hp3 hx hz hzx
  dsimp only at f g
  have equal : padicValRat p x=padicValRat p (y-x) := by
    by_contra ne
    have far := f.2 ne
    by_cases low : padicValRat p x < padicValRat p (y-x)
    · have near := g.2 (by omega)
      omega
    · omega
  have near := g.2 (by omega)
  omega

/-- Each direction is recorded as (root ratio, corresponding cube gap, comparison gap). -/
theorem row_excess {H K q u J L : ℚ} (hq : 0<q) (hq1 : q<1) (row : HasRow H K q 1)
    (dir : (u,J,L) ∈ [(q,H,K),(1-q,K-H,K),(1/q,K,H)])
    (pos : 0 < padicValRat p u) (ex : padicValRat p (J/L) < padicValRat p u) :
    p%3=1 ∧ padicValRat p u % 3 = padicValRat p J % 3 := by
  obtain ⟨x,d,hx,hd,b,c⟩ := row
  rw [one_mul] at c
  let y := x+q*d
  let z := x+d
  have xy : x<y := lt_add_of_pos_right _ (mul_pos hq hd)
  have yz : y<z := by dsimp [y,z]; linarith only [mul_lt_mul_of_pos_right hq1 hd]
  have xz := xy.trans yz
  have H' : y^3-x^3=H := by dsimp [y]; linarith only [b]
  have K' : z^3-x^3=K := by dsimp [z]; linarith only [c]
  have C' : y^3-z^3= -(K-H) := by linarith only [H',K']
  have rq : (y-x)/(z-x)=q := by apply (div_eq_iff (sub_ne_zero.mpr xz.ne')).mpr; dsimp [y,z]; ring
  have rc : (y-z)/(x-z)=1-q := by apply (div_eq_iff (sub_ne_zero.mpr xz.ne)).mpr; dsimp [y,z]; ring
  have row' : HasRow H K q 1 := ⟨x,d,hx,hd,b,by simpa only [one_mul] using c⟩
  have split_of (t v : ℚ) (bd : p%3≠1 → SlopeNonsplitDenominators.Bounds (padicValRat p t) (padicValRat p v))
      (positive : 0 < padicValRat p t) (excess : padicValRat p v < padicValRat p t) : p%3=1 := by
    by_contra ns
    exact excess.not_ge ((bd ns).1 positive.le).1
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir
  rcases dir with ⟨hu,hJ,hL⟩|⟨hu,hJ,hL⟩|⟨hu,hJ,hL⟩ <;> subst u <;> subst J <;> subst L
  · have sp := split_of _ _ (fun ns => (SlopeNonsplitDenominators.row_bounds ns hq hq1 row').1) pos ex
    refine ⟨sp,?_⟩
    rw [←rq] at pos
    rw [←rq,←H']
    rw [←rq,←H',←K'] at ex
    exact oriented_excess (by omega) hx (hx.trans xz) (hx.trans xy) xz.ne' xy.ne' pos ex
  · have sp := split_of _ _ (fun ns => (SlopeNonsplitDenominators.row_bounds ns hq hq1 row').2) pos ex
    have negK : x^3-z^3= -K := by linarith only [K']
    have h := oriented_excess (p:=p) (by omega) (hx.trans xz) hx (hx.trans xy) xz.ne yz.ne
      (by rwa [rc]) (by rwa [rc,C',negK,neg_div_neg_eq])
    exact ⟨sp,by simpa only [rc,C',padicValRat.neg] using h⟩
  · rw [one_div,padicValRat.inv] at pos ex ⊢
    have inv : K/H=(H/K)⁻¹ := by rw [inv_div]
    rw [inv,padicValRat.inv] at ex
    exact SlopeExcessScale.row_congruence hq hq1 row' (by omega) (by omega)

/-- For gaps sA and sB, the excess fixes the scale exponent after subtracting
the valuation of the corresponding normalized gap, even if p divides that gap. -/
theorem scale_residue {A B s q u J L : ℚ} (hA : 0<A) (hAB : A<B) (hs : 0<s)
    (hq : 0<q) (hq1 : q<1) (row : HasRow (s*A) (s*B) q 1)
    (dir : (u,J,L) ∈ [(q,A,B),(1-q,B-A,B),(1/q,B,A)])
    (pos : 0 < padicValRat p u) (ex : padicValRat p (J/L) < padicValRat p u) :
    p%3=1 ∧ (padicValRat p u-padicValRat p J)%3=padicValRat p s%3 := by
  have lift : (u,s*J,s*L) ∈ [(q,s*A,s*B),(1-q,s*B-s*A,s*B),(1/q,s*B,s*A)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir ⊢
    rcases dir with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [mul_sub]
  have jpos : 0 < J := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir
    rcases dir with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> linarith
  have result := row_excess hq hq1 row lift pos (by rwa [mul_div_mul_left _ _ hs.ne'])
  rw [padicValRat.mul hs.ne' jpos.ne'] at result
  exact ⟨result.1,by omega⟩

#print axioms oriented_excess
#print axioms row_excess
#print axioms scale_residue

/-- Two integral triples realize the respective slopes at different scales. -/
theorem rows_938_1791 :
    HasRow (18662*938) (18662*1791) (98/129) 1 ∧
    HasRow (77714*938) (77714*1791) (134/183) 1 := by
  constructor
  · exact ⟨65,258,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨157,366,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Both root directions have order two at 7. The gap for the first direction
has order one at 7, while the gap for the second has order zero. -/
theorem residues_938_1791 (s : ℚ) (hs : 0<s) :
    (HasRow (s*938) (s*1791) (98/129) 1 → padicValRat 7 s % 3 = 1) ∧
    (HasRow (s*938) (s*1791) (134/183) 1 → padicValRat 7 s % 3 = 2) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · intro row
    have h := scale_residue (p:=7) (A:=938) (B:=1791) (q:=98/129) (u:=98/129) (J:=938) (L:=1791)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) row (by simp)
      (by decide +kernel) (by decide +kernel)
    exact h.2.symm.trans (by decide +kernel)
  · intro row
    have h := scale_residue (p:=7) (A:=938) (B:=1791) (q:=134/183) (u:=1-134/183) (J:=1791-938) (L:=1791)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) row (by simp)
      (by decide +kernel) (by decide +kernel)
    exact h.2.symm.trans (by decide +kernel)

theorem no_common_938_1791 (s : ℚ) (hs : 0<s) :
    ¬ (HasRow (s*938) (s*1791) (98/129) 1 ∧ HasRow (s*938) (s*1791) (134/183) 1) := by
  rintro ⟨a,b⟩
  obtain ⟨u,v⟩ := residues_938_1791 s hs
  have ha := u a
  have hb := v b
  omega

#print axioms rows_938_1791
#print axioms residues_938_1791
#print axioms no_common_938_1791

end OMA.SemiMagicCubes.SlopeDirectionalExcess

