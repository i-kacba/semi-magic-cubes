import SlopeQuarticReverseArithmetic
import WholeSquareAllSplitLocal

/-! Local denominator contributions to the marked invariant for both axes. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => PadicInt.toZMod

private theorem prime_nonzero {q : ℕ} (hq : q.Prime) (hne : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))

private theorem nonzero_of_red {x : ℤ_[p]} (h : red x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (map_zero _)

private theorem valuation_of_red {x : ℤ_[p]} (h : red x ≠ 0) : x.valuation = 0 := by
  by_contra hn
  have hm := (PadicInt.mem_span_pow_iff_le_valuation x (nonzero_of_red h) 1).2 (by omega)
  rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  exact h hm

private theorem four_red (h2 : (2 : ZMod p) ≠ 0) : red (4 : ℤ_[p]) ≠ 0 := by
  rw [map_ofNat, show (4 : ZMod p) = 2^2 by ring]
  exact pow_ne_zero 2 h2

private theorem exact_factor {s : ℕ} {u : ℤ_[p]} (h : red u ≠ 0) :
    (p : ℤ_[p])^s * u ≠ 0 ∧ ((p : ℤ_[p])^s * u).valuation = s := by
  have hu := nonzero_of_red h
  refine ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) hu, ?_⟩
  rw [PadicInt.valuation_p_pow_mul s u hu, valuation_of_red h, add_zero]

private theorem equal_residue_step {s : ℕ} {a b k : ℤ_[p]}
    (h3 : (3 : ZMod p) ≠ 0) (ha : red a = 1) (hb : red b = 1) (hk : red k ≠ 0)
    (h : b^3-a^3=(p : ℤ_[p])^s*k) :
    b-a ≠ 0 ∧ (b-a).valuation = s := by
  let f := b^2 + b*a + a^2
  have hf : red f ≠ 0 := by
    simpa [f, ha, hb, show (1+1+1 : ZMod p) = 3 by ring] using h3
  have e : (b-a)*f=(p : ℤ_[p])^s*k := by
    dsimp [f]
    linear_combination h
  obtain ⟨hne,hv⟩ := exact_factor (s := s) hk
  have hstep : b-a ≠ 0 := by
    intro he
    exact hne (by simpa [he] using e.symm)
  rw [← e, PadicInt.valuation_mul hstep (nonzero_of_red hf), valuation_of_red hf, add_zero] at hv
  exact ⟨hstep,hv⟩

def stepH {R : Type*} [CommRing R] (x y : R) (i : Fin 3) : R := ![x,y-x,y] i

structure Contact (i : Fin 3) (x y : ℤ_[p]) (s : ℕ) : Prop where
  marked : ∃ a : ZMod p, a ≠ 0 ∧ (red x,red y) = markPoint i a
  ne : stepH x y i ≠ 0
  val : (stepH x y i).valuation = s

private theorem step_at_other_mark {i j : Fin 3} (hne : j ≠ i) {a : ZMod p} (ha : a ≠ 0) :
    stepH (markPoint i a).1 (markPoint i a).2 j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [stepH,markPoint]

private theorem contact_all_steps {i : Fin 3} {x y : ℤ_[p]} {s : ℕ} (c : Contact i x y s) (j : Fin 3) :
    stepH x y j ≠ 0 ∧ (stepH x y j).valuation = if j=i then s else 0 := by
  by_cases he : j=i
  · subst j
    simpa using And.intro c.ne c.val
  · obtain ⟨a,ha,hr⟩ := c.marked
    have e : red (stepH x y j) = stepH (markPoint i a).1 (markPoint i a).2 j := by
      have ex : red x = (markPoint i a).1 := congrArg Prod.fst hr
      have ey : red y = (markPoint i a).2 := congrArg Prod.snd hr
      fin_cases j <;> simp [stepH,ex,ey]
    have hn := e ▸ step_at_other_mark he ha
    exact ⟨nonzero_of_red hn, by simpa [he] using valuation_of_red hn⟩

private theorem contact_disc {i : Fin 3} {x y : ℤ_[p]} {s : ℕ}
    (h2 : (2 : ZMod p) ≠ 0) (c : Contact i x y s) :
    discH x y ≠ 0 ∧ (discH x y).valuation = 2*s := by
  obtain ⟨a,ha,hr⟩ := c.marked
  have ex : red x = (markPoint i a).1 := congrArg Prod.fst hr
  have ey : red y = (markPoint i a).2 := congrArg Prod.snd hr
  have hn : red (normH x y) ≠ 0 := by
    have e : red (normH x y) = normH (markPoint i a).1 (markPoint i a).2 := by simp [normH,ex,ey]
    rw [e,norm_at_mark]
    exact pow_ne_zero 2 ha
  obtain ⟨n0,v0⟩ := contact_all_steps c 0
  obtain ⟨n1,v1⟩ := contact_all_steps c 1
  obtain ⟨n2,v2⟩ := contact_all_steps c 2
  have hdir : dirH x y = stepH x y 0 * stepH x y 2 * stepH x y 1 := by rfl
  have hd : dirH x y ≠ 0 := by rw [hdir]; exact mul_ne_zero (mul_ne_zero n0 n2) n1
  have vd : (dirH x y).valuation = s := by
    rw [hdir, PadicInt.valuation_mul (mul_ne_zero n0 n2) n1, PadicInt.valuation_mul n0 n2, v0,v1,v2]
    fin_cases i <;> simp
  have h4 := four_red h2
  refine ⟨mul_ne_zero (mul_ne_zero (nonzero_of_red h4) (pow_ne_zero _ hd)) (nonzero_of_red hn),?_⟩
  unfold discH
  rw [PadicInt.valuation_mul (mul_ne_zero (nonzero_of_red h4) (pow_ne_zero _ hd)) (nonzero_of_red hn),
    PadicInt.valuation_mul (nonzero_of_red h4) (pow_ne_zero _ hd), valuation_of_red h4,
    PadicInt.valuation_pow, vd, valuation_of_red hn]
  simp

/-- Distinct endpoint reductions prevent any numerator cancellation. -/
theorem valuation_of_distinct_contacts {i j : Fin 3} {x y u v : ℤ_[p]} {s t : ℕ}
    (h2 : (2 : ZMod p) ≠ 0) (hij : i ≠ j) (c : Contact i x y s) (d : Contact j u v t) :
    (markH (x : ℚ_[p]) y u v).valuation = -2*((s : ℤ)+t) := by
  obtain ⟨a,ha,hr⟩ := c.marked
  obtain ⟨b,hb,hr'⟩ := d.marked
  have ex : red x = (markPoint i a).1 := congrArg Prod.fst hr
  have ey : red y = (markPoint i a).2 := congrArg Prod.snd hr
  have eu : red u = (markPoint j b).1 := congrArg Prod.fst hr'
  have ev : red v = (markPoint j b).2 := congrArg Prod.snd hr'
  have hn : red (numH x y u v) ≠ 0 := by
    have e : red (numH x y u v) = numH (markPoint i a).1 (markPoint i a).2
        (markPoint j b).1 (markPoint j b).2 := by simp [numH,centerH,ex,ey,eu,ev,map_ofNat]
    rw [e,num_at_distinct_marks hij]
    exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  obtain ⟨hn1,hv1⟩ := contact_disc h2 c
  obtain ⟨hn2,hv2⟩ := contact_disc h2 d
  let N := numH x y u v
  let D := (4 : ℤ_[p]) * discH x y * discH u v
  have h4 := four_red h2
  have hd : D ≠ 0 := mul_ne_zero (mul_ne_zero (nonzero_of_red h4) hn1) hn2
  have hv : D.valuation = 2*s+2*t := by
    dsimp [D]
    rw [PadicInt.valuation_mul (mul_ne_zero (nonzero_of_red h4) hn1) hn2,
      PadicInt.valuation_mul (nonzero_of_red h4) hn1, valuation_of_red h4, hv1, hv2, zero_add]
  have e : markH (x : ℚ_[p]) y u v = (N : ℚ_[p])^2/(D : ℚ_[p]) := by
    simp [markH,N,D,numH,centerH,discH,dirH,normH,
      show ((2 : ℤ_[p]) : ℚ_[p]) = 2 from PadicInt.coe_natCast 2,
      show ((3 : ℤ_[p]) : ℚ_[p]) = 3 from PadicInt.coe_natCast 3,
      show ((4 : ℤ_[p]) : ℚ_[p]) = 4 from PadicInt.coe_natCast 4]
  rw [e, div_eq_mul_inv, Padic.valuation_mul
    (pow_ne_zero _ (PadicInt.coe_ne_zero.mpr (nonzero_of_red hn)))
    (inv_ne_zero (PadicInt.coe_ne_zero.mpr hd)), Padic.valuation_pow, Padic.valuation_inv,
    PadicInt.valuation_coe, PadicInt.valuation_coe, valuation_of_red hn, hv]
  push_cast
  ring

/-- The projective contact formula gives the same order for rational slopes. -/
theorem rational_order_of_distinct_contacts {i j : Fin 3} {x y u v : ℤ} {s t : ℕ}
    (h2 : (2 : ZMod p) ≠ 0) (hij : i ≠ j) (hy : y ≠ 0) (hv : v ≠ 0)
    (c : Contact i (x : ℤ_[p]) (y : ℤ_[p]) s) (d : Contact j (u : ℤ_[p]) (v : ℤ_[p]) t) :
    padicValRat p (SlopeQuarticReverse.jMark ((x : ℚ)/y) ((u : ℚ)/v)) = -2*((s : ℤ)+t) := by
  rw [← mark_rational (by exact_mod_cast hy) (by exact_mod_cast hv), ← Padic.valuation_ratCast]
  simpa [markH,numH,centerH,discH,dirH,normH] using valuation_of_distinct_contacts h2 hij c d

def phaseLine {R : Type*} [CommRing R] (z : R) (i : Fin 3) : Fin 3 → R :=
  ![![1,1,z],![z,1,1],![1,z,1]] i

private theorem contact_of_line {i : Fin 3} {s : ℕ} {z : ZMod p}
    (h3 : (3 : ZMod p) ≠ 0) (hz : z ≠ 1) (g : Fin 3 → ℤ_[p])
    (hr : ∀ j, red (g j)=phaseLine z i j)
    (hg : ∀ j, ∃ k : ℤ_[p], red k ≠ 0 ∧
      stepH (g 1^3-g 0^3) (g 2^3-g 0^3) j=(p : ℤ_[p])^s*k) :
    Contact i (g 1-g 0) (g 2-g 0) s := by
  have hpos : z-1 ≠ 0 := sub_ne_zero.mpr hz
  have hneg : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
  obtain ⟨k,hk,hgap⟩ := hg i
  fin_cases i
  · have hs := equal_residue_step h3 (by simpa [phaseLine] using hr 0)
      (by simpa [phaseLine] using hr 1) hk (by simpa [stepH] using hgap)
    refine ⟨⟨z-1,hpos,?_⟩,by simpa [stepH] using hs.1,by simpa [stepH] using hs.2⟩
    simp [phaseLine,markPoint,hr]
  · have e : g 2^3-g 1^3=(p : ℤ_[p])^s*k := by
      simpa [stepH, sub_sub_sub_cancel_right] using hgap
    have hs := equal_residue_step h3 (by simpa [phaseLine] using hr 1)
      (by simpa [phaseLine] using hr 2) hk e
    refine ⟨⟨1-z,hneg,?_⟩,by simpa [stepH,sub_sub_sub_cancel_right] using hs.1,
      by simpa [stepH,sub_sub_sub_cancel_right] using hs.2⟩
    simp [phaseLine,markPoint,hr]
  · have hs := equal_residue_step h3 (by simpa [phaseLine] using hr 0)
      (by simpa [phaseLine] using hr 2) hk (by simpa [stepH] using hgap)
    refine ⟨⟨z-1,hpos,?_⟩,by simpa [stepH] using hs.1,by simpa [stepH] using hs.2⟩
    simp [phaseLine,markPoint,hr]

def colMark (j : Fin 3) : Fin 3 := ![2,0,1] j

private theorem colMark_injective : Function.Injective colMark := by decide

private theorem phase_transpose {R : Type*} [CommRing R] (z : R) (i j : Fin 3) :
    phaseLine z i j = phaseLine z (colMark j) i := by
  fin_cases i <;> fin_cases j <;> rfl

def gridValue (p s : ℕ) (i j : Fin 3) : ℤ :=
  1+(p : ℤ)^s*(![0,16,64] i+![0,1,4] j)

theorem gridValue_additive (p s : ℕ) (i j : Fin 3) :
    gridValue p s i j + gridValue p s 0 0 = gridValue p s i 0 + gridValue p s 0 j := by
  unfold gridValue
  ring

/-- An all-unit realization of the nine prescribed additive cube values. -/
theorem split_grid (hsplit : p % 3 = 1) {s : ℕ} (hs : 0 < s) :
    ∃ (g : Fin 3 → Fin 3 → ℤ_[p]),
      (∀ i j, (g i j)^3=(gridValue p s i j : ℤ_[p])) ∧
      (∀ i j, red (g i j) ≠ 0) ∧
      (∀ i, Contact i (g i 1-g i 0) (g i 2-g i 0) s) ∧
      (∀ j, Contact (colMark j) (g 1 j-g 0 j) (g 2 j-g 0 j) s) := by
  have h2 := prime_nonzero (p := p) Nat.prime_two (by rintro rfl; norm_num at hsplit)
  have h3 := prime_nonzero (p := p) Nat.prime_three (by rintro rfl; norm_num at hsplit)
  obtain ⟨z,hzc,hz⟩ := WholeSquareAllSplitLocal.exists_phase (p := p) hsplit
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzc
  have hphase (i j : Fin 3) : (phaseLine z i j)^3 = 1 := by
    fin_cases i <;> fin_cases j <;> simp [phaseLine,hzc]
  have hphase0 (i j : Fin 3) : phaseLine z i j ≠ 0 := by
    intro h
    simpa [h] using hphase i j
  have hlift (i j : Fin 3) : ∃ x : ℤ_[p], x^3=(gridValue p s i j : ℤ_[p]) ∧ red x=phaseLine z i j := by
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near (p := p)
      (u := gridValue p s i j) (A := (phaseLine z i j).val)
      (by simpa using mul_ne_zero h3 (pow_ne_zero 2 (hphase0 i j)))
      (by simp [gridValue,hs.ne',hphase])
    exact ⟨x,hx,by simpa using hr⟩
  choose g hc hr using hlift
  refine ⟨g,hc,fun i j => hr i j ▸ hphase0 i j,?_,?_⟩
  · intro i
    apply contact_of_line h3 hz (g i) (hr i)
    intro j
    rw [hc i 0, hc i 1, hc i 2]
    fin_cases j
    · exact ⟨1,by simp,by simp [stepH,gridValue]; ring⟩
    · exact ⟨3,by rwa [map_ofNat],by simp [stepH,gridValue]; ring⟩
    · exact ⟨4,four_red h2,by simp [stepH,gridValue]; ring⟩
  · intro j
    apply contact_of_line h3 hz (fun i => g i j) (fun i => (hr i j).trans (phase_transpose z i j))
    intro i
    rw [hc 0 j, hc 1 j, hc 2 j]
    have h16 : red (16 : ℤ_[p]) ≠ 0 := by
      rw [map_ofNat, show (16 : ZMod p) = 2^4 by ring]
      exact pow_ne_zero 4 h2
    have h48 : red (48 : ℤ_[p]) ≠ 0 := by
      rw [map_ofNat, show (48 : ZMod p) = 3*2^4 by ring]
      exact mul_ne_zero h3 (pow_ne_zero 4 h2)
    have h64 : red (64 : ℤ_[p]) ≠ 0 := by
      rw [map_ofNat, show (64 : ZMod p) = 2^6 by ring]
      exact pow_ne_zero 6 h2
    fin_cases i
    · exact ⟨16,h16,by simp [stepH,gridValue]; ring⟩
    · exact ⟨48,h48,by simp [stepH,gridValue]; ring⟩
    · exact ⟨64,h64,by simp [stepH,gridValue]; ring⟩

/-- One split prime gives arbitrarily deep denominators for all six pairs simultaneously. -/
theorem split_all_pair_denominators (hsplit : p % 3 = 1) {s : ℕ} (hs : 0 < s) :
    ∃ (g : Fin 3 → Fin 3 → ℤ_[p]),
      (∀ i j, (g i j)^3=(gridValue p s i j : ℤ_[p])) ∧
      (∀ i j, red (g i j) ≠ 0) ∧
      (∀ i j, i ≠ j →
        (markH (((g i 1-g i 0 : ℤ_[p]) : ℚ_[p])) (g i 2-g i 0 : ℤ_[p])
          (g j 1-g j 0 : ℤ_[p]) (g j 2-g j 0 : ℤ_[p])).valuation = -4*(s : ℤ)) ∧
      (∀ i j, i ≠ j →
        (markH (((g 1 i-g 0 i : ℤ_[p]) : ℚ_[p])) (g 2 i-g 0 i : ℤ_[p])
          (g 1 j-g 0 j : ℤ_[p]) (g 2 j-g 0 j : ℤ_[p])).valuation = -4*(s : ℤ)) := by
  have h2 := prime_nonzero (p := p) Nat.prime_two (by rintro rfl; norm_num at hsplit)
  obtain ⟨g,hc,hu,hr,hv⟩ := split_grid hsplit hs
  refine ⟨g,hc,hu,?_,?_⟩
  · intro i j hij
    rw [valuation_of_distinct_contacts h2 hij (hr i) (hr j)]
    ring
  · intro i j hij
    rw [valuation_of_distinct_contacts h2 (colMark_injective.ne hij) (hv i) (hv j)]
    ring

#print axioms valuation_of_distinct_contacts
#print axioms rational_order_of_distinct_contacts
#print axioms gridValue_additive
#print axioms split_grid
#print axioms split_all_pair_denominators

end OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic
