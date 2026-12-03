import SlopeQuarticRamification

/-! The valuation jump at 19 for scale 133, in explicit homogeneous coordinates
through modulus 19^4, including the direction at infinity. -/

namespace OMA.SemiMagicCubes.SlopeQuarticScale133Lift

open RowSlopeSquare SlopeQuarticFibers SlopeQuarticIntegral SlopeQuarticLocalClasses
open SlopeQuarticRamification

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

def rowSextic (q : ℚ) : ℤ := sextic 65624 1147 q.num q.den

theorem row_valuation {q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow 152551 8727992 q 1) :
    intChar 19 (rowSextic q)=1 := by
  let k : ℚ := 65624/1147
  have row' : HasRow 152551 (152551*k) q 1 := by norm_num [k]; exact row
  have pt := (slopes_double_gap (by norm_num : (0:ℚ)<152551) qp q1).mpr row'
  have chi : charAt 19 (2*152551)=1 := by decide +kernel
  rw [←chi]
  apply sextic_class (p:=19) (u:=65624) (v:=1147) (m:=q.num) (n:=q.den)
    (by decide) (by exact_mod_cast q.den_pos) (by unfold goodShape SlopeQuarticIntegral.norm; decide)
    (rat_primitive _ _) _ (chi ▸ (by decide))
  simpa only [Int.cast_natCast,Rat.num_div_den,Int.cast_ofNat,k] using pt

/-- At every depth 3j+2, a slope in this row already lies at depth at least 3j+4. -/
theorem row_jump {q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow 152551 8727992 q 1)
    (j : ℕ) (h : (19:ℤ)^(3*j+2) ∣ rowSextic q) : (19:ℤ)^(3*j+4) ∣ rowSextic q :=
  skip_two_powers (p:=19) (e:=1) (j:=j) (by decide) (row_valuation qp q1 row) h

/-- The order is infinity, zero, one, the pole, and the two roots of the quadratic norm. -/
def lines {R : Type*} [CommRing R] (m n : R) : List R :=
  [n,m,n-m,m-100098*n,m-2820*n,m-127502*n]

private theorem factor_mod (m n : ZMod 130321) :
    sextic 65624 1147 m n=65624*(lines m n).prod := by
  have h₁ : (65624:ZMod 130321)*100098=1147 := by decide
  have h₂ : (2820:ZMod 130321)+127502=1 := by decide
  have h₃ : (2820:ZMod 130321)*127502=1 := by decide
  have ep : pole 65624 1147 m n=65624*(m-100098*n) := by
    unfold pole
    linear_combination n*h₁
  have nr : norm m n=(m-2820*n)*(m-127502*n) := by
    unfold SlopeQuarticIntegral.norm
    linear_combination m*n*h₂-n^2*h₃
  rw [sextic,ep,nr]
  simp [lines,direction]
  ring

private def sparse : List (ZMod 19) → Bool
  | [] => true
  | a::s => (a != 0 || s.prod != 0) && sparse s

private theorem coprime_unit {a : ℤ} (hu : (a:ZMod 19)≠0) : IsCoprime (19:ℤ) a := by
  exact ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 19)).irreducible.isCoprime_or_dvd a).resolve_right
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a 19).not.mp hu)

private theorem extract_line {k : ℕ} (hk : 0 < k) (s : List ℤ)
    (sp : sparse (s.map (Int.castRingHom (ZMod 19)))=true)
    (h : (19:ℤ)^k ∣ s.prod) : ∃ a ∈ s, (19:ℤ)^k ∣ a := by
  induction s with
  | nil =>
    have bad : (19:ℤ) ∣ 1 := dvd_trans (dvd_pow_self _ hk.ne') h
    exact False.elim ((by decide : ¬(19:ℤ) ∣ 1) bad)
  | cons a s ih =>
    have step : ((a:ZMod 19)≠0 ∨ (s.prod:ZMod 19)≠0) ∧
        sparse (s.map (Int.castRingHom (ZMod 19)))=true := by
      simpa [sparse,←map_list_prod] using sp
    rw [List.prod_cons] at h
    rcases step.1 with hu|hu
    · obtain ⟨b,hb,d⟩ := ih step.2 ((coprime_unit hu).pow_left.dvd_of_dvd_mul_left h)
      exact ⟨b,List.mem_cons_of_mem _ hb,d⟩
    · exact ⟨a,List.mem_cons_self, (coprime_unit hu).pow_left.dvd_of_dvd_mul_right h⟩

/-- Complete factor test for divisibility by each of 19, 361, 6859 and 130321 on primitive
projective coordinates. The six integral linear forms use the same representatives at all depths. -/
theorem lines_iff {m n : ℤ} (prim : (m:ZMod 19)≠0 ∨ (n:ZMod 19)≠0) {k : ℕ}
    (hk : 0 < k) (hk4 : k≤4) :
    (19:ℤ)^k ∣ sextic 65624 1147 m n ↔ ∃ a ∈ lines m n, (19:ℤ)^k ∣ a := by
  have base : (130321:ℤ) ∣ sextic 65624 1147 m n-65624*(lines m n).prod := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 130321).mp
    simpa [sextic,direction,pole,SlopeQuarticIntegral.norm,lines] using
      sub_eq_zero.mpr (factor_mod (m:ZMod 130321) n)
  have diff : (19:ℤ)^k ∣ sextic 65624 1147 m n-65624*(lines m n).prod :=
    dvd_trans (pow_dvd_pow (19:ℤ) hk4) base
  have un : IsCoprime ((19:ℤ)^k) 65624 := (coprime_unit (a:=65624) (by decide)).pow_left
  constructor
  · intro h
    have mul := dvd_sub h diff
    rw [sub_sub_cancel] at mul
    apply extract_line hk _ _ (un.dvd_of_dvd_mul_left mul)
    have table : ∀ a b : ZMod 19, a≠0 ∨ b≠0 → sparse (lines a b)=true := by decide +kernel
    simpa [lines] using table _ _ prim
  · rintro ⟨a,ha,da⟩
    have hp := dvd_trans da (List.dvd_prod ha)
    have sum := dvd_add diff (dvd_mul_of_dvd_right hp (65624:ℤ))
    simpa only [sub_add_cancel] using sum

/-- Each row that enters a marked disk modulo 361 must meet a marked line modulo 130321. -/
theorem row_lift {q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow 152551 8727992 q 1)
    (deep : ∃ a ∈ lines q.num (q.den:ℤ), (361:ℤ) ∣ a) :
    ∃ a ∈ lines q.num (q.den:ℤ), (130321:ℤ) ∣ a := by
  have pr := rat_primitive 19 q
  exact (lines_iff pr (k:=4) (by decide) (by decide)).mp
    (row_jump qp q1 row 0 ((lines_iff pr (k:=2) (by decide) (by decide)).mpr deep))

/-- The slope 6/53 passes the earlier mod-19 norm test and enters its mod-361 disk,
but fails the forced lift. -/
theorem excludes_six_over_fiftythree :
    (361:ℤ) ∣ norm 6 53 ∧ ¬HasRow 152551 8727992 (6/53) 1 := by
  refine ⟨by decide,?_⟩
  intro row
  have bad := row_jump (q:=6/53) (by norm_num) (by norm_num) row 0 (by decide +kernel)
  exact (by decide +kernel : ¬(19:ℤ)^(3*0+4) ∣ rowSextic (6/53)) bad

#print axioms row_valuation
#print axioms row_jump
#print axioms lines_iff
#print axioms row_lift
#print axioms excludes_six_over_fiftythree

end OMA.SemiMagicCubes.SlopeQuarticScale133Lift
