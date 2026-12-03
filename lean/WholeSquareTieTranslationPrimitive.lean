import WholeSquareTieTranslation

/-! Primitive reconstruction from the reduced translation and nine integer cubes. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTranslation

open ResearchClaims WholeSquarePrimitiveFiniteness

private theorem abs_one_of_primitive {g : Grid ℤ} (hg : g ∈ candidates)
    {k : ℤ} (kp : 0 < k) (kl : ∀ i j, k ∣ g i j^3) : k = 1 := by
  by_contra hn
  have n : k.natAbs ≠ 1 := by
    intro e
    apply hn
    have d := congrArg (fun x : ℕ => (x:ℤ)) e
    simpa [Int.natAbs_of_nonneg kp.le] using d
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd n
  have dk : (p:ℤ) ∣ k := Int.natAbs_dvd_natAbs.mp (by simpa using pd)
  apply hg.2 p hp
  intro i j
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (dk.trans (kl i j))

/-- The gap gcd is precisely the denominator of the least cube in gap units.
    The reduced numerators themselves are the physical cubes. -/
theorem primitive_scale {s : Shape} {G : ℤ} {g : Grid ℤ} (hg : g ∈ candidates)
    (Gp : 0 < G) (m : Matches s G g) {t : ℚ} (r : t = (g 0 0:ℚ)^3/G) :
    G = (t.den:ℤ) ∧ ∀ i j, g i j^3 = cell s t i j := by
  have te : Rat.divInt (g 0 0^3) G = t := by
    rw [Rat.divInt_eq_div,r,Int.cast_pow]
  have td : (t.den:ℤ) ∣ G := by rw [←te]; exact Rat.den_dvd _ _
  obtain ⟨k,hk⟩ := td
  have dp : 0 < (t.den:ℤ) := by exact_mod_cast t.den_pos
  have kp : 0 < k := pos_of_mul_pos_right (hk ▸ Gp) dp.le
  have num : g 0 0^3 = t.num*k := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    have nz : (G:ℚ) ≠ 0 := by exact_mod_cast Gp.ne'
    have h : t*(G:ℚ) = (g 0 0:ℚ)^3 := by rw [r,div_mul_cancel₀ _ nz]
    rw [←h,hk]
    push_cast
    rw [←mul_assoc,Rat.mul_den_eq_num]
  have eq (i j : I) : g i j^3 = k*cell s t i j := by
    rw [m i j,num,hk]
    unfold cell
    ring
  have k1 := abs_one_of_primitive hg kp (fun i j => ⟨cell s t i j,eq i j⟩)
  exact ⟨by simpa [k1] using hk,fun i j => by simpa [k1] using eq i j⟩

/-- All common divisors of the nine raw numerators are precisely the
    common divisors of the intercept and denominator. -/
theorem common_divisors {s : Shape} (hs : Admissible s) (U V d : ℤ) :
    (∀ i j, d ∣ U+V*offset s i j) ↔ d ∣ U ∧ d ∣ V := by
  constructor
  · intro h
    have u : d ∣ U := by simpa [offset,row,col] using h 0 0
    have diff (i j k l : I) : d ∣ V*(offset s i j-offset s k l) := by
      have e : V*(offset s i j-offset s k l) = (U+V*offset s i j)-(U+V*offset s k l) := by ring
      rw [e]
      exact (h i j).sub (h k l)
    have each (k : Fin 4) : d ∣ V*gaps s k := by
      fin_cases k
      · simpa [gaps,offset,row,col] using diff 1 0 0 0
      · simpa [gaps,offset,row,col] using diff 0 1 0 0
      · simpa [gaps,offset,row,col,Matrix.cons_val_two] using diff 2 0 1 0
      · simpa [gaps,offset,row,col,Matrix.cons_val_two] using diff 0 2 0 1
    have dl : d ∣ Finset.univ.gcd (fun k : Fin 4 => V*gaps s k) :=
      Finset.dvd_gcd_iff.mpr (fun k _ => each k)
    rw [Finset.gcd_mul_left,hs.2.1,mul_one,dvd_normalize_iff] at dl
    exact ⟨u,dl⟩
  · rintro ⟨u,v⟩ i j
    exact u.add (v.mul_right _)

private theorem numDen (t : ℚ) : IsCoprime t.num (t.den:ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using t.reduced)

theorem primitive_cells {s : Shape} (hs : Admissible s) (t : ℚ) (d : ℤ)
    (h : ∀ i j, d ∣ cell s t i j) : d ∣ 1 := by
  obtain ⟨a,b⟩ := (common_divisors hs t.num t.den d).mp h
  obtain ⟨u,v,e⟩ := numDen t
  rw [←e]
  exact (a.mul_left _).add (b.mul_left _)

private theorem row_strict {s : Shape} (hs : Admissible s) : StrictMono (row s) := by
  have a : 0<s.a := hs.1 0
  have c : 0<s.c := hs.1 2
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact a
  · change s.a < s.a+s.c
    omega

private theorem col_strict {s : Shape} (hs : Admissible s) : StrictMono (col s) := by
  have b : 0<s.b := hs.1 1
  have d : 0<s.d := hs.1 3
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact b
  · change s.b < s.b+s.d
    omega

private theorem cell_pos {s : Shape} (hs : Admissible s) {t : ℚ} (tp : 0 < t) (i j : I) :
    0 < cell s t i j := by
  have dp : 0 < (t.den:ℚ) := by exact_mod_cast t.den_pos
  have np : 0 < t.num := by exact_mod_cast (Rat.mul_den_eq_num t) ▸ mul_pos tp dp
  have a : 0 ≤ row s i := (row_strict hs).monotone (Fin.zero_le i)
  have b : 0 ≤ col s j := (col_strict hs).monotone (Fin.zero_le j)
  unfold cell offset
  have dn : 0 < (t.den:ℤ) := by exact_mod_cast t.den_pos
  positivity

theorem test_iff {s : Shape} (hs : Admissible s) (e : Tie) :
    Test s e ↔ ∃ g ∈ candidates, ∃ G : ℤ, 0 < G ∧ Matches s G g ∧ Holds e g := by
  constructor
  · rintro ⟨dn,tp,dc⟩
    let t := translation s e
    choose g eq using dc
    have dp : 0 < (t.den:ℤ) := by exact_mod_cast t.den_pos
    have pow3 : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
    have gp (i j : I) : 0 < g i j := by
      apply pow3.lt_iff_lt.mp
      rw [eq]
      simpa using cell_pos hs tp i j
    have eq00 : g 0 0^3=t.num := by simpa [cell,offset,row,col,t] using eq 0 0
    have x (i j : I) : g i j^3 = g 0 0^3+(t.den:ℤ)*offset s i j := by
      rw [eq00]
      exact eq i j
    have sort : SortedRootGrid g := by
      refine ⟨?_,gp,?_,?_,?_⟩
      · intro i k j l h
        have h' : (t.den:ℤ)*offset s i j = (t.den:ℤ)*offset s k l := by
          have a := x i j
          have b := x k l
          rw [h] at a
          linarith only [a,b]
        exact hs.2.2 (mul_left_cancel₀ dp.ne' h')
      · intro i j l jl
        apply pow3.lt_iff_lt.mp
        rw [x i j,x i l]
        exact add_lt_add_of_le_of_lt (le_refl _) (mul_lt_mul_of_pos_left
          (add_lt_add_of_le_of_lt (le_refl _) (col_strict hs jl)) dp)
      · intro j i k ik
        apply pow3.lt_iff_lt.mp
        rw [x i j,x k j]
        exact add_lt_add_of_le_of_lt (le_refl _) (mul_lt_mul_of_pos_left
          (add_lt_add_of_lt_of_le (row_strict hs ik) (le_refl _)) dp)
      · intro i j
        rw [x i j,x i 0,x 0 j]
        simp [offset,row,col]
        ring
    have prim : PrimitiveRoots.Primitive g := by
      intro p hp h
      have d := primitive_cells hs t (p:ℤ) (fun i j => by
        rw [←eq i j]; exact dvd_pow (h i j) (by decide : 3 ≠ 0))
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one d)
    refine ⟨g,⟨sort,prim⟩,t.den,dp,x,?_⟩
    apply (linear_tie sort dp x e).mpr
    rw [eq00]
    have hq : (coefficient s e:ℚ)*t = (constant s e:ℚ) := by
      dsimp [t,translation]
      rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast dn : (coefficient s e:ℚ)≠0)]
    have id := congrArg (fun v : ℚ => v*(t.den:ℚ)) hq
    rw [mul_assoc,Rat.mul_den_eq_num,mul_comm (constant s e:ℚ)] at id
    exact_mod_cast id
  · rintro ⟨g,hg,G,Gp,m,h⟩
    obtain ⟨dn,r⟩ := translation_eq hs hg.1 Gp m h
    obtain ⟨_,eq⟩ := primitive_scale hg Gp m r
    have qp : (0:ℚ) < g 0 0 := by exact_mod_cast hg.1.2.1 0 0
    have Gq : (0:ℚ) < G := by exact_mod_cast Gp
    exact ⟨dn,r.symm ▸ div_pos (pow_pos qp 3) Gq,fun i j => ⟨g i j,eq i j⟩⟩

theorem unique_grid {s : Shape} (hs : Admissible s) {e : Tie} {g h : Grid ℤ}
    (gg : g ∈ candidates) (hh : h ∈ candidates) {G H : ℤ} (Gp : 0<G) (Hp : 0<H)
    (mg : Matches s G g) (mh : Matches s H h) (tg : Holds e g) (th : Holds e h) :
    G = H ∧ g = h := by
  have ⟨u,a⟩ := primitive_scale gg Gp mg (translation_eq hs gg.1 Gp mg tg).2
  have ⟨v,b⟩ := primitive_scale hh Hp mh (translation_eq hs hh.1 Hp mh th).2
  refine ⟨u.trans v.symm,?_⟩
  funext i j
  exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective ((a i j).trans (b i j).symm)

/-- All reduced translation cells are coprime to the same denominator. -/
theorem cell_den_coprime (s : Shape) (t : ℚ) (i j : I) :
    IsCoprime (cell s t i j) (t.den:ℤ) := by
  obtain ⟨u,v,h⟩ := numDen t
  refine ⟨u,v-u*offset s i j,?_⟩
  unfold cell
  linear_combination h

/-- This covers both diagonal endpoints and the transverse incomparable
    pair. Equivalently, each cube of a root gcd is supported by the exact
    normalized difference of that pair. -/
theorem common_cube_dvd_offset {s : Shape} {t : ℚ} {i j k l : I} {x y d : ℤ}
    (hx : x^3 = cell s t i j) (hy : y^3 = cell s t k l) (dx : d ∣ x) (dy : d ∣ y) :
    d^3 ∣ offset s k l-offset s i j := by
  have a : d^3 ∣ cell s t i j := hx ▸ pow_dvd_pow_of_dvd dx _
  have b : d^3 ∣ cell s t k l := hy ▸ pow_dvd_pow_of_dvd dy _
  have cp := (cell_den_coprime s t i j).of_isCoprime_of_dvd_left a
  apply cp.dvd_of_dvd_mul_left
  rw [show (t.den:ℤ)*(offset s k l-offset s i j) = cell s t k l-cell s t i j by unfold cell; ring]
  exact b.sub a

theorem corner_scale_dvd {s : Shape} {t : ℚ} {m Z k : ℤ}
    (hm : m^3 = cell s t 0 0) (hz : Z^3 = cell s t 2 2) (km : k∣m) (kz : k∣Z) :
    k^3 ∣ span s := by
  have a := common_cube_dvd_offset hm hz km kz
  have e : offset s 2 2-offset s 0 0=span s := by
    change (s.a+s.c)+(s.b+s.d)-(0+0)=span s
    unfold span
    ring
  rwa [e] at a

theorem transverse_scale_dvd {s : Shape} {t : ℚ} {x y k : ℤ}
    (hx : x^3 = cell s t 0 2) (hy : y^3 = cell s t 2 0) (kx : k∣x) (ky : k∣y) :
    k^3 ∣ (s.a+s.c)-(s.b+s.d) := by
  simpa [offset,row,col,Matrix.cons_val_two] using common_cube_dvd_offset hx hy kx ky

theorem bounded_cube_test {N : ℤ} (p : 0<N) :
    (∃ x : ℤ, x^3 = N) ↔ ∃ x ∈ Finset.Icc 1 N, x^3 = N := by
  constructor
  · rintro ⟨x,h⟩
    have c := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    have xp : 0<x := c.lt_iff_lt.mp (by simpa [h] using p)
    have x1 : 1≤x := by omega
    refine ⟨x,Finset.mem_Icc.mpr ⟨x1,?_⟩,h⟩
    rw [←h]
    simpa using pow_le_pow_right₀ x1 (by decide : 1≤(3:ℕ))
  · rintro ⟨x,_,e⟩
    exact ⟨x,e⟩

#print axioms primitive_scale
#print axioms common_divisors
#print axioms primitive_cells
#print axioms test_iff
#print axioms unique_grid
#print axioms corner_scale_dvd
#print axioms transverse_scale_dvd
#print axioms bounded_cube_test

end OMA.SemiMagicCubes.WholeSquareTieTranslation
