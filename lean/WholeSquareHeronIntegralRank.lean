import WholeSquareHeronSexticMenu
import WholeSquareHeronTransversalIsogeny

/-! Wild-prime support, short-model identities and arithmetic for integral rank. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronIntegralRank

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScaleLocal (Grid pair corner trace)
open WholeSquareHeronSexticMenu (D cubeTable common_D)
open scoped BigOperators

def binary (b : Bool) : ℕ := if b then 1 else 0
def lineRow (b : Grid Bool) (i : I) := ∑ j, binary (b i j)
def lineCol (b : Grid Bool) (j : I) := ∑ i, binary (b i j)
def overlap (b : Grid Bool) (r : I) := ∑ j, binary (b (first r) j && b (second r) j)

private theorem boolean_table :
    ∀ a b c d e f g h i : Bool,
      let m : Grid Bool := ![![a,b,c],![d,e,f],![g,h,i]]
      (∀ r s, lineRow m r % 2 = lineCol m s % 2) →
        ¬ (overlap m 0=2 ∧ overlap m 1=2 ∧ overlap m 2=2) := by
  decide

/-- Common parity of row and column supports rules out all three overlaps of size two. -/
theorem overlaps_not_all_two (b : Grid Bool)
    (h : ∀ r s, lineRow b r % 2 = lineCol b s % 2) :
    ¬ (overlap b 0=2 ∧ overlap b 1=2 ∧ overlap b 2=2) := by
  have eq : ![![b 0 0,b 0 1,b 0 2],![b 1 0,b 1 1,b 1 2],![b 2 0,b 2 1,b 2 2]]=b := by
    funext r s
    fin_cases r <;> fin_cases s <;> rfl
  have v := boolean_table (b 0 0) (b 0 1) (b 0 2) (b 1 0) (b 1 1) (b 1 2) (b 2 0) (b 2 1) (b 2 2)
  dsimp only at v
  rw [eq] at v
  exact v h

def heron {R : Type*} [CommRing R] (a b c : R) : R := (a+b-c)^2-4*a*b
def support (v : Grid ℤ) : Grid Bool := fun i j => decide (v i j≠0)
def occupied (a : ℤ) : ℕ := if a=0 then 0 else 1
def count (a b c : ℤ) := occupied a+occupied b+occupied c

theorem heron_wild_two {a b c : ℤ} (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hc : 0≤c ∧ c≤1) (h : heron a b c % 2=0) :
    count a b c=0 ∨ count a b c=2 := by
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  obtain ⟨_,_⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [heron,count,occupied] at *

theorem heron_wild_three {a b c : ℤ} (ha : -1≤a ∧ a≤1) (hb : -1≤b ∧ b≤1)
    (hc : -1≤c ∧ c≤1) :
    (heron a b c % 9=0 → count a b c=0 ∨ count a b c=2) ∧
      (heron a b c % 9=4 → count a b c=2) ∧
      (heron a b c % 9=0 ∨ heron a b c % 9=1 ∨ heron a b c % 9=4 ∨
        heron a b c % 9=5 ∨ heron a b c % 9=6) := by
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  obtain ⟨_,_⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [heron,count,occupied]

private theorem pair_support (v : Grid ℤ) (r j : I) :
    binary (support v (first r) j && support v (second r) j)=occupied (pair v r j) := by
  by_cases a : v (first r) j=0 <;> by_cases b : v (second r) j=0 <;>
    simp [binary,support,occupied,pair,a,b]

theorem overlap_count (v : Grid ℤ) (r : I) :
    overlap (support v) r=count (pair v r 0) (pair v r 1) (pair v r 2) := by
  simp [overlap,pair_support,count,Fin.sum_univ_three]

private theorem occupancy_parity (v : ℤ) (hv : -1≤v ∧ v≤1) :
    (occupied v:ℤ) ≡ v [ZMOD 2] := by
  obtain ⟨_,_⟩ := hv
  interval_cases v <;> decide

theorem support_parity (v : Grid ℤ) (hv : ∀ i j, -1≤v i j ∧ v i j≤1)
    (h : ∀ i j, (∑ k, v i k) ≡ (∑ k, v k j) [ZMOD 2]) :
    ∀ i j, lineRow (support v) i % 2=lineCol (support v) j % 2 := by
  intro i j
  have hr := ((occupancy_parity _ (hv i 0)).add (occupancy_parity _ (hv i 1))).add (occupancy_parity _ (hv i 2))
  have hc := ((occupancy_parity _ (hv 0 j)).add (occupancy_parity _ (hv 1 j))).add (occupancy_parity _ (hv 2 j))
  have e := (hr.trans (by simpa only [Fin.sum_univ_three] using h i j)).trans hc.symm
  change ((occupied (v i 0):ℤ)+occupied (v i 1)+occupied (v i 2)) % 2 =
    ((occupied (v 0 j):ℤ)+occupied (v 1 j)+occupied (v 2 j)) % 2 at e
  exact_mod_cast (show (((lineRow (support v) i):ℤ) % 2)=((lineCol (support v) j):ℤ) % 2 by
    simpa [lineRow,lineCol,Fin.sum_univ_three,support,binary,occupied] using e)

theorem missing_overlap (b : Grid Bool) (hp : ∀ i j, lineRow b i % 2=lineCol b j % 2)
    (h : ∀ r, overlap b r=0 ∨ overlap b r=2) : ∃ r, overlap b r=0 := by
  by_contra! n
  exact overlaps_not_all_two b hp
    ⟨(h 0).resolve_left (n 0),(h 1).resolve_left (n 1),(h 2).resolve_left (n 2)⟩

theorem all_pair_discriminants (m : Grid ℤ) (S : ℤ) (rows : ∀ i, ∑ j,m i j=S)
    (cols : ∀ j, ∑ i,m i j=S) (r : I) :
    D m=heron (pair m r 0) (pair m r 1) (pair m r 2) := by
  have h := common_D m S rows cols r 0
  simp [trace,corner,first,second,third] at h
  unfold heron
  linear_combination -h

private theorem mod_heron {n a b c x y z : ℤ}
    (h₁ : a ≡ x [ZMOD n]) (h₂ : b ≡ y [ZMOD n]) (h₃ : c ≡ z [ZMOD n]) :
    heron a b c ≡ heron x y z [ZMOD n] :=
  (((h₁.add h₂).sub h₃).pow 2).sub (((Int.ModEq.refl 4).mul h₁).mul h₂)

private theorem pair_reduction (m v : Grid ℤ) (n : ℤ)
    (h : ∀ i j, m i j ≡ v i j [ZMOD n]) (r j : I) :
    pair m r j ≡ pair v r j [ZMOD n] := (h _ _).mul (h _ _)

private theorem overlap_zero_divisibility (m v : Grid ℤ) (S p : ℤ)
    (rows : ∀ i, ∑ j,m i j=S) (cols : ∀ j, ∑ i,m i j=S)
    (div : ∀ i j, v i j=0 → p^3 ∣ m i j) {r : I}
    (hz : overlap (support v) r=0) : p^6 ∣ D m := by
  rw [overlap_count] at hz
  unfold count at hz
  have zero (j : I) : pair v r j=0 := by
    have h₀ : occupied (pair v r 0)=0 := by omega
    have h₁ : occupied (pair v r 1)=0 := by omega
    have h₂ : occupied (pair v r 2)=0 := by omega
    have h : occupied (pair v r j)=0 := by
      fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂
    unfold occupied at h
    split at h
    · assumption
    · omega
  have pv (j : I) : p^3 ∣ pair m r j := by
    rcases mul_eq_zero.mp (zero j) with ha | hb
    · exact dvd_mul_of_dvd_left (div _ _ ha) _
    · exact dvd_mul_of_dvd_right (div _ _ hb) _
  rw [all_pair_discriminants m S rows cols r]
  obtain ⟨a,ha⟩ := pv 0
  obtain ⟨b,hb⟩ := pv 1
  obtain ⟨c,hc⟩ := pv 2
  rw [ha,hb,hc]
  exact ⟨heron a b c, by unfold heron; ring⟩

private theorem line_congruence (m v : Grid ℤ) (S p : ℤ)
    (rows : ∀ i, ∑ j,m i j=S) (cols : ∀ j, ∑ i,m i j=S)
    (eq : ∀ i j, m i j ≡ v i j [ZMOD p]) (i j : I) :
    (v i 0+v i 1+v i 2) ≡ (v 0 j+v 1 j+v 2 j) [ZMOD p] := by
  have hr := (((eq i 0).add (eq i 1)).add (eq i 2)).symm
  have hc := ((eq 0 j).add (eq 1 j)).add (eq 2 j)
  have er := rows i
  have ec := cols j
  simp only [Fin.sum_univ_three] at er ec
  rw [er] at hr
  rw [ec] at hc
  exact hr.trans hc

/-- Transfer through the actual residue table, with all marginal sums retained. -/
theorem dyadic_transfer (m v : Grid ℤ) (S : ℤ)
    (rows : ∀ i, ∑ j,m i j=S) (cols : ∀ j, ∑ i,m i j=S)
    (small : ∀ i j, 0≤v i j ∧ v i j≤1)
    (eq : ∀ i j, m i j ≡ v i j [ZMOD 2])
    (div : ∀ i j, v i j=0 → 2^3 ∣ m i j) (h : D m % 2=0) : (2:ℤ)^6 ∣ D m := by
  have hp := support_parity v (fun i j => ⟨by linarith [(small i j).1],(small i j).2⟩) (by
    intro i j
    simpa only [Fin.sum_univ_three] using line_congruence m v S 2 rows cols eq i j)
  have hc (r j : I) : 0≤pair v r j ∧ pair v r j≤1 :=
    ⟨mul_nonneg (small _ _).1 (small _ _).1,
      by simpa [pair] using mul_le_mul (small (first r) j).2 (small (second r) j).2 (small _ _).1 (by norm_num : (0:ℤ)≤1)⟩
  obtain ⟨r,hr⟩ := missing_overlap (support v) hp (by
    intro r
    have q := mod_heron (pair_reduction m v 2 eq r 0) (pair_reduction m v 2 eq r 1) (pair_reduction m v 2 eq r 2)
    rw [← all_pair_discriminants m S rows cols r] at q
    change D m % 2 = _ at q
    rw [h] at q
    rw [overlap_count]
    exact heron_wild_two (hc r 0) (hc r 1) (hc r 2) q.symm)
  exact overlap_zero_divisibility m v S 2 rows cols div hr

theorem triadic_transfer (m v : Grid ℤ) (S : ℤ)
    (rows : ∀ i, ∑ j,m i j=S) (cols : ∀ j, ∑ i,m i j=S)
    (small : ∀ i j, -1≤v i j ∧ v i j≤1)
    (eq : ∀ i j, m i j ≡ v i j [ZMOD 9])
    (div : ∀ i j, v i j=0 → 3^3 ∣ m i j) :
    (D m % 9=0 → (3:ℤ)^6 ∣ D m) ∧
      (D m % 9=0 ∨ D m % 9=1 ∨ D m % 9=5 ∨ D m % 9=6) := by
  have hp := support_parity v small (by
    intro i j
    have e := line_congruence m v S 9 rows cols eq i j
    obtain ⟨_,_⟩ := small i 0
    obtain ⟨_,_⟩ := small i 1
    obtain ⟨_,_⟩ := small i 2
    obtain ⟨_,_⟩ := small 0 j
    obtain ⟨_,_⟩ := small 1 j
    obtain ⟨_,_⟩ := small 2 j
    have hh : v i 0+v i 1+v i 2=v 0 j+v 1 j+v 2 j := by
      change (v i 0+v i 1+v i 2)%9=(v 0 j+v 1 j+v 2 j)%9 at e
      omega
    simp only [Fin.sum_univ_three,hh,Int.ModEq.refl])
  have prod_small {a b : ℤ} (ha : -1≤a ∧ a≤1) (hb : -1≤b ∧ b≤1) :
      -1≤a*b ∧ a*b≤1 := by
    obtain ⟨_,_⟩ := ha
    obtain ⟨_,_⟩ := hb
    interval_cases a <;> interval_cases b <;> decide
  have hc (r j : I) : -1≤pair v r j ∧ pair v r j≤1 := prod_small (small _ _) (small _ _)
  have q (r : I) : D m % 9 = heron (pair v r 0) (pair v r 1) (pair v r 2) % 9 := by
    rw [all_pair_discriminants m S rows cols r]
    exact mod_heron (pair_reduction m v 9 eq r 0) (pair_reduction m v 9 eq r 1) (pair_reduction m v 9 eq r 2)
  have data (r : I) := heron_wild_three (hc r 0) (hc r 1) (hc r 2)
  constructor
  · intro h
    obtain ⟨r,hr⟩ := missing_overlap (support v) hp (by
      intro r
      rw [overlap_count]
      exact (data r).1 ((q r).symm.trans h))
    exact overlap_zero_divisibility m v S 3 rows cols div hr
  · have hnot : D m % 9≠4 := by
      intro e
      have all (r : I) : overlap (support v) r=2 := by
        rw [overlap_count]
        exact (data r).2.1 ((q r).symm.trans e)
      exact overlaps_not_all_two (support v) hp ⟨all 0,all 1,all 2⟩
    have hh := (data 0).2.2
    rw [← q 0] at hh
    omega

theorem cube_dyadic (g : Grid ℤ) (S : ℤ) (rows : ∀ i, ∑ j,cubeTable g i j=S)
    (cols : ∀ j, ∑ i,cubeTable g i j=S) (h : D (cubeTable g) % 2=0) :
    (2:ℤ)^6 ∣ D (cubeTable g) := by
  apply dyadic_transfer (cubeTable g) (fun i j => g i j % 2) S rows cols _ _ _ h
  · intro i j
    omega
  · intro i j
    have q : g i j ≡ g i j % 2 [ZMOD 2] := by simp [Int.ModEq]
    unfold cubeTable
    refine (q.pow 3).trans ?_
    have r : g i j % 2=0 ∨ g i j % 2=1 := by omega
    rcases r with r | r <;> rw [r] <;> decide
  · intro i j r
    exact pow_dvd_pow_of_dvd (Int.dvd_iff_emod_eq_zero.mpr r) 3

def signedDigit (x : ℤ) := if x % 3=2 then -1 else x % 3

private theorem signed_cube (n : ℤ) : n^3 ≡ signedDigit n [ZMOD 9] := by
  have expand : n^3 ≡ (n%3)^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    have e : n=n%3+3*(n/3) := by omega
    refine ⟨-(n/3)*((n%3)^2+3*(n%3)*(n/3)+3*(n/3)^2),?_⟩
    conv_lhs => arg 2; rw [e]
    ring
  refine expand.trans ?_
  have r : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases r with r|r|r <;> simp [signedDigit,r,Int.ModEq]

theorem cube_triadic (g : Grid ℤ) (S : ℤ) (rows : ∀ i, ∑ j,cubeTable g i j=S)
    (cols : ∀ j, ∑ i,cubeTable g i j=S) :
    (D (cubeTable g) % 9=0 → (3:ℤ)^6 ∣ D (cubeTable g)) ∧
      (D (cubeTable g) % 9=0 ∨ D (cubeTable g) % 9=1 ∨
        D (cubeTable g) % 9=5 ∨ D (cubeTable g) % 9=6) := by
  apply triadic_transfer (cubeTable g) (fun i j => signedDigit (g i j)) S rows cols
  · intro i j
    unfold signedDigit
    split <;> omega
  · intro i j
    exact signed_cube (g i j)
  · intro i j h
    have r : g i j % 3=0 := by
      unfold signedDigit at h
      split at h <;> omega
    exact pow_dvd_pow_of_dvd (Int.dvd_iff_emod_eq_zero.mpr r) 3

/-- When the raw discriminant is already sixth-free the two wild-prime
congruences supply the exact cheap inputs to quasi-minimality. -/
theorem scale_one_wild (g : Grid ℤ) (S : ℤ)
    (rows : ∀ i, ∑ j,cubeTable g i j=S) (cols : ∀ j, ∑ i,cubeTable g i j=S)
    (twoFree : ¬ (2:ℤ)^6 ∣ D (cubeTable g))
    (threeFree : ¬ (3:ℤ)^6 ∣ D (cubeTable g)) :
    (¬ (2:ℤ) ∣ D (cubeTable g)) ∧ (¬ (9:ℤ) ∣ D (cubeTable g)) ∧
      (D (cubeTable g) % 9=1 ∨ D (cubeTable g) % 9=5 ∨ D (cubeTable g) % 9=6) := by
  have wild := cube_triadic g S rows cols
  have n₀ : D (cubeTable g) % 9≠0 := fun h => threeFree (wild.1 h)
  exact ⟨fun h => twoFree (cube_dyadic g S rows cols (Int.dvd_iff_emod_eq_zero.mp h)),
    fun h => n₀ (Int.dvd_iff_emod_eq_zero.mp h),wild.2.resolve_left n₀⟩

theorem corner_collision {b c e f : ℚ} (hb : 0<b) (hc : 0<c)
    (h₁ : b*e=1+c) (h₂ : c*f=1+b)
    (h₃ : (1+b)*(1+f)=(1+e)*(1+c)) : b=c := by
  have z : (b-c)*(1+b+c)^2=0 := by
    linear_combination b*c*h₃ - b*(1+b)*h₂+c*(1+c)*h₁
  rcases mul_eq_zero.mp z with z | z
  · linarith
  · exact False.elim ((pow_pos (by linarith : 0<1+b+c) 2).ne' z)

theorem square_dual_doubling_exception {H N m : ℚ} (hd : 4*H^3-3*N^2=m^2)
    (e : N=3*m) : H^3=7*m^2 := by
  rw [e] at hd
  linear_combination hd/4

open WholeSquareHeronTransversalIsogeny (H N s₁ s₂ s₃) in
theorem dual_homogeneous (a b c u : ℤ) :
    H (u*a) (u*b) (u*c)=u^2*H a b c ∧
      N (u*a) (u*b) (u*c)=u^3*N a b c := by
  constructor <;> simp only [N,H,s₁,s₂,s₃] <;> ring

theorem triadic_square_depth {H N m : ℤ} (eq : 4*H^3-3*N^2=m^2)
    (hm : (3:ℤ)∣m) : (3:ℤ)∣H ∧ (3:ℤ)∣N ∧ (9:ℤ)∣m := by
  obtain ⟨k,hk⟩ := hm
  have dH : (3:ℤ)∣4*H^3 := by
    refine ⟨3*k^2+N^2,?_⟩
    rw [hk] at eq
    nlinarith only [eq]
  have hH : (3:ℤ)∣H := Int.prime_three.dvd_of_dvd_pow
    ((Int.prime_three.dvd_mul.mp dH).resolve_left (by decide))
  obtain ⟨h,hh⟩ := hH
  have dN : (3:ℤ)∣N^2 := by
    refine ⟨12*h^3-k^2,?_⟩
    rw [hk,hh] at eq
    nlinarith only [eq]
  have hN : (3:ℤ)∣N := Int.prime_three.dvd_of_dvd_pow dN
  obtain ⟨n,hn⟩ := hN
  have dk : (3:ℤ)∣k^2 := by
    refine ⟨4*h^3-n^2,?_⟩
    rw [hk,hh,hn] at eq
    nlinarith only [eq]
  obtain ⟨l,hl⟩ := Int.prime_three.dvd_of_dvd_pow dk
  exact ⟨⟨h,hh⟩,⟨n,hn⟩,⟨l,by rw [hk,hl]; ring⟩⟩

theorem triadic_square_depth_four {H N m : ℤ} (eq : 4*H^3-3*N^2=(9*m)^2)
    (hm : ¬ (3:ℤ)∣m) :
    ∃ h n : ℤ, H=3*h ∧ N=3*n ∧ 4*h^3-n^2=3*m^2 ∧
      ¬ (3:ℤ)∣h ∧ ¬ (3:ℤ)∣n := by
  obtain ⟨⟨h,hh⟩,⟨n,hn⟩,_⟩ := triadic_square_depth eq (show (3:ℤ)∣9*m by
    exact dvd_mul_of_dvd_left (by decide) _)
  have r : 4*h^3-n^2=3*m^2 := by rw [hh,hn] at eq; nlinarith only [eq]
  have both : (3:ℤ)∣h ↔ (3:ℤ)∣n := by
    constructor
    · rintro ⟨a,ha⟩
      apply Int.prime_three.dvd_of_dvd_pow (n:=2)
      refine ⟨36*a^3-m^2,?_⟩
      rw [ha] at r
      nlinarith only [r]
    · rintro ⟨b,hb⟩
      apply Int.prime_three.dvd_of_dvd_pow (n:=3)
      apply (Int.prime_three.dvd_mul.mp (show (3:ℤ)∣4*h^3 from ?_)).resolve_left (by decide)
      refine ⟨3*b^2+m^2,?_⟩
      rw [hb] at r
      nlinarith only [r]
  have nh : ¬ (3:ℤ)∣h := by
    intro div
    have dn := both.mp div
    obtain ⟨a,ha⟩ := div
    obtain ⟨b,hb⟩ := dn
    apply hm (Int.prime_three.dvd_of_dvd_pow (n:=2) ?_)
    refine ⟨12*a^3-b^2,?_⟩
    rw [ha,hb] at r
    nlinarith only [r]
  exact ⟨h,n,hh,hn,r,nh,fun div => nh (both.mpr div)⟩

theorem dyadic_good_model (m x y : ℚ) :
    ((8*y+4)^2=(4*x)^3-432*m^2) ↔ y^2+y=x^3+(-27*m^2-1)/4 := by
  constructor <;> intro e
  · linear_combination e/64
  · linear_combination 64*e

theorem dyadic_good_model_after_three (m x y : ℚ) :
    ((8*y+4)^2=(4*x)^3-48*m^2) ↔ y^2+y=x^3+(-3*m^2-1)/4 := by
  constructor <;> intro e
  · linear_combination e/64
  · linear_combination 64*e

theorem exception_double_abscissa :
    (6*(7:ℚ)^2/21)^2-24*7=28 ∧ ¬ (12:ℤ)∣28 := by norm_num

/-- The first index and the two large ranges cannot accommodate four distinct marks. -/
theorem four_indices_impossible (ok : ℕ → Prop) (a b c d : ℕ)
    (ha : ok a) (hb : ok b) (hc : ok c) (hd : ok d) (ab : a<b) (bc : b<c) (cd : c<d)
    (classify : ∀ n, ok n → n=1 ∨ (11≤n ∧ n≤28) ∨ 29≤n)
    (middle : ∀ i j, ok i → ok j → 11 ≤ i → i ≤ 28 → 11 ≤ j → j ≤ 28 → i=j)
    (large : ∀ i j, ok i → ok j → 29 ≤ i → 29 ≤ j → i=j) : False := by
  have A := classify a ha
  rcases classify b hb with b1 | ⟨b2,b3⟩ | b4
  · omega
  · rcases classify c hc with c1 | ⟨c2,c3⟩ | c4
    · omega
    · exact (ne_of_lt bc) (middle b c hb hc b2 b3 c2 c3)
    · exact (ne_of_lt cd) (large c d hc hd c4 (by omega))
  · exact (ne_of_lt bc) (large b c hb hc b4 (by omega))

theorem rank_five_constants :
    (4:ℚ)*(9+2*18*(51/100)^2+(9*8-2*18)*(1/100)^2)<9^2 ∧
    (4:ℚ)*(8+2*14*(51/100)^2+(8*7-2*14)*(1/100)^2)<8^2 ∧
    (4:ℚ)*(7+2*10*(51/100)^2+(7*6-2*10)*(1/100)^2)<7^2 := by norm_num

theorem correlation_constants {L : ℚ} (h : 1000 ≤ L) :
    (4*L+217/100)/2-(499/250)*L < (1/100)*((499/250)*L) ∧
      (6*L+315/100)/2-(499/250)*L < (51/100)*((499/250)*L) := by
  constructor <;> linarith

#print axioms overlaps_not_all_two
#print axioms heron_wild_two
#print axioms heron_wild_three
#print axioms support_parity
#print axioms cube_dyadic
#print axioms cube_triadic
#print axioms scale_one_wild
#print axioms corner_collision
#print axioms square_dual_doubling_exception
#print axioms dual_homogeneous
#print axioms triadic_square_depth
#print axioms triadic_square_depth_four
#print axioms dyadic_good_model
#print axioms dyadic_good_model_after_three
#print axioms exception_double_abscissa
#print axioms four_indices_impossible
#print axioms rank_five_constants
#print axioms correlation_constants

end OMA.SemiMagicCubes.WholeSquareHeronIntegralRank
