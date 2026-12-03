import WholeSquareTwoShiftEffectivity
import WholeSquarePhysicalScale

/-! The effective condition required after selecting one of the six lines. -/
namespace OMA.SemiMagicCubes.WholeSquareAdaptiveLineRadical

open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareTwoShiftEffectivity WholeSquarePhysicalScale WholeSquareArrangementCross

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos

theorem radical_supported {n : ℕ} (hn : n≠0) : Supported (radical n) n := by
  intro p hp h
  exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,h,hn⟩)

theorem radical_dvd (n : ℕ) : radical n ∣ n := Nat.prod_primeFactors_dvd n

/-- The selected line uses its entire integer content. -/
def rowLine {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) : Line g := by
  have dv (j : I) : rowScale g i ∣ row g i j := by
    unfold rowScale lineContent
    fin_cases j
    · exact Nat.gcd_dvd_left ..
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
  have dp : 0 < rowScale g i := Nat.pos_of_dvd_of_pos (dv 0)
    (Int.natAbs_pos.mpr (hg.2.1 i 0).ne')
  refine ⟨i,rowScale g i,fun j => (rowRoot g i j:ℤ),by exact_mod_cast dp,?_⟩
  intro j
  have h : rowScale g i * rowRoot g i j = (g i j).natAbs := Nat.mul_div_cancel' (dv j)
  have e := congrArg (fun n : ℕ => (n:ℤ)) h
  rw [Int.natAbs_of_nonneg (hg.2.1 i j).le] at e
  simpa only [Nat.cast_mul] using e.symm

def height {g : Grid ℤ} (L : Line g) : ℕ := (L.a 2).toNat

def score {g : Grid ℤ} (L : Line g) : ℕ :=
  exponent (height L) (radical L.d.natAbs)

private theorem height_ge_three {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    3 ≤ L.a 2 := by
  have pos := hg.2.1 L.r 0
  rw [L.eq] at pos
  have a : 0<L.a 0 := pos_of_mul_pos_right pos L.pos.le
  have b := hg.2.2.1 L.r (by decide : (0:I)<1)
  have c := hg.2.2.1 L.r (by decide : (1:I)<2)
  rw [L.eq,L.eq] at b c
  have h := (mul_lt_mul_iff_right₀ L.pos).mp b
  have k := (mul_lt_mul_iff_right₀ L.pos).mp c
  omega

private theorem height_cast {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    (height L:ℤ)=L.a 2 :=
  Int.toNat_of_nonneg ((by decide : (0:ℤ)≤3).trans (height_ge_three hg L))

private theorem height_pos {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    0 < height L := by
  have h := height_ge_three hg L
  rw [←height_cast hg L] at h
  exact_mod_cast (show (0:ℤ)<height L by omega)

theorem exponent_floor (X Q : ℕ) :
    Q^243*X^11664 ≤ exponent X Q := by
  let s := Q.primeFactors.card+1
  have p : 0 < (18*s)^(10206*s) := pow_pos (by dsimp [s]; omega) _
  change _ ≤ (18*s)^(10206*s)*Q^243*X^11664
  rw [mul_assoc]
  exact Nat.le_mul_of_pos_left _ p

private theorem basic_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) :
    (g 2 2)^2 < (L.d*(height L:ℤ))^3 := by
  have e := height_of_overlap_and_difference hg prim L
  dsimp only at e
  rw [←(scale_cube hg prim L).2] at e
  rw [mul_pow,height_cast hg L,mul_comm (L.d^3)]
  exact e

theorem radical_height (BEG : BEGDenominator) {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) :
    g 2 2 < (height L:ℤ)^2*(3:ℤ)^score L := by
  have X : 3≤height L := by
    have h := height_ge_three hg L
    rw [←height_cast hg L] at h
    exact_mod_cast h
  exact height_of_fixed_support BEG hg prim L X (radical_pos _)
    (height_cast hg L).ge (radical_supported (Int.natAbs_pos.mpr L.pos.ne').ne')

private theorem le_three_pow (n : ℕ) : n ≤ 3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0 < (3:ℕ)^n := pow_pos (by decide) _
    rw [pow_succ]
    omega

private theorem square_under_score {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    (height L)^2 ≤ 3^score L := by
  have xp := height_pos hg L
  have q : 0 < radical L.d.natAbs ^ 243 := pow_pos (radical_pos _) _
  have f : (height L)^2 ≤ score L := calc
    _ ≤ (height L)^11664 := Nat.pow_le_pow_right xp (by decide)
    _ ≤ radical L.d.natAbs^243*(height L)^11664 := Nat.le_mul_of_pos_left _ q
    _ ≤ _ := exponent_floor (height L) (radical L.d.natAbs)
  exact (le_three_pow _).trans (Nat.pow_le_pow_right (by decide) f)

theorem cutoff_on_line (BEG : BEGDenominator) {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) {C : ℤ}
    (cap : (3:ℤ)^(4*score L) ≤ C*g 2 2) : g 2 2 < C := by
  have e : (height L:ℤ)^2 ≤ (3:ℤ)^score L := by exact_mod_cast square_under_score hg L
  have f := (radical_height BEG hg prim L).trans_le
    (mul_le_mul_of_nonneg_right e (pow_nonneg (by decide : (0:ℤ)≤3) _))
  have gpos := hg.2.1 2 2
  have t := pow_lt_pow_left₀ f gpos.le (by decide : (2:ℕ)≠0)
  rw [←pow_add,←pow_mul,show (score L+score L)*2=4*score L by omega] at t
  exact lt_of_mul_lt_mul_right (by simpa only [pow_two] using t.trans_le cap) gpos.le

theorem cutoff_on_actual_budget (BEG : BEGDenominator) {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) {C : ℤ}
    (cap : (height L:ℤ)^4 * (3:ℤ)^(2*score L) ≤ C*g 2 2) : g 2 2 < C := by
  have zp := hg.2.1 2 2
  have t := pow_lt_pow_left₀ (radical_height BEG hg prim L) zp.le (by decide : (2:ℕ)≠0)
  rw [mul_pow,←pow_mul,←pow_mul,show 2*2=4 by decide,Nat.mul_comm (score L) 2] at t
  exact lt_of_mul_lt_mul_right (by simpa only [pow_two] using t.trans_le cap) zp.le

/-- The chosen support, line and orientation may vary with the grid.
Only the constant in the single budget comparison must be uniform. -/
theorem adaptive_cutoff (BEG : BEGDenominator) {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) {C : ℤ}
    (cap : (∃ i : I, (3:ℤ)^(4*score (rowLine hg i)) ≤ C*g 2 2) ∨
      ∃ j : I, (3:ℤ)^(4*score (rowLine (AxialSearch.transpose_grid hg) j)) ≤ C*g 2 2) :
    g 2 2 < C := by
  rcases cap with ⟨i,hi⟩|⟨j,hj⟩
  · exact cutoff_on_line BEG hg prim _ hi
  · exact cutoff_on_line BEG (AxialSearch.transpose_grid hg)
      (fun p hp all => prim p hp (fun i j => all j i)) _ hj

theorem column_content_le_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : colScale g j ≤ height (rowLine hg i) := by
  let L := rowLine hg i
  have pos := hg.2.1 i j
  change 0<g L.r j at pos
  rw [L.eq] at pos
  have ap : 0 < L.a j := pos_of_mul_pos_right pos L.pos.le
  have rp : 0 < rowRoot g i j := by
    change (0:ℤ)<(rowRoot g i j:ℤ) at ap
    exact_mod_cast ap
  have dv : colScale g j ∣ rowRoot g i j := by
    rw [(cell_reconstruction hg prim i j).2.1]
    exact dvd_mul_right _ _
  have a : L.a j ≤ L.a 2 := by
    have h : g L.r j ≤ g L.r 2 := (hg.2.2.1 L.r).monotone (Fin.le_last j)
    rw [L.eq,L.eq] at h
    exact (mul_le_mul_iff_right₀ L.pos).mp h
  have b : (rowRoot g i j:ℤ) ≤ (height L:ℤ) := by rw [height_cast hg L]; exact a
  exact (Nat.le_of_dvd rp dv).trans (by exact_mod_cast b)

/-- Every line on one orientation has content at most its own normalized
height. In particular its radical is at most that height. -/
theorem small_content_orientation {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (∀ i, rowScale g i ≤ height (rowLine hg i)) ∨
      ∀ j, colScale g j ≤ height (rowLine (AxialSearch.transpose_grid hg) j) := by
  by_cases h : ∀ i : I, ∃ j : I, rowScale g i ≤ colScale g j
  · left
    intro i
    obtain ⟨j,hj⟩ := h i
    exact hj.trans (column_content_le_height hg prim i j)
  · right
    push Not at h
    obtain ⟨i,hi⟩ := h
    intro j
    exact (hi j).le.trans (column_content_le_height (AxialSearch.transpose_grid hg)
      (fun p hp all => prim p hp (fun i j => all j i)) j i)

private theorem cross_gcd_pos {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    0 < crossGcd g i j := by
  have fac := cell_factors hg prim i j
  have nz : 0 < (g i j).natAbs := Int.natAbs_pos.mpr (hg.2.1 i j).ne'
  by_contra! h
  have z : crossGcd g i j=0 := by omega
  rw [fac,z,mul_zero] at nz
  omega

theorem crossing_le {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    (rowLine hg i).d * (rowLine (AxialSearch.transpose_grid hg) j).d ≤ g 2 2 := by
  change (rowScale g i:ℤ)*(colScale g j:ℤ) ≤ g 2 2
  have e : rowScale g i*colScale g j ≤ (g i j).natAbs := by
    rw [cell_factors hg prim i j]
    exact Nat.le_mul_of_pos_right _ (cross_gcd_pos hg prim i j)
  have f : (rowScale g i:ℤ)*(colScale g j:ℤ) ≤ (g i j).natAbs := by exact_mod_cast e
  rw [Int.natAbs_of_nonneg (hg.2.1 i j).le] at f
  exact f.trans (((hg.2.2.1 i).monotone (Fin.le_last j)).trans
    ((hg.2.2.2.1 2).monotone (Fin.le_last i)))

/-- Small normalized heights are confined to one orientation. -/
theorem transverse_floor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    g 2 2 ≤ (height (rowLine hg i):ℤ)*height (rowLine (AxialSearch.transpose_grid hg) j) := by
  have h : (g 2 2).natAbs ≤ rowHeight g i * colHeight g j :=
    (Nat.le_mul_of_pos_right _ (cross_gcd_pos hg prim i j)).trans (crossed_height hg prim i j)
  have a : height (rowLine hg i)=rowHeight g i := Int.toNat_natCast _
  have b : height (rowLine (AxialSearch.transpose_grid hg) j)=colHeight g j := Int.toNat_natCast _
  rw [a,b]
  have e : ((g 2 2).natAbs:ℤ) ≤ (rowHeight g i:ℤ)*colHeight g j := by exact_mod_cast h
  rwa [Int.natAbs_of_nonneg (hg.2.1 2 2).le] at e

/-- Selecting a line with content at most the square root of the height
forces the BEG exponent to be much larger than the needed logarithmic scale. -/
theorem shallow_content_exponent {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) (shallow : L.d^2 ≤ g 2 2) :
    (g 2 2)^1944 < (score L:ℤ) := by
  let Z := g 2 2
  let X : ℤ := height L
  have zp : 0<Z := hg.2.1 2 2
  have xp : 0<X := by
    change (0:ℤ)<(height L:ℤ)
    exact_mod_cast height_pos hg L
  have q : (1:ℤ)≤(radical L.d.natAbs:ℤ)^243 := by
    exact_mod_cast Nat.succ_le_of_lt (pow_pos (radical_pos L.d.natAbs) 243)
  have debt := basic_height hg prim L
  change Z^2 < (L.d*X)^3 at debt
  have h : Z < X^6 := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 3)
    calc
      Z*Z^3 = (Z^2)^2 := by ring
      _ < ((L.d*X)^3)^2 := pow_lt_pow_left₀ debt (sq_nonneg Z) (by decide : (2:ℕ)≠0)
      _ = X^6*(L.d^2)^3 := by ring
      _ ≤ X^6*Z^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg L.d) shallow 3) (pow_nonneg xp.le 6)
  have b : X^11664 ≤ (score L:ℤ) := by
    calc
      X^11664 ≤ (radical L.d.natAbs:ℤ)^243*X^11664 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right q (pow_nonneg xp.le 11664)
      _ ≤ _ := by
        change (radical L.d.natAbs:ℤ)^243*(height L:ℤ)^11664 ≤
          (exponent (height L) (radical L.d.natAbs):ℤ)
        exact_mod_cast exponent_floor (height L) (radical L.d.natAbs)
  have out := pow_lt_pow_left₀ h zp.le (by decide : (1944:ℕ)≠0)
  rw [←pow_mul,show 6*1944=11664 by decide] at out
  exact out.trans_le b

theorem content_le_primitive_height_exponent {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) (small : L.d ≤ (height L:ℤ)) :
    (g 2 2)^1944 < (score L:ℤ) := by
  apply shallow_content_exponent hg prim L
  calc
    L.d^2 = L.d*L.d := by rw [pow_two]
    _ ≤ L.d*(height L:ℤ) := mul_le_mul_of_nonneg_left small L.pos.le
    _ = g L.r 2 := by rw [height_cast hg L, ←L.eq]
    _ ≤ g 2 2 := (hg.2.2.2.1 2).monotone (Fin.le_last L.r)

/-- If the content is at most a fixed power of its radical, the BEG
exponent is at least a positive power of the physical height. -/
theorem bounded_depth_exponent {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) {k : ℕ} (kp : 0<k)
    (depth : L.d≤(radical L.d.natAbs:ℤ)^k) :
    (g 2 2)^162 < (score L:ℤ)^k := by
  let Z := g 2 2
  let X : ℤ := height L
  let Q : ℤ := radical L.d.natAbs
  have zp : 0<Z := hg.2.1 2 2
  have xp : 0<X := by
    change (0:ℤ)<(height L:ℤ)
    exact_mod_cast height_pos hg L
  have x1 : 1≤X := by omega
  have qp : 0<Q := by
    change (0:ℤ)<(radical L.d.natAbs:ℤ)
    exact_mod_cast radical_pos L.d.natAbs
  have debt := basic_height hg prim L
  change Z^2 < (L.d*X)^3 at debt
  have xd : L.d*X ≤ (X*Q)^k := calc
    _ ≤ Q^k*X := mul_le_mul_of_nonneg_right depth xp.le
    _ ≤ Q^k*X^k := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ x1 kp) (pow_nonneg qp.le _)
    _ = _ := by rw [←mul_pow,mul_comm]
  have base : Z^2 < (X*Q)^(3*k) := by
    rw [Nat.mul_comm 3 k, pow_mul]
    exact debt.trans_le (pow_le_pow_left₀ (mul_nonneg L.pos.le xp.le) xd 3)
  have b : (X*Q)^243 ≤ (score L:ℤ) := calc
    _ = Q^243*X^243 := by rw [mul_pow,mul_comm]
    _ ≤ Q^243*X^11664 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ x1 (by decide)) (pow_nonneg qp.le 243)
    _ ≤ _ := by
      change (radical L.d.natAbs:ℤ)^243*(height L:ℤ)^11664 ≤
        (exponent (height L) (radical L.d.natAbs):ℤ)
      exact_mod_cast exponent_floor (height L) (radical L.d.natAbs)
  have p := pow_lt_pow_left₀ base (sq_nonneg Z) (by decide : (81:ℕ)≠0)
  rw [←pow_mul,←pow_mul,show 2*81=162 by decide,
    show (3*k)*81=243*k by omega] at p
  exact p.trans_le (by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (mul_nonneg xp.le qp.le) _) b k)

/-- Exact line contents and coprimality alone permit six unrelated
prime supports. The product table is a control for those identities. -/
theorem product_contents (u v : I → ℕ) (hu : lineContent u=1) (hv : lineContent v=1) :
    (∀ i, lineContent (fun j => u i*v j)=u i) ∧
    ∀ j, lineContent (fun i => u i*v j)=v j := by
  constructor
  · intro i
    unfold lineContent at hv ⊢
    simp only [Nat.gcd_mul_left,hv,mul_one]
  · intro j
    unfold lineContent at hu ⊢
    simp only [Nat.gcd_mul_right,hu,one_mul]

/-- For the fixed-corner perimeter, the centre value forces any
middle-line cube content to be supported on the fixed opposite span. -/
theorem middle_content {D H K M d W : ℤ}
    (gap : K^3-H^3=W*D^3)
    (cover : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → (p:ℤ)∣H → ¬ (p:ℤ)∣M)
    (first : d^3∣H^3) (last : d^3∣K^3) (centre : d^3∣H^3+M^3-D^3) :
    d^3∣W := by
  have dp : d∣H := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp first
  have co : IsCoprime d D := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    have a : (p:ℤ)∣d := Int.natCast_dvd.mpr pa
    have b : (p:ℤ)∣D := Int.natCast_dvd.mpr pb
    have hh := a.trans dp
    have pd := pow_dvd_pow_of_dvd a 3
    have c3 : (p:ℤ)^3∣M^3 := by
      rw [show M^3=(H^3+M^3-D^3)-H^3+D^3 by ring]
      exact dvd_add (dvd_sub (pd.trans centre) (pd.trans first)) (pow_dvd_pow_of_dvd b 3)
    exact cover p hp b hh ((Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp c3)
  have dv := dvd_sub last first
  rw [gap] at dv
  exact (co.pow_left (m:=3)).pow_right.dvd_of_dvd_mul_right dv

/-- Local cube realization of a sum of two cubes with unequal valuations. -/
theorem dominated_cubes {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (bn : b≠0)
    (lt : ‖b‖<‖a‖) : ∃ c : ℚ_[p], c^3=a^3+b^3 ∧ ‖c‖=‖a‖ := by
  have bp := norm_pos_iff.mpr bn
  have h : 1<‖a/b‖ := by
    rw [norm_div]
    exact (lt_div_iff₀ bp).mpr (by rwa [one_mul])
  obtain ⟨u,_,e⟩ := local_both_shifts (p:=p) (fun _ => 1) 0 h
  have root := (e 0).1
  change (u 0)^3=1^3+(a/b)^3 at root
  have nm := (e 0).2.2.2.1
  refine ⟨u 0*b,?_,?_⟩
  · rw [mul_pow,root,div_pow,one_pow,add_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 3 bn),add_comm]
  · rw [norm_mul,nm,norm_div,div_mul_cancel₀ _ bp.ne']

#print axioms radical_supported
#print axioms rowLine
#print axioms exponent_floor
#print axioms radical_height
#print axioms cutoff_on_line
#print axioms cutoff_on_actual_budget
#print axioms adaptive_cutoff
#print axioms column_content_le_height
#print axioms small_content_orientation
#print axioms crossing_le
#print axioms transverse_floor
#print axioms shallow_content_exponent
#print axioms content_le_primitive_height_exponent
#print axioms bounded_depth_exponent
#print axioms product_contents
#print axioms middle_content
#print axioms dominated_cubes
end OMA.SemiMagicCubes.WholeSquareAdaptiveLineRadical
