import WholeSquareMatchedCommonStep

/-! Prime depths of the two outer cube spans against the normalized
ordinary width of a full grid. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedWidthDigits

open ResearchClaims WholeSquareMatchedCommonSupport

def cornerNorm (g : Grid ℤ) : ℤ :=
  (g 2 2)^2+g 2 2*g 0 0+(g 0 0)^2

/-- Adjacent cube gaps after dividing by a common ordinary root step. -/
structure ScaledGaps (g : Grid ℤ) (D : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  ha : (g 0 1)^3-(g 0 0)^3=D*a
  hb : (g 0 2)^3-(g 0 1)^3=D*b
  hc : (g 1 0)^3-(g 0 0)^3=D*c
  he : (g 2 0)^3-(g 1 0)^3=D*e

def H {g : Grid ℤ} {D : ℤ} (s : ScaledGaps g D) := s.a+s.b
def V {g : Grid ℤ} {D : ℤ} (s : ScaledGaps g D) := s.c+s.e

theorem scaled_exists {g : Grid ℤ} {D : ℤ}
    (common : ∀ i j, D ∣ g i j-g 0 0) : Nonempty (ScaledGaps g D) := by
  have d (r s t u : Fin 3) : D ∣ (g r s)^3-(g t u)^3 := by
    rw [show (g r s)^3-(g t u)^3=(g r s-g t u)*
      ((g r s)^2+g r s*g t u+(g t u)^2) by ring]
    exact dvd_mul_of_dvd_left
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub (common r s) (common t u)) _
  obtain ⟨a,ha⟩ := d 0 1 0 0
  obtain ⟨b,hb⟩ := d 0 2 0 1
  obtain ⟨c,hc⟩ := d 1 0 0 0
  obtain ⟨e,he⟩ := d 2 0 1 0
  exact ⟨⟨a,b,c,e,ha,hb,hc,he⟩⟩

theorem width_sum {g : Grid ℤ} (hg : SortedRootGrid g) {D N : ℤ}
    (dn : D≠0) (width : g 2 2-g 0 0=D*N) (s : ScaledGaps g D) :
    H s+V s=N*cornerNorm g := by
  apply mul_left_cancel₀ dn
  have bridge := AxialSearch.rectangle hg 0 2 0 2
  unfold H V cornerNorm
  linear_combination -bridge-s.ha-s.hb-s.hc-s.he+
    ((g 2 2)^2+g 2 2*g 0 0+(g 0 0)^2)*width

private theorem sum_val_or_min {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (an : a≠0) (bn : b≠0) (sn : a+b≠0) :
    min (padicValInt p a) (padicValInt p b)≤padicValInt p (a+b) ∧
      (padicValInt p a≠padicValInt p b →
       padicValInt p (a+b)=min (padicValInt p a) (padicValInt p b)) := by
  have nz : (a:ℚ)+(b:ℚ)≠0 := by exact_mod_cast sn
  have low := padicValRat.min_le_padicValRat_add (p:=p) nz
  have el (h : padicValInt p a≠padicValInt p b) :=
    padicValRat.add_eq_min (p:=p) nz (by exact_mod_cast an : (a:ℚ)≠0)
      (by exact_mod_cast bn : (b:ℚ)≠0) (by
        rw [padicValRat.of_int,padicValRat.of_int]
        exact_mod_cast h)
  constructor
  · have l : (min (padicValInt p a) (padicValInt p b) : ℤ)≤
        (padicValInt p (a+b):ℤ) := by
      simpa only [←Int.cast_add,padicValRat.of_int,Nat.cast_min] using low
    exact_mod_cast l
  · intro hn
    have e : (padicValInt p (a+b):ℤ)=
        (min (padicValInt p a) (padicValInt p b):ℤ) := by
      simpa only [←Int.cast_add,padicValRat.of_int,Nat.cast_min] using el hn
    exact_mod_cast e

private theorem corner_norm_unit {g : Grid ℤ} {D N : ℤ}
    (width : g 2 2-g 0 0=D*N) {p : ℕ} (dv : (p:ℤ) ∣ N)
    (unit : ¬ (p:ℤ) ∣ 3*(g 0 0)^2) : ¬ (p:ℤ) ∣ cornerNorm g := by
  intro d
  have h : (p:ℤ) ∣ g 2 2-g 0 0 := by rw [width]; exact dvd_mul_of_dvd_right dv _
  have hx : (p:ℤ) ∣ (g 2 2-g 0 0)*(g 2 2+2*g 0 0) := dvd_mul_of_dvd_left h _
  exact unit (by
    rw [show 3*(g 0 0)^2=cornerNorm g-(g 2 2-g 0 0)*(g 2 2+2*g 0 0) by
      unfold cornerNorm
      ring]
    exact dvd_sub d hx)

private theorem depth_switch {p : ℕ} [Fact p.Prime] {a b n : ℤ}
    (an : a≠0) (bn : b≠0) (sn : a+b≠0)
    (eq : padicValInt p (a+b)=padicValInt p n) :
    min (padicValInt p a) (padicValInt p b)≤padicValInt p n ∧
    (padicValInt p a≠padicValInt p b →
      padicValInt p n=min (padicValInt p a) (padicValInt p b)) := by
  obtain ⟨lo,ne⟩ := sum_val_or_min (p:=p) an bn sn
  rw [eq] at lo ne
  exact ⟨lo,ne⟩

private theorem axis_digit {p : ℕ} [fp : Fact p.Prime] {X D a b : ℤ}
    (dn : D≠0) (an : a≠0) (bn : b≠0) (sn : a+b≠0)
    (eq : X=D^3*(a*b*(a+b))) (ua : ¬ (p:ℤ) ∣ a)
    (pos : 0<padicValInt p (a+b)) :
    padicValInt p X%3=padicValInt p (a+b)%3 := by
  have s : (p:ℤ) ∣ a+b :=
    (dvd_pow_self _ pos.ne').trans (padicValInt_dvd (a+b))
  have nb : ¬ (p:ℤ) ∣ b := by
    intro db
    exact ua (by simpa only [add_sub_cancel_right] using dvd_sub s db)
  rw [eq,padicValInt.mul (pow_ne_zero _ dn) (mul_ne_zero (mul_ne_zero an bn) sn),
    WholeSquareBlackboard.padicValInt_pow dn,padicValInt.mul (mul_ne_zero an bn) sn,
    padicValInt.mul an bn,padicValInt.eq_zero_of_not_dvd ua,padicValInt.eq_zero_of_not_dvd nb]
  omega

/-- Below the width depth the other outer span has the same depth.
Above it the other span has exactly the width depth. The cube content
removed on division by D does not change the conductor digits. -/
theorem width_digits {g : Grid ℤ} (hg : SortedRootGrid g) {D N : ℤ}
    (dp : 0<D) (nn : N≠0) (width : g 2 2-g 0 0=D*N) (s : ScaledGaps g D)
    {p : ℕ} [Fact p.Prime] (vpN : 0<padicValInt p N)
    (unit : ¬ (p:ℤ) ∣ 3*(g 0 0)^2) (ua : ¬ (p:ℤ) ∣ s.a) (uc : ¬ (p:ℤ) ∣ s.c)
    (hc : 0<padicValInt p (H s)) :
    let k := padicValInt p (H s)
    let n := padicValInt p N
    let l := padicValInt p (V s)
    padicValInt p (horizontal g)%3=k%3 ∧
      padicValInt p (vertical g)%3=l%3 ∧ 0<l ∧ min k l≤n ∧
      (k<n → l=k) ∧ (n<k → l=n) := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ap : 0<s.a := pos_of_mul_pos_right (show 0<D*s.a by
    rw [←s.ha]
    exact sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))) dp.le
  have bp : 0<s.b := pos_of_mul_pos_right (show 0<D*s.b by
    rw [←s.hb]
    exact sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (1:Fin 3)<2)))) dp.le
  have cp : 0<s.c := pos_of_mul_pos_right (show 0<D*s.c by
    rw [←s.hc]
    exact sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))) dp.le
  have ep : 0<s.e := pos_of_mul_pos_right (show 0<D*s.e by
    rw [←s.he]
    exact sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2)))) dp.le
  have hp : 0<H s := add_pos ap bp
  have vp : 0<V s := add_pos cp ep
  have en : (p:ℤ) ∣ N := (dvd_pow_self _ vpN.ne').trans (padicValInt_dvd N)
  have qu := corner_norm_unit width en unit
  have qn : cornerNorm g≠0 := by
    intro h
    apply qu
    rw [h]
    exact dvd_zero _
  have switch := depth_switch (p:=p) hp.ne' vp.ne' (add_pos hp vp).ne' (n:=N) (by
    rw [width_sum hg dp.ne' width s,padicValInt.mul nn qn,padicValInt.eq_zero_of_not_dvd qu,add_zero])
  have heq : horizontal g=D^3*(s.a*s.b*(H s)) := by
    unfold horizontal axisProduct H
    rw [show (g 0 2)^3-(g 0 0)^3=D*(s.a+s.b) by linear_combination s.ha+s.hb]
    rw [s.ha,s.hb]
    ring
  have veq : vertical g=D^3*(s.c*s.e*(V s)) := by
    unfold vertical axisProduct V
    rw [show (g 2 0)^3-(g 0 0)^3=D*(s.c+s.e) by linear_combination s.hc+s.he]
    rw [s.hc,s.he]
    ring
  have lc : 0<padicValInt p (V s) := by
    by_contra! h
    have e := switch.2 (by omega)
    omega
  have hd := axis_digit (p:=p) dp.ne' ap.ne' bp.ne' hp.ne' heq ua hc
  have vd := axis_digit (p:=p) dp.ne' cp.ne' ep.ne' vp.ne' veq uc lc
  refine ⟨hd,vd,lc,switch.1,?_,?_⟩
  · intro lt
    by_contra h
    have e := switch.2 (Ne.symm h)
    omega
  · intro lt
    have e := switch.2 (by have b := switch.1; omega)
    omega

/-- A simple width prime that collides on the outer axes, with unit
adjacent gaps, is necessarily a digit-one prime on at least one axis. -/
theorem simple_width_digit {g : Grid ℤ} (hg : SortedRootGrid g) {D N : ℤ}
    (dp : 0<D) (nn : N≠0) (width : g 2 2-g 0 0=D*N) (s : ScaledGaps g D)
    {p : ℕ} [Fact p.Prime] (vpN : padicValInt p N=1)
    (unit : ¬ (p:ℤ) ∣ 3*(g 0 0)^2) (ua : ¬ (p:ℤ) ∣ s.a) (uc : ¬ (p:ℤ) ∣ s.c)
    (hc : 0<padicValInt p (H s)) :
    padicValInt p (horizontal g)%3=1 ∨ padicValInt p (vertical g)%3=1 := by
  obtain ⟨hd,vd,lc,bound,_,_⟩ := width_digits hg dp nn width s (by omega) unit ua uc hc
  omega

/-- At inert primes outside the pivot, simultaneous outer collisions
must use a prime dividing the normalized width. -/
theorem outer_inert_dvd_width {g : Grid ℤ} (hg : SortedRootGrid g) {D N : ℤ}
    (dn : D≠0) (width : g 2 2-g 0 0=D*N) (s : ScaledGaps g D)
    {p : ℕ} [fp : Fact p.Prime] (inert : p%3=2) (un : ¬ (p:ℤ) ∣ g 0 0)
    (h : (p:ℤ) ∣ H s) (v : (p:ℤ) ∣ V s) : (p:ℤ) ∣ N := by
  have d := dvd_add h v
  rw [width_sum hg dn width s] at d
  exact ((Nat.prime_iff_prime_int.mp fp.out).dvd_mul.mp d).resolve_right
    (fun q => un (NonunitGapDeterminant.inert_form_dvd inert q).2)

#print axioms scaled_exists
#print axioms width_sum
#print axioms width_digits
#print axioms simple_width_digit
#print axioms outer_inert_dvd_width

end OMA.SemiMagicCubes.WholeSquareMatchedWidthDigits
