import WholeSquareIntegralTwistEight

/-! The exact integer that remains to be a cube after all four incident
cubical scales are applied to an unmarked corner. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwistNinth

open ResearchClaims WholeSquareBiaxialDescent WholeSquareEightGapContent WholeSquareIntegralTwistContent

def join (f : Fin 4 → ℕ) := Nat.lcm (Nat.lcm (f 0) (f 1)) (Nat.lcm (f 2) (f 3))

private theorem distrib {a b n : ℕ} (a0 : 0<a) (b0 : 0<b) (n0 : 0<n) :
    Nat.gcd (Nat.lcm a b) n=Nat.lcm (Nat.gcd a n) (Nat.gcd b n) := by
  have ab := Nat.lcm_ne_zero a0.ne' b0.ne'
  have gn := Nat.gcd_ne_zero_right (m:=Nat.lcm a b) n0.ne'
  have an := Nat.gcd_ne_zero_right (m:=a) n0.ne'
  have bn := Nat.gcd_ne_zero_right (m:=b) n0.ne'
  apply Nat.factorization_inj gn (Nat.lcm_ne_zero an bn)
  ext p
  rw [Nat.factorization_gcd ab n0.ne',Nat.factorization_lcm a0.ne' b0.ne',
    Nat.factorization_lcm an bn,Nat.factorization_gcd a0.ne' n0.ne',Nat.factorization_gcd b0.ne' n0.ne']
  change min (max _ _) _ = max (min _ _) (min _ _)
  omega

private theorem edge {m a n : ℕ} (congr : (m:ℤ)^3 ∣ (n:ℤ)-(a:ℤ)^3) :
    Nat.gcd (m^3) n=(Nat.gcd m a)^3 := by
  rw [←Nat.pow_gcd_pow]
  have changeRight {t : ℕ} (tm : t ∣ m^3) : t ∣ n ↔ t ∣ a^3 := by
    have e := (by exact_mod_cast tm : (t:ℤ) ∣ (m:ℤ)^3).trans congr
    constructor
    · intro tn
      exact_mod_cast (show (t:ℤ)∣(a:ℤ)^3 by
        simpa using dvd_sub (by exact_mod_cast tn : (t:ℤ)∣n) e)
    · intro ta
      exact_mod_cast (show (t:ℤ)∣(n:ℤ) by
        simpa using dvd_add e (by exact_mod_cast ta : (t:ℤ)∣(a:ℤ)^3))
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((changeRight (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((changeRight (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

theorem common_cube_part {m a : Fin 4 → ℕ} {n : ℕ} (mp : ∀ i, 0 < m i) (np : 0<n)
    (congr : ∀ i, (m i:ℤ)^3 ∣ (n:ℤ)-(a i:ℤ)^3) :
    Nat.gcd ((join m)^3) n=(join (fun i => Nat.gcd (m i) (a i)))^3 := by
  have p (i) := pow_pos (mp i) 3
  unfold join
  simp only [←Nat.pow_lcm_pow]
  rw [distrib (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (p 0).ne' (p 1).ne'))
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (p 2).ne' (p 3).ne')) np,
    distrib (p 0) (p 1) np,distrib (p 2) (p 3) np]
  rw [edge (congr 0),edge (congr 1),edge (congr 2),edge (congr 3)]

/-- Scaling out the cube forced jointly by the four incident models produces
a positive residual coprime to the remaining joint scale. -/
theorem residual {m a : Fin 4 → ℕ} {n : ℕ} (mp : ∀ i, 0 < m i) (np : 0<n)
    (congr : ∀ i, (m i:ℤ)^3 ∣ (n:ℤ)-(a i:ℤ)^3) :
    let H := join (fun i => Nat.gcd (m i) (a i))
    ∃ R q : ℕ, n=H^3*R ∧ join m=H*q ∧ R.Coprime q ∧
      ((∃ z : ℕ, n=z^3) ↔ ∃ z : ℕ, R=z^3) := by
  let H := join (fun i => Nat.gcd (m i) (a i))
  have g : Nat.gcd ((join m)^3) n=H^3 := common_cube_part mp np congr
  have gcdp : 0<Nat.gcd ((join m)^3) n := Nat.gcd_pos_of_pos_right _ np
  have hp : H≠0 := by intro z; rw [g,z] at gcdp; norm_num at gcdp
  obtain ⟨R,hR⟩ := (show H^3 ∣ n by rw [←g]; exact Nat.gcd_dvd_right _ _)
  have div : H^3 ∣ (join m)^3 := by rw [←g]; exact Nat.gcd_dvd_left _ _
  obtain ⟨q,hq⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=3) (by decide)).mp div
  have cop : Nat.gcd (q^3) R=1 := by
    rw [hq,mul_pow,hR,Nat.gcd_mul_left] at g
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hp) 3)
    simpa using g
  refine ⟨R,q,hR,hq,(show Nat.Coprime (q^3) R from cop).coprime_dvd_left (dvd_pow_self _ (by decide : 3≠0)) |>.symm,?_⟩
  constructor
  · rintro ⟨z,hz⟩
    have dz : H^3∣z^3 := hz ▸ hR ▸ dvd_mul_right _ _
    obtain ⟨t,ht⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=3) (by decide)).mp dz
    refine ⟨t,Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hp) 3) ?_⟩
    rw [←hR,hz,ht,mul_pow]
  · rintro ⟨z,hz⟩
    exact ⟨H*z,by rw [hR,hz,mul_pow]⟩

private theorem join_dvd {f : Fin 4 → ℕ} {u : ℕ} : join f∣u ↔ ∀ i, f i∣u := by
  simp only [join,Nat.lcm_dvd_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ i
    fin_cases i <;> assumption
  · intro h; exact ⟨⟨h 0,h 1⟩,h 2,h 3⟩

/-- The remaining scale is exactly the lcm of all four predicted missing
coordinate denominators, measured from their known partners. -/
theorem neighbor_denominators {m a : Fin 4 → ℕ} {n R q : ℕ} (mp : ∀ i, 0 < m i) (np : 0<n)
    (congr : ∀ i, (m i:ℤ)^3 ∣ (n:ℤ)-(a i:ℤ)^3)
    (value : n=(join (fun i => Nat.gcd (m i) (a i)))^3*R)
    (scale : join m=join (fun i => Nat.gcd (m i) (a i))*q) :
    q=join (fun i => ((a i:ℚ)/m i).den) := by
  let h i := Nat.gcd (m i) (a i)
  let H := join h
  let den i := ((a i:ℚ)/m i).den
  have H0 : 0<H := by
    change n=H^3*R at value
    by_contra! no
    rw [show H=0 by omega] at value
    simp at value
    omega
  have md (i) : m i∣join m := join_dvd.mp (dvd_refl _) i
  have hd (i) : h i∣H := join_dvd.mp (dvd_refl H) i
  have frac (i) : den i=m i/h i := by
    change ((a i:ℚ)/(m i:ℚ)).den=_
    rw [←Int.cast_natCast (a i),←Int.cast_natCast (m i),←Rat.divInt_eq_div,Rat.den_divInt]
    simp [(mp i).ne',h,Int.gcd]
  have fk (i) : h i*den i=m i := by rw [frac,mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  apply Nat.dvd_antisymm
  · have all : join m ∣ H*join den := join_dvd.mpr fun i =>
      (fk i) ▸ mul_dvd_mul (hd i) (join_dvd.mp (dvd_refl (join den)) i)
    rw [scale] at all
    exact (Nat.mul_dvd_mul_iff_left H0).mp all
  · apply join_dvd.mpr
    intro i
    have nd : (m i)^3 ∣ q^3*n := by
      have e : q^3*n=(join m)^3*R := by rw [value,scale]; ring
      rw [e]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (md i) 3) _
    have c := (congr i).mul_left ((q:ℤ)^3)
    have div : ((m i:ℤ)^3) ∣ ((q:ℤ)*(a i:ℤ))^3 := by
      have e : ((q:ℤ)*(a i:ℤ))^3=q^3*(n:ℤ)-(q:ℤ)^3*((n:ℤ)-(a i:ℤ)^3) := by ring
      rw [e]; exact dvd_sub (by exact_mod_cast nd) c
    have dv : m i ∣ q*a i := by
      exact_mod_cast (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=3) (by decide)).mp div
    have qp : q≠0 := by
      intro z
      have zero := scale
      rw [z,mul_zero] at zero
      have az : join m≠0 := by
        unfold join
        exact Nat.lcm_ne_zero (Nat.lcm_ne_zero (mp 0).ne' (mp 1).ne') (Nat.lcm_ne_zero (mp 2).ne' (mp 3).ne')
      exact az zero
    obtain ⟨z,hz⟩ := dv
    have eq : (a i:ℚ)/m i=(z:ℚ)/q := by
      apply (div_eq_div_iff (by exact_mod_cast (mp i).ne') (by exact_mod_cast qp)).mpr
      exact_mod_cast (show a i*q=z*m i by simpa [mul_comm] using hz)
    rw [eq]
    exact_mod_cast (show (((z:ℚ)/q).den:ℤ) ∣ (q:ℤ) by
      simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd (z:ℤ) (q:ℤ))

def axes : Fin 4 → Axis := ![.inr 1,.inr 2,.inl 1,.inl 2]
def known : Fin 4 → Fin 8 := ![4,5,6,7]

theorem corner_residual {y : Fin 8 → ℤ} (hc : Compatible y) (pos : ∀ i, 0<y i)
    (corner : 0<values y 2 2) (M : Model (values y)) :
    let m i := M.m (axes i)
    let H := join (fun i => Nat.gcd (m i) (y (known i)).natAbs)
    ∃ R q : ℕ, (values y 2 2).natAbs=H^3*R ∧ join m=H*q ∧
      q=join (fun i => (((y (known i)).natAbs:ℚ)/m i).den) ∧ R.Coprime q ∧
      ((∃ z : ℕ, (values y 2 2).natAbs=z^3) ↔ ∃ z : ℕ, R=z^3) := by
  let V := values y
  have dif (i) : signed V (axes i)=V 2 2-y (known i)^3 := by
    have miss : V 2 2=y 4^3+y 6^3-y 0^3 := by rw [show V=values y from rfl,values_eq hc]; rfl
    obtain ⟨box,row,col⟩ := hc
    fin_cases i
    · change V 0 2-V 0 0=V 2 2-y 4^3
      rw [miss]; change (y 0^3+y 6^3-y 0^3)-(y 0^3+y 0^3-y 0^3)=_; ring
    · change V 0 2-V 0 1=V 2 2-y 5^3
      have lo : V 0 1=y 1^3 := by rw [show V=values y from rfl,values_eq ⟨box,row,col⟩]; rfl
      have hi : V 0 2=y 6^3 := by rw [show V=values y from rfl,values_eq ⟨box,row,col⟩]; rfl
      rw [miss,lo,hi]; linarith only [row]
    · change V 2 0-V 0 0=V 2 2-y 6^3
      rw [miss]; change (y 4^3+y 0^3-y 0^3)-(y 0^3+y 0^3-y 0^3)=_; ring
    · change V 2 0-V 1 0=V 2 2-y 7^3
      rw [miss]; change (y 4^3+y 0^3-y 0^3)-(y 2^3+y 0^3-y 0^3)=_; linarith only [col]
  have congr (i) : (M.m (axes i):ℤ)^3 ∣ ((values y 2 2).natAbs:ℤ)-((y (known i)).natAbs:ℤ)^3 := by
    rw [Int.natAbs_of_nonneg corner.le,Int.natAbs_of_nonneg (pos (known i)).le,←dif i]
    have d : (M.m (axes i))^3 ∣ (signed V (axes i)).natAbs :=
      (M.gap (axes i)) ▸ dvd_mul_left _ _
    exact_mod_cast Int.ofNat_dvd_left.mpr d
  have mp (i) := M.mp (axes i)
  have np := Int.natAbs_pos.mpr corner.ne'
  obtain ⟨R,q,rv,sc,cop,test⟩ := residual mp np congr
  exact ⟨R,q,rv,sc,neighbor_denominators mp np congr rv sc,cop,test⟩

/-- On a full grid the forced part can also be measured without any model:
the common root gcd of each incident pair is exactly what its scale cancels. -/
theorem pair_content {a z m d : ℕ} (mp : 0 < m) (dp : 0<d)
    (free : ThreeRationalTranslates.CubeFree d) (gap : ((z:ℤ)^3-(a:ℤ)^3).natAbs=d*m^3) :
    Nat.gcd m a=Nat.gcd a z := by
  let G := Nat.gcd a z
  have ga : G∣a := Nat.gcd_dvd_left _ _
  have gz : G∣z := Nat.gcd_dvd_right _ _
  have gc : (G:ℤ)^3∣(z:ℤ)^3-(a:ℤ)^3 := dvd_sub
    (pow_dvd_pow_of_dvd (by exact_mod_cast gz) 3) (pow_dvd_pow_of_dvd (by exact_mod_cast ga) 3)
  have gd : G^3 ∣ d*m^3 := by
    rw [←gap]; apply Int.ofNat_dvd_left.mp; exact_mod_cast gc
  have gm := WholeSquareIntegralTwistContent.cube_div mp dp free gd
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd gm ga)
  let t := Nat.gcd m a
  have td : t^3∣((z:ℤ)^3-(a:ℤ)^3).natAbs := by
    rw [gap]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left m a) 3) _
  have eq : (t:ℤ)^3∣(z:ℤ)^3-(a:ℤ)^3 := by exact_mod_cast Int.ofNat_dvd_left.mpr td
  have ta : (t:ℤ)^3∣(a:ℤ)^3 := pow_dvd_pow_of_dvd (by exact_mod_cast Nat.gcd_dvd_right m a) _
  have tz : (t:ℤ)^3∣(z:ℤ)^3 := by simpa using dvd_add eq ta
  exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    (by exact_mod_cast (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=3) (by decide)).mp tz)

theorem joint_root_content {a m d : Fin 4 → ℕ} {z : ℕ} (zp : 0<z) (ap : ∀ i, 0<a i)
    (mp : ∀ i, 0 < m i) (dp : ∀ i, 0<d i) (free : ∀ i, ThreeRationalTranslates.CubeFree (d i))
    (gap : ∀ i, ((z:ℤ)^3-(a i:ℤ)^3).natAbs=d i*(m i)^3) :
    join (fun i => Nat.gcd (m i) (a i))=Nat.gcd (join a) z := by
  have pair (i) := pair_content (mp i) (dp i) (free i) (gap i)
  unfold join
  simp only [pair]
  rw [distrib (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (ap 0).ne' (ap 1).ne'))
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (ap 2).ne' (ap 3).ne')) zp,
    distrib (ap 0) (ap 1) zp,distrib (ap 2) (ap 3) zp]

#print axioms common_cube_part
#print axioms residual
#print axioms neighbor_denominators
#print axioms corner_residual
#print axioms pair_content
#print axioms joint_root_content

end OMA.SemiMagicCubes.WholeSquareIntegralTwistNinth
