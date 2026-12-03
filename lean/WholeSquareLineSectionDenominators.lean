import WholeSquareEllipticDenominatorGcd

/-! The denominator of an original semimagic line, compared with the
denominator on a Fermat section through one of its roots. -/
namespace OMA.SemiMagicCubes.WholeSquareLineSectionDenominators

/-- The divisor characterization of the largest cube scale. -/
def CubeScale (T k : ℕ) : Prop := ∀ m : ℕ, m ∣ k ↔ m^3 ∣ T

theorem cube_scale_cube (k : ℕ) : CubeScale (k^3) k :=
  fun _ => (Nat.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).symm

private theorem cube_dvd {a b : ℕ} (h : a ∣ b) : a^3 ∣ b^3 := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c^3, mul_pow ..⟩

private theorem add_cube_dvd {a x y : ℕ} (hx : a ∣ x) (hy : a ∣ y) :
    a^3 ∣ x^3+y^3 := dvd_add (cube_dvd hx) (cube_dvd hy)

/-- Any two of the coordinates recover the whole line content when
intersected with the common cube scale. -/
theorem two_roots_content {T k w x y : ℕ} (scale : CubeScale T k)
    (line : T=w^3+(x^3+y^3)) :
    k.gcd (x.gcd y)=w.gcd (x.gcd y) := by
  let d := k.gcd (x.gcd y)
  have ds : d ∣ x.gcd y := Nat.gcd_dvd_right ..
  have dt : d^3 ∣ T := (scale d).mp (Nat.gcd_dvd_left ..)
  have dw : d ∣ w := by
    apply (Nat.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
    rw [line] at dt
    exact (Nat.dvd_add_iff_left
      (add_cube_dvd (ds.trans (Nat.gcd_dvd_left ..)) (ds.trans (Nat.gcd_dvd_right ..)))).mpr dt
  refine Nat.dvd_antisymm (Nat.dvd_gcd dw ds) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right ..))
  apply (scale _).mpr
  rw [line]
  exact dvd_add (cube_dvd (Nat.gcd_dvd_left ..)) (add_cube_dvd
    ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
    ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)))

def reducedDen (k x : ℕ) := k / k.gcd x

theorem reducedDen_eq {k : ℕ} (kp : 0<k) (x : ℕ) :
    ((x:ℚ)/(k:ℚ)).den=reducedDen k x := by
  rw [←Int.cast_natCast x,←Int.cast_natCast k,←Rat.divInt_eq_div,Rat.den_divInt]
  simp [reducedDen,kp.ne',Int.gcd]

/-- Any two normalized roots already clear the entire original line. -/
theorem two_denominators {T k w x y : ℕ} (scale : CubeScale T k)
    (line : T=w^3+(x^3+y^3)) :
    (reducedDen k x).lcm (reducedDen k y)=k/(w.gcd (x.gcd y)) := by
  unfold reducedDen
  rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)]
  have e : (k.gcd x).gcd (k.gcd y)=k.gcd (x.gcd y) := calc
    _ = k.gcd (x.gcd (k.gcd y)) := Nat.gcd_assoc ..
    _ = k.gcd (k.gcd (x.gcd y)) := by
      rw [←Nat.gcd_assoc x k y,Nat.gcd_comm x k,Nat.gcd_assoc k x y]
    _ = _ := by rw [←Nat.gcd_assoc k k (x.gcd y),Nat.gcd_self]
  rw [e,two_roots_content scale line]

/-- The common root has the same clipped content on the common level
and on its complementary Fermat level. -/
theorem common_root_content {T S k K w : ℕ} (level : T=w^3+S)
    (scale : CubeScale T k) (sectionScale : CubeScale S K) :
    k.gcd w=K.gcd w := by
  have both {m : ℕ} (mw : m ∣ w) : m ∣ k ↔ m ∣ K := by
    rw [scale m,sectionScale m,level]
    exact (Nat.dvd_add_iff_right (cube_dvd mw)).symm
  have move {a b : ℕ} (imp : ∀ m, m ∣ w → m ∣ a → m ∣ b) : a.gcd w ∣ b.gcd w :=
    Nat.dvd_gcd (imp _ (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_right ..)
  exact Nat.dvd_antisymm (move (fun _ hw hk => (both hw).mp hk))
    (move (fun _ hw hK => (both hw).mpr hK))

private theorem clipped_denom {k K h a : ℕ} (Kp : 0<K)
    (hk : h ∣ k) (hK : h ∣ K) (aK : a ∣ K) :
    k/(h.gcd a)=(k/h)*((K/a)/((K/h).gcd (K/a))) := by
  have hp := Nat.pos_of_dvd_of_pos hK Kp
  have pos := Nat.div_pos (Nat.le_of_dvd Kp hK) hp
  have cut : h/(h.gcd a)=(K/a)/((K/h).gcd (K/a)) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.div_mul_div hK (Nat.gcd_dvd_left ..),←Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..),
      ←Nat.lcm_eq_mul_div, Nat.div_lcm_eq_div_gcd hK aK]
  rw [←cut,Nat.div_mul_div hk (Nat.gcd_dvd_left ..)]

/-- The common-level line denominator factors into the common root
denominator and the part of its Fermat denominator surviving clipping. -/
theorem section_line_denominator {T S k K w x y : ℕ} (Kp : 0<K)
    (scale : CubeScale T k) (sectionScale : CubeScale S K)
    (level : T=w^3+S) (pair : S=x^3+y^3) :
    let a := x.gcd y
    let h := k.gcd w
    k/(w.gcd a)=reducedDen k w*((K/a)/((K/h).gcd (K/a))) := by
  dsimp only
  have aK : x.gcd y ∣ K := by
    apply (sectionScale _).mpr
    rw [pair]
    exact add_cube_dvd (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have hK : k.gcd w ∣ K := by
    rw [common_root_content level scale sectionScale]; exact Nat.gcd_dvd_left ..
  have g : k.gcd (x.gcd y)=w.gcd (x.gcd y) :=
    two_roots_content scale (level.trans (congrArg (w^3+·) pair))
  have e : w.gcd (x.gcd y)=(k.gcd w).gcd (x.gcd y) := calc
    _ = k.gcd (x.gcd y) := g.symm
    _ = k.gcd (k.gcd (x.gcd y)) := by rw [←Nat.gcd_assoc k k (x.gcd y),Nat.gcd_self]
    _ = k.gcd (w.gcd (x.gcd y)) := congrArg (Nat.gcd k) g
    _ = _ := (Nat.gcd_assoc k w (x.gcd y)).symm
  rw [e]
  exact clipped_denom Kp (Nat.gcd_dvd_left ..) hK aK

/-- At an intersection the same root factor occurs in both line
denominators. The remaining gcd uses only the clipped section data. -/
theorem crossing_gcd {T S k K w x y u v : ℕ} (Kp : 0<K)
    (scale : CubeScale T k) (sectionScale : CubeScale S K)
    (level : T=w^3+S) (row : S=x^3+y^3) (col : S=u^3+v^3) :
    let m := K/(k.gcd w)
    let A := K/(x.gcd y)
    let B := K/(u.gcd v)
    (k/(w.gcd (x.gcd y))).gcd (k/(w.gcd (u.gcd v))) =
      reducedDen k w * (A/(m.gcd A)).gcd (B/(m.gcd B)) := by
  dsimp only
  rw [section_line_denominator Kp scale sectionScale level row,
    section_line_denominator Kp scale sectionScale level col,Nat.gcd_mul_left]

/-- Two complete parallel lines have coprime contents in a primitive
grid, using the common sum on the transverse lines to recover the third. -/
theorem parallel_coprime (a b c : Fin 3 → ℕ) {T : ℕ}
    (row : T=(a 0)^3+((a 1)^3+(a 2)^3))
    (cols : ∀ i, T=(c i)^3+((a i)^3+(b i)^3))
    (prim : ∀ m, (∀ i, m∣a i) → (∀ i, m∣b i) → (∀ i, m∣c i) → m=1) :
    Nat.Coprime ((a 0).gcd ((a 1).gcd (a 2))) ((b 0).gcd ((b 1).gcd (b 2))) := by
  let A := (a 0).gcd ((a 1).gcd (a 2))
  let B := (b 0).gcd ((b 1).gcd (b 2))
  let D := A.gcd B
  have line_dvd (f : Fin 3 → ℕ) (i : Fin 3) : (f 0).gcd ((f 1).gcd (f 2)) ∣ f i := by
    fin_cases i
    · exact Nat.gcd_dvd_left ..
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
  have da (i : Fin 3) : D ∣ a i := (Nat.gcd_dvd_left ..).trans (line_dvd a i)
  have db (i : Fin 3) : D ∣ b i := (Nat.gcd_dvd_right ..).trans (line_dvd b i)
  have dt : D^3 ∣ T := by
    rw [row]
    exact dvd_add (cube_dvd (da 0)) (add_cube_dvd (da 1) (da 2))
  apply prim D da db
  intro i
  have hi := cols i ▸ dt
  exact (Nat.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
    ((Nat.dvd_add_iff_left (add_cube_dvd (da i) (db i))).mpr hi)

/-- Two cross-gcds sharing a line recover its denominator when the other
two lines are parallel and their contents are coprime. -/
theorem two_cross_gcds {k a b c : ℕ} (kp : 0<k)
    (ak : a ∣ k) (bk : b ∣ k) (ck : c ∣ k) (co : b.Coprime c) :
    ((k/a).gcd (k/b)).lcm ((k/a).gcd (k/c))=k/a := by
  let X := k/a
  let Y := k/b
  let Z := k/c
  have xp : 0<X := Nat.div_pos (Nat.le_of_dvd kp ak) (Nat.pos_of_dvd_of_pos ak kp)
  have yp : 0<Y := Nat.div_pos (Nat.le_of_dvd kp bk) (Nat.pos_of_dvd_of_pos bk kp)
  have zp : 0<Z := Nat.div_pos (Nat.le_of_dvd kp ck) (Nat.pos_of_dvd_of_pos ck kp)
  have cover : Y.lcm Z=k := by dsimp [Y,Z]; rw [Nat.div_lcm_eq_div_gcd bk ck,co.gcd_eq_one,Nat.div_one]
  have xk : X ∣ k := ⟨a,(Nat.div_mul_cancel ak).symm⟩
  have d₁ := (Nat.gcd_pos_of_pos_left Y xp).ne'
  have d₂ := (Nat.gcd_pos_of_pos_left Z xp).ne'
  change (X.gcd Y).lcm (X.gcd Z)=X
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero d₁ d₂) xp.ne'
  intro p
  have e := congrArg (fun t : ℕ => t.factorization p) cover
  rw [Nat.factorization_lcm yp.ne' zp.ne',Finsupp.sup_apply] at e
  have le := (Nat.factorization_le_iff_dvd xp.ne' kp.ne').mpr xk p
  rw [Nat.factorization_lcm d₁ d₂,Finsupp.sup_apply,Nat.factorization_gcd xp.ne' yp.ne',
    Nat.factorization_gcd xp.ne' zp.ne',Finsupp.inf_apply,Finsupp.inf_apply]
  omega

theorem line_level_from_cross_gcds {T c k a b d : ℕ} (kp : 0<k)
    (level : T=c*k^3) (ak : a∣k) (bk : b∣k) (dk : d∣k) (co : b.Coprime d) :
    T/a^3=c*(((k/a).gcd (k/b)).lcm ((k/a).gcd (k/d)))^3 := by
  rw [two_cross_gcds kp ak bk dk co,Nat.div_pow ak,level,Nat.mul_div_assoc _ (cube_dvd ak)]

/-- In the small-content branch even one full crossing gcd must carry
the scale up to the product of those two line contents. -/
theorem scale_le_cross_gcd_mul {k a b : ℕ} (kp : 0<k) (ak : a∣k) (bk : b∣k) :
    k≤((k/a).gcd (k/b))*(a*b) := by
  have ap := Nat.pos_of_dvd_of_pos ak kp
  have bp := Nat.pos_of_dvd_of_pos bk kp
  let A := k/a
  let B := k/b
  have ad : k=A*a := (Nat.div_mul_cancel ak).symm
  have bd : k=B*b := (Nat.div_mul_cancel bk).symm
  have divA : k∣A*(a*b) := ⟨b,by rw [←mul_assoc,←ad]⟩
  have divB : k∣B*(a*b) := ⟨a,by rw [mul_comm a b,←mul_assoc,←bd]⟩
  have div := Nat.dvd_gcd divA divB
  rw [Nat.gcd_mul_right] at div
  exact Nat.le_of_dvd (mul_pos (Nat.gcd_pos_of_pos_left B (Nat.div_pos (Nat.le_of_dvd kp ak) ap))
    (mul_pos ap bp)) div

#print axioms cube_scale_cube
#print axioms two_roots_content
#print axioms reducedDen_eq
#print axioms two_denominators
#print axioms common_root_content
#print axioms section_line_denominator
#print axioms crossing_gcd
#print axioms parallel_coprime
#print axioms two_cross_gcds
#print axioms line_level_from_cross_gcds
#print axioms scale_le_cross_gcd_mul

end OMA.SemiMagicCubes.WholeSquareLineSectionDenominators
