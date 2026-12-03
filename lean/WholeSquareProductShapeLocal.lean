import WholeSquareProductShape
import SixGapSharpness

/-! Simultaneous perturbation of cube ratios near the boundary scale one. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape.Local

def Cube (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop := ∃ y : ℚ_[p], y^3=(x:ℚ_[p])

def NonzeroCube (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  ∃ y : ℚ_[p], y≠0 ∧ y^3=(x:ℚ_[p])

def BoundaryAt (p : ℕ) [Fact p.Prime] (k v w h : ℚ) : Prop :=
  NonzeroCube p (1-1/h) ∧ NonzeroCube p (1-k/h) ∧
  NonzeroCube p (1-h*v) ∧ NonzeroCube p (1-h*w)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem of_cube (r : ℚ) : Cube p (r^3) :=
  ⟨(r:ℚ_[p]),by push_cast; rfl⟩

private theorem mul_cube {x y : ℚ} (a : Cube p x) (b : Cube p y) : Cube p (x*y) := by
  obtain ⟨r,er⟩ := a
  obtain ⟨s,es⟩ := b
  exact ⟨r*s,by rw [mul_pow,er,es,Rat.cast_mul]⟩

private theorem div_cube {x y : ℚ} (a : Cube p x) (b : Cube p y) : Cube p (x/y) := by
  obtain ⟨r,er⟩ := a
  obtain ⟨s,es⟩ := b
  exact ⟨r/s,by rw [div_pow,er,es,Rat.cast_div]⟩

private theorem nonzero {x : ℚ} (a : Cube p x) (hx : x≠0) : NonzeroCube p x := by
  obtain ⟨y,e⟩ := a
  refine ⟨y,?_,e⟩
  intro z
  have bad : (x:ℚ_[p])=0 := by simp [←e,z]
  exact hx (by exact_mod_cast bad)

/-- Uniform integral principal units, including the prime 3. -/
theorem principal (m z : ℤ) (pm : (p:ℤ) ∣ m) (m3 : (27:ℤ) ∣ m) :
    Cube p ((1+m*z:ℤ):ℚ) := by
  have diff : (1:ℤ)^3-(1+m*z)= -(m*z) := by ring
  obtain ⟨a,ha⟩ : ∃ a : ℤ_[p], a^3=((1+m*z:ℤ):ℤ_[p]) := by
    by_cases three : p=3
    · subst p
      apply SixGapSharpness.cube_of_mod_27 (a:=1) (by decide)
      rw [diff]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left m3 _)
    · apply SixGapSharpness.cube_of_mod_p (a:=1)
      · norm_num
        exact_mod_cast (show ¬p ∣ 3 from fun d =>
          three ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d))
      · rw [diff]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left pm _)
  have e := congrArg (fun y : ℤ_[p] => (y:ℚ_[p])) ha
  exact ⟨(a:ℚ_[p]),by simpa only [PadicInt.coe_pow,PadicInt.coe_intCast,Rat.cast_intCast] using e⟩

def denom (q m : ℤ) : ℤ := 1+q*m
def parameter (a q m : ℤ) : ℚ := ((a:ℚ)*m)/(denom q m:ℚ)
def scale (t : ℚ) : ℚ := 1/(1-t^3)

private theorem cleared (q z m : ℤ) (pm : (p:ℤ) ∣ m) (m3 : (27:ℤ) ∣ m) :
    Cube p (((denom q m)^3+z*m^3:ℤ):ℚ) := by
  have eq : (denom q m)^3+z*m^3=1+m*(3*q+3*q^2*m+(q^3+z)*m^2) := by unfold denom; ring
  rw [eq]
  exact principal _ _ pm m3

/-- Two perturbations of a rational cube. The integer a is a common multiple
of the rational roots in the sense that a=c*j for an integer j. -/
private theorem perturb (c : ℚ) (a j q m : ℤ) (rel : (a:ℚ)=c*(j:ℚ))
    (pm : (p:ℤ) ∣ m) (m3 : (27:ℤ) ∣ m) (dn : (denom q m:ℚ)≠0) :
    Cube p (c^3-(parameter a q m)^3) ∧
    Cube p (c^3+(1-c^3)*(parameter a q m)^3) := by
  have X (z : ℤ) := mul_cube (of_cube (p:=p) (c/(denom q m:ℚ))) (cleared q z m pm m3)
  constructor
  · convert X (-j^3) using 1
    push_cast
    unfold parameter
    rw [rel]
    field_simp [dn]
    ring
  · convert X (j^3-a^3) using 1
    push_cast
    unfold parameter
    rw [rel]
    field_simp [dn]

/-- The nonzero real inequalities ensure that none of the local roots vanishes. -/
theorem boundary_at {k v w : ℚ} (ord : Ordered k v w) (a j l n q m : ℤ) (x y z : ℚ)
    (kx : x^3=1-k) (vy : y^3=1-v) (wz : z^3=1-w)
    (ax : (a:ℚ)=x*j) (ay : (a:ℚ)=y*l) (az : (a:ℚ)=z*n)
    (pm : (p:ℤ) ∣ m) (m3 : (27:ℤ) ∣ m) (dn : (denom q m:ℚ)≠0)
    (range : InRange v w (scale (parameter a q m))) :
    BoundaryAt p k v w (scale (parameter a q m)) := by
  let t := parameter a q m
  let h := scale t
  change InRange v w h at range
  change BoundaryAt p k v w h
  obtain ⟨kp,ku,vp,vw,wu⟩ := ord
  obtain ⟨hh,bound⟩ := range
  have hp0 : 0<h := by linarith
  have inv : 1/h=1-t^3 := by simp [h,scale]
  have d : 1-t^3≠0 := by rw [←inv]; exact div_ne_zero one_ne_zero hp0.ne'
  have kx' : 1-k/h=x^3+(1-x^3)*t^3 := by rw [div_eq_mul_one_div k,inv,kx]; ring
  have vy' : 1-h*v=(y^3-t^3)/(1-t^3) := by
    dsimp only [h,scale]; rw [vy]; field_simp [d] <;> ring
  have wz' : 1-h*w=(z^3-t^3)/(1-t^3) := by
    dsimp only [h,scale]; rw [wz]; field_simp [d] <;> ring
  have dc : Cube p (1-t^3) := by
    have e := (perturb (p:=p) 1 a a q m (by simp) pm m3 dn).1
    simpa only [one_pow,t] using e
  have c1 : Cube p (1-1/h) := by rw [inv,sub_sub_cancel]; exact of_cube _
  have ck : Cube p (1-k/h) := by rw [kx']; exact (perturb _ _ _ _ _ ax pm m3 dn).2
  have cv : Cube p (1-h*v) := by rw [vy']; exact div_cube (perturb _ _ _ _ _ ay pm m3 dn).1 dc
  have cw : Cube p (1-h*w) := by rw [wz']; exact div_cube (perturb _ _ _ _ _ az pm m3 dn).1 dc
  exact ⟨nonzero c1 (sub_pos.mpr ((div_lt_one hp0).mpr hh)).ne',
    nonzero ck (sub_pos.mpr ((div_lt_one hp0).mpr (ku.trans hh))).ne',
    nonzero cv (sub_pos.mpr ((lt_div_iff₀ vp).mp (lt_min_iff.mp bound).1)).ne',
    nonzero cw (sub_pos.mpr ((lt_div_iff₀ (vp.trans vw)).mp (lt_min_iff.mp bound).2)).ne'⟩

#print axioms of_cube
#print axioms mul_cube
#print axioms div_cube
#print axioms nonzero
#print axioms principal
#print axioms cleared
#print axioms perturb
#print axioms boundary_at
end OMA.SemiMagicCubes.WholeSquareProductShape.Local
