import WholeSquareSixShiftDenominators

/-! The kernel at infinity for every prime, including the two bad primes. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftInfinity
open WholeSquareSixShiftArithmetic WholeSquareSixShiftDenominators WholeSquareSixShiftSaturation
open ExclusiveDiagonalReduction

def AtInfinity (p : ℕ) (Q : E.Point) := Q=0 ∨ p∣delta Q

theorem affine_infinity {p : ℕ} [hp : Fact p.Prime] {x y : ℚ} (e : y^2=x^3+9) :
    AtInfinity p (point x y e) ↔ ¬Intg p x := by
  have sq := delta_sq (point x y e)
  change x.den=_ at sq
  have nz : point x y e≠0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  rw [AtInfinity,or_iff_right nz,intg_iff,not_not,sq]
  exact ⟨fun h => h.trans (dvd_pow_self _ (by decide)),hp.out.dvd_of_dvd_pow⟩

theorem mixed_integral {p : ℕ} [hp : Fact p.Prime] {x y a b : ℚ} (e : y^2=x^3+9)
    (f : b^2=a^3+9) (out : ¬Intg p x) (inside : Intg p a) :
    ¬AtInfinity p (point x y e+point a b f) := by
  have x0 : x≠0 := fun h => out (h ▸ intg_zero)
  have y0 : y≠0 := fun h => no_cube x (by rw [h] at e; linarith)
  have vx : padicValRat p x<0 := lt_of_not_ge (fun h => out (intg_of_val h))
  have vy : 2*padicValRat p y=3*padicValRat p x := by
    have d : 0≤padicValRat p (9:ℚ) := val_nonneg (intg_ofNat 9)
    have nz : x^3+9≠0 := by rw [←e]; exact pow_ne_zero 2 y0
    have cube : padicValRat p (x^3)=3*padicValRat p x := by rw [padicValRat.pow]; norm_num
    have low : padicValRat p (x^3)<padicValRat p (9:ℚ) := by omega
    calc 2*padicValRat p y = padicValRat p (y^2) := by rw [padicValRat.pow]; norm_num
         _ = _ := by rw [e,padicValRat.add_eq_min nz (pow_ne_zero 3 x0) (by norm_num) low.ne,min_eq_left low.le,cube]
  obtain ⟨ix,cx⟩ := zero_of_val (ℓ:=p) (a:=1/x)
    (by rw [padicValRat.div one_ne_zero x0,padicValRat.one]; omega)
  have iy : Intg p (y/x^2) := intg_of_val
    (by rw [padicValRat.div y0 (pow_ne_zero 2 x0),padicValRat.pow]; push_cast; omega)
  have ib : Intg p b := by
    obtain ⟨D,bd,ad⟩ := den_powers f
    rw [intg_iff,ad] at inside
    rw [intg_iff,bd]
    exact fun d => inside ((hp.out.dvd_of_dvd_pow d).trans (dvd_pow_self _ (by decide)))
  let den := 1-a*(1/x)
  have iden : Intg p den := intg_sub intg_one (intg_mul inside ix)
  have unit : (den:ZMod p)=1 := by
    dsimp [den]; rw [cast_sub intg_one (intg_mul inside ix),cast_mul inside ix,cx]; simp
  have ne : x≠a := fun h => out (h ▸ inside)
  have nz : den≠0 := fun h => by rw [h] at unit; simp at unit
  let num := a+a^2*(1/x)+18*(1/x)^2-2*b*(y/x^2)
  have inum : Intg p num := by dsimp [num]; intg_tac
  obtain ⟨h,add⟩ := chord_chart e f ne
  rw [add,affine_infinity,not_not]
  have eq : ((b-y)/(a-x))^2-x-a=num/den^2 := by
    dsimp [num,den]
    dsimp [den] at nz
    field_simp [sub_ne_zero.mpr ne.symm,x0,nz]
    linear_combination (a-x)^2*(e+f)
  rw [eq]
  exact (intg_div inum (intg_pow iden 2) (by rw [cast_pow iden,unit]; norm_num)).1

theorem negative {p : ℕ} [Fact p.Prime] {P : E.Point} (h : AtInfinity p P) :
    AtInfinity p (-P) := by
  by_cases z : P=0
  · rw [z,neg_zero]; exact Or.inl rfl
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero z
  rw [neg_chart,affine_infinity]
  exact (affine_infinity e).mp h

theorem subgroup (p : ℕ) (hp : p.Prime) :
    ∃ H : AddSubgroup E.Point, ∀ Q, Q∈H ↔ AtInfinity p Q := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨{ carrier := {P | AtInfinity p P}, zero_mem' := Or.inl rfl,
            neg_mem' := negative, add_mem' := ?_ },fun _ => Iff.rfl⟩
  intro P Q ph qh
  by_cases pn : P=0
  · simpa [pn] using qh
  by_cases qn : Q=0
  · simpa [qn] using ph
  by_contra outside
  change ¬AtInfinity p (P+Q) at outside
  have sn : P+Q≠0 := fun h => outside (Or.inl h)
  obtain ⟨x,y,e,pt⟩ := affine_of_nonzero (neg_ne_zero.mpr pn)
  obtain ⟨a,b,f,total⟩ := affine_of_nonzero sn
  have hw := negative ph
  rw [pt,affine_infinity] at hw
  rw [total,affine_infinity,not_not] at outside
  have impossible := mixed_integral e f hw outside
  rw [←pt,←total,neg_add_cancel_left] at impossible
  exact impossible qh

#print axioms affine_infinity
#print axioms mixed_integral
#print axioms negative
#print axioms subgroup
end OMA.SemiMagicCubes.WholeSquareSixShiftInfinity

