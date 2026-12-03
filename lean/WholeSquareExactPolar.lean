import WholeSquarePolarMenu

/-! The exact primitive polar chamber and its explicit inverse. -/
namespace OMA.SemiMagicCubes.WholeSquareExactPolar

open WholeSquareReverseRowConjugate

@[ext] structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def gcd3 (w : Triple) : ℤ := WholeSquarePolarHeight.content w.x w.y w.z
def sum (w : Triple) : ℤ := w.x+w.y+w.z
def norm (w : Triple) : ℤ := conjugateNorm w.x w.y w.z
def raw (w : Triple) : Triple := ⟨polar w.x w.y w.z,polar w.y w.z w.x,polar w.z w.x w.y⟩
def scale (s : ℤ) (w : Triple) : Triple := ⟨s*w.x,s*w.y,s*w.z⟩
def reduce (w : Triple) : Triple := ⟨w.x/gcd3 w,w.y/gcd3 w,w.z/gcd3 w⟩
def reducedPolar (w : Triple) : Triple := reduce (raw w)

def PositiveSorted (w : Triple) : Prop := 0 < w.x ∧ w.x < w.y ∧ w.y < w.z

abbrev Signed (w : Triple) : Prop :=
  0 < w.z ∧ -2*w.z < w.x ∧ w.x < 0 ∧ w.x < w.y ∧ w.y < w.z ∧
    0 < sum w ∧ w.y*w.z < w.x^2

private theorem gcd_nonneg (w : Triple) : 0 ≤ gcd3 w := by
  unfold gcd3 WholeSquarePolarHeight.content
  positivity

private theorem gcd_pos_x {w : Triple} (h : w.x ≠ 0) : 0 < gcd3 w := by
  unfold gcd3 WholeSquarePolarHeight.content
  exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h)

private theorem gcd_dvds (w : Triple) : gcd3 w ∣ w.x ∧ gcd3 w ∣ w.y ∧ gcd3 w ∣ w.z := by
  simp only [gcd3,WholeSquarePolarHeight.content,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact ⟨Nat.gcd_dvd_left ..,(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..),
    (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)⟩

private theorem gcd_of_dvds {w : Triple} {d : ℤ} (hx : d ∣ w.x) (hy : d ∣ w.y) (hz : d ∣ w.z) :
    d ∣ gcd3 w := Int.dvd_coe_gcd hx (Int.dvd_coe_gcd hy hz)

private theorem gcd_scale {s : ℤ} (sp : 0 ≤ s) (w : Triple) : gcd3 (scale s w) = s*gcd3 w := by
  simp [gcd3,WholeSquarePolarHeight.content,scale,Int.natAbs_mul,Nat.gcd_mul_left,
    Int.natAbs_of_nonneg sp]

private theorem scale_reduce (w : Triple) : scale (gcd3 w) (reduce w) = w := by
  obtain ⟨hx,hy,hz⟩ := gcd_dvds w
  exact Triple.ext (Int.mul_ediv_cancel' hx) (Int.mul_ediv_cancel' hy) (Int.mul_ediv_cancel' hz)

private theorem gcd_reduce {w : Triple} (hp : 0 < gcd3 w) : gcd3 (reduce w) = 1 := by
  apply mul_left_cancel₀ hp.ne'
  rw [← gcd_scale hp.le,scale_reduce,mul_one]

private theorem reduce_scale {s : ℤ} (sp : 0 < s) (w : Triple) : reduce (scale s w) = reduce w := by
  unfold reduce
  rw [gcd_scale sp.le]
  ext <;> dsimp only [scale] <;> exact Int.mul_ediv_mul_of_pos _ _ sp

private theorem reduce_primitive {w : Triple} (h : gcd3 w = 1) : reduce w = w := by
  ext <;> simp [reduce,h]

private theorem raw_scale (s : ℤ) (w : Triple) : raw (scale s w) = scale (s^2) (raw w) := by
  ext <;> dsimp [raw,scale,polar] <;> ring

theorem raw_twice (w : Triple) : raw (raw w) = scale (norm w) w := by
  ext <;> dsimp [raw,scale,norm,polar,conjugateNorm] <;> ring

theorem steps_raw (w : Triple) : (raw w).y-(raw w).x=(w.y-w.x)*sum w ∧
    (raw w).z-(raw w).y=(w.z-w.y)*sum w := by
  unfold raw sum polar
  constructor <;> ring

private theorem norm_pos {w : Triple} (sp : 0 < sum w) (xy : w.x < w.y) : 0 < norm w := by
  have e : 2*norm w = sum w*((w.x-w.y)^2+(w.y-w.z)^2+(w.z-w.x)^2) := by
    unfold norm sum conjugateNorm
    ring
  have hp := sq_pos_of_pos (sub_pos.mpr xy)
  have sq : 0 < (w.x-w.y)^2+(w.y-w.z)^2+(w.z-w.x)^2 := by
    nlinarith only [hp,sq_nonneg (w.y-w.z),sq_nonneg (w.z-w.x)]
  linarith only [e,mul_pos sp sq]

private theorem raw_sorted {w : Triple} (sp : 0 < sum w) (xy : w.x < w.y) (yz : w.y < w.z) :
    (raw w).x < (raw w).y ∧ (raw w).y < (raw w).z := by
  obtain ⟨h,k⟩ := steps_raw w
  refine ⟨sub_pos.mp ?_,sub_pos.mp ?_⟩
  · rw [h]
    exact mul_pos (sub_pos.mpr xy) sp
  · rw [k]
    exact mul_pos (sub_pos.mpr yz) sp

private theorem raw_signed {w : Triple} (ord : PositiveSorted w) : Signed (raw w) := by
  rcases ord with ⟨xp,xy,yz⟩
  have yp := xp.trans xy
  have zp := yp.trans yz
  have xz := xy.trans yz
  have sp : 0 < sum w := by unfold sum; positivity
  have jp := norm_pos sp xy
  have ⟨ab,bc⟩ := raw_sorted sp xy yz
  have a : (raw w).x < 0 := by
    unfold raw polar
    nlinarith only [mul_lt_mul_of_pos_left xy xp,mul_lt_mul_of_pos_left xz yp]
  have c : 0 < (raw w).z := by
    unfold raw polar
    nlinarith only [mul_lt_mul_of_pos_right xz yp,mul_lt_mul_of_pos_left yz zp]
  have sumpos : 0 < sum (raw w) := by
    have e : 2*sum (raw w) = (w.x-w.y)^2+(w.y-w.z)^2+(w.z-w.x)^2 := by
      unfold sum raw polar
      ring
    have h := sq_pos_of_pos (sub_pos.mpr xy)
    nlinarith only [e,h,sq_nonneg (w.y-w.z),sq_nonneg (w.z-w.x)]
  have first : 0 < (raw (raw w)).x := by
    rw [raw_twice]
    exact mul_pos jp xp
  refine ⟨c,?_,a,ab,bc,sumpos,?_⟩
  · unfold raw polar
    nlinarith only [sq_nonneg (w.z-w.x),mul_pos (sub_pos.mpr yz) (show 0 < 2*w.x+w.z by positivity)]
  · exact sub_pos.mp first

private theorem signed_scale_iff {s : ℤ} (sp : 0 < s) (w : Triple) : Signed (scale s w) ↔ Signed w := by
  unfold Signed scale
  dsimp only
  have eq₁ : -2*(s*w.z)=s*(-2*w.z) := by ring
  have eq₂ : sum ⟨s*w.x,s*w.y,s*w.z⟩=s*sum w := by unfold sum; ring
  have eq₃ : (s*w.y)*(s*w.z)=s^2*(w.y*w.z) := by ring
  have eq₄ : (s*w.x)^2=s^2*w.x^2 := by ring
  rw [eq₁,eq₂,eq₃,eq₄]
  have neg : s*w.x < 0 ↔ w.x < 0 := calc
    s*w.x < 0 ↔ s*w.x < s*0 := by simp
    _ ↔ w.x < 0 := mul_lt_mul_iff_right₀ sp
  simp only [mul_pos_iff_of_pos_left sp,neg,
    mul_lt_mul_iff_right₀ sp,mul_lt_mul_iff_right₀ (sq_pos_of_pos sp)]

private theorem positive_scale_iff {s : ℤ} (sp : 0 < s) (w : Triple) :
    PositiveSorted (scale s w) ↔ PositiveSorted w := by
  simp only [PositiveSorted,scale,mul_pos_iff_of_pos_left sp,mul_lt_mul_iff_right₀ sp]

theorem positive_to_signed {w : Triple} (ord : PositiveSorted w) : Signed (reducedPolar w) := by
  have h := raw_signed ord
  have p := gcd_pos_x h.2.2.1.ne
  apply (signed_scale_iff p _).mp
  simpa only [reducedPolar,scale_reduce] using h

private theorem signed_raw_positive {w : Triple} (h : Signed w) : PositiveSorted (raw w) := by
  obtain ⟨_,_,_,ab,bc,sp,first⟩ := h
  have s := raw_sorted sp ab bc
  exact ⟨sub_pos.mpr first,s⟩

theorem signed_to_positive {w : Triple} (h : Signed w) : PositiveSorted (reducedPolar w) := by
  have o := signed_raw_positive h
  have p := gcd_pos_x o.1.ne'
  apply (positive_scale_iff p _).mp
  simpa only [reducedPolar,scale_reduce] using o

theorem positive_polar_primitive {w : Triple} (h : PositiveSorted w) : gcd3 (reducedPolar w) = 1 :=
  gcd_reduce (gcd_pos_x (raw_signed h).2.2.1.ne)

theorem signed_polar_primitive {w : Triple} (h : Signed w) : gcd3 (reducedPolar w) = 1 :=
  gcd_reduce (gcd_pos_x (signed_raw_positive h).1.ne')

private theorem reduced_twice {w : Triple} (p : 0 < gcd3 (raw w)) (np : 0 < norm w)
    (h : gcd3 w = 1) : reducedPolar (reducedPolar w) = w := by
  have e : raw (raw w) = scale (gcd3 (raw w)^2) (raw (reducedPolar w)) := by
    change raw (raw w) = scale _ (raw (reduce (raw w)))
    rw [← raw_scale,scale_reduce]
  unfold reducedPolar at ⊢
  change reduce (raw (reducedPolar w)) = w
  rw [← reduce_scale (sq_pos_of_pos p),←e,raw_twice,reduce_scale np,reduce_primitive h]

def Lines (M : ℤ) := {w : Triple // PositiveSorted w ∧ gcd3 w = 1 ∧ (reducedPolar w).z ≤ M}
def Chamber (M : ℤ) := {w : Triple // Signed w ∧ gcd3 w = 1 ∧ w.z ≤ M}

/-- The reduced polar map and the reduced inverse polar map form an exact bijection. -/
def polarEquiv (M : ℤ) : Lines M ≃ Chamber M where
  toFun w := ⟨reducedPolar w.val,positive_to_signed w.property.1,
    positive_polar_primitive w.property.1,w.property.2.2⟩
  invFun w := by
    have p := gcd_pos_x (signed_raw_positive w.property.1).1.ne'
    have np := norm_pos w.property.1.2.2.2.2.2.1 w.property.1.2.2.2.1
    have e := reduced_twice p np w.property.2.1
    exact ⟨reducedPolar w.val,signed_to_positive w.property.1,signed_polar_primitive w.property.1,
      by rw [e]; exact w.property.2.2⟩
  left_inv w := by
    have p := gcd_pos_x (raw_signed w.property.1).2.2.1.ne
    have sp : 0 < sum w.val := by
      unfold sum
      have h := w.property.1
      exact add_pos (add_pos h.1 (h.1.trans h.2.1)) ((h.1.trans h.2.1).trans h.2.2)
    exact Subtype.ext (reduced_twice p (norm_pos sp w.property.1.2.1) w.property.2.1)
  right_inv w := Subtype.ext (reduced_twice
    (gcd_pos_x (signed_raw_positive w.property.1).1.ne')
    (norm_pos w.property.1.2.2.2.2.2.1 w.property.1.2.2.2.1) w.property.2.1)

/-- The second polar content is the cubic norm divided by the square of the first content. -/
theorem second_content {w : Triple} (np : 0 ≤ norm w) (primitive : gcd3 w = 1) :
    gcd3 (raw w)^2 * gcd3 (raw (reducedPolar w)) = norm w := by
  have e : raw (raw w) = scale (gcd3 (raw w)^2) (raw (reducedPolar w)) := by
    change raw (raw w) = scale _ (raw (reduce (raw w)))
    rw [← raw_scale,scale_reduce]
  rw [← gcd_scale (sq_nonneg _),←e,raw_twice,gcd_scale np,primitive,mul_one]

/-- The divisor needed in the inverse can be computed from the terminal
polar and the two ordinary differences of the input. -/
theorem content_from_steps {w : Triple} (sp : 0 ≤ sum w) :
    gcd3 (raw w) = Int.gcd (raw w).z ((sum w)*(Int.gcd (w.z-w.x) (w.z-w.y):ℕ) : ℤ) := by
  let d : ℤ := gcd3 (raw w)
  let e : ℤ := Int.gcd (raw w).z ((sum w)*(Int.gcd (w.z-w.x) (w.z-w.y):ℕ) : ℤ)
  have h₁ : (raw w).z-(raw w).x=sum w*(w.z-w.x) := by unfold raw polar sum; ring
  have h₂ : (raw w).z-(raw w).y=sum w*(w.z-w.y) := by unfold raw polar sum; ring
  have ec : e = (Int.gcd (raw w).z (Int.gcd ((raw w).z-(raw w).x)
      ((raw w).z-(raw w).y) : ℤ) : ℤ) := by
    dsimp [e]
    rw [h₁,h₂,Int.gcd_mul_left,Nat.cast_mul,Int.natAbs_of_nonneg sp]
  change d=e
  rw [ec]
  obtain ⟨dx,dy,dz⟩ := gcd_dvds (raw w)
  refine Int.dvd_antisymm (gcd_nonneg _) (by positivity) ?_ ?_
  · exact Int.dvd_coe_gcd dz (Int.dvd_coe_gcd (dvd_sub dz dx) (dvd_sub dz dy))
  · let E : ℤ := Int.gcd (raw w).z (Int.gcd ((raw w).z-(raw w).x)
        ((raw w).z-(raw w).y) : ℤ)
    have ez : E ∣ (raw w).z := Int.gcd_dvd_left ..
    have e₁ : E ∣ (raw w).z-(raw w).x := (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..)
    have e₂ : E ∣ (raw w).z-(raw w).y := (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)
    exact gcd_of_dvds (by simpa using dvd_sub ez e₁) (by simpa using dvd_sub ez e₂) ez

/-- Consecutive root steps and cube gaps read directly from the signed polar data. -/
theorem inverse_steps_gaps (w : Triple) :
    let d := gcd3 (raw w)
    let p := raw w
    let u := reducedPolar w
    d*(u.y-u.x)=(w.y-w.x)*sum w ∧ d*(u.z-u.y)=(w.z-w.y)*sum w ∧
    d^3*(u.y^3-u.x^3)=(w.y-w.x)*sum w*(p.x^2+p.x*p.y+p.y^2) ∧
    d^3*(u.z^3-u.y^3)=(w.z-w.y)*sum w*(p.y^2+p.y*p.z+p.z^2) := by
  dsimp only
  let d := gcd3 (raw w)
  let p := raw w
  let u := reducedPolar w
  have eq : scale d u = p := scale_reduce (raw w)
  have x : d*u.x=p.x := congrArg Triple.x eq
  have y : d*u.y=p.y := congrArg Triple.y eq
  have z : d*u.z=p.z := congrArg Triple.z eq
  obtain ⟨h,k⟩ := steps_raw w
  change d*(u.y-u.x)=(w.y-w.x)*sum w ∧ d*(u.z-u.y)=(w.z-w.y)*sum w ∧
    d^3*(u.y^3-u.x^3)=(w.y-w.x)*sum w*(p.x^2+p.x*p.y+p.y^2) ∧
    d^3*(u.z^3-u.y^3)=(w.z-w.y)*sum w*(p.y^2+p.y*p.z+p.z^2)
  refine ⟨by linarith only [x,y,h],by linarith only [y,z,k],?_,?_⟩
  · rw [show d^3*(u.y^3-u.x^3)=(d*u.y)^3-(d*u.x)^3 by ring,y,x,←h]
    ring
  · rw [show d^3*(u.z^3-u.y^3)=(d*u.z)^3-(d*u.y)^3 by ring,z,y,←k]
    ring

/-- An exact finite table, before inversion, with no duplicate primitive lines. -/
def polarTable (M : ℤ) : Finset Triple :=
  let I := Finset.Icc (-2*M) M
  (((I ×ˢ (I ×ˢ I)).map ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩, by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ eq
    exact Prod.ext (congrArg Triple.x eq) (Prod.ext (congrArg Triple.y eq) (congrArg Triple.z eq))⟩)).filter
    (fun w => Signed w ∧ gcd3 w = 1 ∧ w.z ≤ M)

theorem mem_polarTable (M : ℤ) (w : Triple) :
    w ∈ polarTable M ↔ Signed w ∧ gcd3 w = 1 ∧ w.z ≤ M := by
  unfold polarTable
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨Finset.mem_map.mpr ⟨(w.x,w.y,w.z),?_,by cases w; rfl⟩,h⟩
    have ⟨cp,ac,an,ab,bc,_,_⟩ := h.1
    have cap := h.2.2
    have aI : w.x ∈ Finset.Icc (-2*M) M := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have bI : w.y ∈ Finset.Icc (-2*M) M := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have cI : w.z ∈ Finset.Icc (-2*M) M := Finset.mem_Icc.mpr ⟨by omega,cap⟩
    exact Finset.mem_product.mpr ⟨aI,Finset.mem_product.mpr ⟨bI,cI⟩⟩

def lineTable (M : ℤ) : Finset Triple := (polarTable M).image reducedPolar

theorem mem_lineTable (M : ℤ) (w : Triple) :
    w ∈ lineTable M ↔ PositiveSorted w ∧ gcd3 w = 1 ∧ (reducedPolar w).z ≤ M := by
  constructor
  · intro hm
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
    let t : Chamber M := ⟨u,(mem_polarTable M u).mp hu⟩
    exact ((polarEquiv M).symm t).property
  · intro h
    let l : Lines M := ⟨w,h⟩
    let t := polarEquiv M l
    exact Finset.mem_image.mpr ⟨t.val,(mem_polarTable M t.val).mpr t.property,
      congrArg Subtype.val ((polarEquiv M).left_inv l)⟩

#print axioms raw_twice
#print axioms polarEquiv
#print axioms second_content
#print axioms content_from_steps
#print axioms inverse_steps_gaps
#print axioms mem_polarTable
#print axioms mem_lineTable

end OMA.SemiMagicCubes.WholeSquareExactPolar
