import ThreeGapDeterminant
import WholeSquareMixedVandermondeArithmetic

/-! Full mixed-minor and determinant credit from compatible axial cube-root branches. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitBranchCredit

open ResearchClaims CompatibleGap WholeSquareMixedMinor WholeSquareMixedVandermonde Polynomial
noncomputable section

/-- Compatibility within every row. Applying this definition to the transpose tests columns. -/
def RowCompatible (p : ℕ) (g : Grid ℤ) : Prop :=
  ∀ i j l, (g i j : ZMod p)^3 = (g i l : ZMod p)^3 → (g i j : ZMod p) = (g i l : ZMod p)

/-- A split branch conflict on a common row. -/
def RowConflict (p : ℕ) (g : Grid ℤ) : Prop :=
  ∃ i j l, (g i j : ZMod p)^3 = (g i l : ZMod p)^3 ∧ (g i j : ZMod p) ≠ (g i l : ZMod p)

private abbrev Bi := Polynomial (Polynomial ℤ)
private abbrev con (z : ℤ) : Bi := C (C z)
private abbrev ev (x y : ℤ) : Bi →+* ℤ := (evalRingHom y).comp (evalRingHom (C x))
private abbrev red (p : ℕ) (x y : ℤ) := (Int.castRingHom (ZMod p)).comp (ev x y)

private lemma indicator {p : ℕ} [hp : Fact p.Prime] (x t : ZMod p) :
    1-(x-t)^(p-1) = if x=t then 1 else 0 := by
  split_ifs with h
  · rw [h,sub_self,zero_pow (by have := hp.out.two_le; omega),sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h),sub_self]

/-- Initial polynomial for any assignment constant on the residue blocks of the two axes. -/
private theorem seed {p : ℕ} [Fact p.Prime] (a b : Fin 3 → ℤ) (g : Grid ℤ)
    (compatible : ∀ i j k l, (a i : ZMod p) = (a k : ZMod p) →
      (b j : ZMod p) = (b l : ZMod p) → (g i j : ZMod p) = (g k l : ZMod p)) :
    ∃ P : Bi, ∀ i j, red p (a i) (b j) P = (g i j : ZMod p) := by
  classical
  let atNode (u v : ZMod p) (z : Fin 3 × Fin 3) : Prop :=
    (a z.1 : ZMod p) = u ∧ (b z.2 : ZMod p) = v
  let w (u v : ZMod p) : ℤ :=
    if h : ∃ z, atNode u v z then g h.choose.1 h.choose.2 else 0
  have hw (i j : Fin 3) : (w (a i) (b j) : ZMod p) = (g i j : ZMod p) := by
    have h : ∃ z, atNode (a i) (b j) z := ⟨(i,j),rfl,rfl⟩
    simp only [w,dif_pos h]
    exact compatible _ _ _ _ h.choose_spec.1 h.choose_spec.2
  let I (X₀ : Bi) (u : ZMod p) := 1-(X₀-con u.val)^(p-1)
  have rc (x y z : ℤ) : red p x y (con z) = (z : ZMod p) := by simp [red,ev,con]
  have rx (x y : ℤ) : red p x y X = (x : ZMod p) := by simp [red,ev]
  have ry (x y : ℤ) : red p x y (C X) = (y : ZMod p) := by simp [red,ev]
  have ix (x y : ℤ) (u : ZMod p) : red p x y (I X u) = if (x : ZMod p)=u then 1 else 0 := by
    simp only [I,map_sub,map_one,map_pow,rx,rc,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact indicator _ _
  have iy (x y : ℤ) (u : ZMod p) : red p x y (I (C X) u) = if (y : ZMod p)=u then 1 else 0 := by
    simp only [I,map_sub,map_one,map_pow,ry,rc,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact indicator _ _
  refine ⟨∑ u : ZMod p, ∑ v : ZMod p, con (w u v)*I X u*I (C X) v, fun i j => ?_⟩
  simp only [map_sum,map_mul,ix,iy]
  simpa [mul_ite,ite_mul,red,ev,con] using hw i j

private lemma improve {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    {x y : ℤ} (hx : ¬ (p:ℤ) ∣ x) {n : ℕ} (h : (p:ℤ)^(n+1) ∣ x-y) :
    (p:ℤ)^(n+2) ∣ x-(y+(x^3-y^3)*(3*y^2)^(p-2)) := by
  have same : (x : ZMod p) = (y : ZMod p) :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
      ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans h)).symm
  have ux : (x : ZMod p) ≠ 0 := fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    have pd : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hz)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp pd)
  have zero : (p:ℤ) ∣ 1-(x^2+x*y+y^2)*(3*y^2)^(p-2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [←same,show (x:ZMod p)^2 + x*x + x^2 = 3*x^2 by ring,
      ←pow_succ',show p-2+1=p-1 by have := hp.out.two_le; omega,
      ZMod.pow_card_sub_one_eq_one (mul_ne_zero h3 (pow_ne_zero _ ux)),sub_self]
  rw [show x-(y+(x^3-y^3)*(3*y^2)^(p-2)) =
    (x-y)*(1-(x^2+x*y+y^2)*(3*y^2)^(p-2)) by ring,pow_succ]
  exact mul_dvd_mul h zero

/-- A bivariate polynomial lifts the compatible root branches to arbitrary precision. -/
theorem interpolation {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) (a b : Fin 3 → ℤ) (g : Grid ℤ)
    (cube : ∀ i j, g i j^3 = a i+b j) (unit : ∀ i j, ¬ (p:ℤ) ∣ g i j)
    (compatible : ∀ i j k l, (a i : ZMod p) = (a k : ZMod p) →
      (b j : ZMod p) = (b l : ZMod p) → (g i j : ZMod p) = (g k l : ZMod p)) (n : ℕ) :
    ∃ P : Polynomial (Polynomial ℤ), ∀ i j, (p:ℤ)^(n+1) ∣ g i j - (P.eval (C (a i))).eval (b j) := by
  induction n with
  | zero =>
    obtain ⟨P,hP⟩ := seed a b g compatible
    refine ⟨P,fun i j => ?_⟩
    rw [pow_one]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (hP i j)
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P+(X+C X-P^3)*(3*P^2)^(p-2),fun i j => ?_⟩
    change _ ∣ g i j - ev (a i) (b j) _
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat]
    have x : ev (a i) (b j) X = a i := by simp [ev]
    have y : ev (a i) (b j) (C X) = b j := by simp [ev]
    rw [x,y,←cube]
    exact improve hp3 (unit i j) (hP i j)

private theorem det_transfer {N : ℕ} {g F : Grid ℤ}
    (close : ∀ i j, (N:ℤ) ∣ g i j-F i j) (dv : (N:ℤ) ∣ (Matrix.of F).det) :
    (N:ℤ) ∣ (Matrix.of g).det := by
  have e := det_congr (X:=Matrix.of g) (Y:=Matrix.of F) (c:=1) (d:=1)
    (fun i j => by simpa using close i j)
  simp only [one_pow,one_mul] at e
  simpa using dvd_add e dv

private theorem det_credit {N : ℕ} (a b : Fin 3 → ℤ) (P : Bi) (g : Grid ℤ)
    (divides : (N:ℤ) ∣ vdm a * vdm b)
    (close : ∀ i j, (N:ℤ) ∣ g i j - ev (a i) (b j) P) : (N:ℤ) ∣ (Matrix.of g).det :=
  det_transfer close (divides.trans (ThreeGapDeterminant.polynomial_det P a b))

private lemma shifted (g : Grid ℤ) :
    (Matrix.of fun i j => g i j+1).det-(Matrix.of g).det = minor g := by
  simp only [Matrix.det_fin_three,Matrix.of_apply,minor,m,
    show (0 : Fin 2).castSucc=0 from rfl,show (1 : Fin 2).castSucc=1 from rfl,
    show (0 : Fin 2).succ=1 from rfl,show (1 : Fin 2).succ=2 from rfl]
  ring

/-- Only cubes colliding in the same row or column need compatible roots. -/
theorem axial_credit {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (unit : ∀ i j, ¬ (p:ℤ) ∣ g i j)
    (rows : RowCompatible p g) (cols : RowCompatible p (SixGaps.transpose g)) :
    (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ minor g ∧
    (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a (i : Fin 3) := g i 0^3
  let b (j : Fin 3) := g 0 j^3 - g 0 0^3
  let n := padicValInt p (SixGaps.gapProduct g)
  have cube (i j : Fin 3) : g i j^3 = a i+b j := by dsimp [a,b]; linarith only [hg i j]
  have coord (i j : Fin 3) : (g i j : ZMod p)^3 = (a i : ZMod p)+(b j : ZMod p) := by
    simpa only [Int.cast_pow,Int.cast_add] using congrArg (Int.cast : ℤ → ZMod p) (cube i j)
  have block (i j k l : Fin 3) (ha : (a i : ZMod p)=(a k : ZMod p))
      (hb : (b j : ZMod p)=(b l : ZMod p)) : (g i j : ZMod p)=(g k l : ZMod p) := by
    have e : (g i j : ZMod p)=(g k j : ZMod p) := cols j i k (by change (g i j : ZMod p)^3=(g k j : ZMod p)^3; rw [coord,coord,ha])
    exact e.trans (rows k j l (by rw [coord,coord,hb]))
  obtain ⟨P,hP⟩ := interpolation hp3 a b g cube unit block n
  have div : ((p^n:ℕ):ℤ) ∣ vdm a * vdm b := by
    have s : vdm a*vdm b = SixGaps.gapProduct g := by
      simp only [a,b,vdm,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
        indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      ring
    rw [s,Nat.cast_pow]; exact padicValInt_dvd _
  have close (i j : Fin 3) : ((p^n:ℕ):ℤ) ∣ g i j - ev (a i) (b j) P := by
    rw [Nat.cast_pow]
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans (hP i j)
  have d := det_credit a b P g div close
  have d1 := det_credit a b (P+1) (fun i j => g i j+1) div (fun i j => by simpa using close i j)
  have mk := dvd_sub d1 d
  rw [shifted] at mk
  simpa only [Nat.cast_pow] using And.intro mk d

/-- The all-pairs version applies in particular at compatible split primes. -/
theorem global_credit {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (unit : ∀ i j, ¬ (p:ℤ) ∣ g i j)
    (branch : ∀ i j k l, (g i j : ZMod p)^3 = (g k l : ZMod p)^3 →
      (g i j : ZMod p)=(g k l : ZMod p)) :
    (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ minor g ∧
    (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det :=
  axial_credit hp hp3 hg unit (fun i j l => branch i j i l) (fun j i k => branch i j k j)


/-- With compatible roots inside each row, the full horizontal Vandermonde
is credited even when the column branches conflict. Transposition exchanges the axes. -/
theorem one_axis_credit {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) (unit : ∀ i j, ¬ (p:ℤ) ∣ g i j)
    (rows : RowCompatible p g) :
    let b := fun j => g 0 j ^ 3
    (p:ℤ)^padicValInt p (vdm b) ∣ minor g ∧
    (p:ℤ)^padicValInt p (vdm b) ∣ (Matrix.of g).det := by
  let _ : Fact p.Prime := ⟨hp⟩
  let b (j : Fin 3) := g 0 j ^ 3
  let a (i : Fin 3) := g i 0 ^ 3 - g 0 0 ^ 3
  let n := padicValInt p (vdm b)
  have cube (i j : Fin 3) : g i j^3 = a i+b j := by dsimp [a,b]; linarith only [hg i j]
  have coord (i j : Fin 3) : (g i j : ZMod p)^3 = (a i : ZMod p)+(b j : ZMod p) := by
    simpa only [Int.cast_pow,Int.cast_add] using congrArg (Int.cast : ℤ → ZMod p) (cube i j)
  have poly (i : Fin 3) : ∃ Q : Polynomial ℤ, ∀ j, ((p^n:ℕ):ℤ) ∣ g i j-Q.eval (b j) := by
    obtain ⟨P,hP⟩ := interpolation hp3 (fun _ => a i) b (fun _ j => g i j)
      (fun _ j => cube i j) (fun _ j => unit i j) (fun _ j _ l _ hb =>
        rows i j l (by rw [coord,coord,hb])) n
    refine ⟨P.eval (C (a i)),fun j => ?_⟩
    rw [Nat.cast_pow]
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans (hP 0 j)
  choose Q hQ using poly
  have hdiv : ((p^n:ℕ):ℤ) ∣ vdm b := by rw [Nat.cast_pow]; exact padicValInt_dvd _
  have d := det_transfer hQ (hdiv.trans (vdm_dvd_det_eval Q b))
  have ds := det_transfer (g:=fun i j => g i j+1)
    (F:=fun i j => (Q i+1).eval (b j)) (fun i j => by simpa using hQ i j)
    (hdiv.trans (vdm_dvd_det_eval (fun i => Q i+1) b))
  have m := dvd_sub ds d
  rw [shifted] at m
  simpa only [Nat.cast_pow] using And.intro m d

#print axioms one_axis_credit

#print axioms interpolation
#print axioms axial_credit
#print axioms global_credit

end
end OMA.SemiMagicCubes.WholeSquareSplitBranchCredit
