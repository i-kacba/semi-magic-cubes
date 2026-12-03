import WitnessMovingDiagonalSections
import WitnessQuadraticDiagonalResidue
import WitnessQuotientSection

/-! Reconstruction with fixed normalized width and ratio of the ninth
root to the sum of the two reflected third roots. -/

namespace OMA.WitnessNinthSumJoin

open OMA.WitnessMovingDiagonalSections (quotient quotient_identity scaledNinth)
open OMA.WitnessQuadraticDiagonal (num_eq_mul_den)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

def reflected (x y u v : ℚ) : ℚ :=
  let t := (x+v)/(y+u)
  y-u+3*t^2*(t*y-x)/(1-t^3)

theorem euler_overlap {x y u v : ℚ} (h : x^3+v^3=y^3+u^3)
    (hs : y+u ≠ 0) (hk : (y+u)^3-(x+v)^3 ≠ 0) :
    reflected x y u v = -OMA.WitnessQuotientSection.chordY x y (-v) (-u) := by
  let A := x+v
  let B := y+u
  let K := B^3-A^3
  have hB : B ≠ 0 := hs
  have hK : K ≠ 0 := hk
  have hden : 1-(A/B)^3=K/B^3 := by
    dsimp [K]
    field_simp
  have hpow : (-u-y)^3-(-v-x)^3 = -K := by dsimp [K,A,B]; ring
  unfold reflected OMA.WitnessQuotientSection.chordY OMA.WitnessQuotientSection.chordLam
  dsimp only
  change y-u+3*(A/B)^2*(A/B*y-x)/(1-(A/B)^3) =
    -(y+(3*(y^2*(-u-y)-x^2*(-v-x))/((-u-y)^3-(-v-x)^3))*(-u-y))
  rw [hden,hpow]
  field_simp [hB,hK]
  dsimp [K,A,B] at *
  linear_combination (y+u) * h

structure BinCubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def BinCubic.form {R : Type*} [CommRing R] (g : BinCubic) (u v : R) : R :=
  (g.a:R)*u^3+(g.b:R)*u^2*v+(g.c:R)*u*v^2+(g.d:R)*v^3

def coeffs (m n a b : ℤ) : BinCubic :=
  ⟨b^3*(m^3-3*m^2*n-21*m*n^2-n^3),
   b^3*(72*m^3-72*m*n^2),
   b^3*(270*m^3-54*m*n^2)-216*a^3*m^3,
   216*m^3*(b^3-a^3)⟩

theorem form_identity {m n a b : ℤ} (hn : (n:ℚ)≠0) (hb : (b:ℚ)≠0) (k : ℚ) :
    (coeffs m n a b).form k (1:ℚ) =
      (n:ℚ)^3*(b:ℚ)^3*(quotient ((m:ℚ)/n) k -
        216*(k+1)*((a:ℚ)/b)^3*((m:ℚ)/n)^3) := by
  unfold coeffs BinCubic.form quotient
  push_cast
  field_simp
  ring

def rejects (g : BinCubic) (p : ℕ) : Bool :=
  decide (g.a % (p:ℤ) ≠ 0) &&
    (List.range p).all fun r => decide (g.form ((r:ℤ)^3-1) 1 % (p:ℤ) ≠ 0)

theorem projective_excludes {p : ℕ} (hp : p.Prime) {g : BinCubic}
    (h : rejects g p = true) (μ : ℚ) : g.form (μ^3-1) (1:ℚ) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro hz
  have hnum := num_eq_mul_den μ
  have hi : g.form (μ.num^3-(μ.den:ℤ)^3) ((μ.den:ℤ)^3) = (0:ℤ) := by
    -- Homogenize with the cube of the reduced denominator.
    have e : ((g.form (μ.num^3-(μ.den:ℤ)^3) ((μ.den:ℤ)^3):ℤ):ℚ) =
        g.form (μ^3-1) (1:ℚ) * (μ.den:ℚ)^9 := by
      unfold BinCubic.form
      push_cast [Int.cast_id]
      rw [hnum]
      ring
    rw [hz,zero_mul] at e
    exact Int.cast_eq_zero.mp e
  have hred : g.form ((μ.num:ZMod p)^3-(μ.den:ZMod p)^3) ((μ.den:ZMod p)^3) = 0 := by
    have e := congrArg (fun z : ℤ => (z:ZMod p)) hi
    simpa only [BinCubic.form, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, Int.cast_zero, Int.cast_id] using e
  have hlead : (g.a:ZMod p) ≠ 0 := by
    have H := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
  let d : ZMod p := μ.den
  let u : ZMod p := μ.num
  change g.form (u^3-d^3) (d^3) = 0 at hred
  by_cases hd : d=0
  · have hdvd : p ∣ μ.den := by exact (ZMod.natCast_eq_zero_iff _ _).mp hd
    have hu : u ≠ 0 := by
      intro hu0
      have hndvd : p ∣ μ.num.natAbs :=
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd μ.num p).mp hu0)
      have hd' := Nat.dvd_gcd hndvd hdvd
      rw [show Nat.gcd μ.num.natAbs μ.den=1 from μ.reduced] at hd'
      exact hp.ne_one (Nat.dvd_one.mp hd')
    simp [hd,BinCubic.form,hlead,hu] at hred
  · let r : ZMod p := u/d
    have hur : u=r*d := by simp [r,hd]
    have hhom : g.form (u^3-d^3) (d^3) = g.form (r^3-1) 1 * d^9 := by
      rw [hur]
      unfold BinCubic.form
      ring
    rw [hhom] at hred
    have hr := (mul_eq_zero.mp hred).resolve_right (pow_ne_zero _ hd)
    have htest := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r.val
      (List.mem_range.mpr (ZMod.val_lt r))
    have hr' : ((g.form ((r.val:ℤ)^3-1) (1:ℤ) : ℤ) : ZMod p) = 0 := by
      simpa only [BinCubic.form, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
        Int.cast_natCast, Int.cast_one, Int.cast_id, ZMod.natCast_zmod_val] using hr
    exact of_decide_eq_true htest
      (Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr'))

def Label (q : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 16 ∧ p.2 < q*p.1 ∧ p.1.Coprime p.2

instance (q : ℕ) (p : ℕ × ℕ) : Decidable (Label q p) := by unfold Label; infer_instance

def labels (q : ℕ) : List (ℕ × ℕ) :=
  ((List.range 17).flatMap fun n => (List.range n).map (·,n)).filter (fun p => decide (Label q p))

theorem labels_exact (q m n : ℕ) : (m,n) ∈ labels q ↔ Label q (m,n) := by
  unfold labels
  rw [List.mem_filter]
  constructor
  · exact fun h => of_decide_eq_true h.2
  · intro h
    exact ⟨List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by unfold Label at h; omega),
      List.mem_map.mpr ⟨m,List.mem_range.mpr h.2.1,rfl⟩⟩,decide_eq_true h⟩

def places : List ℕ := [7,13,19,31,37,43,61,67,73]
def scan (w f : ℕ × ℕ) : Bool := places.any (rejects (coeffs w.1 w.2 f.1 f.2))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem verified : (labels 4).length = 59 ∧ (labels 2).length = 39 ∧
    places.all (fun p => decide p.Prime)=true ∧
    (labels 4).all (fun w => (labels 2).all (scan w))=true := by
  decide +kernel

theorem no_quotient_lift {m n a b : ℕ}
    (hw : Label 4 (m,n)) (hf : Label 2 (a,b)) (μ : ℚ) :
    quotient ((m:ℚ)/n) (μ^3-1) ≠ 216*μ^3*((a:ℚ)/b)^3*((m:ℚ)/n)^3 := by
  have ht := List.all_eq_true.mp (List.all_eq_true.mp verified.2.2.2 _
    ((labels_exact 4 m n).mpr hw)) _ ((labels_exact 2 a b).mpr hf)
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp ht
  have hprime := of_decide_eq_true (List.all_eq_true.mp verified.2.2.1 p hp)
  have hn : (n:ℚ)≠0 := by exact_mod_cast (show n ≠ 0 by unfold Label at hw; omega)
  have hb : (b:ℚ)≠0 := by exact_mod_cast (show b ≠ 0 by unfold Label at hf; omega)
  intro h
  apply projective_excludes hprime e μ
  rw [form_identity (by exact_mod_cast hn) (by exact_mod_cast hb)]
  push_cast
  rw [sub_add_cancel,h,sub_self,mul_zero]

def x0 (t : ℚ) : ℚ := (1-t)/2
def v0 (t : ℚ) : ℚ := (1+t)/2
def y0 (μ d : ℚ) : ℚ := (μ-d)/2
def u0 (μ d : ℚ) : ℚ := (μ+d)/2

theorem reflected_normalized {t μ d : ℚ} (hm : μ ≠ 0) (hk : μ^3-1 ≠ 0) :
    2*(μ^3-1)*reflected (x0 t) (y0 μ d) (u0 μ d) (v0 t) =
      3*μ*t-(2*μ^3+1)*d := by
  unfold reflected
  dsimp only
  have e1 : x0 t+v0 t=1 := by unfold x0 v0; ring
  have e2 : y0 μ d+u0 μ d=μ := by unfold y0 u0; ring
  rw [e1,e2,show 1-(1/μ)^3=(μ^3-1)/μ^3 by field_simp]
  unfold x0 y0 u0
  field_simp [hk]
  ring

theorem no_reflected_completion {m n a b : ℕ}
    (hw : Label 4 (m,n)) (hf : Label 2 (a,b))
    {t μ d r : ℚ} (ht : t=(m:ℚ)/n) (hm : μ ≠ 0) (hk : μ^3-1 ≠ 0)
    (rectangle : (x0 t)^3+(v0 t)^3=(y0 μ d)^3+(u0 μ d)^3) :
    let w := reflected (x0 t) (y0 μ d) (u0 μ d) (v0 t)
    let z := reflected (x0 t) (u0 μ d) (y0 μ d) (v0 t)
    r=((a:ℚ)/b)*(w+z) → r^3=w^3+z^3-(x0 t)^3 → False := by
  intro w z hr he
  have hc : 3*t^2-3*μ*d^2=μ^3-1 := by
    unfold x0 v0 y0 u0 at rectangle
    linear_combination 4*rectangle
  have ew : 2*(μ^3-1)*w=3*μ*t-(2*μ^3+1)*d := reflected_normalized hm hk
  have ez := reflected_normalized (t := t) (d := -d) hm hk
  have eu : y0 μ (-d)=u0 μ d := by unfold y0 u0; ring
  have ey : u0 μ (-d)=y0 μ d := by unfold y0 u0; ring
  rw [eu,ey] at ez
  change 2*(μ^3-1)*z=_ at ez
  have ex : 2*(μ^3-1)*x0 t=(μ^3-1)*(1-t) := by unfold x0; ring
  have es : scaledNinth t μ d (μ^3-1)=(2*(μ^3-1)*r)^3 := by
    unfold scaledNinth
    rw [←ew,show 3*μ*t+(2*μ^3+1)*d=3*μ*t-(2*μ^3+1)*(-d) by ring,←ez,←ex]
    linear_combination -(2*(μ^3-1))^3*he
  have er : 2*(μ^3-1)*r=6*μ*((a:ℚ)/b)*t := by
    rw [hr]
    linear_combination ((a:ℚ)/b)*(ew+ez)
  apply no_quotient_lift hw hf μ
  rw [←ht,←quotient_identity rfl hc,es,er]
  ring

def controlParams : Fin 3 → ℚ × ℚ × ℚ :=
  ![(5/7,124/91,1/91),(5/12,169/148,557/5772),(7/13,16/13,1/26)]

def controlRoots (i : Fin 3) : Fin 8 → ℚ :=
  let (t,μ,d) := controlParams i
  let (x,y,u,v) := (x0 t,y0 μ d,u0 μ d,v0 t)
  let w := reflected x y u v
  let z := reflected x u y v
  let e := (z+u)/μ-x
  let s := (w+y)/μ-x
  ![x,y,z,u,v,e,w,s]

def corner (i : Fin 3) : ℚ := (controlRoots i 6)^3+(controlRoots i 2)^3-(controlRoots i 0)^3

def controlVals (i : Fin 3) : Fin 3 → Fin 3 → ℚ :=
  let g := controlRoots i
  ![![ (g 0)^3,(g 4)^3,corner i],
    ![ (g 5)^3,(g 6)^3,(g 1)^3],
    ![ (g 7)^3,(g 2)^3,(g 3)^3]]

theorem controls (i : Fin 3) :
    (controlRoots i 0)^3+(controlRoots i 4)^3=(controlRoots i 1)^3+(controlRoots i 3)^3 ∧
    (∀ j, 0<controlRoots i j ∧ (controlRoots i j)^3<corner i) ∧
    ((List.finRange 8).map (controlRoots i)).Nodup ∧
    ((controlRoots i 6+controlRoots i 2)/2)^3<corner i ∧
    corner i<(controlRoots i 6+controlRoots i 2)^3 ∧
    (∀ j, ∑ k, controlVals i j k = ∑ k, controlVals i 0 k) ∧
    (∀ j, ∑ k, controlVals i k j = ∑ k, controlVals i 0 k) ∧
    cubeRat (corner i)=false := by
  fin_cases i <;> decide +kernel

theorem controls_no_ninth (i : Fin 3) (r : ℚ) : r^3 ≠ corner i := by
  intro e
  have h := (controls i).2.2.2.2.2.2.2
  rw [←e,cubeRat_of_cube] at h
  contradiction

end OMA.WitnessNinthSumJoin

#print axioms OMA.WitnessNinthSumJoin.euler_overlap
#print axioms OMA.WitnessNinthSumJoin.form_identity
#print axioms OMA.WitnessNinthSumJoin.projective_excludes
#print axioms OMA.WitnessNinthSumJoin.labels_exact
#print axioms OMA.WitnessNinthSumJoin.verified
#print axioms OMA.WitnessNinthSumJoin.no_quotient_lift
#print axioms OMA.WitnessNinthSumJoin.reflected_normalized
#print axioms OMA.WitnessNinthSumJoin.no_reflected_completion
#print axioms OMA.WitnessNinthSumJoin.controls
#print axioms OMA.WitnessNinthSumJoin.controls_no_ninth
