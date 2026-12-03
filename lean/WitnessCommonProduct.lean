import WitnessMovedArmControl

/-! Fixed products of two cube complements and their two elliptic quotients. -/

namespace OMA.WitnessCommonProduct

open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)

def comp (r : ℚ) : ℚ := 1-r^3
def product (p : Point) : ℚ := comp p.1 * comp p.2
def discriminant (Q X : ℚ) : ℚ := X^6+(4*Q-2)*X^3+1
def ordinate (p : Point) : ℚ := 1+(p.1/p.2)^3-2*p.1^3

theorem sextic {r s : ℚ} (hs : s≠0) :
    (ordinate (r,s))^2 = discriminant (product (r,s)) (r/s) := by
  simp only [ordinate,product,comp,discriminant,div_pow]
  field_simp [hs]
  ring

def rootSquare (q : ℚ) : ℚ := (q.num.natAbs.sqrt:ℚ)/q.den.sqrt

theorem rootSquare_sq {r : ℚ} (hr : 0 ≤ r) : rootSquare (r^2)=r := by
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  rw [rootSquare,Rat.num_pow,Rat.den_pow,Int.natAbs_pow,Nat.sqrt_eq',Nat.sqrt_eq']
  have e : ((r.num.natAbs:ℕ):ℚ)=r.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn]
  rw [e,Rat.num_div_den]

def sqrt? (q : ℚ) : Option ℚ :=
  let v := rootSquare q
  if v^2=q then some v else none

theorem sqrt_of_square {r : ℚ} (hr : 0≤r) : sqrt? (r^2)=some r := by
  simp [sqrt?,rootSquare_sq hr]

def branch (X Y : ℚ) : Point :=
  let S := (1+X^3-Y)/(2*X^3)
  (X^3*S,S)

def checkedBranch (p : Point) : Bool :=
  decide (0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1) &&
    (cubeRat p.1 && cubeRat p.2)

def decode (Q X : ℚ) : List Point :=
  match sqrt? (discriminant Q X) with
  | none => []
  | some Y => ([branch X Y,branch X (-Y)]).filter checkedBranch

theorem physical_factor {r s : ℚ} (hr : 0 < r) (hrs : r ≤ s) (hs : s < 1) :
    (r^3,s^3) ∈ decode (product (r,s)) (r/s) := by
  have hs₀ : 0 < s := hr.trans_le hrs
  have hr₁ := hrs.trans_lt hs
  have cp := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have ys : 0 < ordinate (r,s) := by
    have e : ordinate (r,s) = (1-r^3)+(r/s)^3*(1-s^3) := by
      simp only [ordinate,Prod.fst,Prod.snd,div_pow]
      field_simp [hs₀.ne'] <;> ring
    rw [e]
    have r₁ : r^3 < 1 := by simpa using cp hr₁
    have s₁ : s^3 < 1 := by simpa using cp hs
    exact add_pos (sub_pos.mpr r₁) (mul_pos (pow_pos (div_pos hr hs₀) 3) (sub_pos.mpr s₁))
  have hsqrt : sqrt? (discriminant (product (r,s)) (r/s))=some (ordinate (r,s)) := by
    rw [←sextic hs₀.ne',sqrt_of_square ys.le]
  have e : branch (r/s) (ordinate (r,s))=(r^3,s^3) := by
    simp only [branch,ordinate,Prod.fst,Prod.snd,div_pow,Prod.mk.injEq]
    constructor <;> field_simp [hr.ne',hs₀.ne'] <;> ring
  have rr : r^3 < 1 := by simpa using cp hr₁
  have ss : s^3 < 1 := by simpa using cp hs
  simp [decode,hsqrt,e,checkedBranch,pow_pos hr 3,pow_pos hs₀ 3,rr,ss,cubeRat_of_cube]

def epsilon (plus : Bool) : ℚ := if plus then 1 else -1
def alpha (Q : ℚ) (plus : Bool) : ℚ := if plus then 4*(Q-1) else 4*Q
def coeff (Q : ℚ) (plus : Bool) : ℚ := -6*epsilon plus*alpha Q plus-27
def constant (Q : ℚ) (plus : Bool) : ℚ := (alpha Q plus)^2+18*epsilon plus*alpha Q plus+54
def trace (X : ℚ) : ℚ := X+1/X
def shift (plus : Bool) (X : ℚ) : ℚ := trace X+2*epsilon plus
def weierstrass (Q : ℚ) (plus : Bool) (X Y : ℚ) : Point :=
  let z := shift plus X
  (3+alpha Q plus/z,alpha Q plus*(Y*(X+epsilon plus)/X^2)/z^2)

theorem elliptic_quotient {Q X Y : ℚ} (plus : Bool) (hx : X≠0)
    (hz : shift plus X≠0) (hy : Y^2=discriminant Q X) :
    let p := weierstrass Q plus X Y
    p.2^2=p.1^3+coeff Q plus*p.1+constant Q plus := by
  let z := shift plus X
  let a := alpha Q plus
  let e := epsilon plus
  let v := Y*(X+e)/X^2
  have hv : v^2=z*(z^3-6*e*z^2+9*z+a) := by
    dsimp only [v,e,z,a]
    cases plus <;>
      simp [epsilon,shift,trace,alpha,div_pow,mul_pow,hy,discriminant] <;>
      field_simp [hx] <;> ring
  change (a*v/z^2)^2=(3+a/z)^3+(-6*e*a-27)*(3+a/z)+(a^2+18*e*a+54)
  rw [div_pow,mul_pow,hv]
  field_simp [show z≠0 from hz]
  ring

def fromTrace (u : ℚ) : Option ℚ :=
  if u<2 then none else (sqrt? (u^2-4)).map (fun d => (u-d)/2)

theorem trace_recovers {X : ℚ} (hx : 0<X) (hx' : X≤1) :
    fromTrace (trace X)=some X := by
  have h := hx.ne'
  have one : (1:ℚ)≤1/X := (le_div_iff₀ hx).mpr (by simpa using hx')
  have d : 0 ≤ 1/X-X := sub_nonneg.mpr (hx'.trans one)
  have delta : (trace X)^2-4=(1/X-X)^2 := by unfold trace; field_simp [h]; ring
  have t : 2 ≤ trace X := by
    have e : trace X-2=(X-1)^2/X := by unfold trace; field_simp [h]; ring
    apply sub_nonneg.mp
    rw [e]
    positivity
  unfold fromTrace
  rw [if_neg t.not_gt,delta,sqrt_of_square d]
  simp only [Option.map_some,Option.some.injEq,trace]
  ring

theorem quotient_trace {Q X Y : ℚ} {plus : Bool}
    (hα : alpha Q plus≠0) (_hz : shift plus X≠0) :
    alpha Q plus/((weierstrass Q plus X Y).1-3)-2*epsilon plus=trace X := by
  change alpha Q plus/(3+alpha Q plus/shift plus X-3)-2*epsilon plus=trace X
  have e : 3+alpha Q plus/shift plus X-3=alpha Q plus/shift plus X := by ring
  rw [e]
  field_simp [hα]
  unfold shift
  ring

end OMA.WitnessCommonProduct

#print axioms OMA.WitnessCommonProduct.sextic
#print axioms OMA.WitnessCommonProduct.physical_factor
#print axioms OMA.WitnessCommonProduct.elliptic_quotient
#print axioms OMA.WitnessCommonProduct.trace_recovers
#print axioms OMA.WitnessCommonProduct.quotient_trace

