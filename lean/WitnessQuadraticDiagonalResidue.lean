import WitnessQuadraticDiagonal

/-! Projective residue exclusions for the residual cubics. -/

namespace OMA.WitnessQuadraticDiagonal

open OMA.WitnessMovingWeight (homogeneous homogeneous_congr)

structure IntegralCubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def IntegralCubic.coeffs (g : IntegralCubic) : List ℤ := [g.d,g.c,g.b,g.a]
def IntegralCubic.eval (g : IntegralCubic) (x : ℚ) : ℚ :=
  ((g.a*x+g.b)*x+g.c)*x+g.d

def Cubic.scale (g : Cubic) : ℚ := (g.a.den:ℚ)*g.b.den*g.c.den*g.d.den
def Cubic.cleared (g : Cubic) : IntegralCubic :=
  ⟨g.a.num*g.b.den*g.c.den*g.d.den,g.b.num*g.a.den*g.c.den*g.d.den,
   g.c.num*g.a.den*g.b.den*g.d.den,g.d.num*g.a.den*g.b.den*g.c.den⟩

theorem num_eq_mul_den (x : ℚ) : (x.num:ℚ)=x*(x.den:ℚ) :=
  (div_eq_iff (by exact_mod_cast x.den_nz)).mp (Rat.num_div_den x)

theorem cleared_eval (g : Cubic) (x : ℚ) : g.cleared.eval x=g.scale*g.eval x := by
  unfold IntegralCubic.eval Cubic.cleared Cubic.scale Cubic.eval
  dsimp
  push_cast
  rw [num_eq_mul_den g.a,num_eq_mul_den g.b,num_eq_mul_den g.c,num_eq_mul_den g.d]
  ring

theorem homogeneous_eval (g : IntegralCubic) (x : ℚ) :
    (homogeneous g.coeffs x.num x.den:ℚ)=g.eval x*(x.den:ℚ)^3 := by
  unfold IntegralCubic.coeffs IntegralCubic.eval
  norm_num [homogeneous]
  rw [num_eq_mul_den x]
  ring

def projectivePass (g : IntegralCubic) (p : ℕ) (u v : ℕ) : Bool :=
  (u==0 && v==0) || (homogeneous g.coeffs u v)%(p:ℤ) != 0

def rejects (g : IntegralCubic) (p : ℕ) : Bool :=
  (List.range p).all fun u => (List.range p).all fun v => projectivePass g p u v

theorem residue_excludes {g : Cubic} {p : ℕ} (hp : 1<p) (hc : rejects g.cleared p=true)
    {x : ℚ} : g.eval x≠0 := by
  intro hx
  have hg := homogeneous_eval g.cleared x
  rw [cleared_eval,hx,mul_zero,zero_mul] at hg
  have hzero : homogeneous g.cleared.coeffs x.num x.den=0 := by exact_mod_cast hg
  let u := (x.num%(p:ℤ)).toNat
  let v := ((x.den:ℤ)%(p:ℤ)).toNat
  have hpos : 0<(p:ℤ) := by exact_mod_cast (show 0<p by omega)
  have hu : (u:ℤ)=x.num%(p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hv : (v:ℤ)=(x.den:ℤ)%(p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hul : u<p := by have oh := Int.emod_lt_of_pos x.num hpos; omega
  have hvl : v<p := by have oh := Int.emod_lt_of_pos (x.den:ℤ) hpos; omega
  have htest := List.all_eq_true.mp (List.all_eq_true.mp hc u (List.mem_range.mpr hul))
    v (List.mem_range.mpr hvl)
  have hcub := homogeneous_congr (Int.mod_modEq x.num (p:ℤ))
    (Int.mod_modEq (x.den:ℤ) (p:ℤ)) g.cleared.coeffs
  rw [←hu,←hv,hzero] at hcub
  have hz : (homogeneous g.cleared.coeffs u v)%(p:ℤ)=0 := by simpa [Int.ModEq] using hcub
  simp [projectivePass,hz] at htest
  obtain ⟨huz,hvz⟩ := htest
  have hu₀ : x.num%(p:ℤ)=0 := by omega
  have hv₀ : (x.den:ℤ)%(p:ℤ)=0 := by omega
  have dnum : p ∣ x.num.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hu₀)
  have dden : p ∣ x.den := by exact_mod_cast (Int.dvd_of_emod_eq_zero hv₀)
  have hd := Nat.dvd_gcd dnum dden
  have hcop : Nat.gcd x.num.natAbs x.den=1 := x.reduced
  rw [hcop] at hd
  exact (by omega : p≠1) (Nat.dvd_one.mp hd)

end OMA.WitnessQuadraticDiagonal

#print axioms OMA.WitnessQuadraticDiagonal.cleared_eval
#print axioms OMA.WitnessQuadraticDiagonal.homogeneous_eval
#print axioms OMA.WitnessQuadraticDiagonal.residue_excludes
