import SlopeQuarticLocalClasses

/-! At a good prime where the target valuation is nonzero modulo three, a single
homogeneous sextic determines the valuation residue on every projective chart. -/

namespace OMA.SemiMagicCubes.SlopeQuarticRamification

open SlopeQuarticFibers SlopeQuarticIntegral SlopeQuarticLocalClasses

def sextic {R : Type*} [CommRing R] (u v m n : R) : R :=
  direction m n * pole u v m n * norm m n

private theorem units_at_direction {K : Type*} [Field K] {u v m n : K}
    (g : goodShape u v) (prim : m≠0 ∨ n≠0) (hd : direction m n=0) :
    pole u v m n≠0 ∧ norm m n≠0 := by
  obtain ⟨_,_,un,vn,uv,_⟩ := g
  rcases mul_eq_zero.mp hd with d|d
  · rcases mul_eq_zero.mp d with h|h
    · subst m
      have hn : n≠0 := prim.resolve_left (by simp)
      simp [pole,SlopeQuarticIntegral.norm,vn,hn]
    · subst n
      have hm : m≠0 := prim.resolve_right (by simp)
      simp [pole,SlopeQuarticIntegral.norm,un,hm]
  · have eq := sub_eq_zero.mp d
    subst n
    have hm : m≠0 := prim.elim id id
    simpa [pole,SlopeQuarticIntegral.norm,←sub_mul,←sq,hm] using mul_ne_zero uv hm

private theorem norm_unit_at_pole {K : Type*} [Field K] {u v m n : K}
    (g : goodShape u v) (prim : m≠0 ∨ n≠0) (e : pole u v m n=0) : norm m n≠0 := by
  have hn : n≠0 := by
    rintro rfl
    simp [pole,g.2.2.1] at e
    simp [e] at prim
  have eq : u^2*norm m n = pole u v m n*(u*m+(v-u)*n)+norm u v*n^2 := by
    unfold pole SlopeQuarticIntegral.norm
    ring
  intro z
  rw [e,z,mul_zero,zero_mul,zero_add] at eq
  exact mul_ne_zero g.2.2.2.2.2 (pow_ne_zero _ hn) eq.symm

variable {p : ℕ} [Fact p.Prime]

private theorem unit_char {a : ℤ} (ha : (a:ZMod p)≠0) : intChar p a=0 := by
  have nd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mp ha
  simp [intChar,charAt,padicValInt.eq_zero_of_not_dvd nd]

private theorem mul_char {a b : ℤ} (ha : a≠0) (hb : b≠0) :
    intChar p (a*b)=intChar p a+intChar p b := by
  simp [intChar,charAt,padicValRat.mul (by exact_mod_cast ha : (a:ℚ)≠0)
    (by exact_mod_cast hb : (b:ℚ)≠0)]

/-- This valuation identity holds for split and inert primes and includes the chart at infinity. -/
theorem sextic_class {u v m n : ℤ} {C : ℚ} (vp : 0<v) (np : 0<n)
    (g : goodShape (u:ZMod p) v) (prim : (m:ZMod p)≠0 ∨ (n:ZMod p)≠0)
    (row : (m:ℚ)/n ∈ slopesInClass ((u:ℚ)/v) C) (hc : charAt p C≠0) :
    intChar p (sextic u v m n)=charAt p C := by
  have t := class_test vp np g prim row
  obtain ⟨_,_,pt,_,_⟩ := row
  have vn : 0<(v:ℚ) := by exact_mod_cast vp
  have nn : 0<(n:ℚ) := by exact_mod_cast np
  have mp : 0 < m := by exact_mod_cast (div_pos_iff_of_pos_right nn).mp pt.1
  have mn : m < n := by exact_mod_cast (div_lt_one nn).mp pt.2.1
  have ep : 0<pole u v m n := by
    have lo := pt.2.2.1
    rw [div_mul_div_comm,lt_div_iff₀ (mul_pos vn nn),one_mul] at lo
    exact sub_pos.mpr (by exact_mod_cast lo)
  have dn : 0<direction m n := mul_pos (mul_pos mp np) (sub_pos.mpr mn)
  have nz : 0<norm m n := by
    rw [show norm m n=(n-m)^2+m*n by unfold SlopeQuarticIntegral.norm; ring]
    positivity
  rw [sextic,mul_char (mul_ne_zero dn.ne' ep.ne') nz.ne',mul_char dn.ne' ep.ne']
  by_cases d : direction (m:ZMod p) n=0
  · obtain ⟨e,b⟩ := units_at_direction g prim d
    have ez := unit_char (p:=p) (a:=pole u v m n) (by simpa [pole] using e)
    have bz := unit_char (p:=p) (a:=norm m n) (by simpa [SlopeQuarticIntegral.norm] using b)
    simpa only [ez,bz,add_zero,or_self,eq_comm] using t
  · have dz := unit_char (p:=p) (a:=direction m n) (by simpa [direction] using d)
    rw [dz,zero_add,zero_add] at t
    rw [dz,zero_add]
    by_cases e : pole (u:ZMod p) v m n=0
    · have b := norm_unit_at_pole g prim e
      have bz := unit_char (p:=p) (a:=norm m n) (by simpa [SlopeQuarticIntegral.norm] using b)
      rw [bz] at t
      simpa only [bz,add_zero] using (t.resolve_right hc).symm
    · have ez := unit_char (p:=p) (a:=pole u v m n) (by simpa [pole] using e)
      rw [ez] at t
      simpa only [ez,zero_add] using (t.resolve_left hc).symm

/-- Above a valuation residue e, divisibility by the next power forces two more powers. -/
theorem skip_two_powers {a : ℤ} {e j : ℕ} (he : e<3)
    (hval : intChar p a=(e:ZMod 3)) (h : (p:ℤ)^(3*j+e+1) ∣ a) :
    (p:ℤ)^(3*j+e+3) ∣ a := by
  have r := congrArg ZMod.val hval
  simp only [intChar,charAt,padicValRat.of_int,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt he] at r
  rw [padicValInt_dvd_iff] at h ⊢
  rcases h with z|lower
  · exact Or.inl z
  · right
    omega

#print axioms sextic_class
#print axioms skip_two_powers

end OMA.SemiMagicCubes.SlopeQuarticRamification
