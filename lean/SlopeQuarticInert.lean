import SlopeQuarticLocalClasses
import EdgeProductGluing

/-! Slopes in a fixed cube class specialize to a single direction at each good inert
prime where the valuation of the class is nonzero modulo three. -/

namespace OMA.SemiMagicCubes.SlopeQuarticInert

open SlopeQuarticFibers SlopeQuarticIntegral SlopeQuarticLocalClasses

variable {p : ℕ} [Fact p.Prime]

private theorem inert_units {u v m n Y : ZMod p} (hi : p%3=2)
    (g : goodShape u v) (prim : m≠0 ∨ n≠0) (h : Y^2=radicand u v m n) :
    direction m n≠0 ∧ norm m n≠0 := by
  obtain ⟨two,_,un,vn,uv,_⟩ := g
  have anis {x y : ZMod p} (eq : x^2+x*y+y^2=0) :=
    EdgeGluing.inert_quadratic_residue hi eq
  have nz : norm m n≠0 := by
    intro z
    have eq : m^2+m*(-n)+(-n)^2=0 := by unfold SlopeQuarticIntegral.norm at z; linear_combination z
    obtain ⟨a,b⟩ := anis eq
    exact prim.elim (fun h => h a) (fun h => h (neg_eq_zero.mp b))
  refine ⟨?_,nz⟩
  intro z
  let L := v*n^2-u*m^2
  have eq : (Y-L)^2+(Y-L)*(2*L)+(2*L)^2=0 := by
    unfold radicand at h
    change m*n*(n-m)=0 at z
    dsimp [L]
    linear_combination h+12*u*v*(n-m)*z
  have lz := (mul_eq_zero.mp (anis eq).2).resolve_left two
  change v*n^2-u*m^2=0 at lz
  rcases mul_eq_zero.mp z with d|d
  · rcases mul_eq_zero.mp d with m0|n0
    · simp [m0,vn] at lz
      exact prim.elim (fun h => h m0) (fun h => h lz)
    · simp [n0,un] at lz
      exact prim.elim (fun h => h lz) (fun h => h n0)
  · have same := sub_eq_zero.mp d
    rw [same,←sub_mul] at lz
    have m0 := pow_eq_zero_iff (n:=2) (by decide) |>.mp
      ((mul_eq_zero.mp lz).resolve_left (sub_ne_zero.mpr (sub_ne_zero.mp uv).symm))
    exact prim.elim (fun h => h m0) (fun h => h (same.trans m0))

private theorem trivial_of_unit {a : ℤ} (ha : (a:ZMod p)≠0) : intChar p a=0 := by
  have nd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mp ha
  simp [intChar,charAt,padicValInt.eq_zero_of_not_dvd nd]

theorem pole_class {u v m n : ℤ} {C : ℚ} (hi : p%3=2) (vp : 0 < v) (np : 0 < n)
    (g : goodShape (u:ZMod p) v) (prim : (m:ZMod p)≠0 ∨ (n:ZMod p)≠0)
    (row : (m:ℚ)/n ∈ slopesInClass ((u:ℚ)/v) C) (hc : charAt p C≠0) :
    intChar p (pole u v m n)=charAt p C := by
  have test := class_test vp np g prim row
  obtain ⟨y,d,pt,_,_⟩ := row
  obtain ⟨Y,_,ys,_⟩ := clear_denominators vp.ne' np.ne' pt.2.2.2.2.2.1
  have zys : (Y:ZMod p)^2=radicand (u:ZMod p) v m n := by
    simpa [radicand] using congrArg (Int.castRingHom (ZMod p)) ys
  obtain ⟨du,nu⟩ := inert_units hi g prim zys
  have dz : intChar p (direction m n)=0 := trivial_of_unit (by simpa [direction] using du)
  have nz : intChar p (norm m n)=0 := trivial_of_unit (by simpa [SlopeQuarticIntegral.norm] using nu)
  rw [dz,nz,zero_add,zero_add] at test
  exact (test.resolve_right hc).symm

/-- If the class valuation is 1 or 2 modulo 3, the corresponding full power of p
divides the same linear expression for every slope in the class. -/
theorem pole_power {u v m n : ℤ} {C : ℚ} (hi : p%3=2) (vp : 0 < v) (np : 0 < n)
    (g : goodShape (u:ZMod p) v) (prim : (m:ZMod p)≠0 ∨ (n:ZMod p)≠0)
    (row : (m:ℚ)/n ∈ slopesInClass ((u:ℚ)/v) C) (hc : charAt p C≠0) :
    (p:ℤ)^(charAt p C).val ∣ u*m-v*n := by
  have eq := congrArg ZMod.val (pole_class hi vp np g prim row hc)
  simp only [intChar,charAt,padicValRat.of_int,Int.cast_natCast,ZMod.val_natCast] at eq
  rw [←show (padicValInt p (pole u v m n))%3=(charAt p C).val from eq]
  apply dvd_trans (pow_dvd_pow _ (Nat.mod_le _ _))
  exact padicValInt_dvd _

/-- Any two rational slopes in the class agree projectively modulo the indicated prime power. -/
theorem pair_power {u v : ℤ} {q r C : ℚ} (hi : p%3=2) (vp : 0 < v)
    (g : goodShape (u:ZMod p) v) (hq : q ∈ slopesInClass ((u:ℚ)/v) C)
    (hr : r ∈ slopesInClass ((u:ℚ)/v) C) (hc : charAt p C≠0) :
    (p:ℤ)^(charAt p C).val ∣ q.num*r.den-r.num*q.den := by
  have one {s : ℚ} (hs : s ∈ slopesInClass ((u:ℚ)/v) C) :
      (p:ℤ)^(charAt p C).val ∣ u*s.num-v*s.den := by
    apply pole_power hi vp (show (0:ℤ)<s.den by exact_mod_cast s.den_pos) g (rat_primitive p s) _ hc
    simpa only [Int.cast_natCast,Rat.num_div_den] using hs
  have nd := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).not.mp g.2.2.1
  have cp := ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible.isCoprime_or_dvd u).resolve_right nd
  apply cp.pow_left.dvd_of_dvd_mul_left
  have eq : u*(q.num*r.den-r.num*q.den) =
      (u*q.num-v*q.den)*r.den-(u*r.num-v*r.den)*q.den := by ring
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_left (one hq) _) (dvd_mul_of_dvd_left (one hr) _)

#print axioms pair_power
#print axioms pole_class
#print axioms pole_power

end OMA.SemiMagicCubes.SlopeQuarticInert
