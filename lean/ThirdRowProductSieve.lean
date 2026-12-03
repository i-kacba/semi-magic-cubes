import FourthLabelHeight
import ThirdRowProductData

/-! A bounded product of the three difference denominators leaves a finite
search in the two smallest, with the largest recovered by exact cube root. -/

namespace OMA.SemiMagicCubes.ThirdRowProduct

open RowLabelDenominators ThirdRowOnePart

theorem mem_candidates (r : Row) (i : Fin 4) {hi : ℕ}
    (lo : 97 < r.rootDen i) (upper : r.rootDen i ≤ hi) : r.rootDen i ∈ candidates hi := by
  obtain ⟨r3,r2⟩ := ExclusiveDiagonalSieveRow.rootDen_mod r i
  have res : r.rootDen i%6=1 := by omega
  apply List.mem_filter.mpr
  refine ⟨ThirdRowOnePart.mem_roots (by omega) res upper, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨lo, ?_⟩
  apply List.all_eq_true.mpr
  intro p hp
  have facts : ∀ l ∈ inert, l.Prime ∧ l%3≠1 := by decide +kernel
  obtain ⟨pp,ns⟩ := facts p hp
  apply bne_iff_ne.mpr
  intro z
  exact ns (((r.prime_dvd_rootDen_iff pp i).mp (Nat.dvd_of_mod_eq_zero z)).2.1)

private theorem bits_cube (z : ℕ) : cubeBits (z^3) = true := by
  have bit {m mask : ℕ} (mp : 0 < m)
      (cert : ∀ i : Fin m, mask.testBit (i.val^3%m)=true) :
      mask.testBit (z^3%m)=true := by
    rw [Nat.pow_mod]
    exact cert ⟨z%m,Nat.mod_lt _ mp⟩
  simp only [cubeBits,Bool.and_eq_true]
  exact ⟨⟨bit (by decide) (by decide +kernel),bit (by decide) (by decide +kernel)⟩,
    bit (by decide) (by decide +kernel)⟩

private theorem caps {x y z : ℕ} (hx : 103 ≤ x) (hxy : x < y) (hyz : y < z)
    (bound : x*y*z ≤ limit) : x ≤ 464 ∧ y ≤ 1000 := by
  change x*y*z ≤ 100000000 at bound
  constructor
  · by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 465≤x by omega) (show 465≤y by omega)) (show 465≤z by omega)
    omega
  · by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul hx (show 1001≤y by omega)) (show 1001≤z by omega)
    omega

private theorem lane_excludes (r : Row) {i j k : Fin 4} {op : ℕ → ℕ → ℕ} {a b c : ℕ}
    (cert : lane op a b c = true) (ij : i≠j) (pos : 0<c)
    (hi : 97<r.rootDen i) (xy : r.rootDen i < r.rootDen j) (yz : r.rootDen j < r.rootDen k)
    (bound : r.rootDen i*r.rootDen j*r.rootDen k ≤ limit)
    (eq : op (a*r.rootDen i^3) (b*r.rootDen j^3) = c*r.rootDen k^3) : False := by
  have ri := ExclusiveDiagonalSieveRow.rootDen_mod r i
  obtain ⟨hx,hy⟩ := caps (by omega) xy yz bound
  have check := List.all_eq_true.mp (List.all_eq_true.mp cert _ (mem_candidates r i hi hx))
    _ (mem_candidates r j (hi.trans xy) hy)
  have gcd := (r.rootDen_coprime ij).gcd_eq_one
  have yy := (Nat.mul_le_mul_left (r.rootDen i*r.rootDen j) yz.le).trans bound
  obtain ⟨z3,z2⟩ := ExclusiveDiagonalSieveRow.rootDen_mod r k
  have z6 : r.rootDen k%6=1 := by omega
  simp [fits,xy,yy,gcd,eq,Nat.mul_div_cancel_left _ pos,Nat.nthRoot_pow (by decide : 3≠0),
    yz,bound,z6,bits_cube] at check

theorem product_of_check (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    (lo : ∀ i, 1 < r.rootDen i)
    (cert : clearClass (r.differences.twist 0) (r.differences.twist 1) (r.differences.twist 2) = true) :
    limit < r.rootDen 0*r.rootDen 1*r.rootDen 2 := by
  by_contra! bound
  let s := r.differences
  have e0 : s.q = s.twist 0*r.rootDen 0^3 := s.step_eq_twist 0
  have e1 : s.t = s.twist 1*r.rootDen 1^3 := s.step_eq_twist 1
  have e2 : s.v = s.twist 2*r.rootDen 2^3 := s.step_eq_twist 2
  have eq : s.twist 0*r.rootDen 0^3+s.twist 1*r.rootDen 1^3=s.twist 2*r.rootDen 2^3 := by
    rw [←e0,←e1,←e2]; rfl
  have pos (i : Fin 3) : 0<s.twist i := Nat.gcd_pos_of_pos_left _ (s.step_pos i)
  have ne (i j : Fin 4) (hn : i≠j) : r.rootDen i ≠ r.rootDen j := by
    intro same
    have cop := r.rootDen_coprime hn
    rw [←same,Nat.coprime_self] at cop
    exact (lo i).ne' cop
  have n01 := ne 0 1 (by decide)
  have n12 := ne 1 2 (by decide)
  have n02 := ne 0 2 (by decide)
  obtain ⟨h0,h1,h2⟩ := ThirdRowOnePart.three_large r hH hK lo
  change clearClass (s.twist 0) (s.twist 1) (s.twist 2) = true at cert
  simp only [clearClass,Bool.and_eq_true] at cert
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := cert
  have cases : (r.rootDen 0 < r.rootDen 1 ∧ r.rootDen 1 < r.rootDen 2) ∨
      (r.rootDen 1 < r.rootDen 0 ∧ r.rootDen 0 < r.rootDen 2) ∨
      (r.rootDen 0 < r.rootDen 2 ∧ r.rootDen 2 < r.rootDen 1) ∨
      (r.rootDen 2 < r.rootDen 0 ∧ r.rootDen 0 < r.rootDen 1) ∨
      (r.rootDen 1 < r.rootDen 2 ∧ r.rootDen 2 < r.rootDen 0) ∨
      (r.rootDen 2 < r.rootDen 1 ∧ r.rootDen 1 < r.rootDen 0) := by omega
  rcases cases with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact lane_excludes r a (by decide) (pos 2) h0 u v bound eq
  · exact lane_excludes r b (by decide) (pos 2) h1 u v (by simpa only [mul_assoc,mul_left_comm,mul_comm] using bound)
      (by omega)
  · exact lane_excludes r c (by decide) (pos 1) h0 u v (by simpa only [mul_assoc,mul_left_comm,mul_comm] using bound)
      (by omega)
  · exact lane_excludes r d (by decide) (pos 1) h2 u v (by simpa only [mul_assoc,mul_left_comm,mul_comm] using bound)
      (by omega)
  · exact lane_excludes r e (by decide) (pos 0) h1 u v (by simpa only [mul_assoc,mul_left_comm,mul_comm] using bound)
      (by omega)
  · exact lane_excludes r f (by decide) (pos 0) h2 u v (by simpa only [mul_assoc,mul_left_comm,mul_comm] using bound)
      (by omega)

#print axioms mem_candidates
#print axioms product_of_check

end OMA.SemiMagicCubes.ThirdRowProduct
