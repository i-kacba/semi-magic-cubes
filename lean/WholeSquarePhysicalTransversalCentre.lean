import WholeSquarePhysicalTransversalScales

/-! Prime powers of the centre are paid for by a short step or one of its
two physical line contents. -/
namespace OMA.SemiMagicCubes.WholeSquarePhysicalTransversalCentre

open ResearchClaims WholeSquareProjectiveTransversalGrowth
open WholeSquarePhysicalTransversalBridge WholeSquarePhysicalTransversalScales

def rowContent (g : Grid ℤ) := (c g).natAbs.gcd ((d g).natAbs.gcd (f g).natAbs)
def colContent (g : Grid ℤ) := (b g).natAbs.gcd ((d g).natAbs.gcd (i g).natAbs)

def numeratorLcm (g : Grid ℤ) := (leftRatio g).num.natAbs.lcm (rightRatio g).num.natAbs

private theorem numerator_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < numeratorLcm g := by
  have e := (minimum_factorization hg).1
  exact Nat.pos_of_dvd_of_pos ⟨commonDepth g,e.trans (Nat.mul_comm _ _)⟩ (score_pos hg 1)

private theorem upper_rect_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    ((rightRatio g).num.natAbs:ℤ)*(f g*i g) = ((rightRatio g).den:ℤ)*(d g*Z g) := by
  let n := (rightRatio g).num.natAbs
  let r := (rightRatio g).den
  let G : ℤ := WholeSquareProjectiveTransversalFiniteness.transversalContent g
  obtain ⟨_,k,_,q⟩ := actual_depths hg
  have cmp : n*score g rightSwap=r*score g 1 := by rw [q,k]; dsimp [n,r]; ac_rfl
  have cmpz : (n:ℤ)*(score g rightSwap:ℤ)=(r:ℤ)*(score g 1:ℤ) := by exact_mod_cast cmp
  have c := congrArg (fun z : ℤ => G*z) cmpz
  have tid := score_product hg 1
  have ts := score_product hg rightSwap
  change G*(score g 1:ℤ)=a g*d g*Z g at tid
  change G*(score g rightSwap:ℤ)=a g*f g*i g at ts
  apply mul_left_cancel₀ (hg.2.1 0 0).ne'
  linear_combination c - (n:ℤ)*ts + (r:ℤ)*tid

private theorem numerator_divisibilities {g : Grid ℤ} (hg : SortedRootGrid g) :
    a g*d g ∣ (numeratorLcm g:ℤ)*b g*c g ∧
    Z g*d g ∣ (numeratorLcm g:ℤ)*f g*i g := by
  have lift {x y r : ℤ} {n N : ℕ} (e : (n:ℤ)*y=r*x) (dv : n∣N) : x∣(N:ℤ)*y := by
    obtain ⟨l,hl⟩ := dv
    refine ⟨r*l,?_⟩
    rw [hl,Nat.cast_mul]
    linear_combination (l:ℤ)*e
  constructor
  · simpa only [numeratorLcm,mul_assoc] using lift (lower_rect_product hg)
      (Nat.dvd_lcm_left (leftRatio g).num.natAbs (rightRatio g).num.natAbs)
  · simpa only [numeratorLcm,mul_assoc,mul_comm (d g) (Z g)] using lift (upper_rect_product hg)
      (Nat.dvd_lcm_right (leftRatio g).num.natAbs (rightRatio g).num.natAbs)

private theorem vd {x : ℤ} {p t : ℕ} (hp : p.Prime) (xp : 0 < x) :
    (↑(p^t):ℤ) ∣ x ↔ t ≤ x.natAbs.factorization p :=
  Int.natCast_dvd.trans (hp.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr xp.ne').ne')

/-- A cube rectangle prevents a deep middle-root factor from being split
between two shallow entries of the opposite pair. -/
theorem power_on_pair {a b c d : ℤ} {n p t : ℕ} (hp : p.Prime) (np : 0<n)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d)
    (eq : a^3+d^3=b^3+c^3) (hd : a*d ∣ (n:ℤ)*b*c)
    (depth : t+n.factorization p≤d.natAbs.factorization p) :
    (↑(p^t):ℤ) ∣ b ∨ (↑(p^t):ℤ) ∣ c := by
  let A := a.natAbs
  let B := b.natAbs
  let C := c.natAbs
  let D := d.natAbs
  have az : A≠0 := (Int.natAbs_pos.mpr ap.ne').ne'
  have bz : B≠0 := (Int.natAbs_pos.mpr bp.ne').ne'
  have cz : C≠0 := (Int.natAbs_pos.mpr cp.ne').ne'
  have dz : D≠0 := (Int.natAbs_pos.mpr dp.ne').ne'
  have dv : A*D ∣ n*B*C := by
    obtain ⟨j,hj⟩ := hd
    exact ⟨j.natAbs,by simpa only [A,B,C,D,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hj⟩
  have cmp := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd
    (mul_ne_zero az dz) (mul_ne_zero (mul_ne_zero np.ne' bz) cz)).mpr dv) p
  simp only [Nat.factorization_mul az dz,Nat.factorization_mul (mul_ne_zero np.ne' bz) cz,
    Nat.factorization_mul np.ne' bz,Finsupp.add_apply] at cmp
  rw [vd hp bp,vd hp cp]
  by_contra no
  push Not at no
  let w := min (B.factorization p) (C.factorization p)
  have bd : (↑(p^w):ℤ) ∣ b := (vd hp bp).mpr (min_le_left _ _)
  have cd : (↑(p^w):ℤ) ∣ c := (vd hp cp).mpr (min_le_right _ _)
  have dd : (↑(p^w):ℤ) ∣ d := (vd hp dp).mpr (by dsimp [w,B,C,D] at *; omega)
  have ae : a^3=b^3+c^3-d^3 := by linear_combination eq
  have cube : (↑(p^w):ℤ)^3 ∣ a^3 := by
    rw [ae]
    exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd bd 3) (pow_dvd_pow_of_dvd cd 3)) (pow_dvd_pow_of_dvd dd 3)
  have wa : w≤A.factorization p := (vd hp ap).mp ((Int.pow_dvd_pow_iff (by decide : 3≠0)).mp cube)
  dsimp [A,B,C,D,w] at *
  omega

/-- After removing the valuation of the lcm of the two reduced numerators, every prime
power of the centre divides a short exterior step or a middle line content. -/
theorem centre_depth {g : Grid ℤ} (hg : SortedRootGrid g) {p t : ℕ} (hp : p.Prime)
    (depth : t+(numeratorLcm g).factorization p≤(d g).natAbs.factorization p) :
    (p^t ∣ (f g-e g : ℤ).natAbs ∨ p^t ∣ (i g-h g : ℤ).natAbs) ∨
    (p^t ∣ rowContent g ∨ p^t ∣ colContent g) := by
  obtain ⟨de,ze,_,_,_⟩ := physical_cubes hg
  obtain ⟨deD,zeD⟩ := numerator_divisibilities hg
  have pos := hg.2.1
  have kp := numerator_pos hg
  have low := power_on_pair hp kp (pos 0 0) (pos 0 1) (pos 1 0) (pos 1 1)
    ((add_comm _ _).trans de) deD depth
  have high := power_on_pair hp kp (pos 2 2) (pos 1 2) (pos 2 1) (pos 1 1)
    ze zeD depth
  have dd : (↑(p^t):ℤ) ∣ d g := (vd hp (pos 1 1)).mpr ((Nat.le_add_right t _).trans depth)
  have ee : (e g)^3=(f g)^3+(b g)^3-(d g)^3 := by
    linear_combination -(AxialSearch.rectangle hg 1 0 2 1)
  have he : (h g)^3=(i g)^3+(c g)^3-(d g)^3 := by
    linear_combination -(AxialSearch.rectangle hg 2 1 1 0)
  have finish {x y z : ℤ} (xp : (↑(p^t):ℤ)∣x) (yp : (↑(p^t):ℤ)∣y)
      (eq : z^3=x^3+y^3-(d g)^3) : p^t ∣ (x-z).natAbs := by
    have q : (↑(p^t):ℤ)^3 ∣ z^3 := by
      rw [eq]
      exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd xp 3) (pow_dvd_pow_of_dvd yp 3))
        (pow_dvd_pow_of_dvd dd 3)
    exact Int.natCast_dvd.mp (dvd_sub xp ((Int.pow_dvd_pow_iff (by decide : 3≠0)).mp q))
  rcases low with bD|cD <;> rcases high with fD|iD
  · exact Or.inl (Or.inl (finish fD bD ee))
  · exact Or.inr (Or.inr (Nat.dvd_gcd (Int.natCast_dvd.mp bD)
      (Nat.dvd_gcd (Int.natCast_dvd.mp dd) (Int.natCast_dvd.mp iD))))
  · exact Or.inr (Or.inl (Nat.dvd_gcd (Int.natCast_dvd.mp cD)
      (Nat.dvd_gcd (Int.natCast_dvd.mp dd) (Int.natCast_dvd.mp fD))))
  · exact Or.inl (Or.inr (finish iD cD he))

theorem centre_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (d g).natAbs ∣ numeratorLcm g *
      (((f g-e g : ℤ).natAbs.lcm (i g-h g : ℤ).natAbs).lcm ((rowContent g).lcm (colContent g))) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p t hp td
  have kp := numerator_pos hg
  have dp := (Int.natAbs_pos.mpr (hg.2.1 1 1).ne').ne'
  have ht := (hp.pow_dvd_iff_le_factorization dp).mp td
  by_cases cap : t≤(numeratorLcm g).factorization p
  · exact dvd_mul_of_dvd_left ((hp.pow_dvd_iff_le_factorization kp.ne').mpr cap) _
  let m := (numeratorLcm g).factorization p
  let t' := t-m
  have sub : t'+m=t := by dsimp [t',m] at *; omega
  have choice := centre_depth hg hp (show t'+m≤_ from sub ▸ ht)
  have dv : p^t' ∣ (((f g-e g : ℤ).natAbs.lcm (i g-h g : ℤ).natAbs).lcm
      ((rowContent g).lcm (colContent g))) := by
    rcases choice with (v|h)|(r|c)
    · exact v.trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
    · exact h.trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))
    · exact r.trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
    · exact c.trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  have dm : p^m ∣ numeratorLcm g := (hp.pow_dvd_iff_le_factorization kp.ne').mpr le_rfl
  rw [←sub,add_comm t' m,pow_add]
  exact Nat.mul_dvd_mul dm dv

#print axioms numerator_divisibilities
#print axioms power_on_pair
#print axioms centre_depth
#print axioms centre_dvd
end OMA.SemiMagicCubes.WholeSquarePhysicalTransversalCentre
