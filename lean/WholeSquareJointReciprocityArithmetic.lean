import WholeSquareJointReciprocityReduction

namespace OMA.SemiMagicCubes.WholeSquareJointReciprocity
open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalReduction

private def xCoord (a b : ℤ) := 12*gapQ a b
private def yCoord (a b : ℤ) := 36*(b+a)*gapQ a b
private def twist (a b : ℤ) := (-432)*(b^3-a^3)^2

/-- Rational divisibility on the twist of the integer edge (without choosing a generator). -/
def rationalMarkDiv (N : ℕ) (a b : ℤ) : Prop :=
  let D := (twist a b : ℚ)
  ∃ h : (curve D).toAffine.Nonsingular (xCoord a b : ℚ) (yCoord a b : ℚ),
    ∃ Q : (curve D).toAffine.Point, N • Q = .some _ _ h

theorem reduce_integer_mark {p N : ℕ} [Fact p.Prime] (h2 : (2:ZMod p)≠0)
    (h3 : (3:ZMod p)≠0) {a b : ℤ} (hne : (b:ZMod p)^3≠(a:ZMod p)^3)
    (hm : rationalMarkDiv N a b) : markDiv N (a:ZMod p) (b:ZMod p) := by
  let D := twist a b
  have g : Good p (D:ℚ) (D:ZMod p) := by
    refine ⟨by simp [Intg], Rat.cast_intCast _,h2,h3,?_⟩
    simp only [D,twist,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_pow,Int.cast_sub]
    rw [show (-432:ZMod p)=-(2^4*3^3) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))
      (pow_ne_zero _ (sub_ne_zero.mpr hne))
  obtain ⟨h,Q,hQ⟩ := hm
  have hx : Intg p (xCoord a b : ℚ) := by simp [Intg]
  have red := red_nonsingular g hx h
  have eq : N • redHom g Q = .some _ _ red := by
    rw [← map_nsmul,hQ]
    exact redP_some_int g h hx
  have pair : ∃ h' : (curve (D:ZMod p)).toAffine.Nonsingular (xCoord a b : ZMod p) (yCoord a b : ZMod p),
      ∃ Q' : (curve (D:ZMod p)).toAffine.Point, N • Q' = .some _ _ h' := by
    simpa only [Rat.cast_intCast] using
      (show ∃ h' : (curve (D:ZMod p)).toAffine.Nonsingular _ _, ∃ Q' : (curve (D:ZMod p)).toAffine.Point,
        N • Q' = .some _ _ h' from ⟨red,redHom g Q,eq⟩)
  have ed : (D : ZMod p)=(-432)*((b:ZMod p)^3-(a:ZMod p)^3)^2 := by simp [D,twist]
  have ex : (xCoord a b : ZMod p)=12*gapQ (a:ZMod p) (b:ZMod p) := by simp [xCoord,gapQ]
  have ey : (yCoord a b : ZMod p)=36*((b:ZMod p)+(a:ZMod p))*gapQ (a:ZMod p) (b:ZMod p) := by
    simp [yCoord,gapQ]
  unfold markDiv
  rw [← ed,← ex,← ey]
  exact pair

def key (v : Cell) : ℕ := 3*v.1.val+v.2.val

def distinctPairs : Finset (Cell × Cell) :=
  Finset.univ.filter fun q => key q.1 < key q.2

def rootVandermonde (z : Cell → ℤ) : ℤ :=
  ∏ q ∈ distinctPairs, |z q.1-z q.2|

private theorem key_inj : ∀ a b : Cell, key a=key b → a=b := by decide +kernel

/-- Every prime at which two residues meet divides the root Vandermonde. -/
theorem collision_dvd {p : ℕ} (z : Cell → ℤ)
    (hn : ¬ Function.Injective (fun i => (z i : ZMod p))) : (p : ℤ) ∣ rootVandermonde z := by
  classical
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,e,ne⟩ := hn
  have local_dvd {i j : Cell} (ij : key i < key j) (eq : (z i : ZMod p)=(z j : ZMod p)) :
      (p:ℤ) ∣ rootVandermonde z := by
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (z i-z j) p).mp (by simp [eq])
    have da : (p:ℤ) ∣ |z i-z j| := by
      rcases le_total 0 (z i-z j) with l|l
      · simpa only [abs_of_nonneg l] using d
      · simpa only [abs_of_nonpos l,dvd_neg] using d
    exact da.trans (Finset.dvd_prod_of_mem (fun q : Cell × Cell => |z q.1-z q.2|)
      (show (i,j) ∈ distinctPairs from Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij⟩))
  rcases lt_or_gt_of_ne (fun eq => ne (key_inj a b eq)) with lt|gt
  · exact local_dvd lt e
  · exact local_dvd gt e.symm

/-- Four global multiples force collisions at every eligible inert prime simultaneously. -/
theorem four_multiples_prime_product (N : ℕ) (z : Cell → ℤ) (A B : Fin 3 → ℤ)
    (grid : ∀ i, (z i)^3=A i.1+B i.2) (H V : Finset Cell) (four : 4≤H.card+V.card)
    (hm : ∀ v ∈ H, rationalMarkDiv N (z (v.1,v.2+1)) (z (v.1,v.2+2)))
    (vm : ∀ v ∈ V, rationalMarkDiv N (z (v.1+1,v.2)) (z (v.1+2,v.2)))
    (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime ∧ 11≤p ∧ p%3=2 ∧ p+1 ∣ 2*N) :
    (∏ p ∈ P, (p:ℤ)) ∣ rootVandermonde z := by
  apply Finset.prod_dvd_of_coprime
  · intro p mp q mq ne
    change IsCoprime (p:ℤ) (q:ℤ)
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using (Nat.coprime_primes (pr p mp).1 (pr q mq).1).mpr ne
  intro p mp
  obtain ⟨prime,large,hi,level⟩ := pr p mp
  let _ : Fact p.Prime := ⟨prime⟩
  have hn (n : ℕ) (pos : 0<n) (small : n<p) : (n : ZMod p)≠0 :=
    fun e => (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).mp e)).not_gt small
  have h2 : (2:ZMod p)≠0 := hn 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := hn 3 (by decide) (by omega)
  have h5 : (5:ZMod p)≠0 := hn 5 (by decide) (by omega)
  apply collision_dvd
  intro inj
  have ci : Function.Injective (fun i : Cell => (z i : ZMod p)^3) := (inert_cubing hi).1.comp inj
  have siblings : ∀ t : Fin 3, t+1≠t+2 := by decide
  have l := divisible_marks_le_three hi h2 h3 h5 level (fun i => (A i:ZMod p))
    (fun j => (B j:ZMod p)) (fun v => (z v:ZMod p)) inj (fun i => by simpa only [Int.cast_add,Int.cast_pow] using congrArg (Int.cast : ℤ → ZMod p) (grid i)) H V
    (fun v hv => reduce_integer_mark h2 h3
      (fun e => siblings v.2 (congrArg Prod.snd (ci e).symm)) (hm v hv))
    (fun v hv => reduce_integer_mark h2 h3
      (fun e => siblings v.1 (congrArg Prod.fst (ci e).symm)) (vm v hv))
  omega

/-- Positive distinct roots bounded by Z give a strict upper bound for the collision divisor. -/
theorem rootVandermonde_height (z : Cell → ℤ) (inj : Function.Injective z) (Z : ℤ)
    (pos : ∀ i, 0<z i) (cap : ∀ i, z i≤Z) : 0<rootVandermonde z ∧ rootVandermonde z<Z^36 := by
  have good (q : Cell × Cell) (hq : q∈distinctPairs) : 0 < |z q.1-z q.2| := by
    apply abs_pos.mpr
    intro e
    have eq := congrArg key (inj (sub_eq_zero.mp e))
    exact (Finset.mem_filter.mp hq).2.ne eq
  refine ⟨Finset.prod_pos good,?_⟩
  have non : distinctPairs.Nonempty := by decide +kernel
  have size : distinctPairs.card=36 := by decide +kernel
  have cmp := Finset.prod_lt_prod_of_nonempty good
    (g:=fun _ => Z) (fun q _ => abs_lt.mpr ⟨by linarith [pos q.1,cap q.2],by linarith [pos q.2,cap q.1]⟩) non
  simpa only [rootVandermonde,Finset.prod_const,size] using cmp

#print axioms reduce_integer_mark
#print axioms collision_dvd
#print axioms four_multiples_prime_product
#print axioms rootVandermonde_height
end OMA.SemiMagicCubes.WholeSquareJointReciprocity
