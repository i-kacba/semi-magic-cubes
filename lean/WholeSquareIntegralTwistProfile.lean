import WholeSquareIntegralTwistSupport

/-! Six integral-point support profiles, and a counting obstruction for small Q. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwistSupport

open ThreeRationalTranslates ResearchClaims WholeSquareBiaxialDescent WholeSquareIntegralTwist

def norm (a b : ℤ) := (a^2+a*b+b^2).natAbs

def Profile (d : ℕ) (N : Fin 3 → ℕ) : Prop :=
  ∃ p, Nat.Prime p ∧ p%3=1 ∧ p∣d ∧ (∀ i, p∣N i) ∧
    ∀ q : ℕ, ∃ t, Nat.Prime t ∧ t%3=1 ∧ t∣d ∧ t≠p ∧ t≠q ∧
      ∃ i j, t∣N i ∧ ¬t∣N j

theorem marked_profile {d : ℕ} (free : CubeFree d) (a b : Fin 3 → ℤ)
    (ap : ∀ i, 0<a i) (ab : ∀ i, a i<b i) (am : StrictMono a) (bm : StrictMono b)
    (gap : ∀ i, (d:ℤ)=b i^3-a i^3) : Profile d (fun i => norm (a i) (b i)) := by
  let h (i) := (b i-a i).natAbs
  let N (i) := norm (a i) (b i)
  have hc (i) : (h i:ℤ)=b i-a i := Int.natAbs_of_nonneg (sub_pos.mpr (ab i)).le
  have nc (i) : (N i:ℤ)=a i^2+a i*b i+b i^2 := Int.natAbs_of_nonneg
    (by positivity [ap i, (ap i).trans (ab i)])
  have fact (i) : d=h i*N i := by
    exact_mod_cast (show (d:ℤ)=h i*N i by rw [gap i,hc,nc]; ring)
  choose w v hw hv wp size cp sp using
    (fun i => reduced_pair (ap i) (ab i) (hc i) (nc i) (fact i) free)
  let D := w 0*v 0
  have idn (i) : d=ram d^2*(w i*v i) := (fact i).trans (by rw [hw i,hv i]; ring)
  have rp : 0<ram d := by unfold ram; split_ifs <;> decide
  have factor (i) : D=w i*v i := Nat.eq_of_mul_eq_mul_left (pow_pos rp 2) ((idn 0).symm.trans (idn i))
  have inj : Function.Injective v := by
    apply StrictMono.injective
    intro i j ij
    have e : N i<N j := by
      exact_mod_cast (show (N i:ℤ)<N j by rw [nc,nc]; gcongr <;> first | exact am ij | exact bm ij | positivity [ap i, (ap i).trans (ab i),ap j,(ap j).trans (ab j)])
    rw [hv i,hv j] at e
    exact Nat.lt_of_mul_lt_mul_left e
  obtain ⟨p,hp,ps,allp,more⟩ := three_primes wp size factor cp sp inj
  have dvd : D∣d := idn 0 ▸ dvd_mul_left _ _
  have roots (i) {t : ℕ} (ht : t.Prime) (ts : t%3=1) : t∣N i ↔ t∣v i := by
    rw [hv i,ht.dvd_mul]
    have no : ¬t∣ram d := by
      unfold ram
      split_ifs
      · intro t3
        have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).mp t3
        omega
      · exact ht.not_dvd_one
    simp [no]
  refine ⟨p,hp,ps,((factor 0 ▸ dvd_mul_of_dvd_right (allp 0) _):p∣D).trans dvd,
    fun i => (roots i hp ps).2 (allp i),?_⟩
  intro q
  obtain ⟨t,pr,ts,td,ne1,ne2,i,j,yes,no⟩ := more q
  exact ⟨t,pr,ts,td.trans dvd,ne1,ne2,i,j,(roots i pr ts).2 yes,mt (roots j pr ts).1 no⟩

def rowAxis (g : Grid ℤ) (s : Axis) : Grid ℤ := s.elim (fun _ => g) (fun _ => SixGaps.transpose g)
def pairIndex (s : Axis) : Fin 3 := s.elim id id
def low (g : Grid ℤ) (s : Axis) (j : Fin 3) := rowAxis g s (indexPair (pairIndex s)).1 j
def high (g : Grid ℤ) (s : Axis) (j : Fin 3) := rowAxis g s (indexPair (pairIndex s)).2 j

/-- This profile requires integrality on just the selected twist, even if a
perpendicular marked point has a denominator. -/
theorem integral_axis {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis)
    (int : jointDen g s (M.m s)=1) : Profile (M.d s)
      (fun j => norm (low g s j / (M.m s:ℤ)) (high g s j / (M.m s:ℤ))) := by
  let G := rowAxis g s
  let r := pairIndex s
  have gs : SortedRootGrid G := by cases s <;> first | exact hg | exact AxialSearch.transpose_grid hg
  have pairs : ∀ t : Fin 3, (indexPair t).1 < (indexPair t).2 := by decide
  have e : axisGap g s=SixGaps.gap G r := by cases s <;> rfl
  have gap (j) : axisGap g s=high g s j^3-low g s j^3 := by
    rw [e]; exact WholeSquarePhasePartition.gap_eq_cubes gs r j
  have div (j) : (M.m s:ℤ) ∣ low g s j ∧ (M.m s:ℤ) ∣ high g s j := by
    have on (i j) (inside : onStrip s i j) := recovered_scale_dvd g s (M.mp s) i j inside
    simp only [int,Nat.div_one] at on
    cases s with
    | inl t => exact ⟨on _ _ (Or.inl rfl),on _ _ (Or.inr rfl)⟩
    | inr t => exact ⟨on _ _ (Or.inl rfl),on _ _ (Or.inr rfl)⟩
  let a j := low g s j / (M.m s:ℤ)
  let b j := high g s j / (M.m s:ℤ)
  have A (j) : low g s j=(M.m s:ℤ)*a j := (Int.mul_ediv_cancel' (div j).1).symm
  have B (j) : high g s j=(M.m s:ℤ)*b j := (Int.mul_ediv_cancel' (div j).2).symm
  have mp : (0:ℤ)<M.m s := by exact_mod_cast M.mp s
  apply marked_profile (M.free s) a b
  · intro j
    have z := gs.2.1 (indexPair r).1 j
    change 0<low g s j at z
    rw [A] at z
    exact pos_of_mul_pos_right z mp.le
  · intro j
    have z : low g s j<high g s j := gs.2.2.2.1 j (pairs r)
    rw [A,B] at z; exact lt_of_mul_lt_mul_left z mp.le
  · intro i j ij
    have z : low g s i<low g s j := gs.2.2.1 _ ij
    rw [A i,A j] at z; exact lt_of_mul_lt_mul_left z mp.le
  · intro i j ij
    have z : high g s i<high g s j := gs.2.2.1 _ ij
    rw [B i,B j] at z; exact lt_of_mul_lt_mul_left z mp.le
  · intro j
    have E := (M.gap s).symm.trans (gap j)
    rw [A,B,mul_pow,mul_pow,←mul_sub,mul_comm (M.d s:ℤ)] at E
    exact mul_left_cancel₀ (pow_ne_zero _ mp.ne') E

/-- Fewer than three distinct split factors. -/
def Sparse (d : ℕ) : Prop := ∃ p q : ℕ, ∀ t : ℕ, t.Prime → t%3=1 → t∣d → t=p ∨ t=q

theorem profile_not_sparse {d : ℕ} {N : Fin 3 → ℕ} (H : Profile d N) : ¬Sparse d := by
  rintro ⟨a,b,only⟩
  obtain ⟨p,pr,ps,pd,_,more⟩ := H
  rcases only p pr ps pd with rfl|rfl
  · obtain ⟨t,ht,ts,td,ta,tb,_⟩ := more b
    exact (only t ht ts td).elim ta tb
  · obtain ⟨t,ht,ts,td,tb,ta,_⟩ := more a
    exact (only t ht ts td).elim ta tb

theorem sparse_count {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)
    (S : Finset Axis) (bad : ∀ s∈S, Sparse (M.d s)) : 2^S.card ≤ WholeSquareIntegralTwist.Q M := by
  classical
  calc 2^S.card = ∏ s : Axis, (if s∈S then 2 else 1 : ℕ) := by simp
       _ ≤ _ := Finset.prod_le_prod' fun s _ => by
          have pos : 0<jointDen g s (M.m s) := Nat.pos_of_dvd_of_pos (jointDen_dvd _ _ _) (M.mp s)
          split_ifs with hs
          · have no : jointDen g s (M.m s) ≠ 1 :=
              fun e => profile_not_sparse (integral_axis hg M s e) (bad s hs)
            omega
          · omega

/-- The gap 721 has two primitive positive pairs. The gap 1147627 attains
the three-split-prime lower bound for a single twist. -/
theorem controls :
    9^3-2^3=(721:ℤ) ∧ 16^3-15^3=(721:ℤ) ∧
    (721:ℕ)=7*103 ∧
    115^3-72^3=(1147627:ℤ) ∧ 178^3-165^3=(1147627:ℤ) ∧ 619^3-618^3=(1147627:ℤ) ∧
    (1147627:ℕ)=13*43*2053 ∧
    Squarefree (721:ℕ) ∧ Squarefree (1147627:ℕ) ∧
    (∀ p∈({7,13,43,103,2053} : Finset ℕ), Nat.Prime p ∧ p%3=1) := by decide +kernel

#print axioms marked_profile
#print axioms integral_axis
#print axioms profile_not_sparse
#print axioms sparse_count
#print axioms controls

end OMA.SemiMagicCubes.WholeSquareIntegralTwistSupport
