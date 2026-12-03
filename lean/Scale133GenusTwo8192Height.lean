import Scale133GenusTwo8192Result

/-! Discharge the two new prime factors in all three denominator branches. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

open Scale133GenusTwo

structure Locks (N a b c w i j : ℕ) : Prop where
  origin : i=0 → j=0 → N∣w
  first : i=1 → j=0 → 103*a*b ≡ 660*c*w [MOD N]
  second : i=0 → j=1 → 1857*a*b ≡ 20470*c*w [MOD N]

theorem Locks.join {m n a b c w i j : ℕ} (h : Nat.Coprime m n) (x : Locks m a b c w i j)
    (y : Locks n a b c w i j) : Locks (m*n) a b c w i j where
  origin e f := h.mul_dvd_of_dvd_of_dvd (x.origin e f) (y.origin e f)
  first e f := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨x.first e f,y.first e f⟩
  second e f := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨x.second e f,y.second e f⟩

theorem Locks.of_mod {N k a b c w i j : ℕ} (hk : 1<k) (v : Locks N a b c w (i%k) (j%k)) :
    Locks N a b c w i j := by
  constructor
  · rintro rfl rfl; exact v.origin (by simp) (by simp)
  · rintro rfl rfl; exact v.first (Nat.mod_eq_of_lt hk) (by simp)
  · rintro rfl rfl; exact v.second (by simp) (Nat.mod_eq_of_lt hk)

def Place.AnchorLabels {p : ℕ} [Fact p.Prime] (D : Place p) :=
  D.coeffLabel 0 0=2 ∧ D.coeffLabel 1 0=3 ∧ D.coeffLabel 0 1=4 ∧
  (103:ZMod p)≠0 ∧ (1857:ZMod p)≠0

theorem locks_of_place {p : ℕ} [Fact p.Prime] {D : Place p} (v : D.Valid) (lab : D.AnchorLabels)
    {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : D.Rep a b c w i j) : Locks p a b c w i j := by
  obtain ⟨o,A,B,da,db⟩ := lab
  constructor
  · rintro rfl rfl; exact Place.lockO v bg cg r o
  · rintro rfl rfl; exact Place.lockA v bg cg r A da
  · rintro rfl rfl; exact Place.lockB v bg cg r B db

abbrev twoPrimes : ℕ := 16927*49297

theorem two_locks {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : Common8192 a b c w i j) : Locks twoPrimes a b c w i j := by
  apply Locks.join (by decide +kernel : Nat.Coprime 16927 49297)
  · apply Locks.of_mod (by decide : 1<512)
    exact locks_of_place valid16927 (by unfold Place.AnchorLabels; decide +kernel) bg cg r.1.2
  · exact locks_of_place valid49297 (by unfold Place.AnchorLabels; decide +kernel) bg cg r.2

def restO (N : ℕ) := infinityModulus/(1321*N)
def restA (N : ℕ) := firstModulus/(affine128*N)
def restB (N : ℕ) := secondModulus/(affine128*N)

def products (N : ℕ) := Nat.Coprime 1321 N ∧ affine128.Coprime N ∧
  infinityModulus=(1321*N)*restO N ∧ (1321*N).Coprime (restO N) ∧
  firstModulus=(affine128*N)*restA N ∧ (affine128*N).Coprime (restA N) ∧
  secondModulus=(affine128*N)*restB N ∧ (affine128*N).Coprime (restB N)

theorem abscissa_dvd_of_modEq {a b c w D U N : ℕ} (h : D*a*b ≡ U*c*w [MOD N]) :
    N∣abscissaSeparation a b c w D U := by
  unfold abscissaSeparation
  rcases le_total (D*a*b) (U*c*w) with l|l
  · rw [max_eq_right l,min_eq_left l]; exact h.dvd'
  · rw [max_eq_left l,min_eq_right l]; exact h.symm.dvd'

theorem height_of_locks {a b c w N : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (global : ∃ i j : Fin 8192, Common8192 a b c w i j ∧ Locks N a b c w i j)
    (ok : products N)
    (o : Common8192 a b c w 0 0 → restO N∣w)
    (a' : Common8192 a b c w 1 0 → restA N∣abscissaSeparation a b c w 103 660)
    (b' : Common8192 a b c w 0 1 → restB N∣abscissaSeparation a b c w 1857 20470) :
    10^183 < w := by
  obtain ⟨dA,dB⟩ := separations_of_unknown hw bg cg newA newB
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,r,l⟩ := global
  change Common8192 a b c w i j at r
  change Locks N a b c w i j at l
  obtain ⟨nO,nA,eO,o',eA,u',eB,v'⟩ := ok
  apply height_from_marked_certificate hw bg cg dA dB
  rcases row_classes8192 bg cg hi hj r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [eO]; apply Or.inl
    exact o'.mul_dvd_of_dvd_of_dvd (nO.mul_dvd_of_dvd_of_dvd
      (Sieve.branchO valid1321 bg cg r.1.1.1.2.1 (by decide)) (l.origin rfl rfl)) (o r)
  · rw [eA]; apply Or.inr; apply Or.inl
    exact u'.mul_dvd_of_dvd_of_dvd
      (abscissa_dvd_of_modEq ((Nat.modEq_and_modEq_iff_modEq_mul nA).mp ⟨affineA128 bg cg r.1.1,l.first rfl rfl⟩)) (a' r)
  · rw [eB]; apply Or.inr; apply Or.inr
    exact v'.mul_dvd_of_dvd_of_dvd
      (abscissa_dvd_of_modEq ((Nat.modEq_and_modEq_iff_modEq_mul nA).mp ⟨affineB128 bg cg r.1.1,l.second rfl rfl⟩)) (b' r)

/-- The residual cofactors now have 49, 82 and 83 prime factors. -/
theorem height8192 {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (global : ∃ i j : Fin 8192, Common8192 a b c w i j)
    (o : Common8192 a b c w 0 0 → restO twoPrimes∣w)
    (a' : Common8192 a b c w 1 0 → restA twoPrimes∣abscissaSeparation a b c w 103 660)
    (b' : Common8192 a b c w 0 1 → restB twoPrimes∣abscissaSeparation a b c w 1857 20470) :
    10^183 < w := by
  obtain ⟨i,j,r⟩ := global
  exact height_of_locks hw bg cg newA newB ⟨i,j,r,two_locks bg cg r⟩
    (by unfold products; decide +kernel) o a' b'

#print axioms two_locks
#print axioms height_of_locks
#print axioms height8192

end OMA.SemiMagicCubes.Scale133Local.High
