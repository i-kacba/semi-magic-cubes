import WitnessDiagonalGapMWSieve

/-! Complete local periods and intersections for the eight marked subgroups. -/

namespace OMA.WitnessDiagonalGapMWSieve

open OMA.WitnessFixedDiagonalGapRatio (gapRatio mark seeds)
open OMA.WitnessDiagonalRatios (Seed)

def residue (p : ℕ) (x : ℚ) : ℤ := (x.num*inv p x.den)%p

def atPlace (s : Seed) (p m : ℕ) : Place :=
  ⟨p,m,residue p (gapRatio s),(residue p (mark s).1,residue p (mark s).2),none⟩

def plans : List (List (ℕ × ℕ × ℕ)) :=
  [[(577,6,6),(109,18,3)], [(829,6,6),(31,18,3)],
   [(241,6,6),(271,18,3)], [(787,4,4),(307,20,5),(373,16,4)],
   [(19,2,2),(331,6,3),(1153,24,4),(31,16,2),(1033,48,1)],
   [(307,10,10),(379,10,1)], [(499,5,5),(1231,5,1)],
   [(241,3,3),(7,6,2),(349,10,5)]]

def rows : List (Seed × List (Place × ℕ)) :=
  seeds.zipWith (fun s ps => (s,ps.map fun (p,m,d) => (atPlace s p m,d))) plans

def places (i : Fin 8) : List (Place × ℕ) := (rows.map Prod.snd)[i.val]!

def verifiedPlace (s : Seed) (l : Place) : Bool :=
  decide (3<l.p ∧ Nat.Prime l.p ∧ 0<l.order ∧
      (gapRatio s).den%l.p≠0 ∧ (mark s).1.den%l.p≠0 ∧ (mark s).2.den%l.p≠0 ∧
      l.h^2%l.p≠1 ∧ (1+l.h^2+l.h^4)%l.p≠0) &&
  decide (l.orbit l.order=none) &&
  (List.range' 1 (l.order-1)).all (fun n => decide (l.orbit n≠none))

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem verified : rows.length=8 ∧ rows.map Prod.fst=seeds ∧
    rows.all (fun r => r.2.all (fun l => verifiedPlace r.1 l.1))=true := by
  decide +kernel

theorem valid_plans : ∀ i : Fin 8, valid 1 (places i) := by decide +kernel

theorem empty_plans : ∀ i : Fin 8, ∀ tr : Bool,
    (plan 1 [0] tr (places i)).2=[] := by decide +kernel

theorem checked_moduli : rows.map (fun r => (plan 1 [0] false r.2).1) =
    [18,18,18,80,48,10,5,30] := by decide +kernel

theorem no_class (i : Fin 8) (tr : Bool) (n : ℕ) :
    ¬ ∀ l ∈ places i, n%l.1.order ∈ l.1.classes tr := by
  intro h
  have hit := (sieve_exact tr (places i) (valid_plans i) n).2 h
  simp only [empty_plans,List.not_mem_nil] at hit

def period (i : Fin 8) : ℕ := (plan 1 [0] false (places i)).1

theorem period_positive : ∀ i, 0<period i := by decide +kernel

theorem period_multiple : ∀ i, ∀ l ∈ places i, l.1.order ∣ period i := by decide +kernel

theorem no_signed_of {ls : List (Place × ℕ)} {tr : Bool} {M : ℕ}
    (hM : 0<M) (hdiv : ∀ l ∈ ls, l.1.order ∣ M)
    (hnat : ∀ n : ℕ, ¬ ∀ l ∈ ls, n%l.1.order ∈ l.1.classes tr) (n : ℤ) :
    ¬ ∀ l ∈ ls, (n%(l.1.order:ℤ)).toNat ∈ l.1.classes tr := by
  intro h
  have hn : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  let a := (n%(M:ℤ)).toNat
  apply hnat a
  intro l hl
  have hd : (l.1.order:ℤ) ∣ (M:ℤ) := by exact_mod_cast hdiv l hl
  have he : ((a%l.1.order:ℕ):ℤ)=n%(l.1.order:ℤ) := by
    rw [Int.natCast_emod,show (a:ℤ)=n%(M:ℤ) from
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn),Int.emod_emod_of_dvd _ hd]
  have e : a%l.1.order=(n%(l.1.order:ℤ)).toNat := by
    simpa only [Int.toNat_natCast] using congrArg Int.toNat he
  rw [e]
  exact h l hl

theorem no_signed_class (i : Fin 8) (tr : Bool) (n : ℤ) :
    ¬ ∀ l ∈ places i, (n%(l.1.order:ℤ)).toNat ∈ l.1.classes tr :=
  no_signed_of (period_positive i) (period_multiple i) (no_class i tr) n

end OMA.WitnessDiagonalGapMWSieve

#print axioms OMA.WitnessDiagonalGapMWSieve.verified
#print axioms OMA.WitnessDiagonalGapMWSieve.valid_plans
#print axioms OMA.WitnessDiagonalGapMWSieve.empty_plans
#print axioms OMA.WitnessDiagonalGapMWSieve.checked_moduli
#print axioms OMA.WitnessDiagonalGapMWSieve.no_class
#print axioms OMA.WitnessDiagonalGapMWSieve.no_signed_class
