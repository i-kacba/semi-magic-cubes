import WitnessCommonSumJoin
import WitnessEightCubeCertificate

/-! All six matchings between each of the two pairs of disjoint complete lines. -/

namespace OMA.WitnessCommonSumJoin

abbrev Triple := Fin 3 → ℕ

def twoLines (r : Roots) (side : Bool) : Triple × Triple :=
  if side then (![r.a,r.d,r.g],![r.b,r.e,r.h]) else (![r.c,r.d,r.e],![r.f,r.g,r.h])

def orders : List (Fin 3 → Fin 3) :=
  [![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

theorem orders_complete : ∀ s : Fin 3 → Fin 3, Function.Injective s → s ∈ orders := by
  decide +kernel

def forced (S : ℕ) (u v : Triple) (s : Fin 3 → Fin 3) (i : Fin 3) : ℕ :=
  S-(u i^3+v (s i)^3)

def checkedRoot (a : ℕ) : Option ℕ :=
  let r := Nat.nthRoot 3 a
  if r^3=a then some r else none

theorem checkedRoot_cube {a n : ℕ} (h : n^3=a) : checkedRoot a=some n := by
  rw [←h]
  simp [checkedRoot,Nat.nthRoot_pow (by decide : 3 ≠ 0)]

theorem integer_cube_of_rational {a : ℕ} {x : ℚ} (h : x^3=(a:ℚ)) :
    ∃ n : ℕ, n^3=a := by
  have h' : ((a:ℤ):ℚ)=x^3 := by exact_mod_cast h.symm
  obtain ⟨k,hk⟩ := OMA.WitnessEightCubeCertificate.int_cube_of_rat_cube h'
  exact ⟨k.natAbs,by simpa [Int.natAbs_pow] using (congrArg Int.natAbs hk).symm⟩

def found (v : Triple) : List ℕ := [v 0,v 1,v 2].filterMap checkedRoot
def sixRoots (u v : Triple) : List ℕ := [u 0,u 1,u 2,v 0,v 1,v 2]

def rematch (S : ℕ) (u v : Triple) (s : Fin 3 → Fin 3) : Bool :=
  let f := forced S u v s
  if (∀ i, 0<f i) then
    let ns := found f
    decide (ns.length < 3) &&
      (decide (s 0=0 ∧ s 1=1 ∧ s 2=2) || decide (ns.length < 2) ||
        !decide ((sixRoots u v ++ ns).Nodup))
  else true

def rematchesOK (r : Saved) : Bool :=
  [false,true].all fun b =>
    let (u,v) := twoLines r.roots b
    orders.all (rematch r.sum u v)

theorem rematch_lookup {r : Saved} (h : rematchesOK r = true)
    (b : Bool) {s : Fin 3 → Fin 3} (hs : Function.Injective s) :
    rematch r.sum (twoLines r.roots b).1 (twoLines r.roots b).2 s = true := by
  have hB := List.all_eq_true.mp h b (by cases b <;> simp)
  exact List.all_eq_true.mp hB s (orders_complete s hs)

theorem no_three_rational_cubes {S : ℕ} {u v : Triple} {s : Fin 3 → Fin 3}
    (h : rematch S u v s=true) (hp : ∀ i, 0 < forced S u v s i)
    (hc : ∀ i, ∃ x : ℚ, x^3=(forced S u v s i:ℚ)) : False := by
  have hn (i : Fin 3) : ∃ n : ℕ, n^3=forced S u v s i := by
    obtain ⟨x,hx⟩ := hc i
    exact integer_cube_of_rational hx
  obtain ⟨n0,h0⟩ := hn 0
  obtain ⟨n1,h1⟩ := hn 1
  obtain ⟨n2,h2⟩ := hn 2
  simp [rematch,hp,found,checkedRoot_cube h0,checkedRoot_cube h1,checkedRoot_cube h2] at h

theorem two_only_identity {S : ℕ} {u v : Triple} {s : Fin 3 → Fin 3}
    (h : rematch S u v s=true) (hp : ∀ i, 0 < forced S u v s i)
    (ht : 2 ≤ (found (forced S u v s)).length)
    (hd : (sixRoots u v ++ found (forced S u v s)).Nodup) : s=id := by
  have hh : s 0=0 ∧ s 1=1 ∧ s 2=2 := by
    simp [rematch,hp,hd,not_lt_of_ge ht] at h
    exact h.2
  funext i
  fin_cases i
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

end OMA.WitnessCommonSumJoin

#print axioms OMA.WitnessCommonSumJoin.orders_complete
#print axioms OMA.WitnessCommonSumJoin.checkedRoot_cube
#print axioms OMA.WitnessCommonSumJoin.integer_cube_of_rational
#print axioms OMA.WitnessCommonSumJoin.rematch_lookup
#print axioms OMA.WitnessCommonSumJoin.no_three_rational_cubes
#print axioms OMA.WitnessCommonSumJoin.two_only_identity
