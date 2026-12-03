import WitnessSynchronizedBandShiftData
import WitnessMovingEdgeTwists
import WitnessTwoShiftBand

/-! Synchronized column translations and complete outer-gap lattice fibres. -/

namespace OMA.WitnessSynchronizedBandShift

open OMA.WitnessFixedSum (prodPow divs mem_divs powModAux powModAux_eq zmod_pow_eq_one prime_mem_of_dvd)
open OMA.WitnessTwoShiftBand (IsRepresentation candidate firstRoot_exact)
open OMA.WitnessGapJoin (factor cofactor)
open OMA.WitnessMovingEdgeTwists (encode decode)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.SemiMagicCubes (toSquare toSquare_semiMagic translatedGrid IsAdditive)

abbrev Pt := ℚ × ℚ

def source : Fin 3 → Fin 3 → Pt :=
  ![![(32,129),(135,166),(183,202)],![(74,333),(291,394),(555,592)],
    ![(176,765),(699,922),(1227,1318)]]

def gap (p : Pt) : ℚ := p.2^3-p.1^3

def recover (D : ℚ) (p : Pt) : Option Pt :=
  let q := decode D (p.1,if 0 < p.2 then -p.2 else p.2)
  if p.1 ≠ 0 ∧ 0 < q.1 ∧ q.1 < q.2 then some q else none

def orderPair (p q : Pt) : Pt × Pt := if p.1 ≤ q.1 then (p,q) else (q,p)

def sortThree (a b c : Pt) : List Pt :=
  let (p,q) := orderPair a b
  let (r,s) := orderPair q c
  let (t,u) := orderPair p r
  [t,u,s]

def drift : Label → Option (List Pt)
  | (s,i,j,flip) => do
    if i ≥ j then none else
    let D := gap (source s 0)
    let mark := fun k => encode D (source s k)
    let P := mark (if flip then j else i)
    let Q := mark (if flip then i else j)
    let T := mordellAdd (some P) (some (Q.1,-Q.2))
    let cols : List Pt := (List.finRange 3).filterMap fun k =>
      (mordellAdd (some (mark k)) T).bind (recover D)
    let roots : List ℚ := cols.flatMap fun p => [p.1,p.2]
    match cols with
    | [a,b,c] => if roots.eraseDups.length=6 then some (sortThree a b c) else none
    | _ => none

def width (r : Roster) : ℕ := r.2.1
def ints (r : Roster) : Fin 3 → ℕ × ℕ := r.2.2.1
def factors (r : Roster) : List (ℕ × ℕ) := r.2.2.2

def columns (r : Roster) : Fin 3 → Pt := fun i =>
  ((ints r i).1 / (width r : ℚ),(ints r i).2 / (width r : ℚ))

def registered (l : Label) : Option (List Pt) :=
  (reports.find? fun r => r.1==l).map (fun r => (List.finRange 3).map (columns r))

def ratio (b : Fin 3 → Pt) : ℚ :=
  ((b 1).1^3-(b 0).1^3)/((b 2).1^3-(b 0).1^3)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem drift_table : (List.finRange 3).all (fun s =>
    (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
      [false,true].all fun flip => decide (drift (s,i,j,flip)=registered (s,i,j,flip)))=true := by
  decide +kernel

theorem drift_complete : ∀ l : Label, drift l=registered l := by
  rintro ⟨s,i,j,f⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp drift_table s (by simp)) i (by simp)) j (by simp)
  exact of_decide_eq_true (List.all_eq_true.mp h f (by cases f <;> simp))

theorem bands_verified : reports.length=4 ∧
    (List.finRange 3).all (fun s =>
      (List.finRange 3).all fun i => decide (gap (source s i)=gap (source s 0)))=true ∧
    reports.all (fun r =>
      decide (0 < width r) &&
      (List.finRange 3).all (fun i =>
        decide (gap (columns r i)=gap (source r.1.1 0))) &&
      (List.finRange 3).all (fun s => decide (ratio (columns r) ≠ ratio (source s))))=true := by
  decide +kernel

def primeCheck (known : List ℕ) (q a : ℕ) (F : List (ℕ × ℕ)) : Bool :=
  2 ≤ q && q < 2^128 && prodPow F == q-1 && F.all (fun x => known.contains x.1) &&
    powModAux 128 a (q-1) q == 1 &&
    F.all (fun x => powModAux 128 a ((q-1)/x.1) q != 1)

theorem primeCheck_sound {known : List ℕ} {q a : ℕ} {F : List (ℕ × ℕ)}
    (hk : ∀ p ∈ known, p.Prime) (h : primeCheck known q a F=true) : q.Prime := by
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,ne_eq,
    List.all_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨h2,h128⟩,hp⟩,hf⟩,ha⟩,hb⟩ := h
  have he : q-1 < 2^128 := by omega
  have hF : ∀ x ∈ F, x.1.Prime := fun x hx => hk _ (hf x hx)
  refine lucas_primality q a ?_ ?_
  · rw [zmod_pow_eq_one h2,← powModAux_eq 128 a (q-1) q he]
    exact ha
  · intro p hpr hdiv hbad
    rw [← hp] at hdiv
    obtain ⟨x,hx,rfl⟩ := prime_mem_of_dvd hpr hF hdiv
    rw [zmod_pow_eq_one h2,← powModAux_eq 128 a ((q-1)/x.1) q
      (lt_of_le_of_lt (Nat.div_le_self _ _) he)] at hbad
    exact hb x hx hbad

def checkChain : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _,[] => true
  | known,(q,a,F)::cs => primeCheck known q a F && checkChain (q::known) cs

theorem chain_sound {cs : List (ℕ × ℕ × List (ℕ × ℕ))} :
    ∀ {known}, (∀ p ∈ known, Nat.Prime p) → checkChain known cs=true →
      ∀ c ∈ cs, Nat.Prime c.1 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro known hk h
    obtain ⟨q,a,F⟩ := c
    simp only [checkChain,Bool.and_eq_true] at h
    have pq := primeCheck_sound hk h.1
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact pq
    · exact ih (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact pq
        · exact hk _ hp) h.2 x hx

theorem chain_valid : checkChain [2] chain=true := by decide +kernel

def ext (e : Fin 3) : ℕ := e.val+1
def extended (r : Roster) (e : Fin 3) : List (ℕ × ℕ) :=
  factors r ++ (![[],[(2,3)],[(3,3)]] : Fin 3 → List (ℕ × ℕ)) e

def N (r : Roster) : ℕ := (ints r 2).1^3-(ints r 0).1^3
def middle (r : Roster) : ℕ := (ints r 1).1^3-(ints r 0).1^3
def oldOuter (r : Roster) (e : Fin 3) : List (ℕ × ℕ) :=
  [(ext e*(ints r 0).1,ext e*(ints r 2).1),(ext e*(ints r 0).2,ext e*(ints r 2).2)]

def fullGap (r : Roster) (e : Fin 3) : ℕ := ext e^3*N r
def tested (r : Roster) (e : Fin 3) : List (ℕ × ℕ) :=
  ((divs (extended r e)).filter fun d => d^3 < fullGap r e).filterMap (candidate (fullGap r e))

def factorScreen (r : Roster) (e : Fin 3) : Bool :=
  decide (prodPow (extended r e)=fullGap r e) &&
  (extended r e).all (fun x => x.1==2 || (chain.map Prod.fst).contains x.1) &&
  decide ((tested r e).length=2) &&
  (tested r e).all (fun p => (oldOuter r e).contains p)

theorem screened : reports.all (fun r =>
    (List.finRange 3).all fun e => factorScreen r e)=true := by decide +kernel

theorem all_lattice_pairs (r : Roster) (hr : r∈reports) (e : Fin 3) (a b : ℕ)
    (h : IsRepresentation (fullGap r e) a b) : (a,b)∈oldOuter r e := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp screened r hr) e (by simp)
  simp only [factorScreen,Bool.and_eq_true,decide_eq_true_eq] at hc
  let d := b-a
  have hd : 0<d := by dsimp [d]; exact Nat.sub_pos_of_lt h.2.1
  have eq : a+d=b := by dsimp [d]; have := h.2.1; omega
  have hf : fullGap r e=d*cofactor a d := by
    have f := factor a d
    rw [eq] at f
    exact Nat.add_left_cancel (h.2.2.trans f.symm)
  have hp : ∀ x ∈ extended r e, x.1.Prime := by
    intro x hx
    have hp := List.all_eq_true.mp hc.1.1.2 x hx
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_map] at hp
    rcases hp with h₂|⟨c,hm,he⟩
    · rw [h₂]; exact Nat.prime_two
    · rw [← he]
      exact chain_sound (known := [2]) (by simp [Nat.prime_two]) chain_valid c hm
  have div : d ∣ fullGap r e := ⟨cofactor a d,hf⟩
  have mem : d ∈ divs (extended r e) := mem_divs hp (hc.1.1.1.symm ▸ div)
  have bound : d^3 < fullGap r e := by
    rw [hf]
    calc
      d^3=d*(d*d) := by ring
      _ < d*cofactor a d := Nat.mul_lt_mul_of_pos_left (by
        unfold cofactor
        have ha := h.1
        have pos : 0 < 3*a*a+3*a*d := by positivity
        omega) hd
  have cand : candidate (fullGap r e) d=some (a,b) := by
    simp [candidate,Nat.mod_eq_zero_of_dvd div,firstRoot_exact hd hf,eq,h]
  have entry : (a,b)∈tested r e :=
    List.mem_filterMap.mpr ⟨d,List.mem_filter.mpr ⟨mem,decide_eq_true_eq.mpr bound⟩,cand⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hc.2 _ entry)

theorem no_new_lattice_start (r : Roster) (hr : r∈reports) (e : Fin 3)
    {x y : ℚ} {a b : ℕ} (hw : 0 < width r)
    (hx : 0 < x) (hxy : x < y)
    (ha : x=(a:ℚ)/((ext e*width r:ℕ):ℚ)) (hb : y=(b:ℚ)/((ext e*width r:ℕ):ℚ))
    (h : x^3+(N r:ℚ)/(width r:ℚ)^3=y^3) :
    x=(columns r 0).1 ∨ x=(columns r 0).2 := by
  have ep : 0 < ext e := by unfold ext; omega
  have dw : (0:ℚ) < ((ext e*width r:ℕ):ℚ) := by exact_mod_cast Nat.mul_pos ep hw
  have hh : IsRepresentation (fullGap r e) a b := by
    refine ⟨?_,?_,?_⟩
    · rw [ha] at hx
      have hpos : (0:ℚ) < a := by simpa using (lt_div_iff₀ dw).mp hx
      exact_mod_cast hpos
    · rw [ha,hb] at hxy
      have he := mul_lt_mul_of_pos_right hxy dw
      rw [div_mul_cancel₀ _ dw.ne',div_mul_cancel₀ _ dw.ne'] at he
      exact_mod_cast he
    · rw [ha,hb,div_pow,div_pow] at h
      push_cast at h
      field_simp [show (width r:ℚ) ≠ 0 by exact_mod_cast hw.ne',
        show (ext e:ℚ) ≠ 0 by exact_mod_cast ep.ne'] at h
      have hv : (a:ℚ)^3+(ext e:ℚ)^3*(N r:ℚ)=(b:ℚ)^3 := by linear_combination h
      exact_mod_cast hv
  have hit := all_lattice_pairs r hr e a b hh
  simp only [oldOuter,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hit
  rw [ha]
  rcases hit with ⟨h,_⟩|⟨h,_⟩
  · left
    simp only [h,columns,Nat.cast_mul]
    rw [mul_div_mul_left _ _ (show (ext e:ℚ) ≠ 0 by exact_mod_cast ep.ne')]
  · right
    simp only [h,columns,Nat.cast_mul]
    rw [mul_div_mul_left _ _ (show (ext e:ℚ) ≠ 0 by exact_mod_cast ep.ne')]

/-- The completed additive value table has six equal sums after Latin reindexing. -/
theorem six_sums (x : Fin 3 → ℕ) (p q : ℕ) :
    let sq := toSquare (translatedGrid x p q)
    (∀ i, ∑ j, sq i j=∑ j, sq 0 j) ∧ (∀ j, ∑ i, sq i j=∑ j, sq 0 j) := by
  apply toSquare_semiMagic
  intro i j
  unfold translatedGrid
  omega

end OMA.WitnessSynchronizedBandShift

#print axioms OMA.WitnessSynchronizedBandShift.drift_complete
#print axioms OMA.WitnessSynchronizedBandShift.bands_verified
#print axioms OMA.WitnessSynchronizedBandShift.chain_valid
#print axioms OMA.WitnessSynchronizedBandShift.screened
#print axioms OMA.WitnessSynchronizedBandShift.all_lattice_pairs
#print axioms OMA.WitnessSynchronizedBandShift.no_new_lattice_start
#print axioms OMA.WitnessSynchronizedBandShift.six_sums
