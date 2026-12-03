import ThirdRowOneSplitBounds
import ThirdRowPrimePower

/-! Any new base for the two known rows needs two distinct split primes. -/

namespace OMA.SemiMagicCubes.ThirdRowOneSplit

open OneGapDenominator ThirdRowDenominator

private def powers : List ℕ := [7,13,19,31,37,43,49,61,67,73,79,97,103,109,127,139,151,
  157,163,169,181,193,199,211,223,229,241,271,277,283]

private theorem powers_table : powers.Nodup ∧ powers.length=30 ∧
    (∀ P∈powers, ∃ p∈powers, p.Prime ∧ p%3=1 ∧ (P=p ∨ P=p^2)) ∧
    ∀ p : Fin 292, p.val.Prime → p.val%3=1 → ∀ e : Fin 3,
      0<e.val → p.val^e.val≤291 → p.val^e.val∈powers := by decide +kernel

private theorem powers_cover {p e : ℕ} (hp : p.Prime) (sp : p%3=1) (he : 0<e) (lim : p^e≤291) :
    p^e∈powers := by
  have p7 : 7≤p := by
    by_contra! h
    exact (by decide : ∀ t : Fin 7, ¬(t.val.Prime ∧ t.val%3=1)) ⟨p,h⟩ ⟨hp,sp⟩
  have ep : e<3 := by
    by_contra! h
    have low := Nat.pow_le_pow_left p7 3
    have le := Nat.pow_le_pow_right hp.pos h
    omega
  have pp := Nat.le_of_dvd (pow_pos hp.pos e) (dvd_pow_self p he.ne')
  exact powers_table.2.2.2 ⟨p,by omega⟩ hp sp ⟨e,ep⟩ he lim

/-- The five possible reduced first roots (numerator, full root denominator)
of the bounded mixed search before imposing the last cube. -/
def starts : List (ℕ × ℕ) :=
  [(46699,740),(4829,670),(2792,657),(254567,1744),(363899,5790)]

private def visit (P I k : ℕ) : Bool :=
  match step (152551*P^3) I (I^3/cN I) k with
  | none => true
  | some (a,_) => Nat.gcd a (I*P) != 1 || starts.contains (a,I*P)

private def noSplit (I : ℕ) := (List.range (I+1)).all (fun q =>
  q%3 != 1 || I%q != 0 || !decide q.Prime)

private def checkI (P I : ℕ) : Bool :=
  if 1<I ∧ 101<I*P ∧ noSplit I=true then
    (List.range (54*(I*P)/(I^3/cN I)+1)).all (visit P I)
  else true

private def checkP (P : ℕ) := (List.range (Nat.sqrt (162*P)+1)).all (checkI P)

open Lean Elab Command in
elab "check_one_split_powers" : command => do
  let mut certs : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] := #[]
  for p in powers do
    let name := mkIdent (Name.mkSimple s!"oneSplitPower{p}")
    elabCommand (← `(private theorem $name : checkP $(quote p)=true := by decide +kernel))
    certs := certs.push (← `(Parser.Tactic.simpLemma| $name:term))
  let name := mkIdent `checked_powers
  elabCommand (← `(private theorem $name : ∀ p∈powers, checkP p=true := by
    have e : powers=$(quote powers) := by decide +kernel
    rw [e]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,$[$certs],*]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option Elab.async false in
check_one_split_powers

/-- Coverage of the first-gap search with the numerical upper bound on the split power. -/
theorem first_gap {p e I a b : ℕ} (hp : p.Prime) (sp : p%3=1) (he : 0<e)
    (mixed : 1<I) (large : 101<I*p^e) (lim : p^e≤291)
    (ns : ∀ q, q.Prime → q∣I → q%3≠1) (ha : 0<a) (cop : a.Coprime (I*p^e))
    (hb : b^3=a^3+152551*(I*p^e)^3) : (a,I*p^e)∈starts := by
  let P := p^e
  let K := I^3/cN I
  have pp : 0<P := pow_pos hp.pos e
  obtain ⟨_,ii,k,hkpos,hksmall,stepok⟩ := inert_gap (by omega : 0<I) pp ha ns cop hb
  have nd : noSplit I=true := by
    apply List.all_eq_true.mpr
    intro q _
    by_cases hq : q.Prime
    · by_cases d : I%q=0
      · simp [ns q hq (Nat.dvd_of_mod_eq_zero d)]
      · simp [d]
    · simp [hq]
  have imem : I∈List.range (Nat.sqrt (162*P)+1) := by
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.le_sqrt.mpr (by simpa only [pow_two] using ii.le)
  have row := List.all_eq_true.mp (checked_powers _ (powers_cover hp sp he lim)) I imem
  unfold checkI at row
  rw [if_pos ⟨mixed,large,nd⟩] at row
  have kp : 0<K := Nat.pos_of_mul_pos_right hkpos
  have kmem : k∈List.range (54*(I*P)/K+1) := List.mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le kp).mpr (by simpa only [Nat.mul_comm k K] using hksmall.le)))
  have ok := List.all_eq_true.mp row k kmem
  change (match step (152551*P^3) I K k with
    | none => true | some (x,_) => Nat.gcd x (I*P) != 1 || starts.contains (x,I*P))=true at ok
  rw [stepok] at ok
  change (_ || starts.contains (a,I*P))=true at ok
  have good : Nat.gcd a (I*P)=1 := cop
  simpa only [good,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] using ok

private def controls : List (ℕ × ℕ × ℕ × ℕ) :=
  [(37,20,46699,54699),(67,10,4829,35829),(73,9,2792,35111),(109,16,254567,258663),
    (193,30,363899,426899)]

/-- The survivor data give the split prime, non-split cofactor and two actual
first-gap roots. All five last cells fail the same local test. -/
theorem survivors :
    controls.map (fun (p,I,a,_) => (a,I*p))=starts ∧ starts.Nodup ∧ starts.length=5 ∧
    (∀ t∈controls, let (p,I,a,b) := t
      p.Prime ∧ p%3=1 ∧ p≤291 ∧ 1<I ∧ 101<I*p ∧ noSplit I=true ∧
      a.Coprime (I*p) ∧ b^3=a^3+152551*(I*p)^3) ∧
    ∀ t∈starts, ∀ z : ZMod 97, z^3≠((t.1^3+8727992*t.2^3 : ℕ) : ZMod 97) := by decide +kernel

/-- For a mixed denominator above the small-denominator theorem, the first two
cube equations are inconsistent whenever there is just one split prime. -/
theorem mixed_impossible {p e I a b c : ℕ} (hp : p.Prime) (sp : p%3=1) (he : 0<e)
    (mixed : 1<I) (large : 101<I*p^e) (ns : ∀ q, q.Prime → q∣I → q%3≠1)
    (ha : 0<a) (cop : a.Coprime (I*p^e))
    (hb : b^3=a^3+152551*(I*p^e)^3) (hc : c^3=a^3+8727992*(I*p^e)^3) : False := by
  have bound := size_bounds hp sp he (by omega : 0<I) ha ns cop hb hc
  have found := first_gap hp sp he mixed large bound.2.1 ns ha cop hb
  exact survivors.2.2.2.2 _ found (c : ZMod 97) (by simpa using congrArg (fun x : ℕ => (x : ZMod 97)) hc)

/-- Besides any specified split divisor, a third compatible base requires a
different split divisor in its reduced root denominator. -/
theorem second_split {T : ℚ} (h : Compatible T) (h₁ : T≠13824/133) (h₂ : T≠1520875/3591)
    {w p : ℕ} (hden : T.den=133*w^3) (hp : p.Prime) (pw : p∣w) (sp : p%3=1) :
    ∃ q : ℕ, q.Prime ∧ q∣w ∧ q%3=1 ∧ q≠p := by
  obtain ⟨ht,a,b,c,u,hu,ha,hd,hb,hc⟩ := compatible_iff.mp h
  have eq : u=w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
  subst u
  let e := w.factorization p
  let I := ordCompl[p] w
  have ie : I*p^e=w := by simpa only [I,e,mul_comm] using Nat.ordProj_mul_ordCompl_eq_self w p
  have ip := Nat.ordCompl_pos p hu.ne'
  have ihe : 0<e := hp.factorization_pos_of_dvd hu.ne' pw
  have mix : 1<I := by
    by_contra! le
    have one : I=1 := by omega
    rw [one,one_mul] at ie
    exact no_prime_power_of_third h h₁ h₂ hden hp ie.symm
  have lg : 101<w := by
    by_contra! wh
    have bd : T.den≤133*101^3 := by rw [hden]; gcongr
    exact (small_base_den h bd).elim h₁ h₂
  have wd : w∣T.den := by rw [hden]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _
  have cop : a.Coprime w := (Nat.coprime_pow_left_iff (by decide : 0<3) a w).mp
    (ha ▸ T.reduced.coprime_dvd_right wd)
  have apos : 0<a := by
    by_contra! z
    have az : a=0 := by omega
    have nz : 0<T.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr ht).ne'
    rw [ha,az] at nz
    omega
  by_contra! no
  have ns (q : ℕ) (hq : q.Prime) (qi : q∣I) : q%3≠1 := by
    intro sq
    have qp := no q hq (qi.trans (Nat.ordCompl_dvd w p)) sq
    subst q
    exact Nat.not_dvd_ordCompl hp hu.ne' qi
  exact mixed_impossible hp sp ihe mix (ie ▸ lg) ns apos (ie ▸ cop) (ie ▸ hb) (ie ▸ hc)

/-- Every third base forces at least two distinct split prime divisors. -/
theorem two_split_primes {T : ℚ} (h : Compatible T) (h₁ : T≠13824/133) (h₂ : T≠1520875/3591) :
    ∃ w p q : ℕ, T.den=133*w^3 ∧ p.Prime ∧ p∣w ∧ p%3=1 ∧ q.Prime ∧ q∣w ∧ q%3=1 ∧ q≠p := by
  obtain ⟨w,p,den,hp,pw,sp⟩ := split_prime_of_third h h₁ h₂
  obtain ⟨q,hq,qw,sq,ne⟩ := second_split h h₁ h₂ den hp pw sp
  exact ⟨w,p,q,den,hp,pw,sp,hq,qw,sq,ne⟩

/-- Exactly the two known bases occur if the reduced root denominator has at
most one distinct prime divisor congruent to one modulo three. -/
theorem compatible_iff_known {T : ℚ} {w : ℕ} (hden : T.den=133*w^3)
    (one : ∀ p q : ℕ, p.Prime → p∣w → p%3=1 → q.Prime → q∣w → q%3=1 → q=p) :
    Compatible T ↔ T=13824/133 ∨ T=1520875/3591 := by
  constructor
  · intro h
    by_contra! hne
    obtain ⟨u,p,q,hu,hp,pd,sp,hq,qd,sq,ne⟩ := two_split_primes h hne.1 hne.2
    have eq : u=w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
    subst u
    exact ne (one p q hp pd sp hq qd sq)
  · obtain ⟨b₁,b₂,_,d₁,d₂,_⟩ := PrimitiveRowFibers.two_bases
    rintro (rfl|rfl)
    · exact ⟨b₁,1,by rw [d₁]; norm_num⟩
    · exact ⟨b₂,1/3,by rw [d₂]; norm_num⟩

#print axioms compatible_iff_known
#print axioms first_gap
#print axioms survivors
#print axioms mixed_impossible
#print axioms second_split
#print axioms two_split_primes

end OMA.SemiMagicCubes.ThirdRowOneSplit
