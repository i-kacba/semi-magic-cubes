import Mathlib

/-! Twenty-four independent local phase prescriptions on the six possible
strips. The output is a grid of roots satisfying finite congruences. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.CRT

abbrev I := Fin 3
abbrev Site := (I ⊕ I) × Fin 4

def phase : Fin 4 → I → ℕ :=
  ![![0,0,1],![0,1,0],![0,1,1],![0,1,2]]

/-- Distinguish the three possible matching pairs and the all-distinct case. -/
theorem phase_patterns : ∀ k : Fin 4,
    (phase k 0=phase k 1 ↔ k=0) ∧ (phase k 0=phase k 2 ↔ k=1) ∧
    (phase k 1=phase k 2 ↔ k=2) := by decide +kernel

def localRoot (s : Site) (h r : ℕ) (i j : I) : ℕ :=
  match s.1 with
  | .inl k => if i=k then r^(phase s.2 j) else h
  | .inr l => if j=l then r^(phase s.2 i) else h

private theorem unit_cube {q r : ℕ} (u : r^3 ≡ 1 [MOD q]) (i : ℕ) :
    (r^i)^3 ≡ 1 [MOD q] := by
  rw [←pow_mul,mul_comm,pow_mul]
  simpa only [one_pow] using u.pow i

theorem local_additive (s : Site) (h r q : ℕ) (unit : r^3 ≡ 1 [MOD q]) (i j : I) :
    localRoot s h r i j^3+localRoot s h r 0 0^3 ≡
      localRoot s h r i 0^3+localRoot s h r 0 j^3 [MOD q] := by
  obtain ⟨axis,k⟩ := s
  cases axis with
  | inl v =>
    let w (a : I) := if a=v then 1 else h^3
    have e (a b : I) : (localRoot (.inl v,k) h r a b)^3 ≡ w a [MOD q] := by
      unfold localRoot w; by_cases eq : a=v <;> simp only [eq,if_true,if_false]
      · exact unit_cube unit _
      · rfl
    exact ((e i j).add (e 0 0)).trans ((e i 0).add (e 0 j)).symm
  | inr v =>
    let w (b : I) := if b=v then 1 else h^3
    have e (a b : I) : (localRoot (.inr v,k) h r a b)^3 ≡ w b [MOD q] := by
      unfold localRoot w; by_cases eq : b=v <;> simp only [eq,if_true,if_false]
      · exact unit_cube unit _
      · rfl
    exact ((e i j).add (e 0 0)).trans (by simpa only [add_comm (w 0) (w j)] using ((e i 0).add (e 0 j)).symm)

/-- The moduli may be arbitrary pairwise coprime prime powers. The input r
is a chosen cubic root of unity at each modulus. A primitive one modulo the
underlying prime distinguishes the four patterns after reduction. -/
theorem simultaneous (q h r : Site → ℕ) (nonzero : ∀ s,q s≠0)
    (cop : Pairwise (fun i j => (q i).Coprime (q j)))
    (unit : ∀ s,r s^3 ≡ 1 [MOD q s]) :
    ∃ G : I → I → ℕ, (∀ s i j,G i j ≡ localRoot s (h s) (r s) i j [MOD q s]) ∧
      ∀ s i j,G i j^3+G 0 0^3 ≡ G i 0^3+G 0 j^3 [MOD q s] := by
  classical
  let V (i j : I) := Nat.chineseRemainderOfFinset (fun s => localRoot s (h s) (r s) i j)
    q Finset.univ (fun s _ => nonzero s) (fun _ _ _ _ ne => cop ne)
  have mark (s : Site) (i j : I) := (V i j).property s (Finset.mem_univ _)
  refine ⟨fun i j => (V i j).val,mark,?_⟩
  intro s i j
  exact (((mark s i j).pow 3).add ((mark s 0 0).pow 3)).trans
    ((local_additive s (h s) (r s) (q s) (unit s) i j).trans
      (((mark s i 0).pow 3).add ((mark s 0 j).pow 3)).symm)

/-- Each split prime supplies a cube root of unity to arbitrary precision
whose reduction still has order three. -/
theorem split_lift {p : ℕ} (hp : p.Prime) (split : p%3=1) (m : ℕ) :
    ∃ r : ℕ,r^3 ≡ 1 [MOD p^(m+1)] ∧ orderOf (r : ZMod p)=3 := by
  have : Fact p.Prime := ⟨hp⟩
  have card : 3∣Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨u,ord⟩ := exists_prime_orderOf_dvd_card 3 card
  let s := (u : ZMod p).val
  have cast : (s : ZMod p)=u := ZMod.natCast_zmod_val _
  have s3 : (s:ZMod p)^3=1 := by rw [cast,←ord,←orderOf_units];exact pow_orderOf_eq_one _
  have eq : s^3 ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;exact s3)
  have spos : 0<s := by
    by_contra! h
    have sz : s=0 := by omega
    rw [sz,Nat.cast_zero] at cast
    exact u.ne_zero cast.symm
  have sp := pow_pos spos 3
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ s^3 by omega)).mp eq.symm
  have e : s^3=1+p*v := by omega
  have mult : p*p*1∣p^p := by
    rw [mul_one,←pow_two]
    exact pow_dvd_pow _ hp.two_le
  obtain ⟨z,hz⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R:=ℕ) (u:=p) (v:=1) hp (one_dvd _) mult v m
  refine ⟨s^(p^m),?_,?_⟩
  · have E : (s^(p^m))^3 = 1+p^(m+1)*(v+z) := by
      rw [←pow_mul,mul_comm (p^m) 3,pow_mul,e,hz,pow_succ,one_mul,Nat.cast_id]
    rw [E]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
      |>.symm
  · rw [Nat.cast_pow,ZMod.pow_card_pow,cast,orderOf_units,ord]

theorem all_sites (p e prec : Site → ℕ) (hp : ∀ s,(p s).Prime)
    (inj : Function.Injective p) (split : ∀ s,p s%3=1) :
    ∃ (r : Site → ℕ) (G : I → I → ℕ),
      (∀ s,orderOf (r s : ZMod (p s))=3) ∧
      (∀ s i j,G i j ≡ localRoot s (p s^e s) (r s) i j [MOD p s^(prec s+1)]) ∧
      ∀ s i j,G i j^3+G 0 0^3 ≡ G i 0^3+G 0 j^3 [MOD p s^(prec s+1)] := by
  choose r unit ord using fun s => split_lift (hp s) (split s) (prec s)
  have cop : Pairwise (fun i j => (p i^(prec i+1)).Coprime (p j^(prec j+1))) := by
    intro i j ne
    exact ((Nat.coprime_primes (hp i) (hp j)).mpr (inj.ne ne)).pow _ _
  obtain ⟨G,mark,add⟩ := simultaneous (fun s => p s^(prec s+1)) (fun s => p s^e s) r
    (fun s => pow_ne_zero _ (hp s).ne_zero) cop unit
  exact ⟨r,G,ord,mark,add⟩

/-- Dilation of the cube VALUES fixes every directional gap ratio,
preserves any prescribed old modulus with lambda = 1 there, and forces a
new arbitrary power into every gap with all values units there. -/
theorem affine_dilation (F : I → I → ℤ)
    (add : ∀ i j,F i j+F 0 0=F i 0+F 0 j) (L factor : ℤ)
    (fresh : L∣factor) (old : ℤ) (stay : old∣factor-1) :
    let V := fun i j => 1+factor*(F i j-1)
    (∀ i j,V i j+V 0 0=V i 0+V 0 j) ∧
    (∀ i j k l,V i j-V k l=factor*(F i j-F k l)) ∧
    (∀ i j,old∣V i j-F i j) ∧ (∀ i j,L∣V i j-1) := by
  dsimp only
  refine ⟨fun i j => ?_,fun i j k l => by ring,fun i j => ?_,fun i j => ?_⟩
  · linear_combination factor*add i j
  · rw [show 1+factor*(F i j-1)-F i j=(factor-1)*(F i j-1) by ring]
    exact dvd_mul_of_dvd_left stay _
  · simpa only [add_sub_cancel_left] using dvd_mul_of_dvd_left fresh (F i j-1)

#print axioms affine_dilation
#print axioms split_lift
#print axioms all_sites
#print axioms phase_patterns
#print axioms local_additive
#print axioms simultaneous
end OMA.SemiMagicCubes.WholeSquareRunge.CRT
