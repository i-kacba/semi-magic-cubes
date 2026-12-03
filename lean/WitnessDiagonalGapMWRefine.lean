import WitnessDiagonalGapMWLatticeControls

/-! Least representatives and exact transfer of an overlapping CRT sieve. -/

namespace OMA.WitnessDiagonalGapMWRefine

open OMA.WitnessDiagonalGapMWLattice

def centered (M r : ℕ) : ℤ :=
  if 2*r<M then (r:ℤ) else (r:ℤ)-M

theorem centered_rem {M r : ℕ} (_hM : 0<M) (hr : r<M) :
    rem (centered M r) M=r := by
  have he : (r:ℤ)%(M:ℤ)=r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
  unfold centered rem
  split
  · rw [he]; simp
  · rw [Int.sub_emod]
    simp [he]

theorem centered_half {M r : ℕ} (hr : r<M) : 2*(centered M r).natAbs≤M := by
  unfold centered
  split
  · simp
    omega
  · rename_i h
    have e : (r:ℤ)-(M:ℤ) = -((M-r:ℕ):ℤ) := by omega
    rw [e,Int.natAbs_neg,Int.natAbs_natCast]
    omega

theorem separated {M : ℕ} (hM : 0<M) {x y : ℤ}
    (h : rem x M=rem y M) (hn : x≠y) : M≤x.natAbs+y.natAbs := by
  have hM' : (M:ℤ)≠0 := by exact_mod_cast hM.ne'
  have e : x%(M:ℤ)=y%(M:ℤ) := by
    have t := congrArg (fun n : ℕ => (n:ℤ)) h
    simpa [rem,Int.toNat_of_nonneg (Int.emod_nonneg _ hM')] using t
  have hm : (M:ℤ) ∣ x-y := Int.modEq_iff_dvd.mp (show y ≡ x [ZMOD (M:ℤ)] from e.symm)
  obtain ⟨k,hk⟩ := hm
  have hk₀ : k≠0 := by
    intro hz
    simp [hz,sub_eq_zero] at hk
    exact hn hk
  have ht := Int.natAbs_sub_le x y
  rw [hk,Int.natAbs_mul,Int.natAbs_natCast] at ht
  have hprod : M≤M*k.natAbs := by
    simpa using Nat.mul_le_mul_left M (show 1≤k.natAbs from by omega)
  exact hprod.trans ht

theorem centered_min {M r : ℕ} (hM : 0<M) (hr : r<M) (x : ℤ) (hx : rem x M=r) :
    (centered M r).natAbs≤x.natAbs := by
  by_cases hh : x=centered M r
  · simp [hh]
  · have hs := separated hM (hx.trans (centered_rem hM hr).symm) hh
    have hc := centered_half hr
    omega

theorem centered_unique {M : ℕ} (hM : 0<M) (x : ℤ) (hx : 2*x.natAbs<M) :
    centered M (rem x M)=x := by
  have hM' : (0:ℤ)<(M:ℤ) := by exact_mod_cast hM
  have ht := Int.emod_lt_of_pos x hM'
  have hr : rem x M<M := by unfold rem; omega
  by_contra he
  have hm := separated hM ((centered_rem hM hr).trans rfl) he
  have hh := centered_min hM hr x rfl
  omega

theorem run_reduced (s : State) (tr : Bool) (rs : List Row)
    (hs : Reduced s.m s.n s.classes) :
    Reduced (run s tr rs).m (run s tr rs).n (run s tr rs).classes := by
  induction rs generalizing s with
  | nil => exact hs
  | cons r rs ih => exact ih _ (keep_reduced hs tr r)

theorem scan_reduced (tr : Bool) (rs : List Row) :
    Reduced (scan tr rs).m (scan tr rs).n (scan tr rs).classes := by
  apply run_reduced
  simp [Reduced]

def centeredWord (s : State) (tr : Bool) (r : Pair) : Word :=
  (centered s.m r.1,centered s.n r.2,tr)

def representatives (s : State) (tr : Bool) : List Word :=
  s.classes.map (centeredWord s tr)

def height (w : Word) : ℕ := max w.1.natAbs w.2.1.natAbs

theorem least_height (s : State) (tr : Bool)
    (hr : Reduced s.m s.n s.classes) (hM : 0<s.m) (hN : 0<s.n)
    (x y : ℤ) (hp : (rem x s.m,rem y s.n) ∈ s.classes) :
    height (centeredWord s tr (rem x s.m,rem y s.n))≤height (x,y,tr) := by
  exact max_le_max (centered_min hM (hr _ hp).1 x rfl)
    (centered_min hN (hr _ hp).2 y rfl)

theorem small_word (tr : Bool) (rs : List Row)
    (hv : Valid 1 1 rs) (hp : Profile tr rs)
    (x y : ℤ) (hx : 2*x.natAbs<(scan tr rs).m) (hy : 2*y.natAbs<(scan tr rs).n) :
    passesBox rs (x,y,tr)=true ↔ (x,y,tr)∈representatives (scan tr rs) tr := by
  have hscan := scan_signed tr rs hv hp.1 hp.2.1 hp.2.2 x y
  simp only [passesBox,List.all_eq_true,← hscan,representatives,List.mem_map]
  set s := scan tr rs
  constructor
  · intro hm
    have ex : centered s.m (rem x s.m)=x := centered_unique hp.1 x hx
    have ey : centered s.n (rem y s.n)=y := centered_unique hp.2.1 y hy
    exact ⟨_,hm,Prod.ext ex (Prod.ext ey rfl)⟩
  · rintro ⟨⟨a,b⟩,hm,he⟩
    have hh := scan_reduced tr rs _ hm
    have ex : centered s.m a=x := congrArg Prod.fst he
    have ey : centered s.n b=y := congrArg (fun w : Word => w.2.1) he
    rw [← ex,← ey,centered_rem hp.1 hh.1,centered_rem hp.2.1 hh.2]
    exact hm

end OMA.WitnessDiagonalGapMWRefine

#print axioms OMA.WitnessDiagonalGapMWRefine.centered_min
#print axioms OMA.WitnessDiagonalGapMWRefine.centered_unique
#print axioms OMA.WitnessDiagonalGapMWRefine.least_height
#print axioms OMA.WitnessDiagonalGapMWRefine.small_word

