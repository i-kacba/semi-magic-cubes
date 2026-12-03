import WitnessFixedSumFactor
import WitnessRationalSupport

/-! Cube-class separation and exact alignment of marked four-cycles. -/

namespace OMA.WitnessCommonSumJoin

open OMA.WitnessFixedSum (powMod powMod_eq)
open OMA.WitnessRationalSupport (line mem_line)

def CubeClass (a b : ℕ) : Prop := ∃ q : ℚ, 0<q ∧ (a:ℚ)=(b:ℚ)*q^3

theorem reduced_scale {a b : ℕ} (h : CubeClass a b) :
    ∃ x y : ℕ, x.Coprime y ∧ a*x^3=b*y^3 := by
  obtain ⟨q,hq,he⟩ := h
  have hnum : (q.num.natAbs:ℚ) = q*(q.den:ℚ) := by
    rw [q.mul_den_eq_num]
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]
  refine ⟨q.den,q.num.natAbs,q.reduced.symm,?_⟩
  exact_mod_cast (show (a:ℚ)*(q.den:ℚ)^3 = (b:ℚ)*(q.num.natAbs:ℚ)^3 by rw [he,hnum]; ring)

theorem reduce_class {a b d e k l : ℕ} (ha : a=d*k^3) (hb : b=e*l^3)
    (hk : 0<k) (hl : 0<l) (h : CubeClass a b) : CubeClass d e := by
  obtain ⟨q,hq,he⟩ := h
  have k0 : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨(l:ℚ)*q/k, by positivity, ?_⟩
  rw [ha,hb] at he
  push_cast at he
  calc
    (d:ℚ) = ((d:ℚ)*(k:ℚ)^3)/(k:ℚ)^3 := by field_simp
    _ = ((e:ℚ)*(l:ℚ)^3*q^3)/(k:ℚ)^3 := by rw [he]
    _ = _ := by rw [div_pow]; ring

def primeOK (p : ℕ) : Prop := p.Prime ∧ p%3=1 ∧ p<65536

theorem character_eq {a b p : ℕ} (hp : primeOK p) (ha : a%p ≠ 0) (hb : b%p ≠ 0)
    (he : CubeClass a b) :
    powMod a ((p-1)/3) p = powMod b ((p-1)/3) p := by
  obtain ⟨x,y,hcop,hxy⟩ := reduced_scale he
  have : Fact p.Prime := ⟨hp.1⟩
  have a0 : (a:ZMod p) ≠ 0 := fun h => ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h))
  have b0 : (b:ZMod p) ≠ 0 := fun h => hb (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b p).mp h))
  have eq := congrArg (fun z : ℕ => (z:ZMod p)) hxy
  push_cast at eq
  have no_both (hx : (x:ZMod p)=0) (hy : (y:ZMod p)=0) : False := by
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp hx) ((ZMod.natCast_eq_zero_iff y p).mp hy)
    rw [hcop.gcd_eq_one] at hd
    exact hp.1.ne_one (Nat.dvd_one.mp hd)
  have x0 : (x:ZMod p) ≠ 0 := by
    intro h
    apply no_both h
    rw [h,zero_pow (by decide : 3 ≠ 0),mul_zero] at eq
    have hy := (mul_eq_zero.mp eq.symm).resolve_left b0
    simpa using hy
  have y0 : (y:ZMod p) ≠ 0 := by
    intro h
    apply no_both ?_ h
    rw [h,zero_pow (by decide : 3 ≠ 0),mul_zero] at eq
    have hx := (mul_eq_zero.mp eq).resolve_left a0
    simpa using hx
  have hp1 := hp.2.1
  have hExp : 3*((p-1)/3)=p-1 := by omega
  have epow := congrArg (fun z : ZMod p => z^((p-1)/3)) eq
  change ((a:ZMod p)*(x:ZMod p)^3)^((p-1)/3) =
    ((b:ZMod p)*(y:ZMod p)^3)^((p-1)/3) at epow
  simp only [mul_pow,← pow_mul,hExp,ZMod.pow_card_sub_one_eq_one x0,
    ZMod.pow_card_sub_one_eq_one y0,mul_one] at epow
  have eN := congrArg ZMod.val epow
  have hbound : (p-1)/3 < 18446744073709551616 := by have := hp.2.2; omega
  rw [powMod_eq hbound,powMod_eq hbound]
  simpa only [← Nat.cast_pow,ZMod.val_natCast] using eN

def signature (ps : List ℕ) (n : ℕ) : ℕ :=
  (ps.map (fun p => powMod n ((p-1)/3) p)).foldl (fun x y => 65536*x+y) 0

theorem signature_eq {ps : List ℕ} {a b : ℕ}
    (hp : ∀ p ∈ ps, primeOK p) (ha : ∀ p ∈ ps, a%p ≠ 0)
    (hb : ∀ p ∈ ps, b%p ≠ 0) (he : CubeClass a b) :
    signature ps a=signature ps b := by
  have hmap : ps.map (fun p => powMod a ((p-1)/3) p) =
      ps.map (fun p => powMod b ((p-1)/3) p) :=
    List.map_congr_left fun p h => character_eq (hp p h) (ha p h) (hb p h) he
  exact congrArg (fun ds : List ℕ => ds.foldl (fun x y => 65536*x+y) 0) hmap

structure Roots where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

structure Saved where
  index : ℕ
  sum : ℕ
  scale : ℕ
  roots : Roots

structure Group where
  rep : ℕ
  first : Saved
  copies : List Saved

def rootList (v : Roots) : List ℕ := [v.a,v.b,v.c,v.d,v.e,v.f,v.g,v.h]

def aligned (r : Saved) : List (Finset ℚ) :=
  let v := r.roots
  let s (n : ℕ) : ℚ := (n:ℚ)/r.scale
  [{s v.c,s v.d,s v.e},{s v.f,s v.g,s v.h},{s v.a,s v.d,s v.g},{s v.b,s v.e,s v.h}]

def valid (d : ℕ) (r : Saved) : Bool :=
  let v := r.roots
  decide (0<r.scale ∧ r.sum=d*r.scale^3 ∧ (rootList v).Nodup) &&
  (rootList v).all (fun n => decide (0<n)) &&
  decide (v.c^3+v.d^3+v.e^3=r.sum ∧ v.f^3+v.g^3+v.h^3=r.sum ∧
    v.a^3+v.d^3+v.g^3=r.sum ∧ v.b^3+v.e^3+v.h^3=r.sum)

def classCheck (ps : List ℕ) (g : Group) : Bool :=
  ps.all (fun p => g.rep%p != 0) && valid g.rep g.first &&
    g.copies.all (fun r => valid g.rep r && decide ((aligned r).toFinset=(aligned g.first).toFinset))

def alignedUnion (g : Group) : List (Finset ℚ) := (g.first :: g.copies).flatMap aligned

theorem same_marked_cycle {ps : List ℕ} {g : Group} (h : classCheck ps g = true)
    {E : Finset ℚ} (he : E ∈ alignedUnion g) : E ∈ aligned g.first := by
  simp only [classCheck,Bool.and_eq_true] at h
  obtain ⟨r,hr,hE⟩ := List.mem_flatMap.mp he
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hE
  · have hh := List.all_eq_true.mp h.2 r hr
    simp only [Bool.and_eq_true] at hh
    have eq := of_decide_eq_true hh.2
    exact List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr hE)

theorem six_lines_need_six {L : List (Finset ℚ)} (hlen : L.length < 6)
    {m : Fin 3 → Fin 3 → ℚ} (hinj : m.Injective2)
    (hr : ∀ i, line (m i) ∈ L) (hc : ∀ j, line (fun i => m i j) ∈ L) : False := by
  let F : Sum (Fin 3) (Fin 3) → {E // E ∈ L.toFinset} :=
    Sum.elim (fun i => ⟨line (m i),List.mem_toFinset.mpr (hr i)⟩)
      (fun j => ⟨line (fun i => m i j),List.mem_toFinset.mpr (hc j)⟩)
  have step : ∀ k : Fin 3, k+1 ≠ k := by decide
  have cross (i j : Fin 3) : line (m i) ≠ line (fun k => m k j) := by
    intro he
    have h : m i (j+1) ∈ line (m i) := mem_line.mpr ⟨j+1,rfl⟩
    rw [he] at h
    obtain ⟨k,hk⟩ := mem_line.mp h
    exact step j (hinj hk.symm).2
  have hF : Function.Injective F := by
    intro a b he
    have hv := congrArg Subtype.val he
    rcases a with i | i <;> rcases b with j | j
    · change line (m i)=line (m j) at hv
      have h : m i 0 ∈ line (m i) := mem_line.mpr ⟨0,rfl⟩
      rw [hv] at h
      obtain ⟨k,hk⟩ := mem_line.mp h
      exact congrArg Sum.inl (hinj hk.symm).1
    · exact (cross i j hv).elim
    · exact (cross j i hv.symm).elim
    · change line (fun k => m k i)=line (fun k => m k j) at hv
      have h : m 0 i ∈ line (fun k => m k i) := mem_line.mpr ⟨0,rfl⟩
      rw [hv] at h
      obtain ⟨k,hk⟩ := mem_line.mp h
      exact congrArg Sum.inr (hinj hk.symm).2
  have h : 6 ≤ L.toFinset.card := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective F hF
  have hc := List.toFinset_card_le L
  omega

theorem no_trade_in_class {ps : List ℕ} {g : Group} (h : classCheck ps g = true)
    {m : Fin 3 → Fin 3 → ℚ} (hinj : m.Injective2)
    (hr : ∀ i, line (m i) ∈ alignedUnion g) (hc : ∀ j, line (fun i => m i j) ∈ alignedUnion g) : False :=
  six_lines_need_six (by simp [aligned] : (aligned g.first).length<6) hinj
    (fun i => same_marked_cycle h (hr i)) (fun j => same_marked_cycle h (hc j))

end OMA.WitnessCommonSumJoin

#print axioms OMA.WitnessCommonSumJoin.reduced_scale
#print axioms OMA.WitnessCommonSumJoin.reduce_class
#print axioms OMA.WitnessCommonSumJoin.character_eq
#print axioms OMA.WitnessCommonSumJoin.signature_eq
#print axioms OMA.WitnessCommonSumJoin.same_marked_cycle
#print axioms OMA.WitnessCommonSumJoin.six_lines_need_six
#print axioms OMA.WitnessCommonSumJoin.no_trade_in_class
