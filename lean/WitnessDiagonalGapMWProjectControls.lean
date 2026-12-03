import WitnessDiagonalGapMWProjectNew

/-! A projected local pass and the actual rational point. -/

namespace OMA.WitnessDiagonalGapMWProject

open OMA.WitnessDiagonalGapMWLattice
open OMA.WitnessDiagonalGapMWRefine (VerifiedGrid point grid ninth_noncube rowsLow)
open OMA.WitnessDiagonalGapMWSieve (RP liftClasses ninthPoly atPlace)
open OMA.WitnessMovingWeight (cubeResidue)
open OMA.WitnessFixedDiagonalGapRatio (gapRatio mark)

def projectPass (M N : ℕ) (r : Row) (w : Word) : Bool :=
  !(keep M N [(rem w.1 M,rem w.2.1 N)] w.2.2 r).isEmpty

theorem rem_lt (x : ℤ) {M : ℕ} (hM : 0<M) : rem x M<M := by
  have hb : (0:ℤ)<(M:ℤ) := by exact_mod_cast hM
  have hh := Int.emod_lt_of_pos x hb
  unfold rem
  omega

theorem projection_necessary {M N : ℕ} (hM : 0<M) (hN : 0<N) (r : Row)
    (hd : 0<r.d) (he : 0<r.e) (h₁ : r.left.order∣M*r.d) (h₂ : r.right.order∣N*r.e)
    (w : Word) (h : passesBox [r] w=true) : projectPass M N r w=true := by
  let a := rem w.1 M
  let b := rem w.2.1 N
  let x := rem w.1 (M*r.d)
  let y := rem w.2.1 (N*r.e)
  have ex : x%M=a := rem_mod _ (Nat.mul_pos hM hd) (dvd_mul_right M r.d)
  have ey : y%N=b := rem_mod _ (Nat.mul_pos hN he) (dvd_mul_right N r.e)
  have hl : r.accepts w.2.2 x y=true := by
    simpa [Row.accepts,x,y,rem_mod _ (Nat.mul_pos hM hd) h₁,
      rem_mod _ (Nat.mul_pos hN he) h₂,passesBox] using h
  have hr : Reduced M N [(a,b)] := by
    simpa [Reduced,a,b] using And.intro (rem_lt w.1 hM) (rem_lt w.2.1 hN)
  have hx := (keep_exact hM hN hr w.2.2 r hd he h₁ h₂).mpr
    ⟨show (x%M,y%N)∈[(a,b)] by rw [ex,ey]; simp,hl⟩
  unfold projectPass
  change (!(keep M N [(a,b)] w.2.2 r).isEmpty)=true
  cases hh : keep M N [(a,b)] w.2.2 r <;> simp_all

#print axioms projection_necessary

def localValue (r : Row) (tr : Bool) (x y : ℕ) : ℤ :=
  let R := r.left.advance (r.left.orbit (x%r.left.order)) (r.right.orbit (y%r.right.order))
  match r.left.translate tr R with
  | none => ninthPoly r.left.h 1 0 0
  | some (u,v) => ninthPoly r.left.h u v 1

theorem accepts_value (r : Row) (tr : Bool) (x y : ℕ) :
    r.accepts tr x y=cubeResidue r.left.p (localValue r tr x y) := by
  have e (q : RP) : r.left.good q=cubeResidue r.left.p
      (match q with | none => ninthPoly r.left.h 1 0 0
                    | some (u,v) => ninthPoly r.left.h u v 1) := by
    rcases q with _ | ⟨u,v⟩ <;> rfl
  unfold Row.accepts Row.localPass localValue
  exact e _

def LiftWitness (M N : ℕ) (r : Row) (w : Word) (a b z : ℕ) : Prop :=
  a<r.d ∧ b<r.e ∧ z<r.left.p ∧
    (z:ℤ)^3%(r.left.p:ℤ)=localValue r w.2.2 (rem w.1 M+M*a) (rem w.2.1 N+N*b)%(r.left.p:ℤ)

instance (M N : ℕ) (r : Row) (w : Word) (a b z : ℕ) :
    Decidable (LiftWitness M N r w a b z) := by unfold LiftWitness; infer_instance

theorem project_of_witness {M N : ℕ} (r : Row) (w : Word) {a b z : ℕ}
    (h : LiftWitness M N r w a b z) : projectPass M N r w=true := by
  let s := (rem w.1 M,rem w.2.1 N)
  let x := s.1+M*a
  let y := s.2+N*b
  have hlift (m d u i : ℕ) (hi : i<d) : u+m*i ∈ liftClasses m d [u] := by
    apply List.mem_flatMap.mpr
    exact ⟨u,by simp,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩
  have hm : (x,y)∈liftPairs M N r.d r.e [s] :=
    mem_liftPairs.mpr ⟨s,by simp,hlift M r.d s.1 a h.1,hlift N r.e s.2 b h.2.1⟩
  have hp : cachedPass r w.2.2 (x,y)=true := by
    rw [cached_eq,accepts_value]
    exact List.any_eq_true.mpr ⟨z,List.mem_range.mpr h.2.2.1,beq_iff_eq.mpr h.2.2.2⟩
  have hr : (x,y)∈keep M N [s] w.2.2 r := List.mem_filter.mpr ⟨hm,hp⟩
  unfold projectPass
  change (!(keep M N [s] w.2.2 r).isEmpty)=true
  cases he : keep M N [s] w.2.2 r <;> simp_all

#print axioms project_of_witness

def projections : List (Spec × ℕ × ℕ × ℕ) :=
  [((13093,72,36,3,1),0,0,6264),((2539,72,432,3,3),0,0,41),
   ((367,96,192,1,4),0,0,43),((277,18,144,3,1),1,0,81),
   ((7219,56,112,7,7),0,0,2310),((313,160,40,5,5),0,0,86),
   ((487,240,48,5,1),0,0,264),((139,80,16,5,1),0,0,11),
   ((3187,12,28,1,7),0,1,1829),((151,42,42,7,7),0,0,70),
   ((1459,24,720,1,5),0,0,606)]

def projectionPlaces : List Row := projections.map (fun x => row first x.1)

def h9Control : Word := (-23,41,false)
def actualPlace : Row := row first (277,18,144,3,1)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem projection_primes (r : Row) (hr : r∈projectionPlaces) : r.left.p.Prime := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  simp only [projections,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [row,atPlace]

theorem projection_orders : projectionPlaces.all (fun r =>
    let p := r.left.p
    let h := r.left.h
    periodTest r.left && periodTest r.right &&
    decide (0<r.d ∧ 0<r.e ∧ r.left.order∣384*r.d ∧ r.right.order∣144*r.e ∧
      3<p ∧ (gapRatio first.seed).den%p≠0 ∧ (mark first.seed).1.den%p≠0 ∧
      (mark first.seed).2.den%p≠0 ∧ first.second.1.den%p≠0 ∧ first.second.2.den%p≠0 ∧
      h^2%p≠1 ∧ (1+h^2+h^4)%p≠0))=true := by
  decide +kernel

#print axioms projection_primes
#print axioms projection_orders

theorem projection_witnesses :
    projections.all (fun (s,a,b,z) => decide (LiftWitness 384 144 (row first s) h9Control a b z))=true := by
  decide +kernel

theorem h9_projected_pass :
    passesBox rowsLow h9Control=true ∧
    projectionPlaces.all (fun r => projectPass 384 144 r h9Control)=true ∧
    passesBox [actualPlace] h9Control=false := by
  refine ⟨by decide +kernel,?_ ,by decide +kernel⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨⟨s,a,b,z⟩,hs,rfl⟩ := List.mem_map.mp hr
  exact project_of_witness (row first s) h9Control
    (of_decide_eq_true (List.all_eq_true.mp projection_witnesses _ hs))

#print axioms projection_witnesses
#print axioms h9_projected_pass

theorem h9_grid : VerifiedGrid h9Control := by
  unfold VerifiedGrid SixSums
  decide +kernel

#print axioms h9_grid

theorem h9_noncube : ¬ ∃ z : ℚ, z^3=(grid h9Control).ninth :=
  ninth_noncube h9Control h9_grid

theorem h9_reduced :
    actualReduction actualPlace.left.p (point h9Control)=computedReduction actualPlace h9Control := by
  decide +kernel

/- For regular affine additions, reduction uses only the slope and the two chord identities.
The general good-reduction homomorphism also handles poles and exceptional sums. -/

theorem regular_chord_map {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (a b d e m x y u w z : R) (ha : f a≠0) (hd : f d≠0)
    (hSlope : m*d=e) (hAbscissa : a*(w+x+u)=m^2-b) (hOrdinate : z=m*(x-w)-y) :
    f m=f e/f d ∧
    f w=((f e/f d)^2-f b)/f a-f x-f u ∧
    f z=(f e/f d)*(f x-f w)-f y := by
  have hm : f m=f e/f d :=
    (eq_div_iff hd).2 (by simpa only [map_mul] using congrArg f hSlope)
  have hw : f w+f x+f u=(f m^2-f b)/f a := by
    apply (eq_div_iff ha).2
    simpa only [map_mul,map_add,map_pow,map_sub,mul_comm] using congrArg f hAbscissa
  refine ⟨hm,?_,?_⟩
  · rw [←hm,←hw]
    ring
  · rw [←hm]
    simp only [hOrdinate,map_sub,map_mul]

end OMA.WitnessDiagonalGapMWProject

#print axioms OMA.WitnessDiagonalGapMWProject.h9_noncube
#print axioms OMA.WitnessDiagonalGapMWProject.h9_reduced
#print axioms OMA.WitnessDiagonalGapMWProject.regular_chord_map

