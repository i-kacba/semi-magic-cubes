import WitnessNinthContacts
import WitnessOffAxisBandJoin

/-! Hermite contacts on signed genus-two quotients of the two-gap curve. -/

namespace OMA.WitnessShiftGenusTwoContacts

open OMA.WitnessOffAxisBandJoin (I pairLo pairHi)
open OMA.WitnessNinthContacts
  (Cubic Quartic Quadratic factor factor_eval sextic residual lowCoefficients nonzero roots
   roots_cover contact_identity)

abbrev Row := I → ℚ
abbrev Band := Row × Row
abbrev Pt := ℚ × ℚ
abbrev Label := I × I × Bool × I

def bands : List Band := [
  (![(4756780693779750/9660770792399),(212725456005240516096110951762279139574555757696139053095946577/302433564747720931125844518475416772813717197682714711794859),(26890503450857622/9660770792399)],![(9274024854596278368/13059495961450381),(253188704412545404901700576403750116320780427225883548382584681/302433564747720931125844518475416772813717197682714711794859),(36484416431260597404/13059495961450381)]),
  (![(37311253463376603/41823797395682),(135529692458323587/41823797395682),(698107699337221943631183265080913281795688099946154357604560801616565728562830266325879393078584312945537024123442095161872013/128225284713333790398325483296759424258556146406510548528246735047696494566863825987946682491615060748801877926159376249924)],![(260025595471/37134487),(268178431618/37134487),(1020432905735691771886036342727683982213282694685892004829687909077214241441717567531858301258426433253696660467177986318375749/128225284713333790398325483296759424258556146406510548528246735047696494566863825987946682491615060748801877926159376249924)]),
  (![(22437229110444864/271563311366371),(983321546890494081539538688054964916154767138048655908824651416560/786846850364371965513013317249306647553627827523039794014078459),(817945493743621836/271563311366371)],![(1306981812092879016/701349065237867),(1600933807406825021914856160408302128116691049109079029975901882728/786846850364371965513013317249306647553627827523039794014078459),(2267543782657542348/701349065237867)]),
  (![(1648203001255229/126800184872611),(462349081505705666485116826612641707938596413007831181340448639572477638929033206464214644320887786375499604347237878411047/3320160450737265296783228825121610281482479924983123577099858993979205811955258831109340436239212423584715717877700059478),(174584179603664816/126800184872611)],![(6855140087626/23455964887),(5428091868774749959088810670090183728502758560159130585204075707757457620881989570443943033209522070156042915862611613158703067/17948396537443056173484620165258439508272943834701203280772491145625206431738506990218946234003418540876471289512415287390734),(32397844491823/23455964887)])
]

def shift (b : Band) (i j : I) := (b.1 j)^3-(b.1 i)^3

def goodBand (b : Band) : Prop :=
  (∀ i, 0<b.1 i ∧ 0<b.2 i) ∧ StrictMono b.1 ∧ StrictMono b.2 ∧
  (∀ i, (b.2 i)^3-(b.2 0)^3=shift b 0 i)

instance (b : Band) : Decidable (goodBand b) := by
  unfold goodBand StrictMono
  infer_instance

def alpha (b : Band) (i : I) := shift b i (pairLo i)
def beta (b : Band) (i : I) := shift b i (pairHi i)
def D (b : Band) (i : I) := beta b i-alpha b i
def E (b : Band) (i : I) := -alpha b i

def inverse (a b u v : ℚ) := (u^3-a-b+v)/2

theorem inverse_product {a b u v : ℚ}
    (h : v^2=sextic (b-a) (-a) u) :
    u^3*inverse a b u v=(inverse a b u v+a)*(inverse a b u v+b) := by
  unfold sextic at h
  unfold inverse
  linear_combination -(1/4:ℚ)*h

theorem third_cube {a b u v x y : ℚ} (h : v^2=sextic (b-a) (-a) u) (yn : y≠0)
    (hx : x^3=inverse a b u v) (hy : y^3=inverse a b u v+a) :
    (u*x/y)^3=inverse a b u v+b := by
  rw [div_pow,mul_pow,hx]
  apply (div_eq_iff (pow_ne_zero 3 yn)).mpr
  rw [hy,mul_comm (inverse a b u v+b)]
  exact inverse_product h

def project (b : Band) (i : I) (r : Row) : Pt :=
  let t := (r i)^3
  (r (pairLo i)*r (pairHi i)/r i,t-alpha b i*beta b i/t)

def marks (b : Band) (i : I) : I → Pt :=
  ![project b i b.1,project b i b.2,(0,D b i)]

def labels : List Label := ([(0,1),(0,2),(1,2)] : List (I × I)).flatMap fun (j,k) =>
  [false,true].flatMap fun f => (List.finRange 3).map fun n => (j,k,f,n)

theorem labels_exact : ∀ (j k : I) (f : Bool) (n : I), (j,k,f,n)∈labels ↔ j<k := by
  decide +kernel

structure Contact where
  a : ℚ
  b : ℚ
  cubic : Cubic
  triple : Bool

def fromTaylor (u v r s t : ℚ) : Cubic :=
  ⟨v-r*u+s*u^2-t*u^3,r-2*s*u+3*t*u^2,s-3*t*u,t⟩

def interpolate (A : ℚ) (P Q : Pt) (tr : Bool) : Contact :=
  let (u,v) := P
  let (x,y) := Q
  let d := x-u
  let r := 3*u^2*(u^3-A)/v
  let k := 3*x^2*(x^3-A)/y
  let s := if tr then (15*u^4-6*A*u-r^2)/(2*v) else (3*(y-v)/d-2*r-k)/d
  let t := if tr then (y-v-r*d-s*d^2)/d^3 else (r+k-2*(y-v)/d)/d^2
  ⟨u,x,fromTaylor u v r s t,tr⟩

def chart (b : Band) (i : I) : Label → Option Contact
  | (j,k,f,n) =>
    let P := marks b i j
    let R := marks b i k
    let Q := if f then (R.1,-R.2) else R
    let A := alpha b i+beta b i
    if P.1≠Q.1 ∧ P.2≠0 ∧ Q.2≠0 then
      if n=2 then some (interpolate A Q P true)
      else some (interpolate A P Q (n==1))
    else none

def quartic (q : Contact) : Quartic :=
  if q.triple then factor q.a q.a q.a q.b else factor q.a q.a q.b q.b

def charts (b : Band) (i : I) : List Contact := labels.filterMap (chart b i)

theorem charts_exact {b : Band} {i : I} {q : Contact} :
    q∈charts b i ↔ ∃ (j k : I) (f : Bool) (n : I), j<k ∧ chart b i (j,k,f,n)=some q := by
  constructor
  · intro hm
    obtain ⟨⟨j,k,f,n⟩,hl,he⟩ := List.mem_filterMap.mp hm
    exact ⟨j,k,f,n,(labels_exact j k f n).mp hl,he⟩
  · rintro ⟨j,k,f,n,h,he⟩
    exact List.mem_filterMap.mpr ⟨(j,k,f,n),(labels_exact j k f n).mpr h,he⟩

def squareResidue (p : ℕ) (n : ℤ) : Bool :=
  (List.range p).any fun r => ((r:ℤ)^2%(p:ℤ))==n%(p:ℤ)

theorem squareResidue_sq {p : ℕ} (hp : 0<p) (z : ℤ) :
    squareResidue p (z^2)=true := by
  have hp' : 0<(p:ℤ) := by exact_mod_cast hp
  have pos := Int.emod_nonneg z hp'.ne'
  have lt := Int.emod_lt_of_pos z hp'
  refine List.any_eq_true.mpr ⟨(z%(p:ℤ)).toNat,List.mem_range.mpr (by omega),?_⟩
  apply beq_iff_eq.mpr
  rw [Int.toNat_of_nonneg pos]
  exact (Int.mod_modEq z (p:ℤ)).pow 2

def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

def badSquare (d : ℚ) : Bool := decide (d<0) ||
  primes.any (fun p => decide (0<p) && (!squareResidue p d.num || !squareResidue p (d.den:ℤ)))

theorem square_not_bad (w : ℚ) : badSquare (w^2)=false := by
  unfold badSquare
  simp only [not_lt.mpr (sq_nonneg w),decide_false,Bool.false_or,List.any_eq_false]
  intro p _
  by_cases hp : 0<p
  · simp [hp,Rat.num_pow,Rat.den_pow,Nat.cast_pow,squareResidue_sq hp]
  · simp [hp]

def rootsFast (q : Quadratic) : List ℚ :=
  if q.c2≠0 ∧ badSquare (q.c1^2-4*q.c2*q.c0)=true then [] else roots q

theorem rootsFast_cover {q : Quadratic} {u : ℚ} (hn : nonzero q) (e : q.eval u=0) :
    u∈rootsFast q := by
  unfold rootsFast
  have h : (2*q.c2*u+q.c1)^2=q.c1^2-4*q.c2*q.c0 := by
    unfold Quadratic.eval at e
    linear_combination 4*q.c2*e
  rw [←h,square_not_bad]
  simpa using roots_cover hn e

def check (b : Band) (i : I) (q : Contact) : Bool :=
  let r := residual q.cubic (quartic q)
  decide (lowCoefficients (D b i) (E b i) q.cubic (quartic q) ∧ nonzero r) &&
    (rootsFast r).all (fun u => decide (u=q.a ∨ u=q.b))

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem counts : bands.length=4 ∧ labels.length=18 ∧
    bands.all (fun b => decide (goodBand b) &&
      (List.finRange 3).all (fun i => decide ((charts b i).length=18)))=true := by
  decide +kernel

theorem checked : bands.all (fun b =>
    (List.finRange 3).all fun i => (charts b i).all (check b i))=true := by
  decide +kernel

theorem no_new_contact (b : Band) (hb : b∈bands) (i : I) (q : Contact) (hq : q∈charts b i)
    (u : ℚ) (a : u≠q.a) (c : u≠q.b) :
    sextic (D b i) (E b i) u ≠ (q.cubic.eval u)^2 := by
  intro touch
  have H := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked b hb)
    i (by simp)) q hq
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at H
  have qr : (quartic q).eval u≠0 := by
    cases t : q.triple with
    | false =>
      simp [quartic,t,factor_eval,sub_ne_zero.mpr a,sub_ne_zero.mpr c]
    | true =>
      simp [quartic,t,factor_eval,sub_ne_zero.mpr a,sub_ne_zero.mpr c]
  have E := contact_identity H.1.1 u
  rw [touch,sub_self] at E
  have rr := rootsFast_cover H.1.2 ((mul_eq_zero.mp E.symm).resolve_left qr)
  rcases of_decide_eq_true (List.all_eq_true.mp H.2 u rr) with ho|ho
  · exact a ho
  · exact c ho

end OMA.WitnessShiftGenusTwoContacts

#print axioms OMA.WitnessShiftGenusTwoContacts.inverse_product
#print axioms OMA.WitnessShiftGenusTwoContacts.third_cube
#print axioms OMA.WitnessShiftGenusTwoContacts.labels_exact
#print axioms OMA.WitnessShiftGenusTwoContacts.charts_exact
#print axioms OMA.WitnessShiftGenusTwoContacts.rootsFast_cover
#print axioms OMA.WitnessShiftGenusTwoContacts.counts
#print axioms OMA.WitnessShiftGenusTwoContacts.checked
#print axioms OMA.WitnessShiftGenusTwoContacts.no_new_contact
