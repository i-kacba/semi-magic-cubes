import WitnessCommonProduct

/-! Bounded elliptic words and the exact recovery of factorization candidates. -/

namespace OMA.WitnessCommonProduct

open OMA.WitnessCubeClassJoin (Point pairLess)
open OMA.WitnessMovedArm (fixed)
open OMA.WitnessMovedArm.Control (badPoint)

def canon (p : Point) : Point := (min p.1 p.2,max p.1 p.2)
def cubed (p : Point) : Point := (p.1^3,p.2^3)

structure Level where
  first : Point
  others : List Point

def level97 : Level := ⟨(1/2,3/131),[(59/131,1/3)]⟩
def localLevel : Level :=
  ⟨(2/15,14329251/384234031),[(389010439/3458106279,1/10)]⟩
def perimeter : Level := ⟨(389010439/3458106279,1002994001/9940030010),[]⟩
def moved : Level :=
  let (a,b) := fixed false
  ⟨(a.1*b.2.1/(b.1*a.2.1),a.1*badPoint.1/(badPoint.2*a.2.2)),[]⟩

def levels : List Level := [level97,localLevel,perimeter,moved]
def Q (l : Level) : ℚ := product l.first
def marks (l : Level) : List Point :=
  ((l.first::l.others).map canon).eraseDups
def known (l : Level) : List Point := (marks l).map cubed

def add (A : ℚ) : Option Point → Option Point → Option Point
  | none, q => q
  | p, none => p
  | some (x,y), some (u,v) =>
    if x=u ∧ y+v=0 then none else
      let m := if x=u ∧ y=v then (3*x^2+A)/(2*y) else (v-y)/(u-x)
      let z := m^2-x-u
      some (z,m*(x-z)-y)

def neg : Option Point → Option Point := Option.map fun p => (p.1,-p.2)

def markPoint (l : Level) (plus : Bool) (p : Point) : Option Point :=
  let X := p.1/p.2
  if X+epsilon plus=0 then none else some (weierstrass (Q l) plus X (ordinate p))

def singles (A : ℚ) (p : Option Point) : List (Option Point) :=
  let p2 := add A p p
  [p,p2,add A p2 p]

def mixed (A : ℚ) (p q : Option Point) : List (Option Point) :=
  [add A p q,add A (add A p p) q,add A p (add A q q)]

def words (l : Level) (plus : Bool) : List (Option Point) :=
  let A := coeff (Q l) plus
  let L := marks l
  let pt := markPoint l plus
  (L.flatMap fun p => singles A (pt p)) ++
    (L.flatMap fun p => L.flatMap fun q =>
      if pairLess p q then mixed A (pt p) (pt q) ++ mixed A (pt p) (neg (pt q)) else [])

def shifts (l : Level) (plus : Bool) : List (Option Point) :=
  let T := some (3,alpha (Q l) plus)
  [none,T,neg T]

def orbit (l : Level) (plus : Bool) : List (Option Point) :=
  ((words l plus).flatMap fun p =>
    (shifts l plus).map (fun q => add (coeff (Q l) plus) p q)).eraseDups

theorem word_scope {l : Level} {plus : Bool} {w : Option Point} :
    w ∈ words l plus ↔
      (∃ p ∈ marks l, w ∈ singles (coeff (Q l) plus) (markPoint l plus p)) ∨
      ∃ p ∈ marks l, ∃ q ∈ marks l, pairLess p q=true ∧
        (w ∈ mixed (coeff (Q l) plus) (markPoint l plus p) (markPoint l plus q) ∨
         w ∈ mixed (coeff (Q l) plus) (markPoint l plus p) (neg (markPoint l plus q))) := by
  have branch (p q : Point) :
      w ∈ (if pairLess p q then
        mixed (coeff (Q l) plus) (markPoint l plus p) (markPoint l plus q) ++
          mixed (coeff (Q l) plus) (markPoint l plus p) (neg (markPoint l plus q))
        else []) ↔ pairLess p q=true ∧
        (w ∈ mixed (coeff (Q l) plus) (markPoint l plus p) (markPoint l plus q) ∨
         w ∈ mixed (coeff (Q l) plus) (markPoint l plus p) (neg (markPoint l plus q))) := by
    cases pairLess p q <;> simp
  simp only [words,List.mem_append,List.mem_flatMap,branch]

theorem orbit_scope {l : Level} {plus : Bool} {w : Option Point} :
    w ∈ orbit l plus ↔
      ∃ p ∈ words l plus, ∃ q ∈ shifts l plus, add (coeff (Q l) plus) p q=w := by
  simp [orbit,List.mem_flatMap]

def recover (l : Level) (plus : Bool) (p : Option Point) : Option ℚ := do
  let w ← p
  if w.1=3 then none else
    fromTrace (alpha (Q l) plus/(w.1-3)-2*epsilon plus)

def ratios (l : Level) : List ℚ :=
  (1 :: [true,false].flatMap fun plus => (orbit l plus).filterMap (recover l plus)).eraseDups

theorem ratios_scope {l : Level} {X : ℚ} : X ∈ ratios l ↔ X=1 ∨
    ∃ b : Bool, ∃ p ∈ orbit l b, recover l b p=some X := by
  simp only [ratios,List.mem_eraseDups,List.mem_cons,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro (h | ⟨b,_,p,hp,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b,p,hp,e⟩
  · rintro (h | ⟨b,p,hp,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b,by cases b <;> simp,p,hp,e⟩

def factors (l : Level) : List Point := ((ratios l).flatMap (decode (Q l))).eraseDups

theorem known_from_ratio {l : Level} {r s : ℚ} (hr : 0 < r) (hrs : r ≤ s) (hs : s < 1)
    (hq : product (r,s)=Q l) (hx : r/s ∈ ratios l) : (r^3,s^3) ∈ factors l := by
  apply List.mem_eraseDups.mpr
  rw [←hq]
  exact List.mem_flatMap.mpr ⟨_,hx,physical_factor hr hrs hs⟩

end OMA.WitnessCommonProduct

#print axioms OMA.WitnessCommonProduct.word_scope
#print axioms OMA.WitnessCommonProduct.orbit_scope
#print axioms OMA.WitnessCommonProduct.ratios_scope
#print axioms OMA.WitnessCommonProduct.known_from_ratio

