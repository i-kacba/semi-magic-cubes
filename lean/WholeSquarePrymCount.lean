import Mathlib

/-! Independent exact count over F_(11^2) and F_(11^4).  Elements are c+d i
with i²=-1 and x+y z with z²=1+i.  The byte lookup certificates are checked
against multiplication in the quadratic field. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymCount
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def a2 (a b : Nat) := (a%11+b%11)%11+11*((a/11+b/11)%11)
def neg2 (a : Nat) := (11-a%11)%11+11*((11-a/11)%11)
def m2 (a b : Nat) := (a%11*(b%11)+10*(a/11)*(b/11))%11+
  11*((a%11*(b/11)+a/11*(b%11))%11)
def pow2 (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => m2 a (pow2 a n)

def byte (tab a : Nat) := (tab >>> (8*a)) % 256

def sqrt2 := byte 0x793879792a1e79791079301b797928797934797939157979792d3a260f7979791879312079797979143b792435790e7979797922791d3c2e7913797979792b791a3d793217797979790d3e7929797979363f27127979791f1c79792579792f7979400c79417979231979791179330b0337162c040205210100
def char2 := byte 0x15d265d5d26265d2601012601265d5d26265d015d015d5d015d265d2601262601262626015d26015d5d5d0126265d2601015d265d5d015d5d265d0101265d2626015d5d5d01265d0126262601262601265d265d015d5d015d015d26265d5d2601260101265d26265d5d265d01010101010101010101010100
def inv2 := byte 0x4767711928251e766a480b4f290f703b3e771224564259571f11272610184e622c616441514b4454386d5a2134533f1b6f781c3a522f6355324a680c1569453150162a174c304039334320235822366c745e5d73652d2b4d2e60720d464914755b35373c1a0e665f5c6b131d3d6e0a05070802090304060100

theorem small_tables : ∀ i : Fin 121,
    (sqrt2 i<121 → m2 (sqrt2 i) (sqrt2 i)=i.val) ∧
    sqrt2 (m2 i i)<121 ∧ char2 i=pow2 i 40 ∧
    (i.val≠0 → m2 i (inv2 i)=1) := by decide +kernel

theorem field_constants : sqrt2 12=121 ∧ m2 12 61=1 ∧
    pow2 38 3=1 ∧ 38≠1 := by decide +kernel

def a4 (a b : Nat) := a2 (a%121) (b%121) + 121*a2 (a/121) (b/121)
def neg4 (a : Nat) := neg2 (a%121)+121*neg2 (a/121)
def m4 (a b : Nat) := a2 (m2 (a%121) (b%121)) (m2 12 (m2 (a/121) (b/121)))+
  121*a2 (m2 (a%121) (b/121)) (m2 (a/121) (b%121))
def norm4 (a : Nat) := a2 (m2 (a%121) (a%121)) (neg2 (m2 12 (m2 (a/121) (a/121))))
def sqrt4 (a : Nat) :=
  let c := a%121
  let d := a/121
  if d=0 then
    let u := sqrt2 c
    if u<121 then u else 121*sqrt2 (m2 61 c)
  else
    let n := sqrt2 (norm4 a)
    if n=121 then 14641 else
    let h := sqrt2 (m2 6 (a2 c n))
    let u := if h<121 then h else sqrt2 (m2 6 (a2 c (neg2 n)))
    u+121*m2 d (inv2 (m2 2 u))

def charVal (large : Bool) (x : Nat) := char2 (if large then norm4 x else x)

/-- A 121 sentinel omits a nonexistent conic point or the totally ramified sign. -/
def values (large : Bool) (s k : Nat) : Nat × Nat :=
  let size := if large then 14641 else 121
  if k=size then
    let atInf := fun w => charVal large (m2 (a2 1 (neg2 s)) (a2 1 (m2 w s)))
    (atInf 38,atInf (m2 38 38))
  else
    let sk := m4 s k
    if sk=1 then
      (charVal large (m2 4 (m2 s (a2 1 (a2 (m2 s s) (neg2 s))))),121)
    else
      let om := a2 1 (neg2 s)
      let ks2 := m4 sk s
      let h := a4 1 (neg4 ks2)
      let d := a4 (m4 sk (m2 om om)) (neg4 (m4 3 (m4 h h)))
      let y := if large then sqrt4 d else sqrt2 d
      if y=size then (121,121) else
      let U := a4 (a4 1 (m4 (m2 2 s) (a4 k 10))) (neg4 ks2)
      let coeff := m4 (m2 6 (m2 s om)) (a4 sk 10)
      let value := fun v => charVal large (m4 coeff (a4 U v))
      (value y, if y=0 then 121 else value (neg4 y))

def weight (a b : Nat) : ℤ := if a=121 ∨ b=121 then 0 else if a=b then -2 else 1
def term (large : Bool) (s r k : Nat) : ℤ :=
  let (a,b) := values large s k
  let (c,d) := values large r k
  weight a c + weight a d + weight b c + weight b d

def block (large : Bool) (s r start len : Nat) : ℤ :=
  (List.range len).foldl (fun acc j => acc+term large s r (start+j)) 0

/-- Continuous powers of a primitive sixteenth root; their squares exhaust the
eight phases needed for square-root testing. -/
theorem phase_constants :
    [1,242,48,11616,110,11979,81,4961].map (m4 242) =
      [242,48,11616,110,11979,81,4961,10] ∧
    [1,48,110,81].map (m2 48)=[48,110,81,10] := by decide +kernel

#print axioms phase_constants
#print axioms small_tables
#print axioms field_constants
end OMA.SemiMagicCubes.WholeSquarePrymCount

