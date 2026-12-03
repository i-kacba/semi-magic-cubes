import WholeSquarePrymCount

/-! Simultaneous arithmetic in base 65536. Each digit stores one residue
modulo 11, and every intermediate digit is below 512. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rep (n : Nat) := ((1 <<< (16*n))-1)/65535
def above (R a b : Nat) := ((a+(256-b)*R) &&& (R <<< 8)) >>> 8
def cut (R a b : Nat) := a-b*above R a b
def plus (R x y : Nat) := cut R (x+y) 11
def minus (R x y : Nat) := cut R (x+11*R-y) 11
def bit (R y j : Nat) := (y >>> j) &&& R
def pick (mask x : Nat) := x &&& (15*mask)
def times (R x y : Nat) :=
  let v := pick (bit R y 0) x + 2*pick (bit R y 1) x +
    4*pick (bit R y 2) x + 8*pick (bit R y 3) x
  cut R (cut R (cut R (cut R v 88) 44) 22) 11

abbrev K2 := Nat × Nat
abbrev K4 := K2 × K2
def add2 (R : Nat) (x y : K2) : K2 := (plus R x.1 y.1,plus R x.2 y.2)
def sub2 (R : Nat) (x y : K2) : K2 := (minus R x.1 y.1,minus R x.2 y.2)
def mul2 (R : Nat) (x y : K2) : K2 :=
  let a := times R x.1 y.1
  let b := times R x.2 y.2
  (minus R a b,minus R (minus R (times R (plus R x.1 x.2) (plus R y.1 y.2)) a) b)
def delta (R : Nat) (x : K2) : K2 := (minus R x.1 x.2,plus R x.1 x.2)
def add (R : Nat) (x y : K4) : K4 := (add2 R x.1 y.1,add2 R x.2 y.2)
def sub (R : Nat) (x y : K4) : K4 := (sub2 R x.1 y.1,sub2 R x.2 y.2)
def mul (R : Nat) (x y : K4) : K4 :=
  let a := mul2 R x.1 y.1
  let b := mul2 R x.2 y.2
  (add2 R a (delta R b),sub2 R (sub2 R (mul2 R (add2 R x.1 x.2) (add2 R y.1 y.2)) a) b)
def con (R a : Nat) : K4 :=
  ((R*(a%11),R*(a/11%11)),(R*(a/121%11),R*(a/1331%11)))
def mulNat (R : Nat) (x : K4) (s : Nat) : K4 :=
  ((times R x.1.1 (s*R),times R x.1.2 (s*R)),(times R x.2.1 (s*R),times R x.2.2 (s*R)))
def chooseK (m : Nat) (x : K4) : K4 :=
  ((pick m x.1.1,pick m x.1.2),(pick m x.2.1,pick m x.2.2))

def eqmask2 (R : Nat) (x y : K2) :=
  R-above R ((x.1 ^^^ y.1) ||| (x.2 ^^^ y.2)) 1
def eqmask (R : Nat) (x y : K4) := eqmask2 R x.1 y.1 &&& eqmask2 R x.2 y.2

def binpow {A : Type*} (one : A) (op : A→A→A) (x : A) (n : Nat) : A :=
  if h : n=0 then one else
    let y := binpow one op (op x x) (n/2)
    if n%2=0 then y else op x y
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def roots (R : Nat) (wide : Bool) (x : K4) : Nat × K4 :=
  let h := binpow (con R 1) (mul R) x (if wide then 458 else 8)
  let h2 := mul R h h
  let choices := if wide then [1,242,48,11616,110,11979,81,4961]
                 else [1,48,110,81]
  choices.foldl (fun (t : Nat×K4) c =>
    let z := con R c
    let m := eqmask R (mul R (mul R z z) h2) x
    (t.1 ||| m,add R t.2 (chooseK m (mul R z h)))) (0,con R 0)

def character (R : Nat) (wide : Bool) (x : K4) : K2 :=
  let y := if wide then sub2 R (mul2 R x.1 x.1) (delta R (mul2 R x.2 x.2)) else x.1
  binpow (R,0) (mul2 R) y 40

abbrev Mark := Nat × K2
def marks (R : Nat) (wide : Bool) (s : Nat) (k : K4) : Mark × Mark :=
  let one := con R 1
  let sk := mulNat R k s
  let special := eqmask R sk one
  let om := (12-s)%11
  let s2k := mulNat R sk s
  let h := sub R one s2k
  let d := sub R (mulNat R sk (om*om%11)) (mulNat R (mul R h h) 3)
  let (valid,y) := roots R wide d
  let U := sub R (add R one (mulNat R (sub R k one) (2*s%11))) s2k
  let c := mulNat R (sub R sk one) (6*s*om%11)
  let single := (4*s*(s*s+12-s)%11)
  let main := chooseK (R-special) (mul R c (add R U y))
  let v := character R wide (add R main (chooseK special (con R single)))
  let z := character R wide (mul R c (sub R U y))
  ((valid,v),((R-special) &&& (R-eqmask R y (con R 0)) &&& valid,z))

def digit (n stride : Nat) :=
  if n ≤ stride then 0 else
    let pattern := ((List.range 11).foldl (fun s i => s+(i <<< (16*stride*i))) 0)*rep stride
    pattern*(((1 <<< (16*n))-1)/((1 <<< (16*11*stride))-1))

def matching (R : Nat) (a b : Mark) : Nat × Nat :=
  let seen := a.1 &&& b.1
  (seen,seen &&& eqmask2 R a.2 b.2)

def finish (R : Nat) (a b : Mark×Mark) : ℤ :=
  let z := [matching R a.1 b.1,matching R a.1 b.2,matching R a.2 b.1,matching R a.2 b.2]
  let all := (z.map Prod.fst).sum % 65535
  let same := (z.map Prod.snd).sum % 65535
  (all:ℤ)-3*same

def sumPacked (wide : Bool) (s r : Nat) : ℤ :=
  let n := if wide then 14641 else 121
  let R := rep n
  let k := ((digit n 1,digit n 11),(digit n 121,digit n 1331))
  finish R (marks R wide s k) (marks R wide r k) + WholeSquarePrymCount.term wide s r n

theorem one_lane : ∀ x y : Fin 11,
    plus 1 x y=(x.val+y.val)%11 ∧ times 1 x y=(x.val*y.val)%11 ∧
    minus 1 x y=(x.val+11-y.val)%11 := by decide +kernel

/-- Encoding a vector in radix 65536 preserves its digit sum modulo 65535. -/
theorem digit_sum_mod (xs : List ℕ) :
    (xs.foldr (fun x z => x+65536*z) 0)%65535=xs.sum%65535 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons,List.sum_cons]
    conv_lhs => rw [Nat.add_mod,Nat.mul_mod,ih]
    conv_rhs => rw [Nat.add_mod]
    norm_num [Nat.mod_mod]

#print axioms one_lane
#print axioms digit_sum_mod
end OMA.SemiMagicCubes.WholeSquarePrymPacked

