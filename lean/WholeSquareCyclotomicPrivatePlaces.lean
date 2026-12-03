import WholeSquarePivotDenominatorEscape

/-! Exact modular certificates for private primitive contacts of all
two-rectangle readings on the common eight-root ellipse. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclotomicPrivatePlaces

open WholeSquarePivotDenominatorEscape (ellipse)

/-- Rectangle labels give the omitted row and column. The low bit selects
the chosen pair of opposite cells in the denominator of its ratio. -/
def endpoints (flag : ℕ) : ℕ × ℕ :=
  let i := flag / 6
  let j := flag / 2 % 3
  let r := if i=0 then 1 else 0
  let s := if i=2 then 1 else 2
  let c := if j=0 then 1 else 0
  let d := if j=2 then 1 else 2
  if flag%2=0 then (3*r+c,3*s+d) else (3*r+d,3*s+c)

def flagsOf (k : ℕ) : ℕ × ℕ :=
  let a := k/4/9
  let b := k/4%9
  (2*a+k/2%2,2*b+k%2)

def signature (k : ℕ) : List ℕ :=
  let (s,t) := flagsOf k
  let (a,b) := endpoints s
  let (c,d) := endpoints t
  [min (s/6) (t/6),max (s/6) (t/6),min (s/2%3) (t/2%3),max (s/2%3) (t/2%3)]
    ++ [5^a+5^b+5^c+5^d]

def readings := (List.range 324).filter fun k => k/4/9 < k/4%9

abbrev Packet := ℕ × ℕ × ℕ × ℕ

/-- Each row gives the reading index, prime, parameter and ninth cube root. -/
def packets : List Packet := [
  (4,1117,618,682),
  (5,1153,275,786),
  (6,1009,1004,889),
  (7,1117,449,478),
  (8,1117,857,788),
  (9,1009,788,884),
  (10,1009,363,451),
  (11,1009,65,694),
  (12,1117,516,843),
  (13,1153,815,708),
  (14,1009,930,503),
  (15,1117,39,839),
  (16,1117,584,1046),
  (17,1117,55,1027),
  (18,1009,172,664),
  (19,1549,46,706),
  (20,1009,64,645),
  (21,1009,628,403),
  (22,1117,924,496),
  (23,1153,123,451),
  (24,1117,874,495),
  (25,1009,373,729),
  (26,1009,502,827),
  (27,1009,691,918),
  (28,1009,586,877),
  (29,1009,247,721),
  (30,1117,126,880),
  (31,1153,96,673),
  (32,1801,471,1398),
  (33,1117,92,875),
  (34,1153,505,1012),
  (35,1009,173,876),
  (44,1153,519,538),
  (45,1117,295,449),
  (46,1009,374,814),
  (47,1117,957,1019),
  (48,1117,370,990),
  (49,1009,334,954),
  (50,1009,129,478),
  (52,1009,38,835),
  (53,1009,715,589),
  (54,1009,717,559),
  (55,1117,741,579),
  (56,1297,869,1131),
  (57,1117,778,506),
  (58,1009,473,726),
  (59,1117,65,644),
  (60,1117,519,625),
  (62,1009,556,808),
  (63,1621,527,1558),
  (64,1117,51,608),
  (65,1117,103,953),
  (66,1009,437,691),
  (67,1009,895,714),
  (68,1009,808,645),
  (69,1117,790,672),
  (70,1009,293,492),
  (71,1009,8,925),
  (84,1117,379,907),
  (85,1009,529,995),
  (87,1621,383,846),
  (89,1009,186,940),
  (90,1009,553,715),
  (91,1153,617,506),
  (92,1297,843,807),
  (93,1009,339,911),
  (94,1117,876,431),
  (95,1117,486,709),
  (97,1009,283,462),
  (98,1009,418,730),
  (99,2089,713,1384),
  (100,1009,184,952),
  (101,1153,292,951),
  (103,1153,551,1114),
  (104,1549,316,1475),
  (105,1153,29,902),
  (106,1009,876,519),
  (107,1117,1115,1090),
  (124,1009,241,787),
  (125,1009,960,686),
  (126,1009,524,913),
  (127,1117,494,590),
  (128,1117,186,900),
  (129,1117,587,441),
  (130,1009,13,992),
  (131,1009,948,513),
  (132,1153,665,1078),
  (133,1117,513,984),
  (134,1009,84,780),
  (135,1117,476,857),
  (136,1297,172,1015),
  (137,1117,606,616),
  (138,1009,256,648),
  (139,1117,4,662),
  (140,1009,666,815),
  (141,1117,660,960),
  (142,1009,243,993),
  (143,1009,399,573),
  (164,1009,94,816),
  (165,1117,282,825),
  (166,1117,49,978),
  (167,1117,58,588),
  (169,1009,739,883),
  (170,1009,78,737),
  (171,1153,1092,437),
  (172,1009,113,773),
  (173,1117,201,1091),
  (174,1117,469,1015),
  (175,1117,710,1110),
  (176,1153,597,856),
  (177,1117,533,880),
  (178,1549,348,1472),
  (179,1153,212,897),
  (204,1009,846,996),
  (206,1153,1067,660),
  (207,1153,126,664),
  (208,1297,677,1122),
  (209,1009,731,956),
  (210,1009,658,940),
  (212,1009,85,834),
  (213,1009,859,868),
  (214,1009,564,741),
  (215,1009,649,826),
  (244,1297,848,647),
  (245,1009,389,626),
  (246,1117,653,654),
  (247,1117,228,655),
  (248,1549,239,800),
  (249,1153,153,990),
  (250,1009,119,803),
  (251,1117,960,747),
  (284,1009,763,889),
  (285,1009,661,476),
  (286,1009,99,929),
  (287,1009,115,683)]

def representatives := packets.map Prod.fst

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem flag_count : readings.length=144 ∧ representatives.length=135 ∧
    ((representatives.map signature).eraseDups.length=135) ∧
    ((readings.map signature).all ((representatives.map signature).contains ·))=true := by
  decide +kernel

/-- Cubed entries in physical row order. -/
def grid (m n : ℕ) : List ℕ := (List.range 9).map fun k =>
  ((ellipse (n:ℤ) (Fin.ofNat 3 (k/3)) (Fin.ofNat 3 (k%3)))%(m:ℤ)).toNat

def minus (m x y : ℕ) := (x + m - y) % m

def complementFlags (m : ℕ) (g : List ℕ) : List (ℕ × ℕ) :=
  let ds := (List.range 18).map fun f =>
    let (a,b) := endpoints f
    g[a]! * g[b]! % m
  (List.range 18).map fun f =>
    let d := ds[f]!
    (minus m d ds[if f%2=0 then f+1 else f-1]!,d)

def reading (m : ℕ) (cs : List (ℕ × ℕ)) (k : ℕ) : ℕ × ℕ :=
  let (f,h) := flagsOf k
  let (a,b) := cs[f]!
  let (c,d) := cs[h]!
  (a*c%m,b*d%m)

def phiZero (p a b : ℕ) : Bool :=
  let x := a^6%p
  let y := b^6%p
  (x*x+y*y)%p == x*y%p

def altMod (p x y z : ℕ) :=
  minus p x y * minus p x z * minus p y z % p

def goodScalar (p : ℕ) (g : List ℕ) : Bool :=
  let score (i step : ℕ) := g[i]! * g[3+(i+step)%3]! * g[6+(i+2*step)%3]! % p
  let ev := altMod p (score 0 1) (score 1 1) (score 2 1)
  let od := altMod p (score 0 2) (score 1 2) (score 2 2)
  ev != 0 && od != 0 && ev != od && (ev+od)%p != 0

def privateContact (W : Packet) : Bool :=
  let (k,p,n,r) := W
  let g := grid p n
  let flags := complementFlags p g
  let q t := reading p flags t
  let m := p*p
  let lift s := reading m (complementFlags m (grid m s)) k
  let (a,b) := lift n
  let (c,d) := lift (n+p)
  decide (Nat.Prime p) && p%36==1 && g.eraseDups.length==9 && !g.contains 0 &&
    r^3%p==g[8]! && goodScalar p g && a*d%m != c*b%m &&
    representatives.all (fun t => phiZero p (q t).1 (q t).2 == (t==k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_1 : (((packets.drop 0).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_2 : (((packets.drop 15).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_3 : (((packets.drop 30).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_4 : (((packets.drop 45).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_5 : (((packets.drop 60).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_6 : (((packets.drop 75).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_7 : (((packets.drop 90).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_8 : (((packets.drop 105).take 15).all privateContact)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem private_9 : (((packets.drop 120).take 15).all privateContact)=true := by
  decide +kernel

/-- Coefficients in descending order over F₁₀₀₉. The two Bézout
identities have degree at most 173 and 107 respectively. -/
def bez0 : List ℕ := [
  225,18,323,170,235,290,417,631,39,320,970,966,
  730,12,773,80,89,222,743,493,958,829,154,977,
  172,252,247,136,613,205,742,983,297,749,384,440,
  401,524,582,404,606,313,930,389,390,272,769,457,
  739,663,494,82,495,558,473,391,447,759,329,27,
  832,108,202,598,700,203,202,284,209,896,647,229,
  531,564,393,362,659,598,652,903,420,262,482,778]

def bez1 : List ℕ := [
  185,567,508,961,257,680,493,267,203,799,997,249,
  76,895,514,320,713,69,596,903,86,846,458,496,
  576,991,218,843,374,855,293,725,221,891,969,746,
  134,597,858,155,762,555,413,684,121,798,685,10,
  513,145,267,844,986,446,130,388,966,159,426,999,
  580,234,452,249,440,738,277,508,945,15,715,78,
  183,398,454,678,92,763,634,709,45,351,775,573,
  888,996,186,672,923,596]

def bez2 : List ℕ := [
  906,107,179,463,233,729,559,629,16,567,213,561,
  743,132,813,510,511,723,396,912,269,987,505,993,
  149,197,176,654,84,181,474,289,300,786,728,632,
  340,707,775,391,585,411,690,409,209,746,895,729,
  174,85,590,925,503,947]

def bez3 : List ℕ := [
  970,460,868,179,820,494,508,658,173,975,326,210,
  461,208,392,98,720,445,535,283,286,97,313,734,
  13,350,259,680,37,401,582,449,596,677,491,253,
  403,343,272,257,206,799,799,712,84,915,462,705,
  265,35,743,314,248,471]

def horner (a : List ℕ) (n : ℕ) := a.foldl (fun x c => (x*n+c)%1009) 0

def gapData (g : List ℕ) :=
  [minus 1009 g[0]! g[1]!,minus 1009 g[0]! g[2]!,minus 1009 g[1]! g[2]!,
   minus 1009 g[0]! g[3]!,minus 1009 g[0]! g[6]!,minus 1009 g[3]! g[6]!]

def vandermondes (g : List ℕ) :=
  let score (i s : ℕ) := g[i]! * g[3+(i+s)%3]! * g[6+(i+2*s)%3]! % 1009
  (altMod 1009 (score 0 1) (score 1 1) (score 2 1),
   altMod 1009 (score 0 2) (score 1 2) (score 2 2))

def cellBezoutAt (n : ℕ) : Bool :=
  let g := grid 1009 n
  -- P is the product and D the sum of products omitting a single factor.
  let (P,D) := (gapData g ++ g).foldl (fun (b : ℕ × ℕ) x =>
    ((b.1*x)%1009,(b.2*x+b.1)%1009)) (1,0)
  (horner bez0 n * P + horner bez1 n * D)%1009==1

def scoreBezoutAt (n : ℕ) : Bool :=
  let (e,o) := vandermondes (grid 1009 n)
  (horner bez2 n * e + horner bez3 n * o)%1009==1

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Each polynomial is one on strictly more field elements than its degree. -/
theorem bezout_samples : (List.range 174).all cellBezoutAt=true ∧
    (List.range 108).all scoreBezoutAt=true ∧
    bez0.length=84 ∧ bez1.length=90 ∧ bez2.length=54 ∧ bez3.length=54 := by
  decide +kernel

/-- Extract the leading term of the original eight quadratics by
their symmetric second difference at zero; homogenize the missing cell. -/
def leadingGrid : List ℕ :=
  let r := WholeSquareMovingUnits.rawRoot
  let lc (i : Fin 8) := (r 1 i+r (-1) i-2*r 0 i)/2
  let g := [lc 0 ^ 3,lc 3 ^ 3,lc 4 ^ 3,lc 2 ^ 3,lc 1 ^ 3,lc 5 ^ 3,
    lc 6 ^ 3,lc 7 ^ 3,lc 4 ^ 3+lc 6 ^ 3-lc 0 ^ 3]
  g.map fun x => (x%1009).toNat

theorem leading_degrees :
    gapData leadingGrid ++ leadingGrid ++ [(vandermondes leadingGrid).1,(vandermondes leadingGrid).2] =
     [477,244,776,405,650,245,546,69,302,141,673,906,905,428,661,34,557] := by
  decide +kernel

/-- Integer obstruction in the rank-two lattice step of the torsion
bound. A nonzero determinant of this size cannot contain 3⁷. -/
theorem determinant_bound {a b c d : ℤ}
    (ha : |a|≤24) (hb : |b|≤24) (hc : |c|≤24) (hd : |d|≤24)
    (nz : a*d-b*c≠0) : ¬ (3:ℤ)^7 ∣ a*d-b*c := by
  have B : |a*d-b*c|≤1152 := by
    calc
      |a*d-b*c| ≤ |a*d|+|b*c| := abs_sub _ _
      _ = |a| * |d| + |b| * |c| := by rw [abs_mul,abs_mul]
      _ ≤ 24*24+24*24 := add_le_add
        (mul_le_mul ha hd (abs_nonneg _) (by norm_num))
        (mul_le_mul hb hc (abs_nonneg _) (by norm_num))
      _ = 1152 := by norm_num
  rintro ⟨k,h⟩
  have kn : k≠0 := by intro e; simp [e] at h; exact nz h
  have kp : 0 < |k| := abs_pos.mpr kn
  rw [h,abs_mul] at B
  norm_num at B
  omega

#print axioms bezout_samples
#print axioms leading_degrees
#print axioms determinant_bound

#print axioms flag_count
#print axioms private_1
#print axioms private_2
#print axioms private_3
#print axioms private_4
#print axioms private_5
#print axioms private_6
#print axioms private_7
#print axioms private_8
#print axioms private_9
end OMA.SemiMagicCubes.WholeSquareCyclotomicPrivatePlaces
