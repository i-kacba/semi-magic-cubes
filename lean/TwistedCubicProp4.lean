import TwistedCubicIntervals

/-!
# Proposition 4: exact data and kernel checks

The rows 0 and 1 of the squarefree 3-by-2 grid of pattern 131 (`twisted_cubic_reduction.md`,
Proposition 3) over `K = ℚ(x, r₃)`, `x = √((1+√13)/2)`, `r₃ = √3`, with
`x⁴ = x² + 3`, `r₃² = 3`. The entries are monic cubics `X^3 + a₂X² + a₁X + a₀` with `aᵢ ∈ K`
(`kx0` … `ky1`, from `twisted_cubic_sections_certificate.py`), and `k₁ = (5 + x²)/27`.

* `ΔA = x₀³ - k₁ x₁³` (rows with equal signs) and `ΔB = x₀³ + k₁ y₁³` (rows with opposite signs).
  The four sign choices of the note give `±ΔA`, `±ΔB`.
* Nine rational centres (65 digits) per polynomial, radius `R = 10⁻⁶`: the kernel checks
  `‖Δ(c)‖² ≤ |lc|² R¹⁸` by exact rational interval arithmetic (`disksA`, `disksB`), pairwise
  distances `> 2R`, one real centre, four centres above `R`, four conjugate centres.
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp4

open Polynomial OMA.SemiMagicCubes.TwistedCubicIntervals

def XI : RI := ⟨(7587449567759898209048143288651570133691505633276472088527998670662273 / 5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (3793724783879949104524071644325785066845752816638236044263999335331137 / 2500000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩

def R3I : RI := ⟨(1732050807568877293527446341505872366942805253810380628055806979451933 / 1000000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (17320508075688772935274463415058723669428052538103806280558069794519331 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩

/-- Bounds for `√13`. -/
def S13I : RI := ⟨(36055512754639892931192212674704959462512965738452462127104530562271669 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (3605551275463989293119221267470495946251296573845246212710453056227167 / 1000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩

def kx0 : List Kel := [[(0, 1, (-1 / 3 : ℚ)), (1, 0, (-4 / 3 : ℚ)), (3, 0, (-8 / 3 : ℚ))], [(0, 0, (1 : ℚ)), (2, 0, (16 / 3 : ℚ))], [(0, 1, (-1 / 3 : ℚ)), (1, 0, (-4 : ℚ))]]

def ky0 : List Kel := [[(0, 1, (1 / 3 : ℚ)), (1, 0, (-4 / 3 : ℚ)), (3, 0, (-8 / 3 : ℚ))], [(0, 0, (1 : ℚ)), (2, 0, (16 / 3 : ℚ))], [(0, 1, (1 / 3 : ℚ)), (1, 0, (-4 : ℚ))]]

def kx1 : List Kel := [[(1, 0, (1 : ℚ)), (2, 1, (-7 / 3 : ℚ)), (3, 0, (-2 / 3 : ℚ))], [(0, 0, (-1 : ℚ)), (1, 1, (4 : ℚ)), (2, 0, (8 / 3 : ℚ)), (3, 1, (-2 / 3 : ℚ))], [(0, 1, (-2 : ℚ)), (1, 0, (-3 : ℚ)), (2, 1, (1 / 3 : ℚ))]]

def ky1 : List Kel := [[(1, 0, (1 : ℚ)), (2, 1, (7 / 3 : ℚ)), (3, 0, (-2 / 3 : ℚ))], [(0, 0, (-1 : ℚ)), (1, 1, (-4 : ℚ)), (2, 0, (8 / 3 : ℚ)), (3, 1, (2 / 3 : ℚ))], [(0, 1, (2 : ℚ)), (1, 0, (-3 : ℚ)), (2, 1, (-1 / 3 : ℚ))]]

def kk1 : Kel := [(0, 0, (5 / 27 : ℚ)), (2, 0, (1 / 27 : ℚ))]

def centersA : List (ℚ × ℚ) := [((121977565673507466184642893601587316008184214155202169088752703613 / 50000000000000000000000000000000000000000000000000000000000000000 : ℚ), (0 : ℚ)),
    ((57081588389254578023656910476935061928673810095498081006636493873 / 50000000000000000000000000000000000000000000000000000000000000000 : ℚ), (118558709966118284927581471027420191390071630539100928845837853111 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((29481223837611383795598171720795172584360699674375835006550486761 / 25000000000000000000000000000000000000000000000000000000000000000 : ℚ), (10491685878918331659456390136910426762315735884875356312749415053 / 10000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((20674947454240525767305651569394365926710907009494879275345594449 / 10000000000000000000000000000000000000000000000000000000000000000 : ℚ), (17510096189208282513788527160465706774031107315260284947104449499 / 12500000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((434070586883139028049365126288032663764598694535195076073141975533 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ), (14720064529650112048911055279305124502841388678573532068807093711 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((57081588389254578023656910476935061928673810095498081006636493873 / 50000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-118558709966118284927581471027420191390071630539100928845837853111 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((29481223837611383795598171720795172584360699674375835006550486761 / 25000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-10491685878918331659456390136910426762315735884875356312749415053 / 10000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((20674947454240525767305651569394365926710907009494879275345594449 / 10000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-17510096189208282513788527160465706774031107315260284947104449499 / 12500000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((434070586883139028049365126288032663764598694535195076073141975533 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-14720064529650112048911055279305124502841388678573532068807093711 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ))]

def centersB : List (ℚ × ℚ) := [((34715755772077978745556649788167225772235101694583095485733276367 / 12500000000000000000000000000000000000000000000000000000000000000 : ℚ), (0 : ℚ)),
    ((27612921268129574912623137961895078426340594769573751839699390141 / 25000000000000000000000000000000000000000000000000000000000000000 : ℚ), (1344449053839440216563234637115398026449621089194235600515316629 / 3125000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((116175812373070908779448259915949367892555213256112156881607427889 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ), (23444786197368607999549082150490924927613314381711838711549023831 / 12500000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((159222201633125199712863000808631779305910532284737774437964359893 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ), (4471138572818171409167830567013521673948094893857610897166102303 / 4000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((84330519678787089340123977608978379421011884824771246321369493299 / 25000000000000000000000000000000000000000000000000000000000000000 : ℚ), (231243905402407801700827744212354694997685502507775266787337574553 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((27612921268129574912623137961895078426340594769573751839699390141 / 25000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-1344449053839440216563234637115398026449621089194235600515316629 / 3125000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((116175812373070908779448259915949367892555213256112156881607427889 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-23444786197368607999549082150490924927613314381711838711549023831 / 12500000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((159222201633125199712863000808631779305910532284737774437964359893 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-4471138572818171409167830567013521673948094893857610897166102303 / 4000000000000000000000000000000000000000000000000000000000000000 : ℚ)),
    ((84330519678787089340123977608978379421011884824771246321369493299 / 25000000000000000000000000000000000000000000000000000000000000000 : ℚ), (-231243905402407801700827744212354694997685502507775266787337574553 / 100000000000000000000000000000000000000000000000000000000000000000 : ℚ))]

/-! ### Interval evaluation -/

def kI (v : Kel) : RI := Kel.ival XI R3I v

/-- `a₀ + a₁ Z + a₂ Z² + Z³`. -/
def cubI (l : List Kel) (Z : CI) : CI :=
  ((CI.ofRI (kI (l.getD 0 []))).add ((CI.ofRI (kI (l.getD 1 []))).mul Z)).add
    (((CI.ofRI (kI (l.getD 2 []))).mul (Z.mul Z)).add ((Z.mul Z).mul Z))

def cubeI (Z : CI) : CI := (Z.mul Z).mul Z

/-- `x₀(Z)³ ± k₁ x₁(Z)³` (`sg = true` for `+`). -/
def deltaI (sg : Bool) (l0 l1 : List Kel) (Z : CI) : CI :=
  if sg then (cubeI (cubI l0 Z)).add ((CI.ofRI (kI kk1)).mul (cubeI (cubI l1 Z)))
  else (cubeI (cubI l0 Z)).sub ((CI.ofRI (kI kk1)).mul (cubeI (cubI l1 Z)))

def lcI (sg : Bool) : RI := if sg then (RI.const 1).add (kI kk1) else (RI.const 1).sub (kI kk1)

def Rad : ℚ := 1 / 10 ^ 6

def diskOK (sg : Bool) (l0 l1 : List Kel) (c : ℚ × ℚ) : Bool :=
  decide ((deltaI sg l0 l1 (CI.const c.1 c.2)).nsq.hi ≤ ((lcI sg).mul (lcI sg)).lo * Rad ^ 18)

theorem disksA : centersA.all (diskOK false kx0 kx1) = true := by decide +kernel

theorem disksB : centersB.all (diskOK true kx0 ky1) = true := by decide +kernel


/-! ### Splittings -/

/-- Indices of the three pairs other than `P0`, in increasing order. -/
def others (P0 : Fin 4) : List (Fin 4) := [0, 1, 2, 3].filter (· ≠ P0)

/-- The box of the root at the upper centre `k`. -/
def boxI (cs : List (ℚ × ℚ)) (k : Fin 4) : CI :=
  let c := cs.getD (k.val + 1) (0, 0)
  ⟨⟨c.1 - Rad, c.1 + Rad⟩, ⟨c.2 - Rad, c.2 + Rad⟩⟩

def rhoI (cs : List (ℚ × ℚ)) : RI := let c := cs.getD 0 (0, 0); ⟨c.1 - Rad, c.1 + Rad⟩

/-- Coefficients (ascending) of `(X - ρ)(X - b)(X - b̄)`. -/
def f0I (ρ : RI) (B : CI) (k : Fin 4) : RI :=
  let n := (B.re.mul B.re).add (B.im.mul B.im)
  match k with
  | 0 => (ρ.mul n).neg
  | 1 => (((RI.const 2).mul B.re).mul ρ).add n
  | 2 => (ρ.add ((RI.const 2).mul B.re)).neg
  | 3 => RI.const 1

/-- Coefficients (ascending) of `(X - w₀)(X - w₁)(X - w₂)`. -/
def f1I (w0 w1 w2 : CI) (k : Fin 4) : CI :=
  match k with
  | 0 => ((w0.mul w1).mul w2).neg
  | 1 => ((w0.mul w1).add (w0.mul w2)).add (w1.mul w2)
  | 2 => ((w0.add w1).add w2).neg
  | 3 => CI.const 1 0

def det3I (a b c : Fin 4 → RI) (i j k : Fin 4) : RI :=
  (((a i).mul (((b j).mul (c k)).sub ((b k).mul (c j)))).sub
    ((a j).mul (((b i).mul (c k)).sub ((b k).mul (c i))))).add
    ((a k).mul (((b i).mul (c j)).sub ((b j).mul (c i))))

def wI (cs : List (ℚ × ℚ)) (k : Fin 4) (s : Bool) : CI :=
  if s then (boxI cs k).conj else boxI cs k

def minorI (cs : List (ℚ × ℚ)) (P0 : Fin 4) (s0 s1 s2 : Bool) (i j k : Fin 4) : RI :=
  let o := others P0
  let w0 := wI cs (o.getD 0 0) s0
  let w1 := wI cs (o.getD 1 0) s1
  let w2 := wI cs (o.getD 2 0) s2
  det3I (f0I (rhoI cs) (boxI cs P0)) (fun m => (f1I w0 w1 w2 m).re) (fun m => (f1I w0 w1 w2 m).im)
    i j k

def colsList : List (Fin 4 × Fin 4 × Fin 4) := [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

def bools : List Bool := [false, true]

/-- A splitting is rejected when some `3 × 3` minor of `[F₀; Re F₁; Im F₁]` is certified nonzero. -/
def rejected (cs : List (ℚ × ℚ)) (P0 : Fin 4) (s0 s1 s2 : Bool) : Bool :=
  colsList.any fun c => (minorI cs P0 s0 s1 s2 c.1 c.2.1 c.2.2).nz

/-- Some `2 × 2` minor of `[Re F₁; Im F₁]` is certified nonzero. -/
def indepF1 (cs : List (ℚ × ℚ)) (P0 : Fin 4) (s0 s1 s2 : Bool) : Bool :=
  let o := others P0
  let w0 := wI cs (o.getD 0 0) s0
  let w1 := wI cs (o.getD 1 0) s1
  let w2 := wI cs (o.getD 2 0) s2
  ([(0, 1), (0, 2), (1, 2)] : List (Fin 4 × Fin 4)).any fun c =>
    (((f1I w0 w1 w2 c.1).re.mul (f1I w0 w1 w2 c.2).im).sub
      ((f1I w0 w1 w2 c.2).re.mul (f1I w0 w1 w2 c.1).im)).nz

def survA : List (Fin 4 × Bool × Bool × Bool) :=
  [(2, false, true, true), (2, true, false, false), (3, false, false, true), (3, true, true, false)]

def survB : List (Fin 4 × Bool × Bool × Bool) :=
  [(0, false, true, false), (0, true, false, true), (2, false, true, false), (2, true, false, true)]

def splitOK (cs : List (ℚ × ℚ)) (surv : List (Fin 4 × Bool × Bool × Bool)) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun P0 => bools.all fun s0 => bools.all fun s1 =>
    bools.all fun s2 =>
      if surv.contains (P0, s0, s1, s2) then indepF1 cs P0 s0 s1 s2 else rejected cs P0 s0 s1 s2

theorem splitA : splitOK centersA survA = true := by decide +kernel

theorem splitB : splitOK centersB survB = true := by decide +kernel

/-! ### Positions of the centres -/

def dist2 (a b : ℚ × ℚ) : ℚ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

def posOK (cs : List (ℚ × ℚ)) : Bool :=
  cs.length == 9 && (cs.getD 0 (0, 0)).2 == 0 &&
    ([1, 2, 3, 4] : List ℕ).all (fun k => decide (Rad < (cs.getD k (0, 0)).2) &&
      cs.getD (k + 4) (0, 0) == ((cs.getD k (0, 0)).1, -(cs.getD k (0, 0)).2)) &&
    (List.range 9).all fun i => (List.range 9).all fun j =>
      i == j || decide ((2 * Rad) ^ 2 < dist2 (cs.getD i (0, 0)) (cs.getD j (0, 0)))

theorem posA : posOK centersA = true := by decide +kernel

theorem posB : posOK centersB = true := by decide +kernel

/-- `0 < k₁ < 1`. -/
theorem k1_bounds : decide (0 < (kI kk1).lo) && decide ((kI kk1).hi < 1) = true := by decide +kernel

end OMA.SemiMagicCubes.TwistedCubicProp4

#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.disksA
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.disksB
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.splitA
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.splitB
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.posA
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.posB
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.k1_bounds
