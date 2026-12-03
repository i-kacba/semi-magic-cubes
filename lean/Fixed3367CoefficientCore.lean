import Fixed3367Sieve

/-! Finite coordinate replay. The group-law and good-reduction interpretation is external. -/
namespace OMA.SemiMagicCubes.Fixed3367Coefficient

structure Place where
  h : ℕ
  p : ℕ
  firstOrder : ℕ
  secondOrder : ℕ
  firstX : ℕ
  firstY : ℕ
  secondX : ℕ
  secondY : ℕ

structure Table where
  firstModulus : ℕ
  secondModulus : ℕ
  columns : List (ℕ × ℕ × ℕ)
  allowed : List ℕ
  deriving DecidableEq, Repr

private abbrev Pt (p : ℕ) := Option (ZMod p × ZMod p)

private def add {p : ℕ} [Fact p.Prime] (b : ZMod p) (P Q : Pt p) : Pt p :=
  match P, Q with
  | none, _ => Q
  | _, none => P
  | some (x,y), some (z,w) =>
    if x = z ∧ y+w = 0 then none else
    let s := if x = z then (3*x^2+18*x-6*b)/(2*y) else (w-y)/(z-x)
    let X := s^2-9-x-z
    some (X, s*(x-X)-y)

private def powers {p : ℕ} [Fact p.Prime] (b : ZMod p) (P : Pt p) : ℕ → Pt p → List (Pt p)
  | 0, _ => []
  | n+1, Q => Q :: powers b P n (add b Q P)

private def onCurve {p : ℕ} (b : ZMod p) : Pt p → Bool
  | none => true
  | some (x,y) => decide (y^2=x^3+(3*x-b)^2)

private def pointCode {p : ℕ} : Pt p → ℕ
  | none => 0
  | some (x,y) => 1+x.val*p+y.val

private def residues (p : ℕ) : List (ZMod p) := (List.range p).map (fun n => (n : ZMod p))

private def numPoints {p : ℕ} (b : ZMod p) : ℕ :=
  1 + ((residues p).map (fun x =>
    let f := x^3+(3*x-b)^2
    if f = 0 then 1 else if f^((p-1)/2) = 1 then 2 else 0)).sum

private def sameSizeNoDuplicates (codes : List ℕ) (n : ℕ) : Bool :=
  let ordered := codes.insertionSort (· ≤ ·)
  decide (ordered.length = n) && (ordered.zip ordered.tail).all (fun (a,b) => decide (a < b))

private def addLabel (g l : ℕ) (i j : ℕ) : ℕ := i % g + g*(j % l)

private inductive Chart (p : ℕ)
  | startPole
  | quotientPole
  | affine (t u : ZMod p)

private def image {p : ℕ} [Fact p.Prime] (h b τ : ZMod p) : Chart p → Pt p
  | .startPole => none
  | .quotientPole => add b (some (0,-b)) (some (0,-b))
  | .affine t u =>
    let P := if u+τ = 0 then none else
      some (b*τ*u/(u+τ)^2,b*(2*t+h-u^3)/(u+τ)^3)
    add b P (some (0,-b))

private def isCube {p : ℕ} (x : ZMod p) : Bool :=
  decide (p%3 = 2 ∨ x=0 ∨ x^((p-1)/3)=1)

private def cubeRoots {p : ℕ} (x : ZMod p) : List (ZMod p) :=
  if p%3 = 2 then [x^((2*p-1)/3)] else (residues p).filter (fun u => decide (u^3=x))

private def charts {p : ℕ} [Fact p.Prime] (h : ZMod p) : List (Chart p) :=
  .startPole :: (residues p).flatMap (fun t =>
    let y := t+h
    let z := t+35929
    if isCube t && isCube y && isCube z then
      if z = 0 then [.quotientPole] else (cubeRoots (t*y/z)).map (Chart.affine t)
    else [])

private def marked {p : ℕ} [Fact p.Prime] (x y z : ℤ) : Chart p :=
  if (z : ZMod p) = 0 then .quotientPole else
    .affine ((x : ZMod p)^3) ((x : ZMod p)*(y : ZMod p)/(z : ZMod p))

private def markPair (p : ℕ) [Fact p.Prime] (h : ℕ) : Chart p × Chart p :=
  if h = 721 then (marked 2 9 33, marked 15 16 34) else
    (marked (-33) (-9) (-2), marked (-34) (-16) (-15))

private def pack (base : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldl (fun acc digit => acc*base+digit) 0

private def tableAtPrime (d : Place) [Fact d.p.Prime] (m : ℕ) : Option Table := do
  let h : ZMod d.p := d.h
  let _ ← if 6*h*35929*(35929-h) = 0 then none else some ()
  let b := 4*(35929-h)/h
  let A : Pt d.p := if d.firstOrder = 1 then none else some (d.firstX,d.firstY)
  let B : Pt d.p := if d.secondOrder = 1 then none else some (d.secondX,d.secondY)
  let L := powers b A d.firstOrder none
  let R := powers b B d.secondOrder none
  let g := Nat.gcd d.firstOrder m
  let l := Nat.gcd d.secondOrder m
  let grid := L.zipIdx.flatMap (fun (P,i) =>
    R.zipIdx.map (fun (Q,j) => (pointCode (add b P Q), addLabel g l i j)))
  if onCurve b A && onCurve b B &&
      decide (add b (L.getLastD none) A = none ∧ add b (R.getLastD none) B = none) &&
      sameSizeNoDuplicates (grid.map Prod.fst) (numPoints b) then
    let label := fun P : Pt d.p => (grid.find? (fun row => row.1 == pointCode P)).map Prod.snd
    let taus := (residues d.p).filter (fun τ => decide (τ^3=h))
    let (M,N) := markPair d.p d.h
    let T ← label (some (0,b))
    let cols ← taus.mapM (fun (τ : ZMod d.p) => do
      let a ← label (image h b τ M)
      let c ← label (image h b τ N)
      pure (a,c,T))
    let values ← (charts h).mapM (fun c => do
      let digits ← taus.mapM (fun τ => label (image h b τ c))
      pure (pack (g*l) digits))
    pure ⟨g,l,cols,(values.insertionSort (· ≤ ·)).eraseDups⟩
  else none

def finiteTable (d : Place) (m : ℕ) : Option Table :=
  if hp : d.p.Prime then
    letI : Fact d.p.Prime := ⟨hp⟩
    tableAtPrime d m
  else none

abbrev Coefficients := ℕ × ℕ × ℕ

def signature (tab : Table) (c : Coefficients) : ℕ :=
  let (a,b,j) := c
  let g := tab.firstModulus
  let l := tab.secondModulus
  let digits := tab.columns.map fun (A,B,T) =>
    addLabel g l (a*(A%g)+b*(B%g)+j*(T%g)) (a*(A/g)+b*(B/g)+j*(T/g))
  pack (g*l) digits

def allCoefficients (m : ℕ) : List Coefficients :=
  (List.range m).flatMap fun a => (List.range m).flatMap fun b => (List.range 3).map (a,b,·)

def survives (tables : List Table) (c : Coefficients) : Bool :=
  tables.all (fun tab => tab.allowed.contains (signature tab c))

def survivors (m : ℕ) (tables : List Table) : List Coefficients :=
  (allCoefficients m).filter (survives tables)

theorem finite_coefficient_coverage (m a b j : ℕ) (tables : List Table)
    (ha : a < m) (hb : b < m) (hj : j < 3) (test : survives tables (a,b,j) = true) :
    (a,b,j) ∈ survivors m tables := by
  refine List.mem_filter.mpr ⟨?_, test⟩
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, ?_⟩
  exact List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb,
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- The projective infinity chart at a prime in the common denominator.
    Good reduction and the reduction-map homomorphism are separate inputs. -/
theorem pole_chart {F : Type*} [Field F] {h d x y z : F}
    (hd : d=0) (hy : y ≠ 0) (hyz : y^3=z^3) :
    d*z/(x*y)=0 ∧ 2*(z/y)^3+h*(d*z/(x*y))^3-1=1 := by
  have hr : (z/y)^3 = 1 := by rw [div_pow, ← hyz, div_self (pow_ne_zero _ hy)]
  simp [hd, hr]
  ring

/-- Common-modulus filtering on any axis. `represent` is precisely the
    rational image coverage needed before coefficient sieving an arbitrary start. -/
theorem joint_modulus {H K t : ℚ} {Γ I : Type*} [AddCommGroup Γ]
    {G : I → Type*} [∀ i, AddCommGroup (G i)]
    (image : ℚ → Γ) (ρ : ∀ i, Γ →+ G i) (allowed : ∀ i, Set (G i))
    (ht : t ∈ ThreeRationalTranslates.starts H K)
    (localImages : ∀ s ∈ ThreeRationalTranslates.starts H K, ∀ i, ρ i (image s) ∈ allowed i)
    (M a b j : ℕ) (A B T W : Γ) (kill : ∀ i (x : G i), M • x = 0)
    (represent : image t = a • A + b • B + j • T + M • W) (i : I) :
    a • ρ i A + b • ρ i B + j • ρ i T ∈ allowed i := by
  simpa [represent, map_nsmul, kill] using localImages t ht i

#print axioms finite_coefficient_coverage
#print axioms pole_chart
#print axioms joint_modulus

end OMA.SemiMagicCubes.Fixed3367Coefficient
