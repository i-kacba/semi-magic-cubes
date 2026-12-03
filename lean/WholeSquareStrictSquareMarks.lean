import WholeSquareVandermondeCover

/-! Oriented square classes at a pair of transversal pivots. -/
namespace OMA.SemiMagicCubes.WholeSquareStrictSquareMarks

open WholeSquareVandermondeCover (orient)

/-- In incoming coordinates the projective scores are (xy,z,w) and (zw,x,y),
up to permutations within each parity. -/
theorem incoming_chart {e u v o p q : ℚ} (he : e ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (ho : o ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (prod : e*u*v=o*p*q) :
    let x := e/p
    let y := e/q
    let z := o/u
    let w := o/v
    let h := p*q/e
    h*(x*y)=e ∧ h*z=v ∧ h*w=u ∧ h*(z*w)=o ∧ h*x=q ∧ h*y=p := by
  dsimp only
  constructor
  · field_simp
  constructor
  · field_simp; linear_combination -prod
  constructor
  · field_simp; linear_combination -prod
  constructor
  · field_simp; linear_combination -prod
  constructor <;> field_simp

theorem incoming_identity {K : Type*} [CommRing K] (x y z w : K) :
    (x*y)^3+z^3+w^3-((z*w)^3+x^3+y^3) =
      (x^3-1)*(y^3-1)-(z^3-1)*(w^3-1) := by ring

theorem incoming_twist {x d s : ℚ} (xn : x≠0) (mark : orient (1/x)=d*s^2) :
    x^3-1=d*(s*x^2)^2 := by
  unfold orient at mark
  field_simp [xn] at mark
  linear_combination mark

theorem fourth_incoming {x y z w a b c l m n : ℚ} (cn : c≠0) (nn : n≠0)
    (hx : x^3-1=a*l^2) (hy : y^3-1=b*m^2) (hz : z^3-1=c*n^2)
    (eq : (x^3-1)*(y^3-1)=(z^3-1)*(w^3-1)) :
    w^3-1=(a*b/c)*(l*m/n)^2 := by
  rw [hx,hy,hz] at eq
  field_simp [cn,nn]
  linear_combination -eq

def ordY (a : ℤ) := a = -3 ∨ a=0 ∨ a=1
def isPole (a : ℤ) : ℤ := if a = -3 then 1 else 0

/-- Two ordinates on each side permit exact recovery of pole multiplicity,
including a coincident pole and zero of two different coordinates. -/
theorem pole_count {a b c d : ℤ} (ha : ordY a) (hb : ordY b) (hc : ordY c)
    (hd : ordY d) (eq : a+b=c+d) : isPole a+isPole b=isPole c+isPole d := by
  unfold ordY at *
  unfold isPole
  split_ifs <;> omega

theorem maximal_fibre {α : Type*} [DecidableEq α] (F G H : Finset α)
    (npos : 0 < F.card) (cov : F ⊆ G ∪ H)
    (smallG : 3*(F ∩ G).card ≤ F.card) (smallH : 3*(F ∩ H).card ≤ F.card) : False := by
  have sub : F ⊆ (F ∩ G) ∪ (F ∩ H) := by
    intro x h
    rcases Finset.mem_union.mp (cov h) with hG | hH
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,hG⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,hH⟩)
  have bd := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

/-- Norm m²-mn+n² is never two. This rules out an index-two
intersection of distinct Eisenstein kernel cosets. -/
theorem norm_ne_two (m n : ℤ) : m^2-m*n+n^2 ≠ 2 := by
  intro h
  have e : (m+n)^2 = 2 + 3*(m*n) := by linear_combination h
  have mod3 := congrArg (fun t : ℤ => (t : ZMod 3)) e
  push_cast at mod3
  have bad : ∀ a : ZMod 3, a^2 ≠ 2 := by decide
  rw [show (3 : ZMod 3)=0 by decide] at mod3
  simpa using bad _ (by simpa using mod3 : ((m : ZMod 3)+n)^2=2)

/-- An eligible strict point cannot lie on a direction where one abscissa
on each side agrees after cubing. -/
theorem no_cross_cube {x z : ℝ} (h : x ≠ z) : x^3 ≠ z^3 :=
  fun eq => h ((Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective eq)

/-- Normalized scores for a full outgoing star and one transverse edge,
in either orientation. The transverse ratio is t=u/A. -/
theorem transverse_identity {A B C t u v : ℝ} (hu : u=A*t)
    (hv : v*t=B*C) (s : 1+u^3+v^3=A^3+B^3+C^3) :
    (B^3-t^3)*(C^3-t^3)=t^3*(t^3-1)*(1-A^3) := by
  rw [hu] at s
  have cube := congrArg (fun z : ℝ => z^3) hv
  linear_combination t^3*s - cube

theorem scores_above_one {A B C u v : ℝ} (ha : 1≤A) (hb : 1≤B) (hc : 1≤C)
    (p : u*v=A*B*C) (s : 1+u^3+v^3=A^3+B^3+C^3) :
    1 ≤ u ∧ 1 ≤ v := by
  have mon := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3))
  have a : 0 ≤ A^3-1 := by simpa using sub_nonneg.mpr (mon.monotone ha)
  have b : 0 ≤ B^3-1 := by simpa using sub_nonneg.mpr (mon.monotone hb)
  have c : 0 ≤ C^3-1 := by simpa using sub_nonneg.mpr (mon.monotone hc)
  have cp := congrArg (fun r : ℝ => r^3) p
  have pp : (u^3-1)*(v^3-1) =
      (A^3-1)*(B^3-1)+(A^3-1)*(C^3-1)+(B^3-1)*(C^3-1)+
      (A^3-1)*(B^3-1)*(C^3-1) := by linear_combination cp-s
  have non : 0 ≤ (u^3-1)*(v^3-1) := by rw [pp]; positivity
  have sum : 2 ≤ u^3+v^3 := by linarith
  constructor
  · by_contra! h
    have lt : u^3 < 1 := by simpa using mon h
    have gt : 1 < v^3 := by linarith
    exact (not_lt_of_ge non) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · by_contra! h
    have lt : v^3 < 1 := by simpa using mon h
    have gt : 1 < u^3 := by linarith
    exact (not_lt_of_ge non) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

theorem reverse_between {A B C t : ℝ} (ha : 1 ≤ A) (ht : 1 ≤ t)
    (eq : (B^3-t^3)*(C^3-t^3)=t^3*(t^3-1)*(1-A^3)) :
    (B ≤ t ∧ t ≤ C) ∨ (C ≤ t ∧ t ≤ B) := by
  have mon := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3))
  have a : A^3 ≥ 1 := by simpa using mon.monotone ha
  have h : t^3 ≥ 1 := by simpa using mon.monotone ht
  have sg : (B^3-t^3)*(C^3-t^3) ≤ 0 := by
    rw [eq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rcases mul_nonpos_iff.mp sg with h' | h'
  · exact Or.inr ⟨mon.le_iff_le.mp (by linarith [h'.2]),mon.le_iff_le.mp (by linarith [h'.1])⟩
  · exact Or.inl ⟨mon.le_iff_le.mp (by linarith [h'.1]),mon.le_iff_le.mp (by linarith [h'.2])⟩

theorem flex_stabilizer {z : ℂ} (h : (1+z)^3=(1-z)^3) :
    z=0 ∨ z^2= -3 := by
  have eq : z*(z^2+3)=0 := by linear_combination h/2
  rcases mul_eq_zero.mp eq with h0 | hn
  · exact Or.inl h0
  · exact Or.inr (by linear_combination hn)

theorem derivative_trace {X Y : ℂ} (eq : Y^2=X^3-1) :
    2*Y*Y+3*X^2*X=5*X^3-2 := by linear_combination 2*eq

theorem cross_trace {a : ℚ} (trace : 1+a^3*(2/5+2/5)=a^3+2/5+2/5) :
    a=1 := by
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  norm_num
  linarith

/-- Mordell–Lang gives the finite coset cover. The pole argument excludes
a moving coset at an eligible point; fixed profiles have finite grid fibres. -/
theorem finite_from_cosets {G P C : Type*} (grids : Set G) (profile : G → P)
    (cosets : Set C) (fc : cosets.Finite) (slice : C → Set P)
    (ml : profile '' grids ⊆ ⋃ c ∈ cosets, slice c)
    (rigid : ∀ c ∈ cosets, (slice c ∩ profile '' grids).Subsingleton)
    (fibre : ∀ p ∈ profile '' grids, {g ∈ grids | profile g=p}.Finite) : grids.Finite := by
  classical
  have profiles : (profile '' grids).Finite := by
    refine (fc.biUnion (fun c hc => (rigid c hc).finite)).subset ?_
    intro p hp
    obtain ⟨c,hc,hit⟩ := Set.mem_iUnion₂.mp (ml hp)
    exact Set.mem_iUnion₂.mpr ⟨c,hc,hit,hp⟩
  apply (profiles.biUnion fibre).subset
  intro g hg
  exact Set.mem_iUnion₂.mpr ⟨profile g,⟨g,hg,rfl⟩,hg,rfl⟩

/-- Flex translations of X; this is also the rational-function identity
giving its positive mean logarithm on the complex torus. Here z=iY. -/
theorem flex_product {x z : ℂ} (xn : x≠0) (h : z^2=1-x^3) :
    x*((-2-2*z)/x^2)*((-2+2*z)/x^2)=4 := by
  field_simp [xn]
  linear_combination -4*h

theorem cube_four_obstruction (r : ℚ) (m : ℕ) (h : r^3=4^m) : 3 ∣ m := by
  have v := congrArg (padicValRat 2) h
  have self : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide)
  have four : padicValRat 2 (4:ℚ)=2 := by
    rw [show (4:ℚ) = 2^2 by norm_num,padicValRat.pow,self]
    norm_num
  rw [padicValRat.pow,padicValRat.pow,four] at v
  norm_num at v
  omega

def ordX (a : ℤ) := a = -2 ∨ a=0 ∨ a=1
def isXPole (a : ℤ) : ℤ := if a = -2 then 1 else 0

theorem x_pole_count {a b c d : ℤ} (ha : ordX a) (hb : ordX b) (hc : ordX c)
    (hd : ordX d) (eq : a+b=c+d) : isXPole a+isXPole b=isXPole c+isXPole d := by
  unfold ordX at *
  unfold isXPole
  split_ifs <;> omega

theorem three_pole {a b : ℤ} (ha : ordX a) (hb : ordX b) (eq : -2+a+b=0) :
    a=1 ∧ b=1 := by unfold ordX at *; omega

theorem matching_branch {a b c t u v : ℚ} (p : a*b*c=1)
    (l : a*t+b*u+c*v=t+u+v) :
    let I := a*t*b*u+a*t*c*v+b*u*c*v-(t*u+t*v+u*v)
    (t-a*t)*(t-b*u)*(t-c*v)=t*I := by
  dsimp only
  linear_combination -t*u*v*(p)-t^2*l

theorem matching_genus : 2*10-2=2*(2*1-2)+2*9 := by decide

theorem adjacent_fibre {a b u v : ℚ} (s : a*b*(1+u+v-a-b)=u*v) :
    (u-a*b)*(v-a*b)=a*b*(a-1)*(b-1) := by linear_combination -s

theorem forward_collision {A B C X : ℝ} (xn : X≠0)
    (eq : (B^3-(1/X)^3)*(C^3-(1/X)^3)=(1/X)^3*((1/X)^3-1)*(1-A^3)) :
    ((X*B)^3-1)*((X*C)^3-1)=(1-X^3)*(1-A^3) := by
  field_simp [xn] at eq
  linear_combination eq

theorem valuation_collision :
    let a : ℤ := 0
    let b : ℤ := -2
    let c : ℤ := 1
    let d : ℤ := 1
    a≠b ∧ b≠c ∧ c≠a ∧ min 0 (min (a+d) (b+c-d))=min a (min b c) := by decide

/-- At fixed D these bit vectors represent the cell and axial divisor
parities of each of the eighteen oriented classes. -/
def signature (n : Nat) : Nat := Id.run do
  let m := n % 9
  let i := m / 3
  let j := m % 3
  let r := (i+3-j)%3
  let c := (6-i-j)%3
  let mut v := (2^(9+r)) ^^^ (2^(12+c))
  for h in [:3] do
    let b := if n < 9 then 3*i+h else 3*h+j
    if b ≠ m then v := v ^^^ (2^b)
  return v

def signedSpan (M : List Nat) : List Nat :=
  M.foldl (fun span n => span ++ span.map (· ^^^ signature n)) [0,32256]

def forced (M : List Nat) : List Nat :=
  let span := signedSpan M
  (List.range 18).filter (fun n => span.contains (signature n))

theorem closure_outgoing : forced [0,1]=[0,1,2] := by decide +kernel
theorem closure_incoming : forced [0,3,16]=[0,3,16,17] := by decide +kernel
theorem closure_mixed : forced [0,1,12]=[0,1,2,12] := by decide +kernel
theorem closure_mutual : forced [0,1,11]=[0,1,2,11] := by decide +kernel

def source (n : Nat) := if n < 9 then n/3 else 3+n%3
def edge (v o : Nat) := if v < 3 then 3*v+o%3 else 9+3*o+v%3
def layer (v : Nat) := [0,3,4,1,2,5][v]!

def markCases (M : List Nat) : Bool × Bool := Id.run do
  let C := forced M
  let verts := List.range 6
  let three := List.range 3
  let pos := fun i j => C.contains (3*i+j) || C.contains (9+3*i+j)
  let full := verts.filter (fun v => (List.range 18).all (fun n => source n != v || C.contains n))
  let paired := (List.range 9).filter (fun n => C.contains n && C.contains (9+n))
  let arms := three.any fun i => three.any fun j => three.all fun h =>
    (h == i || C.contains (3*h+j)) && (h == j || C.contains (9+3*i+h))
  let matching := three.any fun a => three.any fun b => a != b &&
    pos 0 a && pos 1 b && pos 2 (3-a-b)
  let block4 := three.any fun i => three.any fun j => three.all fun h =>
    three.all fun b => h == i || b == j || pos h b
  let extremal := full.contains 0 && C.any fun n => (n%9)/3 != 0
  let fixedOff := full.any fun v => paired.any fun m =>
    if v<3 then m/3 != v else m%3 != v%3
  let mixed := full.any fun v => verts.any fun o =>
    let opp := verts.filter (fun b => b/3 != v/3)
    let above := (opp.filter (fun b => b != o && layer b > layer v)).length
    o/3 != v/3 && verts.any fun e => e/3 == v/3 && e != v && layer e > layer o &&
      C.contains (edge o e) &&
      ((layer o > layer v && above >= 1) || (layer o < layer v && above == 1))
  let profiles := arms || matching || block4 || extremal || fixedOff || mixed ||
      paired.length >= 2 || full.length >= 2
  let grids := profiles || paired.any (fun m => C.any fun n => n%9 != m)
  return (profiles,grids)

def placements : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a :: tail => (placements k tail).map (a :: ·) ++ placements (k+1) tail

def tally (k : Nat) : Nat × Nat × Nat := Id.run do
  let mut total := 0
  let mut profiles := 0
  let mut grids := 0
  for M in placements k (List.range 18) do
    let (p,g) := markCases M
    total := total+1
    if p then profiles := profiles+1
    if g then grids := grids+1
  return (total,profiles,grids)

#eval (tally 2, tally 3, tally 4)

abbrev Arm := Fin 4 → ℚ
abbrev Coeff := Fin 3 → ℚ

def collide (q : Arm) : Prop := q 0=q 2 ∨ q 0=q 3 ∨ q 1=q 2 ∨ q 1=q 3

def coefficients (c : Coeff) : Arm := ![c 0,c 1,c 2,c 0*c 1/c 2]

def marked (q d : ℚ) : Prop := ∃ y : ℚ, q^3-1=d*y^2

/-- Finiteness of incoming profiles. The geometric input is a finite
Mordell–Lang cover on the fixed four elliptic curves, with each moving
piece forcing a cross equality. The three input classes may be correlated. -/
theorem incoming_three_profiles (P : Set Arm) (menu : Set Coeff) (fin : menu.Finite)
    (openPt : ∀ q∈P, ¬ collide q ∧ q 2 ^3≠1)
    (prod : ∀ q∈P, (q 0 ^3-1)*(q 1 ^3-1)=(q 2 ^3-1)*(q 3 ^3-1))
    (three : ∀ q∈P, ∃ c∈menu, marked (q 0) (c 0) ∧ marked (q 1) (c 1) ∧ marked (q 2) (c 2))
    (geometry : ∀ c∈menu, ∃ pieces : Set (Set Arm), pieces.Finite ∧
      (∀ q∈P, (∀ i, marked (q i) (coefficients c i)) → ∃ s∈pieces, q∈s) ∧
      (∀ s∈pieces, s.Subsingleton ∨ ∀ q∈s, collide q)) : P.Finite := by
  classical
  let locus (c : Coeff) := {q ∈ P | ∀ i, marked (q i) (coefficients c i)}
  have four (c : Coeff) (hc : c ∈ menu) : (locus c).Finite := by
    obtain ⟨parts,fp,cov,directions⟩ := geometry c hc
    let small := {s ∈ parts | s.Subsingleton}
    have fs : small.Finite := fp.subset fun s hs => hs.1
    apply (fs.biUnion (fun s hs => hs.2.finite)).subset
    rintro q ⟨hq,m⟩
    obtain ⟨s,hs,hq'⟩ := cov q hq m
    rcases directions s hs with h | h
    · exact Set.mem_iUnion₂.mpr ⟨s,⟨hs,h⟩,hq'⟩
    · exact ((openPt q hq).1 (h q hq')).elim
  apply (fin.biUnion four).subset
  intro q hq
  obtain ⟨c,hc,⟨l,hl⟩,⟨m,hm⟩,⟨n,hn⟩⟩ := three q hq
  have nz : c 2*n^2 ≠ 0 := by
    rw [←hn]; exact sub_ne_zero.mpr (openPt q hq).2
  have cn := (mul_ne_zero_iff.mp nz).1
  have nn : n≠0 := by intro h; simp [h] at nz
  refine Set.mem_iUnion₂.mpr ⟨c,hc,hq,fun i => ?_⟩
  fin_cases i
  · exact ⟨l,hl⟩
  · exact ⟨m,hm⟩
  · exact ⟨n,hn⟩
  · exact ⟨l*m/n,fourth_incoming cn nn hl hm hn (prod q hq)⟩

/-- Two fresh primes with shapes p/(p+q) and 1/3 hit all rows of the
omitted-cell table. The other axis has order two in each position. -/
theorem two_prime_rows (i : Fin 3) :
    Odd ((![4,3,3] : Fin 3 → ℕ) i + 2) ∨ Odd ((![3,4,3] : Fin 3 → ℕ) i + 2) := by
  fin_cases i <;> decide

/-- After taking a minimum over finitely many allowed placements, a bound
on their largest coefficient suffices for finiteness of the grids. -/
theorem bounded_triples {G : Type*} (P : Set G) (admissible : G → (Fin 3 → ℤ) → Prop)
    (weight : G → ℕ) (B : ℕ) (bound : ∀ g∈P, weight g≤B)
    (choose : ∀ g∈P, ∃ c, admissible g c ∧ ∀ i, (c i).natAbs ≤ weight g)
    (geom : ∀ c, {g∈P | admissible g c}.Finite) : P.Finite := by
  classical
  let vals := Set.Icc (-(B:ℤ)) (B:ℤ)
  let menu := {c : Fin 3 → ℤ | ∀ i, c i ∈ vals}
  have f : menu.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  apply (f.biUnion (fun c _ => geom c)).subset
  intro g hg
  obtain ⟨c,chosen,cost⟩ := choose g hg
  refine Set.mem_iUnion₂.mpr ⟨c,?_,hg,chosen⟩
  intro i
  have small := (cost i).trans (bound g hg)
  change -(B:ℤ) ≤ c i ∧ c i ≤ (B:ℤ)
  omega

/-- A fixed matching can have infinitely many positive rational score
profiles at unrestricted D. The curve and its invariant simplify here. -/
theorem matching_nine_example {x y : ℚ} (h : x^3+y^3=9) :
    1*(2*x)*(2*y)=x*y*4 ∧
    1^3+(2*x)^3+(2*y)^3=x^3+y^3+4^3 ∧
    (2*x)^3+(2*y)^3+(2*x)^3*(2*y)^3-(x^3*y^3+64*x^3+64*y^3)=
      63*(x^3-1)*(8-x^3) := by
  refine ⟨by ring,?_,?_⟩
  · linear_combination 7*h
  · linear_combination (63*x^3-56)*h

theorem nine_mordell {x y : ℚ} (nz : x+y≠0) (h : x^3+y^3=9) :
    let X := 108/(x+y)
    let Y := 324*(y-x)/(x+y)
    Y^2=X^3-34992 := by
  dsimp only
  field_simp [nz]
  linear_combination 139968*h

theorem nine_doubling :
    (108:ℚ)^2=36^3-34992 ∧
    (3*(36:ℚ)^2)/(2*108)=18 ∧ (18:ℚ)^2-2*36=252 ∧
    (18:ℚ)*(36-252)-108= -3996 ∧
    (3*(252:ℚ)^2)/(2*(-3996))= -882/37 ∧
    (-882/37:ℚ)^2-2*252=87948/1369 ∧ (87948:ℤ)%37=36 := by norm_num

def independentMarks : List Nat → Bool
  | [] => true
  | n :: rest => !(signedSpan rest).contains (signature n) && independentMarks rest

def basis : List Nat := [0,1,3,4,6,7,9,12]

set_option maxHeartbeats 1500000 in
/-- Eight independent mark characters generate all eighteen after the
distinguished six-gap character is made constant. -/
theorem rank_certificate : independentMarks basis = true ∧ forced basis = List.range 18 := by
  decide +kernel

def starCount (M : List Nat) : Nat :=
  let C := forced M
  ((List.range 6).filter (fun v => (List.range 18).all
    (fun n => source n != v || C.contains n))).length

def tripleReps : List (List Nat) :=
  [[0,1,2],[0,1,3],[0,1,5],[0,1,9],[0,1,11],[0,1,12],[0,1,14],[0,3,6],[0,3,7],[0,3,9],[0,3,10],[0,3,15],[0,3,16],[0,4,8],[0,4,9],[0,4,10],[0,4,11],[0,4,15],[0,4,17]]

set_option maxHeartbeats 1500000 in
/-- Closure never gives two whole outgoing stars on any of the nineteen
orbits of three directed positions. -/
theorem triple_star_certificate : tripleReps.all (fun M => starCount M <= 1) = true := by
  decide +kernel

def chartI (X Y Z W : ℚ) := X*Y*Z+X*Y*W+Z*W-(Z*W*X+Z*W*Y+X*Y)

/-- The invariant on the two incoming arms. Capitals denote cubed ratios. -/
theorem invariant_on_two {X Y Z W : ℚ} (h : X*Y+Z+W=Z*W+X+Y) :
    chartI X Y Z W*(Z-1)=(X-1)*(Y-1)*(X-Z)*(Y-Z) := by
  have E : chartI X Y Z W=(W-1)*(X-Z)*(Y-Z) := by
    unfold chartI
    linear_combination Z*h
  rw [E]
  linear_combination -(X-Z)*(Y-Z)*h

/-- Here a=X-1, b=Y-1, s=(Z-1)/a and lambda=b/a. The square class
of lambda is specified by the two incoming marks; its value can vary. -/
theorem moving_legendre {a b s l D J d v : ℚ} (an : a≠0) (dn : d≠0) (vn : v≠0)
    (y : b=d*v^2) (slope : b=a*l)
    (h : D*J^2*(a*s)=a*b*(a-a*s)*(b-a*s)) :
    (D/d)*(s*J/(a*v))^2=s*(s-1)*(s-l) := by
  have E : D*J^2*(a*s)=a*(d*v^2)*(a-a*s)*(a*l-a*s) := h.trans (by rw [←y,←slope])
  have zero : a*(D*J^2*s-a^2*d*v^2*(s-1)*(s-l))=0 := by linear_combination E
  have cancel := (mul_eq_zero.mp zero).resolve_left an
  field_simp [dn,an,vn]
  linear_combination s*cancel

#print axioms invariant_on_two
#print axioms moving_legendre
#print axioms rank_certificate
#print axioms triple_star_certificate
#print axioms matching_nine_example
#print axioms nine_mordell
#print axioms nine_doubling
#print axioms two_prime_rows
#print axioms bounded_triples
#print axioms incoming_three_profiles
#print axioms flex_product
#print axioms cube_four_obstruction
#print axioms x_pole_count
#print axioms three_pole
#print axioms matching_branch
#print axioms matching_genus
#print axioms adjacent_fibre
#print axioms forward_collision
#print axioms valuation_collision
#print axioms closure_outgoing
#print axioms closure_incoming
#print axioms closure_mixed
#print axioms closure_mutual
#print axioms incoming_chart
#print axioms incoming_identity
#print axioms incoming_twist
#print axioms fourth_incoming
#print axioms pole_count
#print axioms maximal_fibre
#print axioms norm_ne_two
#print axioms no_cross_cube
#print axioms transverse_identity
#print axioms scores_above_one
#print axioms reverse_between
#print axioms flex_stabilizer
#print axioms derivative_trace
#print axioms cross_trace
#print axioms finite_from_cosets
end OMA.SemiMagicCubes.WholeSquareStrictSquareMarks
