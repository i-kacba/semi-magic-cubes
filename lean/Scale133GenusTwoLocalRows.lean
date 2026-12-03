import Scale133GenusTwoLocalGroup

/-! Local row coverage, including both exceptional divisors of XY/(ZW), and the bridge
from an elliptic specialization homomorphism to a checked coefficient mask. -/

namespace OMA.SemiMagicCubes.Scale133Local

inductive Mark (F : Type)
  | infinity
  | pole
  | affine (s u : F)
deriving DecidableEq

def knownA {F : Type} [Field F] : Mark F := .affine (24^3) (660/103)
def knownB {F : Type} [Field F] : Mark F := .affine (115^3/27) (20470/1857)

def project {F : Type} [Field F] [DecidableEq F] (k t : F) : Mark F → Raw F
  | .infinity => some (0,k)
  | .pole => some (0,-k)
  | .affine s u =>
    if u+t=0 then none else
    some (k*t*u/(u+t)^2,k*(2*s+152551-u^3)/(u+t)^3)

def rowMark {F : Type} [Field F] [DecidableEq F] (a b c w : F) : Mark F :=
  if w=0 then .infinity else if c=0 then .pole else .affine ((a/w)^3) (a*b/(c*w))

abbrev PairTag := Tag × Tag

def encodeTag (t : Tag) := t.1.val+64*t.2.val
def key (t : PairTag) := encodeTag t.1+256*encodeTag t.2

structure Sieve (p : ℕ) extends Table p where
  tau₁ : ZMod p
  tau₂ : ZMod p
  zeta : ZMod p
  cubeCode : ℕ
  allow : ℕ
  lockO : Bool
  lockA : Bool
  lockB : Bool
  tagA : PairTag
  tagB : PairTag

namespace Sieve

variable {p : ℕ} [Fact p.Prime] (S : Sieve p)

def pair (M : Mark (ZMod p)) : PairTag :=
  (S.tag (project S.k S.tau₁ M),S.tag (project S.k S.tau₂ M))

def pass (M : Mark (ZMod p)) : Bool :=
  let t := S.pair M
  S.allow.testBit (key t) &&
  decide ((S.lockO=true → t=0 → M=.infinity) ∧
          (S.lockA=true → t=S.tagA → M=knownA) ∧
          (S.lockB=true → t=S.tagB → M=knownB))

def cubeRoot (x : ZMod p) : ZMod p := slot S.cubeCode S.wordBits x.val
def cubeOK (s : ZMod p) := decide ((S.cubeRoot s)^3=s)
def cells (s : ZMod p) := S.cubeOK s && S.cubeOK (s+152551) && S.cubeOK (s+8727992)

def cubeTest (n : ℕ) : Bool :=
  let x : ZMod p := n
  let r := S.cubeRoot (x^3)
  decide (r^3=x^3 ∧ (x=r ∨ x=S.zeta*r ∨ x=S.zeta^2*r))

def rowTest (n : ℕ) : Bool :=
  let s : ZMod p := n
  if S.cells s then
    if s+8727992=0 then S.pass .pole else
      let u := S.cubeRoot (s*(s+152551)/(s+8727992))
      S.pass (.affine s u) && S.pass (.affine s (S.zeta*u)) &&
        S.pass (.affine s (S.zeta^2*u))
  else true

structure Valid : Prop where
  group : S.toTable.Valid
  good : (curve S.k).Δ≠0
  knownRowA : rowMark (24:ZMod p) 55 206 1=knownA
  knownRowB : rowMark (115:ZMod p) 178 619 3=knownB
  model : S.k*152551=4*(8727992-152551)
  roots : S.tau₁^3=152551 ∧ S.tau₂^3=152551 ∧ S.tau₁≠S.tau₂
  a : S.pair knownA=S.tagA
  b : S.pair knownB=S.tagB
  infinity : S.pass .infinity=true
  cubes : every S.cubeTest p=true
  rows : every S.rowTest p=true

variable {S} (V : S.Valid)
include V

theorem cube_cases (x : ZMod p) : (S.cubeRoot (x^3))^3=x^3 ∧
    (x=S.cubeRoot (x^3) ∨ x=S.zeta*S.cubeRoot (x^3) ∨ x=S.zeta^2*S.cubeRoot (x^3)) := by
  have e := every_spec V.cubes x.val_lt
  simpa only [cubeTest,ZMod.natCast_zmod_val,decide_eq_true_eq] using e

theorem normalized_cells (a b c w : ZMod p) (bGap : b^3=a^3+152551*w^3)
    (cGap : c^3=a^3+8727992*w^3) (hw : w≠0) :
    (b/w)^3=(a/w)^3+152551 ∧ (c/w)^3=(a/w)^3+8727992 ∧ S.cells ((a/w)^3)=true := by
  let s := (a/w)^3
  have eb : (b/w)^3=s+152551 := by dsimp [s]; rw [div_pow,div_pow]; field_simp [hw]; linear_combination bGap
  have ec : (c/w)^3=s+8727992 := by dsimp [s]; rw [div_pow,div_pow]; field_simp [hw]; linear_combination cGap
  have ok (x t : ZMod p) (e : x^3=t) : S.cubeOK t=true := by
    exact decide_eq_true (e ▸ (cube_cases V x).1)
  refine ⟨eb,ec,?_⟩
  change S.cells s=true
  simp only [cells,ok (a/w) s rfl,ok (b/w) _ eb,ok (c/w) _ ec,Bool.and_self]

/-- All reduced rows pass, including the affine zero-coordinate cases. -/
theorem field_row (a b c w : ZMod p) (bGap : b^3=a^3+152551*w^3)
    (cGap : c^3=a^3+8727992*w^3) : S.pass (rowMark a b c w)=true := by
  by_cases hw : w=0
  · simpa [rowMark,hw] using V.infinity
  let s := (a/w)^3
  obtain ⟨eb,ec,so⟩ := normalized_cells V a b c w bGap cGap hw
  change (b/w)^3=s+152551 at eb
  change (c/w)^3=s+8727992 at ec
  change S.cells s=true at so
  have h := every_spec V.rows s.val_lt
  simp only [rowTest,ZMod.natCast_zmod_val,so,if_true] at h
  by_cases hc : c=0
  · have z : s+8727992=0 := by simp [←ec,hc]
    simpa [rowMark,hw,hc,z] using h
  · have z : s+8727992≠0 := by rw [←ec]; exact pow_ne_zero _ (div_ne_zero hc hw)
    simp only [if_neg z,Bool.and_eq_true_iff] at h
    let u := a*b/(c*w)
    have eu : u^3=s*(s+152551)/(s+8727992) := by
      dsimp [u]; rw [←eb,←ec]; dsimp [s]; field_simp [hw,hc]
    have choices := (cube_cases V u).2
    rw [eu] at choices
    change S.pass (if w=0 then .infinity else if c=0 then .pole else .affine s u)=true
    rw [if_neg hw,if_neg hc]
    rcases choices with h₁|h₂|h₃
    · rw [h₁]; exact h.1.1
    · rw [h₂]; exact h.1.2
    · rw [h₃]; exact h.2

theorem nat_row (a b c w : ℕ) (bGap : b^3=a^3+152551*w^3)
    (cGap : c^3=a^3+8727992*w^3) :
    S.pass (rowMark (a:ZMod p) b c w)=true :=
  field_row V _ _ _ _ (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) bGap)
    (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) cGap)

omit V

def combine (i j : ℕ) (A B : Tag) : Tag :=
  ((i:ZMod 64)*A.1+j*B.1,(i:ZMod 4)*A.2+j*B.2)

theorem combine_eq (i j : ℕ) (A B : Tag) : combine i j A B=i • A+j • B := by
  ext <;> simp [combine,nsmul_eq_mul]

def combination (i j : ℕ) : PairTag :=
  (combine i j S.tagA.1 S.tagB.1,combine i j S.tagA.2 S.tagB.2)

def allowed (i j : ℕ) := S.allow.testBit (key (S.combination i j))

/-- The arithmetic input at a prime. The same coefficient pair is used at both embeddings.
The equation lives in Mathlib's elliptic group and permits an arbitrary point in 64E. -/
def LocalRep (M : Mark (ZMod p)) (i j : ℕ) : Prop :=
  ∀ t ∈ [S.tau₁,S.tau₂], ∃ R A B Q : (curve S.k).Point,
    raw R=project S.k t M ∧ raw A=project S.k t knownA ∧ raw B=project S.k t knownB ∧
      R=i • A+j • B+64 • Q

/-- A global representation and two specialization homomorphisms supply the local input. -/
theorem localRep_of_maps {G : Type*} [AddCommGroup G] {R A B Q : G}
    {M : Mark (ZMod p)} {i j : ℕ} (rep : R=i • A+j • B+64 • Q)
    (maps : ∀ t ∈ [S.tau₁,S.tau₂], ∃ f : G →+ (curve S.k).Point,
      raw (f R)=project S.k t M ∧ raw (f A)=project S.k t knownA ∧ raw (f B)=project S.k t knownB) :
    S.LocalRep M i j := by
  intro t ht
  obtain ⟨f,r,a,b⟩ := maps t ht
  exact ⟨f R,f A,f B,f Q,r,a,b,by rw [rep]; simp⟩

include V

theorem tags_of_rep {M : Mark (ZMod p)} {i j : ℕ} (rep : S.LocalRep M i j) :
    S.pair M=S.combination i j := by
  let χ := Table.character V.group
  have killed (T : Tag) : (64:ℕ) • T=0 := by
    ext <;> simp [nsmul_eq_mul,show (64:ZMod 64)=0 by decide,show (64:ZMod 4)=0 by decide]
  have place (t : ZMod p) (ht : t∈[S.tau₁,S.tau₂]) :
      S.tag (project S.k t M)=combine i j (S.tag (project S.k t knownA)) (S.tag (project S.k t knownB)) := by
    obtain ⟨R,A,B,Q,hr,ha,hb,h⟩ := rep t ht
    rw [←hr,←ha,←hb,combine_eq]
    change χ R=i • χ A+j • χ B
    rw [h]; simp only [map_add,map_nsmul,killed,add_zero]
  dsimp only [combination]
  rw [←V.a,←V.b]
  exact Prod.ext (place _ (by simp)) (place _ (by simp))

theorem allowed_of_row {a b c w i j : ℕ} (bGap : b^3=a^3+152551*w^3)
    (cGap : c^3=a^3+8727992*w^3) (rep : S.LocalRep (rowMark (a:ZMod p) b c w) i j) :
    S.allowed i j=true := by
  have h := (Bool.and_eq_true_iff.mp (nat_row V a b c w bGap cGap)).1
  simpa only [allowed,←tags_of_rep V rep] using h

abbrev RepRow (S : Sieve p) (a b c w i j : ℕ) :=
  S.LocalRep (rowMark (a:ZMod p) b c w) i j

theorem locked (a b c w : ℕ) (bGap : b^3=a^3+152551*w^3)
    (cGap : c^3=a^3+8727992*w^3) :
    let M := rowMark (a:ZMod p) b c w
    (S.lockO=true → S.pair M=0 → M=.infinity) ∧
    (S.lockA=true → S.pair M=S.tagA → M=knownA) ∧
    (S.lockB=true → S.pair M=S.tagB → M=knownB) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (nat_row V a b c w bGap cGap)).2

omit V

theorem infinity_iff (a b c w : ℕ) : rowMark (a:ZMod p) b c w=.infinity ↔ p∣w := by
  rw [← ZMod.natCast_eq_zero_iff]
  by_cases h : (w:ZMod p)=0
  · simp [rowMark,h]
  · by_cases g : (c:ZMod p)=0 <;> simp [rowMark,h,g]

theorem abscissa_modEq {a b c w D U : ℕ} {s : ZMod p} (hd : (D:ZMod p)≠0)
    (h : rowMark (a:ZMod p) b c w=.affine s ((U:ZMod p)/D)) :
    D*a*b ≡ U*c*w [MOD p] := by
  by_cases hw : (w:ZMod p)=0
  · simp [rowMark,hw] at h
  by_cases hc : (c:ZMod p)=0
  · simp [rowMark,hw,hc] at h
  have eq := (Mark.affine.inj (by simpa [rowMark,hw,hc] using h :
    Mark.affine (((a:ZMod p)/w)^3) ((a:ZMod p)*b/(c*w)) = .affine s ((U:ZMod p)/D))).2
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  field_simp [hw,hc,hd] at eq
  linear_combination eq

include V

theorem branchA {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (rep : S.RepRow a b c w 1 0) (onA : S.lockA=true) (d : (103:ZMod p)≠0) :
    103*a*b ≡ 660*c*w [MOD p] := by
  apply abscissa_modEq (s:=(24:ZMod p)^3) d
  apply (locked V a b c w bg cg).2.1 onA
  simpa [combination,combine] using tags_of_rep V rep

theorem branchB {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (rep : S.RepRow a b c w 0 1) (onB : S.lockB=true) (d : (1857:ZMod p)≠0) :
    1857*a*b ≡ 20470*c*w [MOD p] := by
  apply abscissa_modEq (s:=(115:ZMod p)^3/27) d
  apply (locked V a b c w bg cg).2.2 onB
  simpa [combination,combine] using tags_of_rep V rep

theorem branchO {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (rep : S.RepRow a b c w 0 0) (onO : S.lockO=true) : p∣w := by
  apply (infinity_iff (p:=p) a b c w).mp
  apply (locked V a b c w bg cg).1 onO
  rw [tags_of_rep V rep]
  ext <;> simp [combination,combine]

end Sieve

#print axioms Sieve.nat_row
#print axioms Sieve.localRep_of_maps
#print axioms Sieve.tags_of_rep
#print axioms Sieve.allowed_of_row

end OMA.SemiMagicCubes.Scale133Local
