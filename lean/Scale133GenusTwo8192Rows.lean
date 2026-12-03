import Scale133GenusTwo8192Atlas
import Scale133GenusTwoLocalRows

namespace OMA.SemiMagicCubes.Scale133Local.High

inductive Search where
  | empty
  | node (key value : ℕ) (lo hi : Search)

def Search.find : ℕ → Search → ℕ → ℕ
  | 0, _, _ | _, .empty, _ => 0
  | n+1, .node x v l r, k => if k=x then v else find n (if k<x then l else r) k

def Search.get (s : Search) (k : ℕ) := find 32 s k

inductive Pairs where
  | empty
  | node (key : ℕ) (values : Search) (lo hi : Pairs)

def Pairs.find : ℕ → Pairs → ℕ → ℕ → ℕ
  | 0, _, _, _ | _, .empty, _, _ => 0
  | n+1, .node k v l r, x, y => if x=k then v.get y else find n (if x<k then l else r) x y

def Pairs.get (s : Pairs) (x y : ℕ) := find 32 s x y

def pointKey {p : ℕ} : Raw (ZMod p) → ℕ
  | none => 0
  | some (x,y) => 1+p*x.val+y.val

structure Place (p : ℕ) extends Atlas p where
  tau₁ : ZMod p
  tau₂ : ZMod p
  zeta : ZMod p
  lower : ℕ
  cubes : Blocks
  roots : Blocks
  pairs : Pairs
  a₁ : Raw (ZMod p)
  b₁ : Raw (ZMod p)
  a₂ : Raw (ZMod p)
  b₂ : Raw (ZMod p)

namespace Place

variable {p : ℕ} [Fact p.Prime] (D : Place p)

def value (t : ZMod p) (m : Mark (ZMod p)) := mulBits D.k (project D.k t m) D.oddPart

def label (m : Mark (ZMod p)) := D.pairs.get (pointKey (D.value D.tau₁ m)) (pointKey (D.value D.tau₂ m))

def pass (m : Mark (ZMod p)) := let v := D.label m
  decide (v≠1 ∧ (v=2 → m=.infinity) ∧ (v=3 → m=knownA) ∧ (v=4 → m=knownB))

def hit (x : ZMod p) := decide (D.cubes.get 1 x.val=1)

def cubeTest (n : ℕ) := D.hit ((n:ZMod p)^3)

def starts (x : ZMod p) := D.hit x && D.hit (x+152551) && D.hit (x+8727992)

def rowTest (n : ℕ) : Bool :=
  let s : ZMod p := n
  if D.starts s then
    if s+8727992=0 then D.pass .pole else
      let v : ZMod p := D.roots.get D.width n
      decide (v^3*(s+8727992)=s*(s+152551)) && D.pass (.affine s v) &&
        D.pass (.affine s (D.zeta*v)) && D.pass (.affine s (D.zeta^2*v))
  else true

def coeffPoint (A B : Raw (ZMod p)) (i j : ℕ) :=
  add D.k (mulBits D.k A i) (mulBits D.k B j)

def coeffLabel (i j : ℕ) := D.pairs.get (pointKey (D.coeffPoint D.a₁ D.b₁ i j))
    (pointKey (D.coeffPoint D.a₂ D.b₂ i j))

def expected (i j : ℕ) : ℕ :=
  if i=0 ∧ j=0 then 2 else if i=1 ∧ j=0 then 3 else if i=0 ∧ j=1 then 4 else 1

def coeffTest (i j : ℕ) := decide (D.coeffLabel i j=expected i j)

def grid (x : ℕ) : Bool := every (fun y =>
  let i := D.lower*x
  let j := D.lower*y
  D.coeffTest i j && D.coeffTest (1+i) j && D.coeffTest i (1+j)) (D.modulus/D.lower)

structure Valid : Prop where
  atlas : D.toAtlas.Valid
  level : 0<D.lower ∧ D.lower∣D.modulus
  model : D.k*152551=4*(8727992-152551)
  embedding : D.tau₁^3=152551 ∧ D.tau₂^3=152551 ∧ D.tau₁≠D.tau₂
  zeta : D.zeta^2+D.zeta+1=0
  anchors : D.value D.tau₁ knownA=D.a₁ ∧ D.value D.tau₁ knownB=D.b₁ ∧
    D.value D.tau₂ knownA=D.a₂ ∧ D.value D.tau₂ knownB=D.b₂
  infinity : D.pass .infinity=true
  cubes : every D.cubeTest p=true
  rows : every D.rowTest p=true
  grid : every D.grid (D.modulus/D.lower)=true

variable {D} (V : D.Valid)
include V

theorem cube_cases {u v : ZMod p} (e : u^3=v^3) :
    u=v ∨ u=D.zeta*v ∨ u=D.zeta^2*v := by
  have h : (u-v)*(u-D.zeta*v)*(u-D.zeta^2*v)=0 := by
    linear_combination e+(u-v)*(-u*v+(D.zeta-1)*v^2)*V.zeta
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using h

theorem field_pass {a b c w : ZMod p} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) : D.pass (rowMark a b c w)=true := by
  by_cases hw : w=0
  · simpa [rowMark,hw] using V.infinity
  let s := (a/w)^3
  have eb : (b/w)^3=s+152551 := by dsimp [s]; rw [div_pow,div_pow]; field_simp [hw]; linear_combination bg
  have ec : (c/w)^3=s+8727992 := by dsimp [s]; rw [div_pow,div_pow]; field_simp [hw]; linear_combination cg
  have cube (y : ZMod p) : D.hit (y^3)=true := by
    simpa only [cubeTest,ZMod.natCast_zmod_val] using every_spec V.cubes y.val_lt
  have ok : D.starts s=true := by simp only [starts,←eb,←ec,cube,Bool.and_self,s]
  have h := every_spec V.rows s.val_lt
  simp only [rowTest,ZMod.natCast_zmod_val,ok,if_true] at h
  by_cases hc : c=0
  · have z : s+8727992=0 := by simp [←ec,hc]
    simpa [rowMark,hw,hc,z] using h
  have nz : s+8727992≠0 := by rw [←ec]; exact pow_ne_zero _ (div_ne_zero hc hw)
  simp only [if_neg nz,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  let u := a*b/(c*w)
  let v : ZMod p := D.roots.get D.width s.val
  have uv : u^3=v^3 := by
    apply mul_right_cancel₀ nz
    rw [h.1.1.1]; dsimp [u]; rw [←eb,←ec]; dsimp [s]; field_simp [hw,hc]
  change D.pass (if w=0 then .infinity else if c=0 then .pole else .affine s u)=true
  rw [if_neg hw,if_neg hc]
  rcases cube_cases V uv with f|f|f
  · rw [f]; exact h.1.1.2
  · rw [f]; exact h.1.2
  · rw [f]; exact h.2

theorem row_pass {a b c w : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) : D.pass (rowMark (a:ZMod p) b c w)=true :=
  field_pass V (by simpa using congrArg (fun n : ℕ => (n:ZMod p)) bg)
    (by simpa using congrArg (fun n : ℕ => (n:ZMod p)) cg)

omit V

def Rep (D : Place p) (a b c w i j : ℕ) :=
  ∀ t ∈ [D.tau₁,D.tau₂], ∃ R A B Q : (curve D.k).Point,
    raw R=project D.k t (rowMark (a:ZMod p) b c w) ∧
    raw A=project D.k t knownA ∧ raw B=project D.k t knownB ∧ R=i • A+j • B+D.modulus • Q

include V

theorem label_of_rep {a b c w i j : ℕ} (rep : D.Rep a b c w i j) :
    D.label (rowMark (a:ZMod p) b c w)=D.coeffLabel i j := by
  have atPlace (t : ZMod p) (ht : t∈[D.tau₁,D.tau₂]) :
      D.value t (rowMark (a:ZMod p) b c w)=D.coeffPoint (D.value t knownA) (D.value t knownB) i j := by
    obtain ⟨R,A,B,Q,hr,ha,hb,e⟩ := rep t ht
    have kill : D.oddPart • (D.modulus • Q)=0 := by rw [smul_smul]; exact Atlas.annihilates V.atlas Q
    have g : D.oddPart • R=i • (D.oddPart • A)+j • (D.oddPart • B) := by
      rw [e,nsmul_add,nsmul_add,kill,add_zero,smul_comm D.oddPart i A,smul_comm D.oddPart j B]
    dsimp only [value,coeffPoint]
    rw [←hr,←ha,←hb,←raw_mul,←raw_mul,←raw_mul,←raw_mul,←raw_mul,←raw_add,g]
  obtain ⟨a₁,b₁,a₂,b₂⟩ := V.anchors
  simp only [label,coeffLabel,←a₁,←b₁,←a₂,←b₂,atPlace D.tau₁ (by simp),atPlace D.tau₂ (by simp)]

theorem grid_label {i j : ℕ} (hi : i<D.modulus) (hj : j<D.modulus)
    (small : (i%D.lower=0 ∧ j%D.lower=0) ∨ (i%D.lower=1 ∧ j%D.lower=0) ∨ (i%D.lower=0 ∧ j%D.lower=1)) :
    D.coeffLabel i j=expected i j := by
  have quot (n : ℕ) (hn : n<D.modulus) : n/D.lower<D.modulus/D.lower := by
    apply (Nat.div_lt_iff_lt_mul V.level.1).mpr
    rwa [Nat.div_mul_cancel V.level.2]
  have g := every_spec (every_spec V.grid (quot i hi)) (quot j hj)
  simp only [Bool.and_eq_true_iff,coeffTest,decide_eq_true_eq] at g
  have f := Nat.mod_add_div i D.lower
  have h := Nat.mod_add_div j D.lower
  rcases small with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a] at f <;> rw [b] at h
  · simp only [zero_add] at f h; exact (f ▸ h ▸ g.1.1)
  · simp only [zero_add] at h; exact (f ▸ h ▸ g.1.2)
  · simp only [zero_add] at f; exact (f ▸ h ▸ g.2)

theorem lift_classes {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (hi : i<D.modulus) (hj : j<D.modulus)
    (rep : D.Rep a b c w i j)
    (old : (i%D.lower=0 ∧ j%D.lower=0) ∨ (i%D.lower=1 ∧ j%D.lower=0) ∨ (i%D.lower=0 ∧ j%D.lower=1)) :
    (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) := by
  have h := (of_decide_eq_true (row_pass V bg cg)).1
  rw [label_of_rep V rep,grid_label V hi hj old] at h
  unfold expected at h
  split at h
  next e => exact Or.inl e
  next =>
    split at h
    next e => exact Or.inr (Or.inl e)
    next =>
      split at h
      next e => exact Or.inr (Or.inr e)
      next => exact False.elim (h rfl)

end Place

#print axioms Place.field_pass
#print axioms Place.label_of_rep
#print axioms Place.lift_classes

end OMA.SemiMagicCubes.Scale133Local.High
