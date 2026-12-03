import Scale133GenusTwoLocalRows

/-! Higher characters and tests on the same local elliptic groups and cube-root charts. -/

namespace OMA.SemiMagicCubes.Scale133Local

namespace Table

variable {p : ℕ} [Fact p.Prime] (D : Table p)

def tag128 (P : Raw (ZMod p)) : ZMod 128 := (D.index P%D.period:ℕ)

def shift128 (i : ℕ) : Bool :=
  let P := D.atIndex i
  let pass := fun b => decide (D.tag128 (add D.k P (D.generator b))=D.tag128 P+D.tag128 (D.generator b))
  pass false && pass true

variable {D} (V : D.Valid) (H : every D.shift128 D.size=true)

include V H in
private theorem tag128_shift (P : (curve D.k).Point) (b : Bool) :
    D.tag128 (raw (P+genPoint V b))=D.tag128 (raw P)+D.tag128 (raw (genPoint V b)) := by
  obtain ⟨hi,e⟩ := position V P
  have h := Bool.and_eq_true_iff.mp (every_spec H hi)
  rw [raw_add,raw_gen V,←e]
  cases b
  · exact of_decide_eq_true h.1
  · exact of_decide_eq_true h.2

def character128 : (curve D.k).Point →+ ZMod 128 where
  toFun P := D.tag128 (raw P)
  map_zero' := by simp [raw,tag128,index]
  map_add' P Q := by
    apply induction_points V (fun R => D.tag128 (raw (P+R))=D.tag128 (raw P)+D.tag128 (raw R)) _ _ Q
    · change D.tag128 (raw (P+0))=D.tag128 (raw P)+D.tag128 none
      rw [add_zero]; simp [tag128,index]
    · intro R b ih
      rw [←add_assoc,tag128_shift V H,ih,tag128_shift V H,add_assoc]

end Table

namespace Sieve

variable {p : ℕ} [Fact p.Prime] (S : Sieve p)

def pair128 (M : Mark (ZMod p)) : ZMod 128 × ZMod 128 :=
  (S.tag128 (project S.k S.tau₁ M),S.tag128 (project S.k S.tau₂ M))

def rowTestWith (f : Mark (ZMod p) → Bool) (n : ℕ) : Bool :=
  let s : ZMod p := n
  if !S.cells s then true else if s+8727992=0 then f .pole else
    let u := S.cubeRoot (s*(s+152551)/(s+8727992))
    f (.affine s u) && f (.affine s (S.zeta*u)) && f (.affine s (S.zeta^2*u))

variable {S} (V : S.Valid)
include V

/-- Reuse the certified cube-root chart to test an arbitrary higher-character condition. -/
theorem passWith {f : Mark (ZMod p) → Bool} (inf : f .infinity=true)
    (all : every (S.rowTestWith f) p=true) {a b c w : ℕ}
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3) :
    f (rowMark (a:ZMod p) b c w)=true := by
  by_cases hw : (w:ZMod p)=0
  · simpa only [rowMark,if_pos hw] using inf
  let s := ((a:ZMod p)/w)^3
  obtain ⟨eb,ec,so⟩ := normalized_cells V (a:ZMod p) b c w
    (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) bg)
    (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) cg) hw
  change ((b:ZMod p)/w)^3=s+152551 at eb
  change ((c:ZMod p)/w)^3=s+8727992 at ec
  change S.cells s=true at so
  have h := every_spec all s.val_lt
  simp only [rowTestWith,ZMod.natCast_zmod_val,so,Bool.not_true,Bool.false_eq_true,if_false] at h
  by_cases hc : (c:ZMod p)=0
  · have z : s+8727992=0 := by simp [←ec,hc]
    simpa [rowMark,hw,hc,z] using h
  · have z : s+8727992≠0 := by rw [←ec]; exact pow_ne_zero _ (div_ne_zero hc hw)
    simp only [if_neg z,Bool.and_eq_true_iff] at h
    let u := (a:ZMod p)*b/(c*w)
    have eu : u^3=s*(s+152551)/(s+8727992) := by
      dsimp [u]; rw [←eb,←ec]; dsimp [s]; field_simp [hw,hc]
    have choices := (cube_cases V u).2
    rw [eu] at choices
    change f (if (w:ZMod p)=0 then .infinity else if (c:ZMod p)=0 then .pole else .affine s u)=true
    rw [if_neg hw,if_neg hc]
    rcases choices with h₁|h₂|h₃
    · rw [h₁]; exact h.1.1
    · rw [h₂]; exact h.1.2
    · rw [h₃]; exact h.2

omit V

def Rep128 (S : Sieve p) (a b c w i j : ℕ) : Prop :=
  ∀ t ∈ [S.tau₁,S.tau₂], ∃ R A B Q : (curve S.k).Point,
    raw R=project S.k t (rowMark (a:ZMod p) b c w) ∧ raw A=project S.k t knownA ∧
    raw B=project S.k t knownB ∧ R=i • A+j • B+128 • Q

include V

theorem tags128 {a b c w i j : ℕ} (H : every S.shift128 S.size=true) (e : S.Rep128 a b c w i j) :
    S.pair128 (rowMark (a:ZMod p) b c w)=i • S.pair128 knownA+j • S.pair128 knownB := by
  let χ := Table.character128 V.group H
  have atPlace (t : ZMod p) (ht : t∈[S.tau₁,S.tau₂]) :
      S.tag128 (project S.k t (rowMark (a:ZMod p) b c w))=
        i • S.tag128 (project S.k t knownA)+j • S.tag128 (project S.k t knownB) := by
    obtain ⟨R,A,B,Q,hr,ha,hb,h⟩ := e t ht
    rw [←hr,←ha,←hb]
    change χ R=i • χ A+j • χ B
    rw [h]; simp [nsmul_eq_mul,show (128:ZMod 128)=0 by decide]
  exact Prod.ext (atPlace _ (by simp)) (atPlace _ (by simp))

end Sieve

#print axioms Table.character128
#print axioms Sieve.passWith
#print axioms Sieve.tags128

end OMA.SemiMagicCubes.Scale133Local
