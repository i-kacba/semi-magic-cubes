import Scale133GenusTwo8192Rows
import Scale133GenusTwoLocalResult

/-! Specialization, level reduction, and the geometric meaning of the three local labels. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

variable {G : Type*} [AddCommGroup G]

/-- Keep the same global coefficients when passing to any divisor of the level. -/
theorem reduce_rep {R A B Q : G} {i j l N : ℕ} (d : l∣N) (eq : R=i • A+j • B+N • Q) :
    ∃ U, R=(i%l) • A+(j%l) • B+l • U := by
  obtain ⟨k,rfl⟩ := d
  have split (t : ℕ) (X : G) : t • X=(t%l) • X+l • ((t/l) • X) := by
    calc t • X = (t%l+l*(t/l)) • X := congrArg (· • X) (Nat.mod_add_div t l).symm
         _ = _ := by rw [add_nsmul,←smul_smul]
  refine ⟨(i/l) • A+(j/l) • B+k • Q,?_⟩
  rw [eq,split i A,split j B,←smul_smul l k Q]; simp only [nsmul_add]; abel

structure OldMaps (R A B : G) (a b c w : ℕ) : Prop where
  p571 : Specializes R A B sieve571 a b c w
  p1213 : Specializes R A B sieve1213 a b c w
  p1321 : Specializes R A B sieve1321 a b c w
  p1741 : Specializes R A B sieve1741 a b c w
  p3517 : Specializes R A B sieve3517 a b c w

def SpecializesAt {p : ℕ} [Fact p.Prime] (D : Place p) (R A B : G) (a b c w : ℕ) :=
  ∀ t ∈ [D.tau₁,D.tau₂], ∃ f : G →+ (curve D.k).Point,
    raw (f R)=project D.k t (rowMark (a:ZMod p) b c w) ∧
    raw (f A)=project D.k t knownA ∧ raw (f B)=project D.k t knownB

theorem at_of_maps {p : ℕ} [Fact p.Prime] {D : Place p} {a b c w i j : ℕ}
    {R A B Q : G} (eq : R=i • A+j • B+D.modulus • Q) (h : SpecializesAt D R A B a b c w) :
    D.Rep a b c w i j := by
  intro t ht; obtain ⟨f,hr,ha,hb⟩ := h t ht
  exact ⟨f R,f A,f B,f Q,hr,ha,hb,by rw [eq]; simp⟩

private theorem at128_of_maps {p : ℕ} [Fact p.Prime] {S : Sieve p} {a b c w i j : ℕ}
    {R A B Q : G} (eq : R=i • A+j • B+(128:ℕ) • Q) (h : Specializes R A B S a b c w) :
    S.Rep128 a b c w i j := by
  intro t ht; obtain ⟨f,hr,ha,hb⟩ := h t ht
  exact ⟨f R,f A,f B,f Q,hr,ha,hb,by rw [eq]; simp⟩

theorem old_of_rep {a b c w i j : ℕ} {R A B Q : G} (eq : R=i • A+j • B+(128:ℕ) • Q)
    (s : OldMaps R A B a b c w) : Common128 a b c w i j :=
  ⟨⟨weakening128 (at128_of_maps eq s.p571),weakening128 (at128_of_maps eq s.p1321),
    weakening128 (at128_of_maps eq s.p1741)⟩,at128_of_maps eq s.p1213,at128_of_maps eq s.p3517⟩

namespace Place

variable {p : ℕ} [Fact p.Prime] {D : Place p} (v : D.Valid)
include v

theorem lockO {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : D.Rep a b c w 0 0) (tag : D.coeffLabel 0 0=2) : p∣w := by
  have h := (of_decide_eq_true (row_pass v bg cg)).2.1
  apply (Sieve.infinity_iff (p:=p) a b c w).mp
  exact h ((label_of_rep v r).trans tag)

theorem lockA {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : D.Rep a b c w 1 0) (tag : D.coeffLabel 1 0=3) (hd : (103:ZMod p)≠0) :
    103*a*b ≡ 660*c*w [MOD p] := by
  apply Sieve.abscissa_modEq (s:=(24:ZMod p)^3) hd
  exact (of_decide_eq_true (row_pass v bg cg)).2.2.1 ((label_of_rep v r).trans tag)

theorem lockB {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : D.Rep a b c w 0 1) (tag : D.coeffLabel 0 1=4) (hd : (1857:ZMod p)≠0) :
    1857*a*b ≡ 20470*c*w [MOD p] := by
  apply Sieve.abscissa_modEq (s:=(115:ZMod p)^3/27) hd
  exact (of_decide_eq_true (row_pass v bg cg)).2.2.2 ((label_of_rep v r).trans tag)

def markedOK (D : Place p) (t : ZMod p) : Bool :=
  onCurve D.k (project D.k t knownA) && onCurve D.k (project D.k t knownB) &&
  onCurve D.k (some (0,D.k)) && decide (mulBits D.k (some (0,D.k)) (D.modulus*2)=some (0,D.k))

def AllMarked (D : Place p) := D.Rep 1 1 1 0 0 0 ∧ D.Rep 24 55 206 1 1 0 ∧ D.Rep 115 178 619 3 0 1

theorem all_marked (x : D.markedOK D.tau₁=true) (y : D.markedOK D.tau₂=true)
    (a : rowMark (24:ZMod p) 55 206 1=knownA) (b : rowMark (115:ZMod p) 178 619 3=knownB) :
    D.AllMarked := by
  have pts (t : ZMod p) (ht : t∈[D.tau₁,D.tau₂]) :
      ∃ I A B : (curve D.k).Point, raw I=some (0,D.k) ∧ D.modulus • ((2:ℕ) • I)=I ∧
        raw A=project D.k t knownA ∧ raw B=project D.k t knownB := by
    have chk : D.markedOK t=true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl; exacts [x,y]
    simp only [markedOK,Bool.and_eq_true_iff,decide_eq_true_eq] at chk
    obtain ⟨I,hI⟩ := realize v.atlas.good chk.1.2
    obtain ⟨A,hA⟩ := realize v.atlas.good chk.1.1.1
    obtain ⟨B,hB⟩ := realize v.atlas.good chk.1.1.2
    refine ⟨I,A,B,hI,?_,hA,hB⟩
    apply raw_injective; rw [smul_smul,raw_mul,hI]; exact chk.2
  refine ⟨?_,?_,?_⟩
  · intro t ht; obtain ⟨I,A,B,e,f,g,h⟩ := pts t ht
    exact ⟨I,A,B,(2:ℕ) • I,by simpa [rowMark,project] using e,g,h,by simpa using f.symm⟩
  · intro t ht; obtain ⟨_,A,B,_,_,g,h⟩ := pts t ht
    exact ⟨A,A,B,0,by simpa only [Nat.cast_ofNat,Nat.cast_one,a] using g,g,h,by simp⟩
  · intro t ht; obtain ⟨_,A,B,_,_,g,h⟩ := pts t ht
    exact ⟨B,A,B,0,by simpa only [Nat.cast_ofNat,b] using h,g,h,by simp⟩

end Place

#print axioms reduce_rep
#print axioms at_of_maps
#print axioms Place.all_marked
#print axioms Place.lockO
#print axioms Place.lockA
#print axioms Place.lockB

end OMA.SemiMagicCubes.Scale133Local.High
