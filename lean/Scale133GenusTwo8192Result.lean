import Scale133GenusTwo8192At512
import Scale133GenusTwo8192P49297

/-! The two-place lift to 8192 and the complete set of intermediate global classes. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

def Common8192 (a b c w i j : ℕ) :=
  Common512 a b c w (i%512) (j%512) ∧ D49297.Rep a b c w i j

theorem row_classes8192 {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (hi : i<8192) (hj : j<8192) (r : Common8192 a b c w i j) :
    Three i j := by
  have old := row_classes512 bg cg (Nat.mod_lt i (by decide)) (Nat.mod_lt j (by decide)) r.1
  exact Place.lift_classes valid49297 bg cg hi hj r.2 old

theorem marked8192 : Common8192 1 1 1 0 0 0 ∧ Common8192 24 55 206 1 1 0 ∧
    Common8192 115 178 619 3 0 1 := by
  obtain ⟨o,a,b⟩ := marked512
  obtain ⟨o',a',b'⟩ := Place.all_marked valid49297 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨⟨o,o'⟩,⟨a,a'⟩,⟨b,b'⟩⟩

variable {G : Type*} [AddCommGroup G]

structure Maps (R A B : G) (a b c w : ℕ) : Prop extends OldMaps R A B a b c w where
  p16927 : SpecializesAt D16927 R A B a b c w
  p49297 : SpecializesAt D49297 R A B a b c w

theorem common8192_of_rep {R A B Q : G} {a b c w i j : ℕ}
    (eq : R=i • A+j • B+(8192:ℕ) • Q) (f : Maps R A B a b c w) : Common8192 a b c w i j := by
  obtain ⟨U,u⟩ := reduce_rep (by decide : 512∣8192) eq
  exact ⟨common512_of_rep u f.toOldMaps f.p16927,at_of_maps eq f.p49297⟩

theorem common8192_from_upper {R A B : G} {a b c w : ℕ}
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4)) (f : Maps R A B a b c w) :
    ∃ i j : Fin 8192, Common8192 a b c w i j := by
  obtain ⟨i,j,Q,e⟩ := lift_span (span_of_upper_bound upper f.p1321) 13 R
  exact ⟨i,j,common8192_of_rep e f⟩

private theorem digit_bound {i x m q : ℕ} (hi : i < m) (hx : x < q) : i+m*x < m*q := by
  calc i+m*x < m+m*x := Nat.add_lt_add_right hi _
       _ = m*(x+1) := by ring
       _ ≤ m*q := Nat.mul_le_mul_left m hx

/-- Every global representation at every intermediate two-power level can be
extended through 8192 while preserving its original digits. -/
theorem all_levels {R A B U : G} {a b c w n : ℕ} (hn : n≤13)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4)) (f : Maps R A B a b c w)
    (i j : Fin (2^n)) (e : R=i.val • A+j.val • B+(2^n:ℕ) • U) : Three i.val j.val := by
  let m := 2^n
  let q := 2^(13-n)
  have size : m*q=8192 := by dsimp [m,q]; rw [←pow_add,show n+(13-n)=13 by omega]; decide
  obtain ⟨x,y,T,t⟩ := lift_span (span_of_upper_bound upper f.p1321) (13-n) U
  change U=x.val • A+y.val • B+q • T at t
  have h : R=(i.val+m*x.val) • A+(j.val+m*y.val) • B+(8192:ℕ) • T := by
    rw [e,t,←size]; simp only [nsmul_add,add_nsmul,smul_smul,m]; abel
  have hi := digit_bound (m:=m) (q:=q) i.isLt x.isLt
  have hj := digit_bound (m:=m) (q:=q) j.isLt y.isLt
  rw [size] at hi hj
  have v := row_classes8192 bg cg hi hj (common8192_of_rep h f)
  unfold Three at v ⊢
  rcases v with v|v|v <;> omega

#print axioms row_classes8192
#print axioms marked8192
#print axioms common8192_from_upper
#print axioms all_levels

end OMA.SemiMagicCubes.Scale133Local.High
