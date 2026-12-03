import Scale133GenusTwo8192Bridge
import Scale133GenusTwo8192P16927

/-! The two-place lift from 128 to 512 above 16927. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

def Common512 (a b c w i j : ℕ) := Common128 a b c w (i%128) (j%128) ∧ D16927.Rep a b c w i j

theorem row_classes512 {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (hi : i<512) (hj : j<512) (r : Common512 a b c w i j) :
    Three i j := by
  have old := row_classes128 bg cg (Nat.mod_lt i (by decide)) (Nat.mod_lt j (by decide)) r.1.1 r.1.2.2
  exact Place.lift_classes valid16927 bg cg hi hj r.2 old

theorem marked512 : Common512 1 1 1 0 0 0 ∧ Common512 24 55 206 1 1 0 ∧
    Common512 115 178 619 3 0 1 := by
  obtain ⟨o,a,b⟩ := marked_realized
  obtain ⟨o',a',b'⟩ := Place.all_marked valid16927 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨⟨o,o'⟩,⟨a,a'⟩,⟨b,b'⟩⟩

theorem common512_of_rep {G : Type*} [AddCommGroup G] {R A B Q : G} {a b c w i j : ℕ}
    (eq : R=i • A+j • B+(512:ℕ) • Q) (old : OldMaps R A B a b c w)
    (new : SpecializesAt D16927 R A B a b c w) : Common512 a b c w i j := by
  obtain ⟨U,u⟩ := reduce_rep (by decide : 128∣512) eq
  exact ⟨old_of_rep u old,at_of_maps eq new⟩

theorem common512_from_upper {G : Type*} [AddCommGroup G] {R A B : G} {a b c w : ℕ}
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4)) (old : OldMaps R A B a b c w)
    (new : SpecializesAt D16927 R A B a b c w) : ∃ i j : Fin 512, Common512 a b c w i j := by
  obtain ⟨i,j,Q,e⟩ := lift_span (span_of_upper_bound upper old.p1321) 9 R
  exact ⟨i,j,common512_of_rep e old new⟩

#print axioms row_classes512
#print axioms marked512
#print axioms common512_of_rep
#print axioms common512_from_upper

end OMA.SemiMagicCubes.Scale133Local.High
