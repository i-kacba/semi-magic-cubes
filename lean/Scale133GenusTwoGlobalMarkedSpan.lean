import Scale133GenusTwoGlobalMarkedLower

/-! The two marked points are independent over the integers. Their four
Kummer classes parametrize the entire target exactly if the upper bound holds. -/

namespace OMA.SemiMagicCubes.Scale133Global.Marked

open Scale133Local

noncomputable section

def lin (m n : ℤ) : G := m • point false+n • point true

theorem split_lin (m n : ℤ) :
    lin m n=(2:ℕ) • lin (m/2) (n/2)+lin (m%2) (n%2) := by
  have split (p : G) (v : ℤ) : v • p=(v/2) • p+(v/2) • p+(v%2) • p := by
    rw [←add_zsmul,←add_zsmul]
    congr 1
    omega
  unfold lin
  rw [two_nsmul,split (point false) m,split (point true) n]
  abel

def modTwo {A : Type*} [AddCommGroup A] := QuotientAddGroup.mk' (twice A)

theorem modTwo_twice {A : Type*} [AddCommGroup A] (P : A) : modTwo ((2:ℕ) • P)=0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨P,rfl⟩

theorem relation_even (m n : ℤ) (rel : lin m n=0) : m%2=0 ∧ n%2=0 := by
  let q := modTwo (A:=G)
  have he := congrArg q rel
  rw [split_lin,map_add,show q ((2:ℕ) • lin (m/2) (n/2))=0 from
    modTwo_twice _,zero_add (q _)] at he
  have nz (i : Fin 4) (hi : i≠0) : q (fourPoints i)≠q 0 := fun h => hi (@quotient_injection i 0 h)
  rcases Int.emod_two_eq_zero_or_one m with a|a <;> rcases Int.emod_two_eq_zero_or_one n with b|b
  · exact ⟨a,b⟩
  · exfalso; apply nz 2 (by decide); change q (point true)=q 0; simpa only [a,b,lin,zero_zsmul,one_zsmul,zero_add] using he
  · exfalso; apply nz 1 (by decide); change q (point false)=q 0; simpa only [a,b,lin,zero_zsmul,one_zsmul,add_zero] using he
  · exfalso; apply nz 3 (by decide); change q (point false+point true)=q 0; simpa only [a,b,lin,one_zsmul] using he

theorem independent (m n : ℤ) (rel : lin m n=0) : m=0 ∧ n=0 := by
  by_cases z : m=0 ∧ n=0
  · exact z
  have ⟨a,b⟩ := relation_even m n rel
  have h : lin (m/2) (n/2)=0 := by
    apply two_torsion
    rw [split_lin,a,b,show lin 0 0=0 by simp [lin]] at rel
    exact (add_zero ((2:ℕ) • lin (m/2) (n/2))).symm.trans rel
  have ma : m.natAbs=2*(m/2).natAbs := by
    calc m.natAbs = (2*(m/2)).natAbs := congrArg Int.natAbs (by omega)
         _ = _ := Int.natAbs_mul .. 
  have nb : n.natAbs=2*(n/2).natAbs := by
    calc n.natAbs = (2*(n/2)).natAbs := congrArg Int.natAbs (by omega)
         _ = _ := Int.natAbs_mul ..
  have nz : 0 < m.natAbs+n.natAbs := by
    by_contra! h
    exact z ⟨Int.natAbs_eq_zero.mp (by omega),Int.natAbs_eq_zero.mp (by omega)⟩
  obtain ⟨mh,nh⟩ := independent (m/2) (n/2) h
  omega
termination_by m.natAbs+n.natAbs
decreasing_by omega

theorem linear_independent : LinearIndependent ℤ ![point false,point true] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  rw [Fin.sum_univ_two] at h
  have v := independent (g 0) (g 1) h
  fin_cases i
  · exact v.1
  · exact v.2

theorem rank_at_least_two : 2≤Module.rank ℤ G :=
  (Module.le_rank_iff (n:=2)).mpr ⟨_,linear_independent⟩

theorem upper_iff_marked_quadrics :
    Nonempty ((G ⧸ twice G) ↪ Fin 4) ↔
    ∀ q ∈ solubleClasses, ∃ i : Fin 4, squareClass (fourPoints i)=q := by
  let f (i : Fin 4) := (fourPoints i : G ⧸ twice G)
  constructor
  · rintro ⟨e⟩ q h
    obtain ⟨R,rfl⟩ := (soluble_iff_kummer _).mp h
    have sur : Function.Surjective (e ∘ f) := Finite.surjective_of_injective (e.injective.comp quotient_injection)
    obtain ⟨i,hi⟩ := sur (e R)
    have eq : f i=R := e.injective hi
    exact ⟨i,(kummer_representative _).symm.trans (congrArg (fun z => (kummer z).toMul) eq)⟩
  · intro cover
    have sur : Function.Surjective f := by
      intro R
      obtain ⟨i,eq⟩ := cover _ ((soluble_iff_kummer _).mpr ⟨R,rfl⟩)
      exact ⟨i,kummer_injective (congrArg Additive.ofMul ((kummer_representative _).trans eq))⟩
    exact ⟨(Equiv.ofBijective f ⟨quotient_injection,sur⟩).symm.toEmbedding⟩

#print axioms modTwo
#print axioms modTwo_twice
#print axioms linear_independent
#print axioms rank_at_least_two
#print axioms lin
#print axioms split_lin
#print axioms relation_even
#print axioms independent
#print axioms upper_iff_marked_quadrics

end
end OMA.SemiMagicCubes.Scale133Global.Marked
