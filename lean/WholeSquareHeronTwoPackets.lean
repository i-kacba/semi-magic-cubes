import WholeSquareHeronGlobalMenu
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Reconstruction and counting from two ordered packets of the rectangle marks. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTwoPackets

open WholeSquareUnitaryCubes (I)
open WholeSquareHeronFixedTwist

/-- The missing ordinate of a line with two specified ordinates. -/
def completeOrdinate (d u v : ℚ) : ℚ := (-16*d-u*v)/(u+v)

theorem packet_ordinate_completion {d : ℚ} {p : Packet} (hp : Allowed d p)
    {i j k : I} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (p i).2+(p j).2≠0 ∧ (p k).2=completeOrdinate d (p i).2 (p j).2 := by
  have trace : (p i).2*(p j).2+(p i).2*(p k).2+(p j).2*(p k).2= -16*d := by
    let a := (p ⟨0,by decide⟩).2
    let b := (p ⟨1,by decide⟩).2
    let c := (p ⟨2,by decide⟩).2
    have h : a*b+a*c+b*c= -16*d := hp.2
    dsimp only [a,b,c] at h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim |
        linear_combination h
  have factored : ((p j).2+(p i).2)*((p k).2+(p i).2)=(p i).1^3 :=
    (factored_relation (hp.1 i).2).mp (by linear_combination trace)
  have nonzero : (p i).2+(p j).2≠0 := by
    intro h
    rw [add_comm (p j).2, h, zero_mul] at factored
    exact (pow_pos (hp.1 i).1 3).ne' factored.symm
  refine ⟨nonzero,(eq_div_iff nonzero).mpr ?_⟩
  linear_combination trace

private theorem packet_ordinates_eq {d : ℚ} {p q : Packet}
    (hp : Allowed d p) (hq : Allowed d q) {i j : I} (hij : i≠j)
    (hi : (p i).2=(q i).2) (hj : (p j).2=(q j).2) :
    (fun k => (p k).2)=(fun k => (q k).2) := by
  funext k
  by_cases hik : i=k
  · simpa only [←hik] using hi
  by_cases hjk : j=k
  · simpa only [←hjk] using hj
  rw [(packet_ordinate_completion hp hij hik hjk).2,
    (packet_ordinate_completion hq hij hik hjk).2,hi,hj]

/-- Recover a positive rational abscissa from its ordinate on the fixed twist.
For physical data the numerator and denominator of the radicand are exact cubes. -/
def readAbscissa (d y : ℚ) : ℚ :=
  let q := y^2-16*d
  (Nat.nthRoot 3 q.num.natAbs : ℚ)/(Nat.nthRoot 3 q.den : ℚ)

theorem read_abscissa {d x y : ℚ} (xp : 0<x) (curve : y^2=x^3+16*d) :
    readAbscissa d y=x := by
  have q : y^2-16*d=x^3 := by linear_combination curve
  dsimp only [readAbscissa]
  rw [q,Rat.num_pow,Rat.den_pow,Int.natAbs_pow,
    Nat.nthRoot_pow (by decide : 3≠0),Nat.nthRoot_pow (by decide : 3≠0)]
  have n : (x.num.natAbs : ℤ)=x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr xp.le)
  have nq : (x.num.natAbs : ℚ)=(x.num : ℚ) := by
    rw [←Int.cast_natCast, n]
  rw [nq,Rat.num_div_den]

/-- Any two distinct rows and two distinct columns of ordinates determine
every rectangle mark, with the original trace sign. -/
theorem row_packets_eq_of_block {d : ℚ} {m n : Model d} {r₀ r₁ c₀ c₁ : I}
    (hr : r₀≠r₁) (hc : c₀≠c₁)
    (e₀₀ : (rowPacket m r₀ c₀).2=(rowPacket n r₀ c₀).2)
    (e₀₁ : (rowPacket m r₀ c₁).2=(rowPacket n r₀ c₁).2)
    (e₁₀ : (rowPacket m r₁ c₀).2=(rowPacket n r₁ c₀).2)
    (e₁₁ : (rowPacket m r₁ c₁).2=(rowPacket n r₁ c₁).2) :
    rowPacket m=rowPacket n := by
  have h₀ := packet_ordinates_eq (row_packet_allowed m r₀) (row_packet_allowed n r₀) hc e₀₀ e₀₁
  have h₁ := packet_ordinates_eq (row_packet_allowed m r₁) (row_packet_allowed n r₁) hc e₁₀ e₁₁
  funext r c
  have hy : (rowPacket m r c).2=(rowPacket n r c).2 := congrFun
    (packet_ordinates_eq (col_packet_allowed m c) (col_packet_allowed n c) hr
      (congrFun h₀ c) (congrFun h₁ c)) r
  have xm := (row_packet_allowed m r).1 c
  have xn := (row_packet_allowed n r).1 c
  exact Prod.ext ((read_abscissa xm.1 xm.2).symm.trans (hy ▸ read_abscissa xn.1 xn.2)) hy

/-- Two ordered row packets determine the primitive roots and the reduction scale. -/
theorem two_packets_injective (d : ℚ) {r₀ r₁ : I} (hr : r₀≠r₁) :
    Function.Injective (fun m : Model d => (rowPacket m r₀,rowPacket m r₁)) := by
  intro m n e
  have h₀ := congrArg Prod.fst e
  have h₁ := congrArg Prod.snd e
  apply row_packets_injective d
  exact row_packets_eq_of_block hr (show (0:I)≠1 by decide)
    (congrArg (fun p : Packet => (p 0).2) h₀) (congrArg (fun p : Packet => (p 1).2) h₀)
    (congrArg (fun p : Packet => (p 0).2) h₁) (congrArg (fun p : Packet => (p 1).2) h₁)

private def completeLine (d u v : ℚ) : I → ℚ := ![u,v,completeOrdinate d u v]

private theorem complete_line {d : ℚ} {p : Packet} (hp : Allowed d p) :
    completeLine d (p 0).2 (p 1).2 = fun i => (p i).2 := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact (packet_ordinate_completion hp
      (show (0:I)≠1 by decide) (show (0:I)≠2 by decide) (show (1:I)≠2 by decide)).2.symm

def initialBlock {d : ℚ} (m : Model d) (r c : Fin 2) : ℚ :=
  (rowPacket m (r.castLE (by decide)) (c.castLE (by decide))).2

/-- Complete the first two rows and then complete each column. -/
def marksFromBlock (d : ℚ) (b : Fin 2 → Fin 2 → ℚ) : I → Packet :=
  fun r c =>
    let y₀ := completeLine d (b 0 0) (b 0 1) c
    let y₁ := completeLine d (b 1 0) (b 1 1) c
    let y := completeLine d y₀ y₁ r
    (readAbscissa d y,y)

theorem marks_from_block {d : ℚ} (m : Model d) :
    marksFromBlock d (initialBlock m)=rowPacket m := by
  funext r c
  have h₀ := congrFun (complete_line (row_packet_allowed m 0)) c
  have h₁ := congrFun (complete_line (row_packet_allowed m 1)) c
  have h₂ := congrFun (complete_line (col_packet_allowed m c)) r
  change completeLine d (rowPacket m 0 c).2 (rowPacket m 1 c).2 r=(rowPacket m r c).2 at h₂
  have y : completeLine d (completeLine d (initialBlock m 0 0) (initialBlock m 0 1) c)
      (completeLine d (initialBlock m 1 0) (initialBlock m 1 1) c) r=(rowPacket m r c).2 := by
    change completeLine d (completeLine d (rowPacket m 0 0).2 (rowPacket m 0 1).2 c)
      (completeLine d (rowPacket m 1 0).2 (rowPacket m 1 1).2 c) r=_
    rw [h₀,h₁,h₂]
  have x := (row_packet_allowed m r).1 c
  dsimp only [marksFromBlock]
  rw [y]
  exact Prod.ext (read_abscissa x.1 x.2) rfl

theorem roots_from_block {d : ℚ} (m : Model d) :
    WholeSquareHeronGlobalMenu.decode (marksFromBlock d (initialBlock m))=m.roots := by
  rw [marks_from_block, WholeSquareHeronGlobalMenu.decode_packets]

theorem finite_transfer_two (d : ℚ) (S : Finset Packet)
    {r₀ r₁ : I} (hr : r₀≠r₁)
    (cover : ∀ p : Packet, Allowed d p → p∈S) :
    Finite (Model d) ∧ Nat.card (Model d)≤S.card^2 := by
  let encode (m : Model d) : ↥S × ↥S :=
    (⟨rowPacket m r₀,cover _ (row_packet_allowed m r₀)⟩,
      ⟨rowPacket m r₁,cover _ (row_packet_allowed m r₁)⟩)
  have injective : Function.Injective encode := fun _ _ e =>
    two_packets_injective d hr (congrArg (fun p : ↥S × ↥S => (p.1.val,p.2.val)) e)
  refine ⟨Finite.of_injective encode injective,?_⟩
  calc
    _ ≤ Nat.card (↥S × ↥S) := Nat.card_le_card_of_injective encode injective
    _ = _ := by rw [Nat.card_prod,Nat.card_eq_finsetCard,pow_two]

theorem finite_transfer_distinct (d : ℚ) (S : Finset Packet)
    {r₀ r₁ : I} (hr : r₀≠r₁)
    (cover : ∀ p : Packet, Allowed d p → p∈S)
    (different : ∀ m : Model d, rowPacket m r₀≠rowPacket m r₁) :
    Finite (Model d) ∧ Nat.card (Model d)≤S.card*(S.card-1) := by
  let encode (m : Model d) : ↥S.offDiag :=
    ⟨(rowPacket m r₀,rowPacket m r₁),Finset.mem_offDiag.mpr
      ⟨cover _ (row_packet_allowed m r₀),cover _ (row_packet_allowed m r₁),different m⟩⟩
  have injective : Function.Injective encode := fun _ _ e =>
    two_packets_injective d hr (congrArg Subtype.val e)
  refine ⟨Finite.of_injective encode injective,?_⟩
  calc
    _ ≤ Nat.card (↥S.offDiag) := Nat.card_le_card_of_injective encode injective
    _ = _ := by rw [Nat.card_eq_finsetCard,Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]

#print axioms packet_ordinate_completion
#print axioms read_abscissa
#print axioms row_packets_eq_of_block
#print axioms two_packets_injective
#print axioms marks_from_block
#print axioms roots_from_block
#print axioms finite_transfer_two
#print axioms finite_transfer_distinct

end OMA.SemiMagicCubes.WholeSquareHeronTwoPackets
