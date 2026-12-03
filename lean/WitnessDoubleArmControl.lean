import WitnessDoubleArmCertified

/-! A noncube missed by all nine residue tests after moving both arms. -/

namespace OMA.WitnessDoubleArm.Control

open OMA.WitnessCubeClassJoin (Point)
open OMA.WitnessReverseHole (Strip strips)

def source : Strip :=
  ⟨(74,333,11891219211/118599407),(555,592,65899934174/118599407),(291,394),
    (291:ℚ)^3+(11891219211/118599407:ℚ)^3-(74:ℚ)^3⟩

def sample : Chart := makeChart source 0

def P : Point := (16135177189105315842233723583104825486025663166/183397161439028339574427235850494625429232969,7845477040526480630093561614236945561394942419/183397161439028339574427235850494625429232969)
def Q : Point := (2726373469931459/4792526071542,1142698981607531/4792526071542)

theorem source_in_R47 : source ∈ strips := by decide +kernel

theorem in_scope : sample ∈ charts ∧ (P,Q) ∈ trials sample := by
  constructor
  · exact chart_scope.mpr ⟨by decide +kernel,source,source_in_R47,0,by decide,rfl⟩
  · decide +kernel

theorem sample_eight :
    (eight sample P Q).Nodup ∧ (eight sample P Q).all (fun x => decide (0 < x)) = true ∧
    0 < ninth sample P Q := by decide +kernel

theorem exact_ninth : ninth sample P Q = 107541082558993686241497771195930582130756163013192648232853659454308474847841203638686896049241350015453876477454245308036288303654275387442167514729060450265143026707671843/8129720137929999789712340466563049735857742457852056178204355568255240248881124219882592847823935180488889897541762143951594917684791282768470842662124219994543499352 := by
  decide +kernel

def cubeMod (p : ℕ) (n : ℚ) (z : ℕ) : Prop :=
  n.den % p ≠ 0 ∧ n.num % (p:ℤ) = ((z:ℤ)^3*(n.den:ℤ)) % (p:ℤ)

theorem sample_sieve_primes :
    cubeMod 31 (ninth sample P Q) 12 ∧
    cubeMod 61 (ninth sample P Q) 16 ∧
    cubeMod 73 (ninth sample P Q) 21 ∧
    cubeMod 97 (ninth sample P Q) 30 ∧
    cubeMod 7 (ninth sample P Q) 1 ∧
    cubeMod 13 (ninth sample P Q) 4 ∧
    cubeMod 19 (ninth sample P Q) 2 ∧
    cubeMod 37 (ninth sample P Q) 0 ∧
    cubeMod 43 (ninth sample P Q) 10 ∧
    cubeMod (37^4) (ninth sample P Q) (37^4-37) := by
  unfold cubeMod
  decide +kernel

theorem sample_noncube : ¬ ∃ z : ℚ, z^3 = ninth sample P Q := by
  obtain ⟨hp,hq,he⟩ := trials_exact.mp in_scope.2
  exact no_completion in_scope.1 hp hq he

theorem sample_sums :
    (∀ i, ∑ j, squareValues sample P Q i j = sumValue sample P Q) ∧
    (∀ j, ∑ i, squareValues sample P Q i j = sumValue sample P Q) :=
  six_sums (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.WitnessDoubleArm.Control

#print axioms OMA.WitnessDoubleArm.Control.source_in_R47
#print axioms OMA.WitnessDoubleArm.Control.in_scope
#print axioms OMA.WitnessDoubleArm.Control.sample_eight
#print axioms OMA.WitnessDoubleArm.Control.exact_ninth
#print axioms OMA.WitnessDoubleArm.Control.sample_sieve_primes
#print axioms OMA.WitnessDoubleArm.Control.sample_noncube
#print axioms OMA.WitnessDoubleArm.Control.sample_sums
