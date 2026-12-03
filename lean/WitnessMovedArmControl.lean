import WitnessMovedArmCertified

/-! Two counterexamples about preserving local cubeness when moving the R50 hole. -/

namespace OMA.WitnessMovedArm.Control

open OMA.WitnessCubeClassJoin (Point)
open OMA.WitnessReverseHole (atCol)
open OMA.WitnessDoubleArm.Control (cubeMod sample P Q)
open OMA.WitnessSearch (IsResidue cast_eq_of_isResidue)

def badLane : Lane := lane false (0,2,1)
def badPoint : Point := (80337652120525569992699046013/298587979903327338929350932,55228141735805374726935996037/298587979903327338929350932)
def goodLane : Lane := lane true (1,2,0)
def goodPoint : Point := (71362746884702203996836603777392075488529071293893958616193376419738032540640650136066958129812221665321476266157816353147449273615747341773101781518960512596575923702363044259635055786360335549290885543858300798228063787643302/39998440200444554386377190505823846069965321363924975337912118239119461791522133693855392182049568924198317514338649986324705626638615252661225014237530869262205057089392371933833192092482488619524152379198270154326044704359,70639723443434013988852379489546077669772721387667111171540957750660490118378543111368998069788684602132043895096399078245397976193638874021636260998407048397460195644060555732932818874472150792144898784968297133815812214808058/39998440200444554386377190505823846069965321363924975337912118239119461791522133693855392182049568924198317514338649986324705626638615252661225014237530869262205057089392371933833192092482488619524152379198270154326044704359)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tested_examples :
    (badLane ∈ lanes ∧ badPoint ∈ points badLane) ∧
    (goodLane ∈ lanes ∧ goodPoint ∈ points goodLane) :=
  ⟨⟨lane_covered false (i:=0) (k:=1) (by decide) (by decide) (by decide),
      List.mem_append.mpr (Or.inl (show badPoint ∈ firstStage badLane from by decide +kernel))⟩,
    ⟨lane_covered true (i:=1) (k:=0) (by decide) (by decide) (by decide),
      List.mem_append.mpr (Or.inr (show goodPoint ∈ secondStage goodLane from by decide +kernel))⟩⟩

def goodEight (l : Lane) (p : Point) : Prop :=
  (eight l p).Nodup ∧ (eight l p).all (fun r => decide (0 < r)) = true ∧
    0 < ninth l p ∧ l.hole ≠ 2

theorem both_eight : goodEight badLane badPoint ∧ goodEight goodLane goodPoint := by
  unfold goodEight
  decide +kernel

theorem ninth_values : ninth badLane badPoint = 307779872972140938906575950366574682809978278062172636864611704392599779409954815812131968811185205788212029011/44408337443771614812275789177813697263049152375473625879500631781727991813971516574916124005988170028224 ∧
    ninth goodLane goodPoint = 352511059729328698707409875609458979077835507432979541191916452092113540289640145823951869927555478188059973728932763583100536490755095809124660299512385714624452903971252852369960209699382370535959514231926554079165649830526257939922688013221063828563745013434819305048054128481141931048309114218010191045521794225024322477017228848830518671940970506993267067591778565899992191660335471656858302892475919016381109178107351657760515147274563232355862681685992401794257962534656464161136410269650645950517811791904572589817277922399699625327656826043416095010119316341406175078452693593719566147439088906845389879936927358842658576956078292467325998485741481754724185078440217045979/63992513254087024482028158373042515288227113839620110335157811362194451048578602661424429793612342866984932679614828284945735488836876092693144009913247797917113119497389040071941233223948241116200922877209436296096368388569152558280590269046273413741918890664069622194623203650021174003264709730127792605854115366210863133111123886293351835162418447875105223329742686474413315032959027729261901548528377982706590710526836060898988130994963984660936842186536837805082812372180392355836288471569994220688773518892703236659857346033714615048284368406939422909185226898672203234947907419225414615201407079514026860164743658293423794403516305340717685654463873254648966940279 := by
  decide +kernel

def originalValues (l : Lane) (p : Point) : Fin 3 → Fin 3 → ℚ :=
  ![(fun j => (atCol l.first j)^3),(fun j => (atCol l.second j)^3),
    (fun j => if j=l.lo then p.2^3 else if j=l.hi then p.1^3 else ninth l p)]

def squareValues (l : Lane) (p : Point) : Fin 3 → Fin 3 → ℚ :=
  let g := originalValues l p
  ![![g 1 2,g 0 1,g 2 0],![g 0 0,g 2 2,g 1 1],![g 2 1,g 1 0,g 0 2]]

def equalSums (g : Fin 3 → Fin 3 → ℚ) : Prop :=
  (∀ i, ∑ j, g i j = (∑ j, g 0 j)) ∧ (∀ j, ∑ i, g i j = (∑ j, g 0 j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem both_sums : equalSums (squareValues badLane badPoint) ∧
    equalSums (squareValues goodLane goodPoint) := by
  unfold equalSums
  constructor <;> (constructor <;> intro i <;> fin_cases i <;> decide +kernel)

local instance : Fact (Nat.Prime 61) := ⟨by decide⟩

theorem local_mismatch :
    cubeMod 61 (OMA.WitnessDoubleArm.ninth sample P Q) 16 ∧
      ∀ z : ZMod 61, z^3 ≠ (ninth badLane badPoint : ZMod 61) := by
  have res : IsResidue 61 (ninth badLane badPoint) 55 := by
    unfold IsResidue
    decide +kernel
  refine ⟨by unfold cubeMod; decide +kernel,?_⟩
  rw [cast_eq_of_isResidue res]
  decide +kernel

theorem all_local :
    cubeMod 31 (ninth goodLane goodPoint) 3 ∧
    cubeMod 61 (ninth goodLane goodPoint) 36 ∧
    cubeMod 73 (ninth goodLane goodPoint) 11 ∧
    cubeMod 97 (ninth goodLane goodPoint) 52 ∧
    cubeMod 7 (ninth goodLane goodPoint * (7:ℚ)^3) 3 ∧
    cubeMod 13 (ninth goodLane goodPoint) 2 ∧
    cubeMod 19 (ninth goodLane goodPoint) 10 ∧
    cubeMod 37 (ninth goodLane goodPoint / (37:ℚ)^3) 17 ∧
    cubeMod 43 (ninth goodLane goodPoint) 10 := by
  unfold cubeMod
  decide +kernel

theorem both_noncube :
    (¬ ∃ z : ℚ, z^3=ninth badLane badPoint) ∧
      (¬ ∃ z : ℚ, z^3=ninth goodLane goodPoint) :=
  ⟨no_lift tested_examples.1.1 tested_examples.1.2 (by decide +kernel),
    no_lift tested_examples.2.1 tested_examples.2.2 (by decide +kernel)⟩

end OMA.WitnessMovedArm.Control

#print axioms OMA.WitnessMovedArm.Control.tested_examples
#print axioms OMA.WitnessMovedArm.Control.both_eight
#print axioms OMA.WitnessMovedArm.Control.ninth_values
#print axioms OMA.WitnessMovedArm.Control.both_sums
#print axioms OMA.WitnessMovedArm.Control.local_mismatch
#print axioms OMA.WitnessMovedArm.Control.all_local
#print axioms OMA.WitnessMovedArm.Control.both_noncube
