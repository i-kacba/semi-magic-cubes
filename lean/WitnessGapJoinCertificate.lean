import WitnessGapJoinScope
import WitnessGapJoinBlock0
import WitnessGapJoinBlock1
import WitnessGapJoinBlock2
import WitnessGapJoinBlock3
import WitnessGapJoinBlock4
import WitnessGapJoinBlock5
import WitnessGapJoinBlock6
import WitnessGapJoinBlock7
import WitnessGapJoinBlock8
import WitnessGapJoinBlock9
import WitnessGapJoinBlock10
import WitnessGapJoinBlock11
import WitnessGapJoinBlock12
import WitnessGapJoinBlock13
import WitnessGapJoinBlock14
import WitnessGapJoinBlock15

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

def allScans : List (ℕ × Roster) := (List.range 64).map (fun i => scan (1 + 32*i))

def checkpoint : List (ℕ × Roster) := [⟨33,[⟨15,[⟨2,9⟩,⟨15,16⟩]⟩]⟩,
  ⟨37,[⟨33,[⟨2,15⟩,⟨9,16⟩,⟨33,34⟩]⟩,⟨54,[⟨17,24⟩,⟨54,55⟩]⟩,⟨57,[⟨9,22⟩,⟨57,58⟩]⟩,⟨59,[⟨3,22⟩,⟨59,60⟩]⟩]⟩,
  ⟨34,[⟨92,[⟨11,30⟩,⟨92,93⟩]⟩,⟨96,[⟨20,33⟩,⟨96,97⟩]⟩]⟩,
  ⟨33,[⟨120,[⟨42,49⟩,⟨120,121⟩]⟩]⟩,
  ⟨33,[⟨151,[⟨4,41⟩,⟨151,152⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨35,[⟨225,[⟨17,54⟩,⟨24,55⟩,⟨225,226⟩]⟩,⟨239,[⟨87,94⟩,⟨239,240⟩]⟩]⟩,
  ⟨33,[⟨267,[⟨11,60⟩,⟨267,268⟩]⟩]⟩,
  ⟨34,[⟨309,[⟨5,66⟩,⟨309,310⟩]⟩,⟨318,[⟨41,72⟩,⟨318,319⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨414,[⟨33,82⟩,⟨414,415⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨34,[⟨456,[⟨47,90⟩,⟨66,97⟩,⟨456,457⟩]⟩]⟩,
  ⟨33,[⟨492,[⟨11,90⟩,⟨492,493⟩]⟩]⟩,
  ⟨34,[⟨530,[⟨197,204⟩,⟨530,531⟩]⟩,⟨534,[⟨113,132⟩,⟨534,535⟩]⟩]⟩,
  ⟨33,[⟨551,[⟨6,97⟩,⟨551,552⟩]⟩]⟩,
  ⟨34,[⟨590,[⟨36,103⟩,⟨590,591⟩]⟩,⟨605,[⟨45,106⟩,⟨605,606⟩]⟩]⟩,
  ⟨31,[]⟩,
  ⟨33,[⟨666,[⟨53,114⟩,⟨666,667⟩]⟩]⟩,
  ⟨34,[⟨692,[⟨35,114⟩,⟨692,693⟩]⟩,⟨699,[⟨96,133⟩,⟨699,700⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨749,[⟨56,123⟩,⟨749,750⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨35,[⟨833,[⟨105,148⟩,⟨833,834⟩]⟩,⟨852,[⟨186,205⟩,⟨852,853⟩]⟩,⟨858,[⟨78,139⟩,⟨858,859⟩]⟩]⟩,
  ⟨34,[⟨866,[⟨324,331⟩,⟨866,867⟩]⟩,⟨895,[⟨7,134⟩,⟨895,896⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨950,[⟨81,148⟩,⟨950,951⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨34,[⟨1046,[⟨54,151⟩,⟨1046,1047⟩]⟩,⟨1047,[⟨284,297⟩,⟨1047,1048⟩]⟩]⟩,
  ⟨33,[⟨1069,[⟨157,194⟩,⟨1069,1070⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨1251,[⟨35,168⟩,⟨1251,1252⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨1327,[⟨295,314⟩,⟨1327,1328⟩]⟩]⟩,
  ⟨34,[⟨1346,[⟨141,202⟩,⟨1346,1347⟩]⟩,⟨1359,[⟨8,177⟩,⟨1359,1360⟩]⟩]⟩,
  ⟨33,[⟨1408,[⟨127,200⟩,⟨1408,1409⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨34,[⟨1457,[⟨89,192⟩,⟨1457,1458⟩]⟩,⟨1461,[⟨144,211⟩,⟨1461,1462⟩]⟩]⟩,
  ⟨34,[⟨1476,[⟨224,261⟩,⟨1476,1477⟩]⟩,⟨1486,[⟨25,188⟩,⟨1486,1487⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨1705,[⟨25,206⟩,⟨1705,1706⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨35,[⟨1766,[⟨120,223⟩,⟨1766,1767⟩]⟩,⟨1772,[⟨62,213⟩,⟨1772,1773⟩]⟩,⟨1773,[⟨170,243⟩,⟨1773,1774⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨1851,[⟨507,520⟩,⟨1851,1852⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨1919,[⟨722,729⟩,⟨1919,1920⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨1961,[⟨9,226⟩,⟨1961,1962⟩]⟩]⟩,
  ⟨32,[]⟩,
  ⟨33,[⟨2022,[⟨38,231⟩,⟨2022,2023⟩]⟩]⟩]

def catalog : Roster := checkpoint.flatMap Prod.snd

theorem scans_exact : allScans=checkpoint := by
  change [scan 1,scan 33,scan 65,scan 97,scan 129,scan 161,scan 193,scan 225,scan 257,scan 289,scan 321,scan 353,scan 385,scan 417,scan 449,scan 481,scan 513,scan 545,scan 577,scan 609,scan 641,scan 673,scan 705,scan 737,scan 769,scan 801,scan 833,scan 865,scan 897,scan 929,scan 961,scan 993,scan 1025,scan 1057,scan 1089,scan 1121,scan 1153,scan 1185,scan 1217,scan 1249,scan 1281,scan 1313,scan 1345,scan 1377,scan 1409,scan 1441,scan 1473,scan 1505,scan 1537,scan 1569,scan 1601,scan 1633,scan 1665,scan 1697,scan 1729,scan 1761,scan 1793,scan 1825,scan 1857,scan 1889,scan 1921,scan 1953,scan 1985,scan 2017] = checkpoint
  rw [shard0,shard1,shard2,shard3,shard4,shard5,shard6,shard7,
    shard8,shard9,shard10,shard11,shard12,shard13,shard14,shard15,
    shard16,shard17,shard18,shard19,shard20,shard21,shard22,shard23,
    shard24,shard25,shard26,shard27,shard28,shard29,shard30,shard31,
    shard32,shard33,shard34,shard35,shard36,shard37,shard38,shard39,
    shard40,shard41,shard42,shard43,shard44,shard45,shard46,shard47,
    shard48,shard49,shard50,shard51,shard52,shard53,shard54,shard55,
    shard56,shard57,shard58,shard59,shard60,shard61,shard62,shard63]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem catalog_counts : (checkpoint.map Prod.fst).sum=2102 ∧ catalog.length=52 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem triple_rosters : triples catalog = [[(2,15),(9,16),(33,34)],[(17,54),(24,55),(225,226)],[(47,90),(66,97),(456,457)]] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem joins_checked : JoinCheck catalog := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.scans_exact
#print axioms OMA.WitnessGapJoin.catalog_counts
#print axioms OMA.WitnessGapJoin.triple_rosters
#print axioms OMA.WitnessGapJoin.joins_checked
