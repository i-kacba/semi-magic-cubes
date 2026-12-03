import WholeSquareRarityCalibrationCertificates

/-! The exact four cumulative counts for the frozen bounded census. -/

namespace OMA.WholeSquareRarityCalibration

private def roster : List Core := [
  ⟨1,9,10,12⟩,  ⟨2,9,15,16⟩,  ⟨2,18,20,24⟩,  ⟨10,19,24,27⟩,  ⟨4,18,30,32⟩,
  ⟨2,15,33,34⟩,  ⟨9,16,33,34⟩,  ⟨3,27,30,36⟩,  ⟨17,26,36,39⟩,  ⟨12,31,33,40⟩,
  ⟨4,36,40,48⟩,  ⟨6,27,45,48⟩,  ⟨12,38,43,51⟩,  ⟨8,29,50,53⟩,  ⟨20,38,48,54⟩,
  ⟨17,24,54,55⟩,  ⟨9,22,57,58⟩,  ⟨3,22,59,60⟩,  ⟨5,45,50,60⟩,  ⟨8,36,60,64⟩,
  ⟨4,30,66,68⟩,  ⟨18,32,66,68⟩,  ⟨30,51,58,67⟩,  ⟨6,54,60,72⟩,  ⟨42,56,61,69⟩,
  ⟨5,48,69,76⟩,  ⟨17,38,73,76⟩,  ⟨10,45,75,80⟩,  ⟨34,52,72,78⟩,  ⟨15,54,71,80⟩,
  ⟨24,62,66,80⟩,  ⟨30,57,72,81⟩,  ⟨7,63,70,84⟩,  ⟨51,64,75,82⟩,  ⟨2,41,86,89⟩,
  ⟨11,30,92,93⟩,  ⟨23,63,84,94⟩,  ⟨8,72,80,96⟩,  ⟨12,54,90,96⟩,  ⟨20,33,96,97⟩,
  ⟨24,63,89,98⟩,  ⟨35,59,92,98⟩,  ⟨29,60,92,99⟩,  ⟨50,59,93,96⟩,  ⟨47,66,90,97⟩,
  ⟨6,45,99,102⟩,  ⟨23,60,95,102⟩,  ⟨24,76,86,102⟩,  ⟨27,48,99,102⟩,  ⟨1,64,94,103⟩,
  ⟨16,58,100,106⟩,  ⟨9,81,90,108⟩,  ⟨40,76,96,108⟩,  ⟨4,67,101,110⟩,  ⟨34,48,108,110⟩,
  ⟨14,63,105,112⟩,  ⟨62,90,93,109⟩,  ⟨18,44,114,116⟩,  ⟨55,92,94,113⟩,  ⟨6,44,118,120⟩,
  ⟨10,90,100,120⟩,  ⟨51,78,108,117⟩,  ⟨36,93,99,120⟩,  ⟨42,49,120,121⟩,  ⟨2,95,106,127⟩,
  ⟨16,72,120,128⟩,  ⟨11,99,110,132⟩,  ⟨23,95,116,134⟩,  ⟨8,60,132,136⟩,  ⟨36,64,132,136⟩,
  ⟨50,95,120,135⟩,  ⟨60,102,116,134⟩,  ⟨18,94,123,139⟩,  ⟨10,103,121,142⟩,  ⟨12,108,120,144⟩,
  ⟨18,81,135,144⟩,  ⟨84,112,122,138⟩,  ⟨76,85,138,141⟩,  ⟨1,73,144,150⟩,  ⟨2,83,141,150⟩,
  ⟨4,41,151,152⟩,  ⟨10,96,138,152⟩,  ⟨34,76,146,152⟩,  ⟨18,121,122,153⟩,  ⟨36,114,129,153⟩,
  ⟨13,117,130,156⟩,  ⟨26,123,125,156⟩,  ⟨24,87,150,159⟩,  ⟨20,90,150,160⟩,  ⟨68,104,144,156⟩,
  ⟨30,108,142,160⟩,  ⟨10,84,153,161⟩,  ⟨48,124,132,160⟩,  ⟨23,121,137,163⟩,  ⟨60,114,144,162⟩,
  ⟨24,86,157,165⟩,  ⟨27,100,152,165⟩,  ⟨32,129,135,166⟩,  ⟨51,72,162,165⟩,  ⟨25,64,164,167⟩,
  ⟨14,126,140,168⟩,  ⟨10,75,165,170⟩,  ⟨76,102,157,165⟩,  ⟨45,80,165,170⟩,  ⟨36,93,163,172⟩,
  ⟨27,66,171,174⟩,  ⟨37,136,141,174⟩,  ⟨71,135,144,172⟩,  ⟨22,99,165,176⟩,  ⟨102,128,150,164⟩,
  ⟨4,82,172,178⟩,  ⟨51,115,162,178⟩,  ⟨40,107,166,179⟩,  ⟨9,66,177,180⟩,  ⟨15,135,150,180⟩,
  ⟨72,115,165,178⟩,  ⟨57,113,166,180⟩,  ⟨99,120,163,172⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem roster_exact : cores 180 = roster := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certificate_roster : certificates.map CoreCertificate.core = roster := by decide +kernel

def cumulativeProfile (B : ℕ) (primitive : Bool) : List ℕ :=
  flags.map fun (a,b) => cumulative 180 B primitive a b

theorem tally_exact (B : ℕ) :
    tally B certificates = cumulativeProfile B false ++ cumulativeProfile B true := by
  have h (p a b : Bool) :
      (certificates.map fun c => sparseCount B c p a b) =
        certificates.map (fun c => pairCount B c.core p a b) := by
    apply List.map_congr_left
    intro c hc
    exact sparse_count_exact B (List.all_eq_true.mp certificates_checked c hc) p a b
  simp [tally, cumulativeProfile, cumulative, roster_exact, ← certificate_roster,
    List.map_map, Function.comp_def, h]

private theorem total_profiles {B : ℕ} {a b c d e f g h : ℕ}
    (hn : tally B certificates = [a,b,c,d,e,f,g,h]) :
    cumulativeProfile B false = [a,b,c,d] ∧ cumulativeProfile B true = [e,f,g,h] := by
  have ht := (tally_exact B).symm.trans hn
  constructor
  · simpa [cumulativeProfile,flags] using congrArg (List.take 4) ht
  · simpa [cumulativeProfile,flags] using congrArg (List.drop 4) ht

theorem totals100 : cumulativeProfile 100 false = [342641,350,186,0] ∧
    cumulativeProfile 100 true = [318181,274,143,0] := total_profiles checkedTally100

theorem totals250 : cumulativeProfile 250 false = [6724749,4168,3616,0] ∧
    cumulativeProfile 250 true = [6123017,3482,3071,0] := total_profiles checkedTally250

theorem totals500 : cumulativeProfile 500 false = [28709438,8830,11826,0] ∧
    cumulativeProfile 500 true = [26074022,7356,9475,0] := total_profiles checkedTally500

theorem totals700 : cumulativeProfile 700 false = [56815720,13145,20094,2] ∧
    cumulativeProfile 700 true = [51560141,11053,16315,2] := total_profiles checkedTally700

#print axioms core_scope
#print axioms core_no_duplicates
#print axioms cube_in_exact
#print axioms pair_scope
#print axioms pair_count_exact
#print axioms cumulative_exact
#print axioms band_exact
#print axioms certified_difference
#print axioms sparse_count_exact
#print axioms certificates_checked
#print axioms roster_exact
#print axioms certificate_roster
#print axioms tally_exact
#print axioms totals100
#print axioms totals250
#print axioms totals500
#print axioms totals700

end OMA.WholeSquareRarityCalibration
