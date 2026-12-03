import Scale133GenusTwo8192P49297CoverPart0
import Scale133GenusTwo8192P49297CoverPart1
import Scale133GenusTwo8192P49297CoverPart2
import Scale133GenusTwo8192P49297CoverPart3
import Scale133GenusTwo8192P49297CoverPart4
import Scale133GenusTwo8192P49297CoverPart5
import Scale133GenusTwo8192P49297CoverPart6

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cover49297Through8192 : every (D49297.tileCover) 8192=true :=
  block_extend (D49297.tileCover) 0 8192 (by rfl) cover49297Part0

private theorem cover49297Through16384 : every (D49297.tileCover) 16384=true :=
  block_extend (D49297.tileCover) 8192 8192 cover49297Through8192 cover49297Part1

private theorem cover49297Through24576 : every (D49297.tileCover) 24576=true :=
  block_extend (D49297.tileCover) 16384 8192 cover49297Through16384 cover49297Part2

private theorem cover49297Through32768 : every (D49297.tileCover) 32768=true :=
  block_extend (D49297.tileCover) 24576 8192 cover49297Through24576 cover49297Part3

private theorem cover49297Through40960 : every (D49297.tileCover) 40960=true :=
  block_extend (D49297.tileCover) 32768 8192 cover49297Through32768 cover49297Part4

private theorem cover49297Through49152 : every (D49297.tileCover) 49152=true :=
  block_extend (D49297.tileCover) 40960 8192 cover49297Through40960 cover49297Part5

theorem cover49297 : every (D49297.tileCover) 49297=true :=
  block_extend (D49297.tileCover) 49152 145 cover49297Through49152 cover49297Part6

#print axioms cover49297


end OMA.SemiMagicCubes.Scale133Local.High
