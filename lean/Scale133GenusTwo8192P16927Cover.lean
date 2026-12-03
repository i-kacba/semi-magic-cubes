import Scale133GenusTwo8192P16927CoverPart0
import Scale133GenusTwo8192P16927CoverPart1
import Scale133GenusTwo8192P16927CoverPart2
import Scale133GenusTwo8192P16927CoverPart3
import Scale133GenusTwo8192P16927CoverPart4
import Scale133GenusTwo8192P16927CoverPart5
import Scale133GenusTwo8192P16927CoverPart6
import Scale133GenusTwo8192P16927CoverPart7
import Scale133GenusTwo8192P16927CoverPart8
import Scale133GenusTwo8192P16927CoverPart9
import Scale133GenusTwo8192P16927CoverPart10
import Scale133GenusTwo8192P16927CoverPart11

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cover16927Through1536 : every (D16927.tileCover) 1536=true :=
  block_extend (D16927.tileCover) 0 1536 (by rfl) cover16927Part0

private theorem cover16927Through3072 : every (D16927.tileCover) 3072=true :=
  block_extend (D16927.tileCover) 1536 1536 cover16927Through1536 cover16927Part1

private theorem cover16927Through4608 : every (D16927.tileCover) 4608=true :=
  block_extend (D16927.tileCover) 3072 1536 cover16927Through3072 cover16927Part2

private theorem cover16927Through6144 : every (D16927.tileCover) 6144=true :=
  block_extend (D16927.tileCover) 4608 1536 cover16927Through4608 cover16927Part3

private theorem cover16927Through7680 : every (D16927.tileCover) 7680=true :=
  block_extend (D16927.tileCover) 6144 1536 cover16927Through6144 cover16927Part4

private theorem cover16927Through9216 : every (D16927.tileCover) 9216=true :=
  block_extend (D16927.tileCover) 7680 1536 cover16927Through7680 cover16927Part5

private theorem cover16927Through10752 : every (D16927.tileCover) 10752=true :=
  block_extend (D16927.tileCover) 9216 1536 cover16927Through9216 cover16927Part6

private theorem cover16927Through12288 : every (D16927.tileCover) 12288=true :=
  block_extend (D16927.tileCover) 10752 1536 cover16927Through10752 cover16927Part7

private theorem cover16927Through13824 : every (D16927.tileCover) 13824=true :=
  block_extend (D16927.tileCover) 12288 1536 cover16927Through12288 cover16927Part8

private theorem cover16927Through15360 : every (D16927.tileCover) 15360=true :=
  block_extend (D16927.tileCover) 13824 1536 cover16927Through13824 cover16927Part9

private theorem cover16927Through16896 : every (D16927.tileCover) 16896=true :=
  block_extend (D16927.tileCover) 15360 1536 cover16927Through15360 cover16927Part10

theorem cover16927 : every (D16927.tileCover) 16927=true :=
  block_extend (D16927.tileCover) 16896 31 cover16927Through16896 cover16927Part11

#print axioms cover16927


end OMA.SemiMagicCubes.Scale133Local.High
