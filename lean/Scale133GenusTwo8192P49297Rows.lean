import Scale133GenusTwo8192P49297RowsPart0
import Scale133GenusTwo8192P49297RowsPart1
import Scale133GenusTwo8192P49297RowsPart2
import Scale133GenusTwo8192P49297RowsPart3
import Scale133GenusTwo8192P49297RowsPart4
import Scale133GenusTwo8192P49297RowsPart5
import Scale133GenusTwo8192P49297RowsPart6
import Scale133GenusTwo8192P49297RowsPart7
import Scale133GenusTwo8192P49297RowsPart8

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows49297Through6144 : every (D49297.rowTest) 6144=true :=
  block_extend (D49297.rowTest) 0 6144 (by rfl) rows49297Part0

private theorem rows49297Through12288 : every (D49297.rowTest) 12288=true :=
  block_extend (D49297.rowTest) 6144 6144 rows49297Through6144 rows49297Part1

private theorem rows49297Through18432 : every (D49297.rowTest) 18432=true :=
  block_extend (D49297.rowTest) 12288 6144 rows49297Through12288 rows49297Part2

private theorem rows49297Through24576 : every (D49297.rowTest) 24576=true :=
  block_extend (D49297.rowTest) 18432 6144 rows49297Through18432 rows49297Part3

private theorem rows49297Through30720 : every (D49297.rowTest) 30720=true :=
  block_extend (D49297.rowTest) 24576 6144 rows49297Through24576 rows49297Part4

private theorem rows49297Through36864 : every (D49297.rowTest) 36864=true :=
  block_extend (D49297.rowTest) 30720 6144 rows49297Through30720 rows49297Part5

private theorem rows49297Through43008 : every (D49297.rowTest) 43008=true :=
  block_extend (D49297.rowTest) 36864 6144 rows49297Through36864 rows49297Part6

private theorem rows49297Through49152 : every (D49297.rowTest) 49152=true :=
  block_extend (D49297.rowTest) 43008 6144 rows49297Through43008 rows49297Part7

theorem rows49297 : every (D49297.rowTest) 49297=true :=
  block_extend (D49297.rowTest) 49152 145 rows49297Through49152 rows49297Part8

#print axioms rows49297


end OMA.SemiMagicCubes.Scale133Local.High
