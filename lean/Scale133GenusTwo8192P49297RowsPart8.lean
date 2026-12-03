import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows49297Part8_32 : every (fun i => D49297.rowTest (49152+i)) 32=true :=
  block_extend (fun i => D49297.rowTest (49152+i)) 0 32 (by rfl) (by decide +kernel)

private theorem rows49297Part8_64 : every (fun i => D49297.rowTest (49152+i)) 64=true :=
  block_extend (fun i => D49297.rowTest (49152+i)) 32 32 rows49297Part8_32 (by decide +kernel)

private theorem rows49297Part8_96 : every (fun i => D49297.rowTest (49152+i)) 96=true :=
  block_extend (fun i => D49297.rowTest (49152+i)) 64 32 rows49297Part8_64 (by decide +kernel)

private theorem rows49297Part8_128 : every (fun i => D49297.rowTest (49152+i)) 128=true :=
  block_extend (fun i => D49297.rowTest (49152+i)) 96 32 rows49297Part8_96 (by decide +kernel)

theorem rows49297Part8 : every (fun i => D49297.rowTest (49152+i)) 145=true :=
  block_extend (fun i => D49297.rowTest (49152+i)) 128 17 rows49297Part8_128 (by decide +kernel)

#print axioms rows49297Part8


end OMA.SemiMagicCubes.Scale133Local.High
