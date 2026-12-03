import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cover49297Part6_32 : every (fun i => D49297.tileCover (49152+i)) 32=true :=
  block_extend (fun i => D49297.tileCover (49152+i)) 0 32 (by rfl) (by decide +kernel)

private theorem cover49297Part6_64 : every (fun i => D49297.tileCover (49152+i)) 64=true :=
  block_extend (fun i => D49297.tileCover (49152+i)) 32 32 cover49297Part6_32 (by decide +kernel)

private theorem cover49297Part6_96 : every (fun i => D49297.tileCover (49152+i)) 96=true :=
  block_extend (fun i => D49297.tileCover (49152+i)) 64 32 cover49297Part6_64 (by decide +kernel)

private theorem cover49297Part6_128 : every (fun i => D49297.tileCover (49152+i)) 128=true :=
  block_extend (fun i => D49297.tileCover (49152+i)) 96 32 cover49297Part6_96 (by decide +kernel)

theorem cover49297Part6 : every (fun i => D49297.tileCover (49152+i)) 145=true :=
  block_extend (fun i => D49297.tileCover (49152+i)) 128 17 cover49297Part6_128 (by decide +kernel)

#print axioms cover49297Part6


end OMA.SemiMagicCubes.Scale133Local.High
