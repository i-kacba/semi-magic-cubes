import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows16927Part13_32 : every (fun i => D16927.rowTest (16640+i)) 32=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 0 32 (by rfl) (by decide +kernel)

private theorem rows16927Part13_64 : every (fun i => D16927.rowTest (16640+i)) 64=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 32 32 rows16927Part13_32 (by decide +kernel)

private theorem rows16927Part13_96 : every (fun i => D16927.rowTest (16640+i)) 96=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 64 32 rows16927Part13_64 (by decide +kernel)

private theorem rows16927Part13_128 : every (fun i => D16927.rowTest (16640+i)) 128=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 96 32 rows16927Part13_96 (by decide +kernel)

private theorem rows16927Part13_160 : every (fun i => D16927.rowTest (16640+i)) 160=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 128 32 rows16927Part13_128 (by decide +kernel)

private theorem rows16927Part13_192 : every (fun i => D16927.rowTest (16640+i)) 192=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 160 32 rows16927Part13_160 (by decide +kernel)

private theorem rows16927Part13_224 : every (fun i => D16927.rowTest (16640+i)) 224=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 192 32 rows16927Part13_192 (by decide +kernel)

private theorem rows16927Part13_256 : every (fun i => D16927.rowTest (16640+i)) 256=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 224 32 rows16927Part13_224 (by decide +kernel)

theorem rows16927Part13 : every (fun i => D16927.rowTest (16640+i)) 287=true :=
  block_extend (fun i => D16927.rowTest (16640+i)) 256 31 rows16927Part13_256 (by decide +kernel)

#print axioms rows16927Part13


end OMA.SemiMagicCubes.Scale133Local.High
