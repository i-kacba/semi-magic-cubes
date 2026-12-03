import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem grid49297Part0_1 : every (fun i => D49297.grid (0+i)) 1=true :=
  block_extend (fun i => D49297.grid (0+i)) 0 1 (by rfl) (by decide +kernel)

private theorem grid49297Part0_2 : every (fun i => D49297.grid (0+i)) 2=true :=
  block_extend (fun i => D49297.grid (0+i)) 1 1 grid49297Part0_1 (by decide +kernel)

private theorem grid49297Part0_3 : every (fun i => D49297.grid (0+i)) 3=true :=
  block_extend (fun i => D49297.grid (0+i)) 2 1 grid49297Part0_2 (by decide +kernel)

private theorem grid49297Part0_4 : every (fun i => D49297.grid (0+i)) 4=true :=
  block_extend (fun i => D49297.grid (0+i)) 3 1 grid49297Part0_3 (by decide +kernel)

private theorem grid49297Part0_5 : every (fun i => D49297.grid (0+i)) 5=true :=
  block_extend (fun i => D49297.grid (0+i)) 4 1 grid49297Part0_4 (by decide +kernel)

private theorem grid49297Part0_6 : every (fun i => D49297.grid (0+i)) 6=true :=
  block_extend (fun i => D49297.grid (0+i)) 5 1 grid49297Part0_5 (by decide +kernel)

private theorem grid49297Part0_7 : every (fun i => D49297.grid (0+i)) 7=true :=
  block_extend (fun i => D49297.grid (0+i)) 6 1 grid49297Part0_6 (by decide +kernel)

theorem grid49297Part0 : every (fun i => D49297.grid (0+i)) 8=true :=
  block_extend (fun i => D49297.grid (0+i)) 7 1 grid49297Part0_7 (by decide +kernel)

#print axioms grid49297Part0


end OMA.SemiMagicCubes.Scale133Local.High
