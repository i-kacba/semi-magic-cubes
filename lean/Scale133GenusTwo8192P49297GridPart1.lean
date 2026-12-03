import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem grid49297Part1_1 : every (fun i => D49297.grid (8+i)) 1=true :=
  block_extend (fun i => D49297.grid (8+i)) 0 1 (by rfl) (by decide +kernel)

private theorem grid49297Part1_2 : every (fun i => D49297.grid (8+i)) 2=true :=
  block_extend (fun i => D49297.grid (8+i)) 1 1 grid49297Part1_1 (by decide +kernel)

private theorem grid49297Part1_3 : every (fun i => D49297.grid (8+i)) 3=true :=
  block_extend (fun i => D49297.grid (8+i)) 2 1 grid49297Part1_2 (by decide +kernel)

private theorem grid49297Part1_4 : every (fun i => D49297.grid (8+i)) 4=true :=
  block_extend (fun i => D49297.grid (8+i)) 3 1 grid49297Part1_3 (by decide +kernel)

private theorem grid49297Part1_5 : every (fun i => D49297.grid (8+i)) 5=true :=
  block_extend (fun i => D49297.grid (8+i)) 4 1 grid49297Part1_4 (by decide +kernel)

private theorem grid49297Part1_6 : every (fun i => D49297.grid (8+i)) 6=true :=
  block_extend (fun i => D49297.grid (8+i)) 5 1 grid49297Part1_5 (by decide +kernel)

private theorem grid49297Part1_7 : every (fun i => D49297.grid (8+i)) 7=true :=
  block_extend (fun i => D49297.grid (8+i)) 6 1 grid49297Part1_6 (by decide +kernel)

theorem grid49297Part1 : every (fun i => D49297.grid (8+i)) 8=true :=
  block_extend (fun i => D49297.grid (8+i)) 7 1 grid49297Part1_7 (by decide +kernel)

#print axioms grid49297Part1


end OMA.SemiMagicCubes.Scale133Local.High
