import Scale133GenusTwo8192Rows

namespace OMA.SemiMagicCubes.Scale133Local.High

theorem block_extend (f : ℕ → Bool) (n m : ℕ) (s : every f n=true)
    (t : every (fun i => f (n+i)) m=true) : every f (n+m)=true := by
  induction m with
  | zero => exact s
  | succ m ih =>
    obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp t
    exact Bool.and_eq_true_iff.mpr ⟨h,ih r⟩

#print axioms block_extend

end OMA.SemiMagicCubes.Scale133Local.High
