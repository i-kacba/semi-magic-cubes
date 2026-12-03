import Scale133GenusTwo8192Saturation

namespace OMA.SemiMagicCubes.Scale133Local.High.Place

variable {p : ℕ} [Fact p.Prime] {D : Place p}

/-- Simultaneous representations at the two places at any specified level. -/
def RepAt (D : Place p) (m a b c w i j : ℕ) :=
  ∀ t ∈ [D.tau₁,D.tau₂], ∃ R A B Q : (curve D.k).Point,
    raw R=project D.k t (rowMark (a:ZMod p) b c w) ∧
    raw A=project D.k t knownA ∧ raw B=project D.k t knownB ∧ R=i • A+j • B+m • Q

private theorem truncate {X : Type*} [AddCommGroup X] (n N : ℕ) {T : X} (kill : N • T=0) :
    n • T=(n%N) • T := by
  conv_lhs => rw [←Nat.mod_add_div n N,add_nsmul,Nat.mul_comm N (n/N),←smul_smul,kill,nsmul_zero,add_zero]

/-- Every intermediate representation over the pair of finite fields lifts to
the top level with the same intermediate digits. No global group occurs here. -/
theorem local_extension {table : Blocks} (V : D.Valid) (sat : D.Saturated table)
    {m a b c w i j : ℕ} (lm : D.lower∣m) (mn : m∣D.modulus) (hi : i < m) (hj : j < m)
    (rep : D.RepAt m a b c w i j) :
    ∃ I J : Fin D.modulus, I.val%m=i ∧ J.val%m=j ∧ D.Rep a b c w I J := by
  obtain ⟨R₁,A₁,B₁,Q₁,r₁,a₁,b₁,e₁⟩ := rep D.tau₁ (by simp)
  obtain ⟨R₂,A₂,B₂,Q₂,r₂,a₂,b₂,e₂⟩ := rep D.tau₂ (by simp)
  let A := (A₁,A₂)
  let B := (B₁,B₂)
  let R := (R₁,R₂)
  let Q := (Q₁,Q₂)
  have e : R=i • A+j • B+m • Q := Prod.ext e₁ e₂
  let h := D.oddPart
  have a₁' : raw (h • A).1=D.a₁ := by rw [Prod.smul_fst,raw_mul,a₁]; exact V.anchors.1
  have a₂' : raw (h • A).2=D.a₂ := by rw [Prod.smul_snd,raw_mul,a₂]; exact V.anchors.2.2.1
  have b₁' : raw (h • B).1=D.b₁ := by rw [Prod.smul_fst,raw_mul,b₁]; exact V.anchors.2.1
  have b₂' : raw (h • B).2=D.b₂ := by rw [Prod.smul_snd,raw_mul,b₂]; exact V.anchors.2.2.2
  obtain ⟨u,v,corr⟩ := corrections V sat a₁' a₂' b₁' b₂' Q
  obtain ⟨d,hd⟩ := lm
  have tail : h • (m • Q)=(m*u) • (h • A)+(m*v) • (h • B) := by
    calc h • (m • Q) = d • ((D.lower*h) • Q) := by rw [hd]; simp only [smul_smul]; congr 1; ring
         _ = _ := by rw [corr,nsmul_add,hd]; simp only [smul_smul]; congr 1 <;> congr 1 <;> ring
  have kill (T : (curve D.k).Point × (curve D.k).Point) : D.modulus • (h • T)=0 := by
    rw [smul_smul,Nat.mul_comm]
    exact Prod.ext (Atlas.annihilates V.atlas T.1) (Atlas.annihilates V.atlas T.2)
  let I := (i+m*u)%D.modulus
  let J := (j+m*v)%D.modulus
  have hi' : I%m=i := by simp [I,Nat.mod_mod_of_dvd _ mn,Nat.mod_eq_of_lt hi]
  have hj' : J%m=j := by simp [J,Nat.mod_mod_of_dvd _ mn,Nat.mod_eq_of_lt hj]
  have prim : h • R=h • (I • A+J • B) := by
    rw [e,nsmul_add,nsmul_add,tail,smul_comm h i A,smul_comm h j B,nsmul_add,smul_comm h I A,smul_comm h J B]
    dsimp only [I,J]
    rw [←truncate _ _ (kill A),←truncate _ _ (kill B),add_nsmul,add_nsmul]
    abel
  let T := R-(I • A+J • B)
  have ht : h • T=0 := by dsimp [T]; rw [nsmul_sub,prim,sub_self]
  obtain ⟨k,s,inv⟩ := sat.recover
  have eqT : D.modulus • (k • T)=T := by
    rw [smul_smul,inv,add_nsmul,one_nsmul,Nat.mul_comm D.oddPart s,←smul_smul,ht,nsmul_zero,add_zero]
  have full : R=I • A+J • B+D.modulus • (k • T) := by rw [eqT]; dsimp [T]; abel
  have pos : 0<D.modulus := by
    by_contra! hm
    have empty : D.modulus=0 := by omega
    have z := sat.exponent_pos
    change 0<D.oddPart*D.modulus at z
    simp [empty] at z
  refine ⟨⟨I,Nat.mod_lt _ pos⟩,⟨J,Nat.mod_lt _ pos⟩,hi',hj',?_⟩
  intro t tmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tmem
  rcases tmem with rfl|rfl
  · exact ⟨R₁,A₁,B₁,(k • T).1,r₁,a₁,b₁,congrArg Prod.fst full⟩
  · exact ⟨R₂,A₂,B₂,(k • T).2,r₂,a₂,b₂,congrArg Prod.snd full⟩

theorem classes_between {table : Blocks} (V : D.Valid) (sat : D.Saturated table)
    {m a b c w i j : ℕ} (lm : D.lower∣m) (mn : m∣D.modulus) (hm : 1 < m)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3) (hi : i < m) (hj : j < m)
    (rep : D.RepAt m a b c w i j)
    (old : (i%D.lower=0 ∧ j%D.lower=0) ∨ (i%D.lower=1 ∧ j%D.lower=0) ∨ (i%D.lower=0 ∧ j%D.lower=1)) :
    (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) := by
  obtain ⟨I,J,r,s,z⟩ := local_extension V sat lm mn hi hj rep
  rw [←r,←s,Nat.mod_mod_of_dvd _ lm,Nat.mod_mod_of_dvd _ lm] at old
  have top := lift_classes V bg cg I.isLt J.isLt z old
  rw [←r,←s]
  rcases top with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> simp [x,y,Nat.mod_eq_of_lt hm]

#print axioms local_extension
#print axioms classes_between

end OMA.SemiMagicCubes.Scale133Local.High.Place
