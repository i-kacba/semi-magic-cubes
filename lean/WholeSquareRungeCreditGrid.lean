import WholeSquareRungeCredit

/-! All three perpendicular strip contents divide both determinants of the
two remaining full parallel lines. The two charts use the original integer
numerators with the common scale of the selected line. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint
open ResearchClaims PrimitiveRoots WholeSquareSingleLineHeight WholeSquareTwistMenuDescentStrip

def entry (T : Data) : Fin 3 → ℤ := ![T.x,T.y,T.z]
def opposite (T : Data) : Fin 3 → ℤ := ![T.n-T.m,T.n,T.m]

private theorem step_dvd (T : Data) (i j : Fin 3) : T.g∣entry T i-entry T j := by
  have corner (k : Fin 3) : T.g∣entry T k-T.x := by
    fin_cases k
    · simp [entry]
    · exact ⟨_,T.u⟩
    · exact ⟨_,T.w⟩
  have h := dvd_sub (corner i) (corner j)
  rwa [show entry T i-T.x-(entry T j-T.x)=entry T i-entry T j by ring] at h

theorem strip_edge (T : Data) {k : ℤ} (j : Fin 3) (cop : IsCoprime k T.d)
    (keep : ∀ l,l≠j → k∣entry T l) (om : IsCoprime (entry T j) k) :
    k∣opposite T j ∧ k∣T.e := by
  have kg : IsCoprime k T.g := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp pk pg
    obtain ⟨l,lj⟩ : ∃ l : Fin 3,l≠j := by fin_cases j <;> decide
    have pe : (p:ℤ)∣entry T j := by
      simpa using dvd_add (pg.trans (step_dvd T j l)) (pk.trans (keep l lj))
    obtain ⟨a,b,eq⟩ := om
    have one : (p:ℤ)∣1 := eq ▸ dvd_add (pe.mul_left a) (pk.mul_left b)
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one one
  have div : k∣T.g*opposite T j := by
    fin_cases j
    · exact (differences T) ▸ dvd_sub (keep 2 (by decide)) (keep 1 (by decide))
    · exact T.w ▸ dvd_sub (keep 2 (by decide)) (keep 0 (by decide))
    · exact T.u ▸ dvd_sub (keep 1 (by decide)) (keep 0 (by decide))
  have edge := kg.dvd_of_dvd_mul_left div
  have f : k∣(T.y-T.x)*(T.z-T.x)*(T.z-T.y) := by
    fin_cases j
    · exact dvd_mul_of_dvd_right (dvd_sub (keep 2 (by decide)) (keep 1 (by decide))) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sub (keep 2 (by decide)) (keep 0 (by decide))) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_sub (keep 1 (by decide)) (keep 0 (by decide))) _) _
  exact ⟨edge,(show IsCoprime k (T.d^3) from cop.pow_right).dvd_of_dvd_mul_right
    (T.v ▸ dvd_mul_of_dvd_right f T.c)⟩

private theorem strips_pair (P Q : Data) {k : ℤ} (j : Fin 3) (p : k∣opposite P j) (q : k∣opposite Q j)
    (pe : k∣P.e) (qe : k∣Q.e) : k∣slopeDet P Q ∧ k∣valueDet P Q := by
  refine ⟨?_,dvd_sub (pe.mul_right _) (qe.mul_right _)⟩
  fin_cases j
  · have h := dvd_sub (q.mul_left P.m) (p.mul_left Q.m)
    simpa only [opposite,Matrix.cons_val_zero] using
      (show k∣slopeDet P Q from by
        change k∣P.m*(Q.n-Q.m)-Q.m*(P.n-P.m) at h
        rwa [show slopeDet P Q=P.m*(Q.n-Q.m)-Q.m*(P.n-P.m) by unfold slopeDet;ring])
  · exact dvd_sub (q.mul_left _) (p.mul_left _)
  · exact dvd_sub (p.mul_right _) (q.mul_right _)

private theorem pair_prod (c : Fin 3 → ℤ) {V : ℤ} (pair : Pairwise fun i j => IsCoprime (c i) (c j))
    (all : ∀ j,c j∣V) : c 0*c 1*c 2∣V :=
  ((pair (by decide : (0:Fin 3)≠2)).mul_left (pair (by decide : (1:Fin 3)≠2))).mul_dvd
    ((pair (by decide : (0:Fin 3)≠1)).mul_dvd (all 0) (all 1)) (all 2)

private theorem raw_chart {G : Grid ℤ} (hg : SortedRootGrid G) (L : Line G) (i : Fin 3) :
    ∃ T : Data,(∀ j,entry T j=G i j) ∧ T.d=L.d ∧
      T.A=L.a 1^3-L.a 0^3 ∧ T.B=L.a 2^3-L.a 0^3 := by
  have gaps (j : Fin 3) : G i j^3-G i 0^3=(L.a j^3-L.a 0^3)*L.d^3 := by
    have rect := AxialSearch.rectangle hg i L.r j 0
    rw [L.eq,L.eq] at rect
    linear_combination rect
  let t : Column := ⟨_,_,_,_,_,_,hg.2.1 i 0,hg.2.2.1 i (by decide : (0:Fin 3)<1),
    hg.2.2.1 i (by decide : (1:Fin 3)<2),L.pos,gaps 1,gaps 2⟩
  obtain ⟨T,eq⟩ := data_exists t
  refine ⟨T,?_,congrArg Column.d eq,congrArg Column.A eq,congrArg Column.B eq⟩
  intro j
  fin_cases j
  · exact congrArg Column.x eq
  · exact congrArg Column.y eq
  · exact congrArg Column.z eq

/-- Uniform entry point for every row and, by transposition, every column.
The c_j can be the exact three perpendicular six-root strip gcds. -/
theorem transverse_credit {G : Grid ℤ} (hg : SortedRootGrid G) (pr : Primitive G) (L : Line G)
    (c : Fin 3 → ℤ) (pos : ∀ j,0<c j) (keep : ∀ j i l,l≠j → c j∣G i l) :
    let W := c 0*c 1*c 2
    ∃ P Q : Data, (∀ j,entry P j=G (leftCol L.r) j) ∧ (∀ j,entry Q j=G (rightCol L.r) j) ∧
      P.d=L.d ∧ Q.d=L.d ∧ P.B=L.a 2^3-L.a 0^3 ∧
      IsCoprime W L.d ∧ W∣slopeDet P Q ∧ W∣valueDet P Q ∧
      W^4*(P.B*L.d^3)^2<9*P.B^9*residual L.d (slopeDet P Q)^3*residual L.d (valueDet P Q) ∧
      W^4*(G 2 2)^4<9*P.B^9*residual L.d (slopeDet P Q)^3*residual L.d (valueDet P Q) := by
  dsimp only
  let i := leftCol L.r
  let k := rightCol L.r
  obtain ⟨P,pe,pd,pa,pb⟩ := raw_chart hg L i
  obtain ⟨Q,qe,qd,qa,qb⟩ := raw_chart hg L k
  have ax : P.A=Q.A := pa.trans qa.symm
  have bx : P.B=Q.B := pb.trans qb.symm
  have ord (r : Fin 3) : leftCol r<rightCol r := by fin_cases r <;> decide
  have xlt : P.x<Q.x := by
    change entry P 0<entry Q 0
    rw [pe,qe];exact hg.2.2.2.1 0 (ord L.r)
  have lt : P.x*Q.d<Q.x*P.d := by rw [pd,qd];exact mul_lt_mul_of_pos_right xlt L.pos
  have pair : Pairwise fun i j => IsCoprime (c i) (c j) := by
    intro i j ij
    exact strip_contents_coprime (a:=.inr i) (b:=.inr j) hg pr (by simpa using ij) (keep i) (keep j)
  have cp (j : Fin 3) : IsCoprime (c j) L.d := by
    obtain ⟨l,lj⟩ : ∃ l : Fin 3,l≠j := by fin_cases j <;> decide
    exact (perpendicular_divides hg pr L (k:=l) (fun r => keep j r l lj)).1
  have one (T : Data) (r : Fin 3) (eq : ∀ j,entry T j=G r j) (den : T.d=L.d) (j : Fin 3) :=
    strip_edge T j (den ▸ cp j) (fun l h => eq l ▸ keep j r l h)
      (eq j ▸ omitted_coprime hg pr (keep j) r)
  have both (j : Fin 3) := strips_pair P Q j (one P i pe pd j).1 (one Q k qe qd j).1
      (one P i pe pd j).2 (one Q k qe qd j).2
  have sd := pair_prod c pair fun j => (both j).1
  have vd := pair_prod c pair fun j => (both j).2
  have wp := mul_pos (mul_pos (pos 0) (pos 1)) (pos 2)
  have cd := ((cp 0).mul_left (cp 1)).mul_left (cp 2)
  have big := credit_bound P Q ax bx lt pd.le qd.le wp cd sd vd
  have bp := (sizes P).1.trans (sizes P).2.1
  have wh : (width G L.d 2 : ℤ)≤L.d :=
    Int.le_of_dvd L.pos (by simpa only [width,root,←Rat.divInt_eq_div] using Rat.den_dvd (G 2 0) L.d)
  have z := height_from_widths hg L
  rw [←pb] at z
  have gap : G 2 2^2<P.B*L.d^3 := by
    nlinarith only [z,mul_le_mul_of_nonneg_left wh (mul_nonneg bp.le (sq_nonneg L.d))]
  have sq := pow_lt_pow_left₀ gap (sq_nonneg _) (by decide : 2≠0)
  refine ⟨P,Q,pe,qe,pd,qd,pb,cd,sd,vd,big,?_⟩
  nlinarith only [mul_lt_mul_of_pos_left sq (pow_pos wp 4),big]

#print axioms strip_edge
#print axioms transverse_credit
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
