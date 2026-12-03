import WholeSquareRungeGrid

/-! The three private denominators divide different coordinates of the
complementary reduced gap ratio. All three parallel charts share a curve. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge
open ResearchClaims PrimitiveRoots WholeSquareTwistMenuDescentStrip

abbrev I := Fin 3
def leftCol : I → I := ![1,0,0]
def rightCol : I → I := ![2,2,1]
def axisEdge (M N : ℤ) : I → ℤ := ![N-M,N,M]

private theorem kept (j : I) : leftCol j≠j ∧ rightCol j≠j ∧ leftCol j≠rightCol j := by
  fin_cases j <;> decide

def Horizontal (G : Grid ℤ) (h M N : ℤ) : Prop :=
  G 2 1^3-G 2 0^3=h*M ∧ G 2 2^3-G 2 0^3=h*N

theorem reduced_ratio {G : Grid ℤ} (hg : SortedRootGrid G) :
    ∃ h M N : ℤ, 0<h ∧ 0<M ∧ M<N ∧ IsCoprime M N ∧ Horizontal G h M N := by
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have f := hg.2.2.1 2
  obtain ⟨h,M,N,hp,Mp,_,u,v,cop⟩ := reduced (sub_pos.mpr (mono (f (by decide : (0:I)<1))))
    (sub_pos.mpr (mono (f (by decide : (0:I)<2))))
  exact ⟨h,M,N,hp,Mp,(mul_lt_mul_iff_right₀ hp).mp (by linarith only [u,v,mono (f (by decide : (1:I)<2))]),cop,u,v⟩

theorem content_edge {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    {j : I} {d h M N : ℤ} (ret : ∀ i l, l≠j → d∣G i l) (ratio : Horizontal G h M N) :
    d^3∣axisEdge M N j := by
  let v : I → ℤ := ![0,M,N]
  have pos (i : I) : G 2 i^3=G 2 0^3+h*v i := by
    obtain ⟨a,b⟩ := ratio
    fin_cases i <;> simp [v] <;> linarith only [a,b]
  have shape : v (rightCol j)-v (leftCol j)=axisEdge M N j := by
    fin_cases j <;> simp [v,leftCol,rightCol,axisEdge]
  have dvd (i : I) (keep : i≠j) : d^3∣G 2 i^3 := pow_dvd_pow_of_dvd (ret 2 i keep) 3
  have D := dvd_sub (dvd (rightCol j) (kept j).2.1) (dvd (leftCol j) (kept j).1)
  have eq (a b : I) : G 2 a^3-G 2 b^3=h*(v a-v b) := by linear_combination pos a-pos b
  rw [eq,shape] at D
  have cop : IsCoprime d h := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp pd ph
    have pr := Nat.prime_iff_prime_int.mp hp
    have dr := pd.trans (ret 2 (leftCol j) (kept j).1)
    have deq : (p:ℤ)∣G 2 j^3-G 2 (leftCol j)^3 := eq j (leftCol j) ▸ dvd_mul_of_dvd_left ph _
    have du : (p:ℤ)∣G 2 j^3 := by simpa using dvd_add deq (dvd_pow dr (by decide : 3 ≠ 0))
    exact pr.not_isUnit ((omitted_coprime hg prim ret 2).isUnit_of_dvd' (pr.dvd_of_dvd_pow du) pd)
  exact (show IsCoprime (d^3) h from cop.pow_left).dvd_of_dvd_mul_left D

/-- A bound for the full height with one primitive strip and the numerator
of its complementary gap ratio. No local phase selection is required. -/
theorem ratio_height {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    {j : I} {d X h M N : ℤ} (dp : 0<d) (Mp : 0<M) (MN : M<N)
    (ret : ∀ i l, l≠j → d∣G i l) (height : ∀ i l, l≠j → G i l≤d*X)
    (ratio : Horizontal G h M N) : G 2 2^3≤N*X^3 := by
  have ed := content_edge hg prim ret ratio
  have np := Mp.trans MN
  have ep : 0<axisEdge M N j := by fin_cases j <;> simp [axisEdge] <;> omega
  have dl := Int.le_of_dvd ep ed
  have dN : d^3≤N := by
    have : axisEdge M N j≤N := by fin_cases j <;> simp [axisEdge] <;> omega
    exact dl.trans this
  have xp : 0<X := pos_of_mul_pos_right ((hg.2.1 2 _).trans_le (height 2 _ (kept j).1)) dp.le
  have cube (i : I) (keep : i≠j) : G 2 i^3≤d^3*X^3 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (hg.2.1 2 i).le (height 2 i keep) 3
  by_cases hj : (2:I)=j
  · subst j
    change d^3≤M at dl
    have br := cube 1 (by decide)
    have bound := br.trans (mul_le_mul_of_nonneg_right dl (pow_nonneg xp.le 3))
    have R : M*(G 2 2^3-G 2 0^3)=N*(G 2 1^3-G 2 0^3) := by linear_combination M*ratio.2-N*ratio.1
    apply (mul_le_mul_iff_right₀ Mp).mp
    nlinarith only [R,mul_le_mul_of_nonneg_left bound np.le,mul_pos (sub_pos.mpr MN) (pow_pos (hg.2.1 2 0) 3)]
  · exact (cube 2 hj).trans (mul_le_mul_of_nonneg_right dN (pow_nonneg xp.le 3))

theorem ratio_power_bound (t : Data) {L : ℤ} (pos : 0<L) (edge : t.d^3∣L) :
    t.n^7≤27*t.B^8*L^2 := by
  have h := pow_le_pow_left₀ (pow_nonneg t.dp.le 3) (Int.le_of_dvd pos edge) 2
  rw [←pow_mul] at h
  exact (sublinear t).trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- The factor shared by the two other six-root strips divides all three
roots of this column. The full product cubed divides every transverse gap. -/
theorem parallel_chart {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    (d : I → ℤ) (dp : ∀ j,0<d j) (ret : ∀ j i l,l≠j → d j∣G i l) :
    ∃ A B : ℤ, G 1 0^3-G 0 0^3=A*(d 0*d 1*d 2)^3 ∧
      G 2 0^3-G 0 0^3=B*(d 0*d 1*d 2)^3 ∧ ∀ j : I,∃ t : Data,
      t.d=d j ∧ t.A=A ∧ t.B=B ∧ (∀ i : I,
        G i j=(d (leftCol j)*d (rightCol j))*(![t.x,t.y,t.z] : I → ℤ) i) := by
  let D := d 0*d 1*d 2
  have cop {i j : I} (ne : i≠j) : IsCoprime (d i) (d j) :=
    strip_contents_coprime (a:=.inr i) (b:=.inr j) hg prim (by simpa using ne) (ret i) (ret j)
  have rowgap (i j : I) : G i j^3-G 0 j^3=G i 0^3-G 0 0^3 := by
    linarith only [AxialSearch.rectangle hg i 0 j 0]
  have gap (i : I) : D^3∣G i 0^3-G 0 0^3 := by
    have each (j : I) : d j^3∣G i 0^3-G 0 0^3 := by
      rw [←rowgap i (leftCol j)]
      exact dvd_sub (pow_dvd_pow_of_dvd (ret j i _ (kept j).1) 3) (pow_dvd_pow_of_dvd (ret j 0 _ (kept j).1) 3)
    have c3 {j l : I} (ne : j≠l) : IsCoprime (d j^3) (d l^3) := (cop ne).pow_left.pow_right
    dsimp [D]; rw [mul_pow,mul_pow]
    exact ((c3 (by decide : (0:I)≠2)).mul_left (c3 (by decide : (1:I)≠2))).mul_dvd
      ((c3 (by decide : (0:I)≠1)).mul_dvd (each 0) (each 1)) (each 2)
  obtain ⟨A,ha⟩ := gap 1
  obtain ⟨B,hb⟩ := gap 2
  have ha' : G 1 0^3-G 0 0^3=A*D^3 := by rw [ha,mul_comm A]
  have hb' : G 2 0^3-G 0 0^3=B*D^3 := by rw [hb,mul_comm B]
  refine ⟨A,B,ha',hb',?_⟩
  intro j
  let E := d (leftCol j)*d (rightCol j)
  have ep : 0<E := mul_pos (dp _) (dp _)
  have fac : D=E*d j := by fin_cases j <;> dsimp [D,E,leftCol,rightCol] <;> ring
  have div (i : I) : E∣G i j :=
    (cop (kept j).2.2).mul_dvd (ret _ i _ (kept j).1.symm) (ret _ i _ (kept j).2.1.symm)
  obtain ⟨xx,hx⟩ := div 0
  obtain ⟨yy,hy⟩ := div 1
  obtain ⟨zz,hz⟩ := div 2
  have xxp : 0<xx := pos_of_mul_pos_right (hx ▸ hg.2.1 0 j) ep.le
  have xy : xx<yy := (mul_lt_mul_iff_right₀ ep).mp (by rw [←hx,←hy];exact hg.2.2.2.1 j (by decide : (0:I)<1))
  have yz : yy<zz := (mul_lt_mul_iff_right₀ ep).mp (by rw [←hy,←hz];exact hg.2.2.2.1 j (by decide : (1:I)<2))
  have ea := (rowgap 1 j).trans ha'
  have eb := (rowgap 2 j).trans hb'
  rw [hx,hy,fac] at ea
  rw [hx,hz,fac] at eb
  let col : Column := ⟨xx,yy,zz,d j,A,B,xxp,xy,yz,dp j,
    by apply mul_left_cancel₀ (pow_ne_zero 3 ep.ne');linear_combination ea,
    by apply mul_left_cancel₀ (pow_ne_zero 3 ep.ne');linear_combination eb⟩
  obtain ⟨t,ht⟩ := data_exists col
  refine ⟨t,congrArg Column.d ht,congrArg Column.A ht,congrArg Column.B ht,?_⟩
  intro i
  have ex := congrArg Column.x ht
  have ey := congrArg Column.y ht
  have ez := congrArg Column.z ht
  change t.x=xx at ex
  change t.y=yy at ey
  change t.z=zz at ez
  fin_cases i <;> simp [ex,ey,ez] <;> assumption

/-- The arithmetic ratio clears each private denominator in the Runge
bound on the *same* transverse curve, even if all four phase types occur. -/
theorem simultaneous_ratios {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    (d : I → ℤ) (dp : ∀ j,0<d j) (ret : ∀ j i l,l≠j → d j∣G i l)
    {h M N : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal G h M N) :
    ∃ A B : ℤ, G 1 0^3-G 0 0^3=A*(d 0*d 1*d 2)^3 ∧
      G 2 0^3-G 0 0^3=B*(d 0*d 1*d 2)^3 ∧
      (∀ j : I,∃ t : Data,t.A=A ∧ t.B=B ∧ t.d=d j ∧
        t.n^7≤27*B^8*(axisEdge M N j)^2 ∧
        (∀ i : I,G i j=(d (leftCol j)*d (rightCol j))*(![t.x,t.y,t.z] : I → ℤ) i)) ∧
      4*G 2 2^2 < B*N^3 ∧ G 2 2^6 < B^3*(N-M)^2*N^2*M^3 := by
  obtain ⟨A,B,ha,hb,cols⟩ := parallel_chart hg prim d dp ret
  have ep (j : I) : 0<axisEdge M N j := by fin_cases j <;> simp [axisEdge] <;> omega
  have div (j : I) := content_edge hg prim (ret j) ratio
  have dl (j : I) := Int.le_of_dvd (ep j) (div j)
  refine ⟨A,B,ha,hb,?_,?_⟩
  · intro j
    obtain ⟨t,td,ta,tb,f⟩ := cols j
    exact ⟨t,ta,tb,td,tb ▸ ratio_power_bound t (ep j) (td ▸ div j),f⟩
  obtain ⟨t,td,_,tb,line⟩ := cols 2
  have zline : G 2 2=(d 0*d 1)*t.z := line 2
  have zp := t.xp.trans (t.xy.trans t.yz)
  have delta : 1≤t.z-t.x := by linarith only [t.xy,t.yz]
  have zbound : t.z^2<B*d 2^3 := by
    have q := mul_le_mul_of_nonneg_right delta (sq_nonneg t.z)
    have r := mul_pos (sub_pos.mpr (t.xy.trans t.yz)) (mul_pos t.xp (add_pos zp t.xp))
    have f := t.b; rw [tb,td] at f
    nlinarith only [q,r,f]
  have Bp : 0<B := by rw [←tb];exact (sizes t).1.trans (sizes t).2.1
  have left : G 2 2^2 < B*((d 0*d 1)^2*d 2^3) := by
    rw [zline]; nlinarith only [mul_lt_mul_of_pos_left zbound (sq_pos_of_pos (mul_pos (dp 0) (dp 1)))]
  have l0 : d 0^3≤N-M := dl 0
  have l1 : d 1^3≤N := dl 1
  have l2 : d 2^3≤M := dl 2
  have each (r s u a b c : ℤ) (r0 : 0≤r) (s0 : 0 ≤ s) (u0 : 0≤u)
      (ra : r≤a) (sb : s ≤ b) (uc : u≤c) : r*s*u ≤ a*b*c :=
    mul_le_mul (mul_le_mul ra sb s0 (r0.trans ra)) uc u0 (mul_nonneg (r0.trans ra) (s0.trans sb))
  have p0 := dp 0; have p1 := dp 1; have p2 := dp 2
  have w := each _ _ _ _ _ _ (pow_nonneg p0.le 3) (pow_nonneg p1.le 3) (pow_nonneg p2.le 3) l0 l1 l2
  have v := each _ _ _ _ _ _ (sq_nonneg (d 0^3)) (sq_nonneg (d 1^3)) (pow_nonneg (pow_nonneg p2.le 3) 3)
    (pow_le_pow_left₀ (pow_nonneg p0.le 3) l0 2) (pow_le_pow_left₀ (pow_nonneg p1.le 3) l1 2)
    (pow_le_pow_left₀ (pow_nonneg p2.le 3) l2 3)
  constructor
  · have Dp := mul_pos p0 p1
    have lower := mul_nonneg (sq_nonneg (d 0*d 1)) (show 0≤d 0*d 1-1 by omega)
    have g := mul_nonneg (mul_nonneg lower (pow_nonneg p2.le 3)) Bp.le
    have m := mul_nonneg (mul_nonneg Bp.le (Mp.trans MN).le) (sq_nonneg (N-2*M))
    nlinarith only [left,g,m,mul_le_mul_of_nonneg_left w Bp.le]
  · have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) left
    nlinarith only [cube,mul_le_mul_of_nonneg_left v (pow_nonneg Bp.le 3)]

/-- The remaining scale is the common transverse gap content after dividing
out all three parallel strip contents cubed. Both rational gap ratios are
in lowest terms when the original horizontal ratio is. -/
theorem residual_height {G : Grid ℤ} (hg : SortedRootGrid G) (prim : Primitive G)
    (d : I → ℤ) (dp : ∀ j,0<d j) (ret : ∀ j i l,l≠j → d j∣G i l)
    {h M N : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal G h M N) :
    ∃ δ R S : ℤ, 0<δ ∧ 0<R ∧ R<S ∧ IsCoprime R S ∧
      G 1 0^3-G 0 0^3=δ*(d 0*d 1*d 2)^3*R ∧ G 2 0^3-G 0 0^3=δ*(d 0*d 1*d 2)^3*S ∧
      4*G 2 2^2 < δ*S*N^3 ∧ G 2 2^6 < (δ*S)^3*(N-M)^2*N^2*M^3 := by
  obtain ⟨A,B,a,b,pts,raw,sharp⟩ := simultaneous_ratios hg prim d dp ret Mp MN ratio
  obtain ⟨t,ta,tb,_⟩ := pts 0
  obtain ⟨ap,ab,_⟩ := sizes t
  rw [ta,tb] at ab
  rw [ta] at ap
  obtain ⟨k,R,S,kp,rp,_,u,v,cop⟩ := reduced ap (ap.trans ab)
  refine ⟨k,R,S,kp,rp,(mul_lt_mul_iff_right₀ kp).mp (by rwa [←u,←v]),cop,?_,?_,v ▸ raw,v ▸ sharp⟩
  · rw [a,u];ring
  · rw [b,v];ring

#print axioms residual_height
#print axioms simultaneous_ratios
#print axioms reduced_ratio
#print axioms content_edge
#print axioms ratio_height
#print axioms ratio_power_bound
#print axioms parallel_chart
end OMA.SemiMagicCubes.WholeSquareRunge
