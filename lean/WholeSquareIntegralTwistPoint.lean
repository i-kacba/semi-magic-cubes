import WholeSquareIntegralTwistContent

/-! Exact residual factors at every marked affine coordinate of a full grid. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwistPoint

open ResearchClaims WholeSquareBiaxialDescent WholeSquareIntegralTwist WholeSquareIntegralTwistContent

def fullData {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    Data (fun i j => g i j^3) g where
  rect i k j l := by linarith only [AxialSearch.rectangle hg i k j l]
  corner := (2,2)
  marked _ _ _ := rfl
  last := .inr rfl
  primitive := prim

def fullModel {g : Grid ℤ} (M : Models g) : Model (fun i j => g i j^3) where
  m := M.m
  d := M.d
  mp := M.mp
  dp := M.dp
  free := M.free
  gap s := by
    have e : signed (fun i j => g i j^3) s=axisGap g s := by cases s <;> rfl
    rw [e,M.gap,←Nat.cast_pow,←Nat.cast_mul,Int.natAbs_natCast]

/-- The order on the perpendicular strips puts the unique strip missing the
cell first, followed by its two perpendicular strips containing the cell. -/
def order : Fin 3 → Fin 3 → Fin 3 := ![![2,0,1],![1,0,2],![0,1,2]]
def cross (s : Axis) (i j k : Fin 3) : Axis :=
  s.elim (fun _ => .inr (order j k)) (fun _ => .inl (order i k))

private theorem incidence : ∀ s i j, ¬onStrip (cross s i j 0) i j ∧
    onStrip (cross s i j 1) i j ∧ onStrip (cross s i j 2) i j ∧
    s≠cross s i j 1 ∧ s≠cross s i j 2 ∧ cross s i j 1≠cross s i j 2 := by decide

private theorem product_cross (g : Grid ℤ) (s : Axis) (i j : Fin 3) :
    oppositeContents g s=content g (cross s i j 0)*content g (cross s i j 1)*content g (cross s i j 2) := by
  cases s with
  | inl r => fin_cases j <;> simp [cross,order,oppositeContents,Fin.prod_univ_three,mul_comm,mul_left_comm,mul_assoc]
  | inr r => fin_cases i <;> simp [cross,order,oppositeContents,Fin.prod_univ_three,mul_comm,mul_left_comm,mul_assoc]

theorem scalar {m F c k : ℕ} {a : ℤ} (mp : 0 < m) (eq : m=F*c*k)
    (div : F∣a.natAbs) (cop : c.Coprime a.natAbs) :
    ∃ u v : ℕ, Nat.gcd m a.natAbs=F*u ∧ ((a:ℚ)/m).den=c*v ∧ u*v=k ∧ u.Coprime c := by
  let G := Nat.gcd m a.natAbs
  let q := ((a:ℚ)/m).den
  have frac : q=m/G := by
    change ((a:ℚ)/(m:ℚ)).den=_
    rw [←Int.cast_natCast m,←Rat.divInt_eq_div,Rat.den_divInt]
    simp [mp.ne',G,Int.gcd]
  have prod : G*q=m := by rw [frac,mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have fM : F∣m := eq ▸ (dvd_mul_right F c).trans (dvd_mul_right _ k)
  have cM : c∣m := eq ▸ (dvd_mul_left c F).trans (dvd_mul_right _ k)
  have cpG : c.Coprime G := cop.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  obtain ⟨u,hu⟩ := Nat.dvd_gcd fM div
  obtain ⟨v,hv⟩ := cpG.dvd_of_dvd_mul_left (prod.symm ▸ cM : c∣G*q)
  have go : 0<F*c := Nat.pos_of_mul_pos_right (eq ▸ mp)
  have h : F*c*(u*v)=F*c*k := by
    calc F*c*(u*v) = (F*u)*(c*v) := by ring
         _ = m := by rw [←hu,←hv]; exact prod
         _ = _ := eq
  exact ⟨u,v,hu,hv,Nat.eq_of_mul_eq_mul_left go h,
    (cpG.coprime_dvd_right (show u∣G by change u∣Nat.gcd m a.natAbs; rw [hu]; exact dvd_mul_left _ _)).symm⟩

/-- Writing q_s = (product of opposite contents) k_s, the actual denominator
at this coordinate divided by its opposite strip content is an exact divisor
of k_s. Its complementary divisor is the remaining part of gcd(m_s,a). -/
theorem coordinate {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) (s : Axis) (i j : Fin 3) (on : onStrip s i j)
    {k : ℕ} (eq : jointDen g s (M.m s)=oppositeContents g s*k) :
    let b := fun t => content g (cross s i j t)
    ∃ u v : ℕ, Nat.gcd (M.m s) (g i j).natAbs = content g s*b 1*b 2*u ∧
      (((g i j:ℤ):ℚ)/M.m s).den=b 0*v ∧ u*v=k ∧ u.Coprime (b 0) := by
  let b t := content g (cross s i j t)
  let F := content g s*b 1*b 2
  obtain ⟨out,h1,h2,n1,n2,n3⟩ := incidence s i j
  have X := fullData hg prim
  let N := fullModel M
  have cf := content_times_den X N s
  change content g s*jointDen g s (M.m s)=M.m s at cf
  have mEq : M.m s=F*b 0*k := by rw [←cf,eq,product_cross g s i j]; dsimp [F,b]; ring
  have dv {t : Axis} (h : onStrip t i j) : content g t∣(g i j).natAbs :=
    Int.ofNat_dvd_left.mp ((dvd_content.mp (dvd_refl _)) i j h)
  have p1 := contents_coprime X n1
  have p2 := contents_coprime X n2
  have p3 := contents_coprime X n3
  have dF : F∣(g i j).natAbs := (Nat.coprime_mul_iff_left.mpr ⟨p2,p3⟩).mul_dvd_of_dvd_of_dvd
    (p1.mul_dvd_of_dvd_of_dvd (dv on) (dv h1)) (dv h2)
  have copZ := exterior_coprime hg prim (s:=cross s i j 0) (c:=(b 0:ℤ))
    (dvd_content.mp (dvd_refl _)) out
  have cop : (b 0).Coprime (g i j).natAbs := by simpa using Int.isCoprime_iff_nat_coprime.mp copZ
  exact scalar (M.mp s) mEq dF cop

#print axioms fullData
#print axioms fullModel
#print axioms scalar
#print axioms coordinate

end OMA.SemiMagicCubes.WholeSquareIntegralTwistPoint
