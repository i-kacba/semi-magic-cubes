import WholeSquareTwistCouplingBounds

/-! Two ordinary gap classes already force finiteness of primitive 2 by 3
strips. The shared column is placed first; either outer gap may be signed. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip
open WholeSquareTwistCouplingBounds
abbrev Strip (K : Type) := Fin 2 → Fin 3 → K

def side (r h : ℚ) : Set ℚ := {t | ∃ w:ℚ, w^3=t*(t+h)*(r^3*t+h)^2}
/-- Faltings on the four-branch cyclic cubic for fixed r and h. -/
def FiniteSide : Prop := ∀ r h : ℚ, 1<r → h≠0 → (side r h).Finite

def normalized (h k : ℚ) : Set (Strip ℚ) := {g | g 0 0=1 ∧ 1<g 1 0 ∧
  (∀ i j, g i j^3+1=g i 0^3+g 0 j^3) ∧ raw h (g 0 1^3-1) ∧ raw k (g 0 2^3-1)}

def pad (g : Strip ℚ) (j : Fin 3) (u : ℚ) : Triple :=
  ![(g 0 0/u,g 0 j/u),(g 1 0/u,g 1 j/u),(g 0 0/u,g 0 j/u)]

def tag (g : Strip ℚ) : Fin 3 → ℚ := ![1,g 1 0,1]

theorem padded {g : Strip ℚ} {j : Fin 3} {u h : ℚ} (a : g 0 0=1)
    (e : ∀ i j, g i j^3+1=g i 0^3+g 0 j^3) (un : u≠0) (eq : g 0 j^3-1=h*u^3) :
    valid h (pad g j u) ∧ key (pad g j u)=tag g := by
  constructor
  · refine ⟨by simpa [pad,a] using un,?_⟩
    intro i; fin_cases i <;> dsimp [pad] <;> try rw [a]
    all_goals field_simp [un] <;> first | linarith only [eq] | linarith only [eq,e 1 j]
  · funext i; fin_cases i <;> dsimp [key,pad,tag] <;> rw [a] <;> field_simp [un]

theorem side_code {g : Strip ℚ} (j : Fin 3) {h : ℚ}
    (e : ∀ i j, g i j^3+1=g i 0^3+g 0 j^3) (m : raw h (g 0 j^3-1)) :
    ∃ t∈side (g 1 0) h, g 0 j^3-1=h/t := by
  obtain ⟨u,un,eq⟩ := m
  let x := 1/u
  let y := g 0 j/u
  let z := g 1 j/u
  have xn : x≠0 := one_div_ne_zero un
  have ay : x^3+h=y^3 := by dsimp [x,y]; field_simp [un]; linarith only [eq]
  have az : (g 1 0)^3*x^3+h=z^3 := by dsimp [x,z]; field_simp [un]; linarith only [eq,e 1 j]
  refine ⟨x^3,⟨x*y*z^2,by rw [ay,az];ring⟩,?_⟩
  dsimp [x]; field_simp [un]; linear_combination eq

theorem finite_normalized (cover : ProductCover) (F : FiniteSide) {h k : ℚ}
    (hn : h≠0) (kn : k≠0) (diff : Inequivalent h k) : (normalized h k).Finite := by
  let keys := (fun z : Triple × Triple => key z.1) '' incidence h k
  let ratios := (fun q : Fin 3 → ℚ => q 1) '' keys
  have rf : ratios.Finite := (finite_common_keys cover hn kn diff).image _
  let fixed (r : ℚ) := {g∈normalized h k | g 1 0=r}
  have fin (r : ℚ) : (fixed r).Finite := by
    by_cases hr : 1<r
    · let enc (g : Strip ℚ) := (g 0 1^3-1,g 0 2^3-1)
      have bf := ((F r h hr hn).image (fun t => h/t)).prod ((F r k hr kn).image (fun t => k/t))
      apply Set.Finite.of_injOn (f:=enc) (ht:=bf)
      · rintro g ⟨⟨_,_,e,m,n⟩,er⟩
        obtain ⟨s,hs,es⟩ := side_code 1 e m
        obtain ⟨t,ht,et⟩ := side_code 2 e n
        rw [er] at hs ht; exact ⟨⟨s,hs,es.symm⟩,⟨t,ht,et.symm⟩⟩
      · rintro g ⟨⟨ga,_,ge,_,_⟩,gr⟩ f ⟨⟨fa,_,fe,_,_⟩,fr⟩ eq
        have o := congrArg Prod.fst eq; have w := congrArg Prod.snd eq
        dsimp [enc] at o w
        have row (j : Fin 3) : g 0 j^3=f 0 j^3 := by
          fin_cases j
          · exact congrArg (fun x:ℚ => x^3) (ga.trans fa.symm)
          · change g 0 1^3=f 0 1^3
            linarith only [o]
          · change g 0 2^3=f 0 2^3
            linarith only [w]
        have col (i : Fin 2) : g i 0=f i 0 := by fin_cases i <;> first | exact ga.trans fa.symm | exact gr.trans fr.symm
        funext i j; apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
        have g0 := ge i j; rw [col i,row j] at g0; linarith only [g0,fe i j]
    · apply Set.finite_empty.subset; rintro g ⟨⟨_,gt,_⟩,gr⟩; exact (hr (gr ▸ gt)).elim
  apply (rf.biUnion (fun r _ => fin r)).subset
  intro g hg
  have parts := hg
  obtain ⟨ga,_,e,⟨u,un,eu⟩,⟨v,vn,ev⟩⟩ := parts
  obtain ⟨pu,ku⟩ := padded ga e un eu
  obtain ⟨pv,kv⟩ := padded ga e vn ev
  exact Set.mem_iUnion₂.mpr ⟨g 1 0,⟨tag g,⟨(pad g 1 u,pad g 2 v),⟨pu,pv,ku.trans kv.symm⟩,ku⟩,rfl⟩,hg,rfl⟩

def norm (g : Strip ℤ) : Strip ℚ := fun i j => (g i j:ℚ)/(g 0 0:ℚ)
def primitive (g : Strip ℤ) := ∀ p : ℕ,p.Prime → ¬∀ i j,(p:ℤ) ∣ g i j

private theorem scale {g f : Strip ℤ} (pg : ∀ i j,0<g i j) (pf : ∀ i j,0<f i j)
    (prim : primitive g) (e : norm g=norm f) : g 0 0 ∣ f 0 0 := by
  let q : ℚ := (f 0 0:ℚ)/(g 0 0:ℚ)
  have gi (i j) : (g i j:ℚ)≠0 := by exact_mod_cast (pg i j).ne'
  have fi : (f 0 0:ℚ)≠0 := by exact_mod_cast (pf 0 0).ne'
  have dv (i j) : (q.den : ℤ) ∣ g i j := by
    have eq := congrFun (congrFun e i) j
    have ratio : q=(f i j:ℚ)/(g i j:ℚ) := by
      change (g i j:ℚ)/(g 0 0:ℚ)=(f i j:ℚ)/(f 0 0:ℚ) at eq
      apply (div_eq_div_iff (gi 0 0) (gi i j)).2
      linear_combination (div_eq_div_iff (gi 0 0) fi).1 eq
    rw [ratio,←Rat.divInt_eq_div]; exact Rat.den_dvd _ _
  have den : q.den=1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    exact prim p hp (fun i j => (show (p:ℤ) ∣ q.den by exact_mod_cast pd).trans (dv i j))
  refine ⟨q.num,?_⟩; apply Int.cast_injective (α:=ℚ); push_cast
  have m := Rat.mul_den_eq_num q; rw [den] at m; simp only [Nat.cast_one,mul_one] at m
  rw [←m]; dsimp [q]; field_simp [gi 0 0]

theorem finite_primitive (cover : ProductCover) (F : FiniteSide) {h k : ℚ} (hn : h≠0) (kn : k≠0)
    (diff : Inequivalent h k) :
    {g : Strip ℤ | (∀ i j,0<g i j) ∧ primitive g ∧ norm g∈normalized h k}.Finite := by
  apply Set.Finite.of_injOn (f:=norm) (ht:=finite_normalized cover F hn kn diff) (fun _ m => m.2.2)
  rintro g ⟨pg,ag,_⟩ f ⟨pf,af,_⟩ e
  have root := le_antisymm (Int.le_of_dvd (pf 0 0) (scale pg pf ag e)) (Int.le_of_dvd (pg 0 0) (scale pf pg af e.symm))
  have gn : (g 0 0:ℚ)≠0 := by exact_mod_cast (pg 0 0).ne'
  funext i j
  have eq := congrFun (congrFun e i) j; simp only [norm,←root] at eq
  exact_mod_cast (div_left_inj' gn).mp eq

#print axioms padded
#print axioms side_code
#print axioms finite_normalized
#print axioms finite_primitive
end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip
