import WholeSquareSpectralOneDirection

/-! Ordered positive balanced profiles have only the scaling frame. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreFramePositive

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection

section OrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def sum3 (A : Fin 3 → F) : F := A 0+A 1+A 2
def pair3 (A : Fin 3 → F) : F := A 0*A 1+A 0*A 2+A 1*A 2
def prod3 (A : Fin 3 → F) : F := A 0*A 1*A 2

def poleMap (p q t x : F) : F := q+t/(p-x)
private def reciprocal (p : F) (A : Fin 3 → F) (i : Fin 3) : F := 1/(p-A i)
private def poleProduct (p : F) (A : Fin 3 → F) : F := (p-A 0)*(p-A 1)*(p-A 2)

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem reciprocal_data (p : F) (A : Fin 3 → F) (ha : ∀ i, p≠A i) :
    sum3 (reciprocal p A)*poleProduct p A=3*p^2-2*sum3 A*p+pair3 A ∧
    pair3 (reciprocal p A)=(3*p-sum3 A)/poleProduct p A ∧
    prod3 (reciprocal p A)=1/poleProduct p A := by
  have n₀ := sub_ne_zero.mpr (ha 0)
  have n₁ := sub_ne_zero.mpr (ha 1)
  have n₂ := sub_ne_zero.mpr (ha 2)
  unfold reciprocal poleProduct sum3 pair3 prod3
  refine ⟨?_,?_,?_⟩ <;> field_simp [n₀,n₁,n₂] <;> ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem transformed_data (U : Fin 3 → F) (q t : F) :
    sum3 (fun i => q+t*U i)=3*q+t*sum3 U ∧
    prod3 (fun i => q+t*U i)=q^3+q^2*t*sum3 U+q*t^2*pair3 U+t^3*prod3 U := by
  unfold sum3 pair3 prod3
  constructor <;> ring

private theorem ordered_pole_sign {p q t a x z : F}
    (ax : a<x) (xz : x<z) (na : p≠a) (nx : p≠x) (nz : p≠z)
    (f₁ : poleMap p q t a<poleMap p q t x)
    (f₂ : poleMap p q t x<poleMap p q t z) :
    0<t ∧ (p<a ∨ z<p) := by
  have diff {u v : F} (nu : p≠u) (nv : p≠v) :
      (poleMap p q t v-poleMap p q t u)*((p-u)*(p-v))=t*(v-u) := by
    unfold poleMap
    field_simp [sub_ne_zero.mpr nu,sub_ne_zero.mpr nv]
    ring
  have positive : 0<(t*(x-a))*(t*(z-x))*(t*(z-a)) := by
    rw [←diff na nx,←diff nx nz,←diff na nz]
    have eq :
        ((poleMap p q t x-poleMap p q t a)*((p-a)*(p-x)))*
        ((poleMap p q t z-poleMap p q t x)*((p-x)*(p-z)))*
        ((poleMap p q t z-poleMap p q t a)*((p-a)*(p-z))) =
        ((poleMap p q t x-poleMap p q t a)*(poleMap p q t z-poleMap p q t x)*
        (poleMap p q t z-poleMap p q t a))*((p-a)*(p-x)*(p-z))^2 := by ring
    rw [eq]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr f₁) (sub_pos.mpr f₂)) (sub_pos.mpr (f₁.trans f₂)))
      (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr na) (sub_ne_zero.mpr nx))
        (sub_ne_zero.mpr nz)))
  have tp : 0<t := by
    by_contra! ht
    have l := mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr ax.le)
    have m := mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr xz.le)
    have r := mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr (ax.trans xz).le)
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos l m) r)) positive
  have outer : 0<(p-a)*(p-z) := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr (f₁.trans f₂).le)
    rw [diff na nz]
    exact mul_pos tp (sub_pos.mpr (ax.trans xz))
  refine ⟨tp,?_⟩
  rcases lt_or_gt_of_ne na with lo|hi
  · exact Or.inl lo
  · exact Or.inr (sub_pos.mp (pos_of_mul_pos_right outer (sub_nonneg.mpr hi.le)))

/-- A positive, order-preserving frame has no finite pole, over any ordered
field. Only the three fixed anchors are required to be distinct. -/
theorem no_finite_pole {A B : Fin 3 → F} {p q t : F}
    (an : ∀ i, p≠A i) (bn : ∀ i, p≠B i)
    (ha : ∀ i, 0<A i ∧ A 0≤A i ∧ A i≤B 2)
    (ax : A 0<B 0) (xz : B 0<B 2)
    (fax : poleMap p q t (A 0)<poleMap p q t (B 0))
    (fxz : poleMap p q t (B 0)<poleMap p q t (B 2))
    (fpos : ∀ i, 0<poleMap p q t (A i))
    (s : sum3 A=sum3 B) (v : prod3 A=prod3 B) (j : pair3 A≠pair3 B)
    (fs : sum3 (poleMap p q t ∘ A)=sum3 (poleMap p q t ∘ B))
    (fv : prod3 (poleMap p q t ∘ A)=prod3 (poleMap p q t ∘ B)) : False := by
  obtain ⟨tp, outside⟩ := ordered_pole_sign ax xz (an 0) (bn 0) (bn 2) fax fxz
  let U := reciprocal p A
  let V := reciprocal p B
  let C := poleProduct p A
  let D := poleProduct p B
  let J := pair3 A-pair3 B
  let S := sum3 A
  let L := 3*p^2-2*S*p+pair3 A
  let M := 3*p^2-2*S*p+pair3 B
  have jn : J≠0 := sub_ne_zero.mpr j
  have cn : C≠0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (an 0)) (sub_ne_zero.mpr (an 1)))
    (sub_ne_zero.mpr (an 2))
  have dn : D≠0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (bn 0)) (sub_ne_zero.mpr (bn 1)))
    (sub_ne_zero.mpr (bn 2))
  have hC : C-D=J*p := by
    dsimp [C,D,J,poleProduct,sum3,pair3,prod3] at *
    linear_combination -p^2*s-v
  have eqA : poleMap p q t ∘ A=(fun i => q+t*U i) := by
    funext i
    simp [poleMap,U,reciprocal,div_eq_mul_inv]
  have eqB : poleMap p q t ∘ B=(fun i => q+t*V i) := by
    funext i
    simp [poleMap,V,reciprocal,div_eq_mul_inv]
  obtain ⟨uS,u2,u3⟩ := reciprocal_data p A an
  obtain ⟨vS,v2,v3⟩ := reciprocal_data p B bn
  rw [←s] at vS v2
  change sum3 U*C=L at uS
  change sum3 V*D=M at vS
  change pair3 U=(3*p-S)/C at u2
  change pair3 V=(3*p-S)/D at v2
  change prod3 U=1/C at u3
  change prod3 V=1/D at v3
  rw [eqA,eqB,(transformed_data U q t).1,(transformed_data V q t).1] at fs
  have hS : sum3 U=sum3 V := by
    apply mul_left_cancel₀ tp.ne'
    linear_combination fs
  have wr : L*D-M*C=0 := by rw [←uS,←vS,hS]; ring
  have hL : L-M=J := by dsimp [L,M,J]; ring
  have cp : C=p*L := by
    apply mul_left_cancel₀ jn
    linear_combination wr+L*hC-C*hL
  have pn : p≠0 := by intro hp; exact cn (by simpa [hp] using cp)
  have crit : p*sum3 U=1 := by
    apply mul_right_cancel₀ cn
    linear_combination p*uS+cp.symm
  rw [eqA,eqB,(transformed_data U q t).2,(transformed_data V q t).2,hS,u2,v2,u3,v3] at fv
  have nd : 1/C-1/D≠0 := by
    intro eq
    have same := (div_eq_div_iff cn dn).mp (sub_eq_zero.mp eq)
    have jz : J*p=0 := by linear_combination -hC-same
    exact (mul_ne_zero jn pn) jz
  have qrel : q*(3*p-S)+t=0 := by
    apply (mul_eq_zero.mp (show (t^2*(1/C-1/D))*(q*(3*p-S)+t)=0 by
      linear_combination fv)).resolve_left (mul_ne_zero (pow_ne_zero _ tp.ne') nd)
  have fp : 0<sum3 (poleMap p q t ∘ A) :=
    add_pos (add_pos (fpos 0) (fpos 1)) (fpos 2)
  have trace : p*sum3 (poleMap p q t ∘ A)=q*S := by
    rw [eqA,(transformed_data U q t).1]
    linear_combination t*crit+qrel
  have sp : 0<S := add_pos (add_pos (ha 0).1 (ha 1).1) (ha 2).1
  rcases lt_or_gt_of_ne pn with hp|hp
  · have qp : 0<q := by
      by_contra! h
      have bad := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0≤S-3*p)
      have rel : q*(S-3*p)=t := by linear_combination -qrel
      rw [rel] at bad
      exact (not_lt_of_ge bad) tp
    have neg := mul_neg_of_neg_of_pos hp fp
    rw [trace] at neg
    exact (not_lt_of_ge (mul_pos qp sp).le) neg
  · rcases outside with left|right
    · have un (i : Fin 3) : U i<0 := div_neg_of_pos_of_neg one_pos (sub_neg.mpr (left.trans_le (ha i).2.1))
      have us : sum3 U<0 := add_neg (add_neg (un 0) (un 1)) (un 2)
      have bad := mul_neg_of_pos_of_neg hp us
      rw [crit] at bad
      exact (not_lt_of_ge zero_le_one) bad
    · have up (i : Fin 3) : 1<p*U i := by
        have den := sub_pos.mpr ((ha i).2.2.trans_lt right)
        change 1<p*(1/(p-A i))
        rw [mul_one_div]
        exact (lt_div_iff₀ den).mpr (by linarith only [(ha i).1])
      unfold sum3 at crit
      nlinarith only [crit,up 0,up 1,up 2]

private theorem affine_scale {A B : Fin 3 → F} {q h : F} (hn : h≠0)
    (s : sum3 A=sum3 B) (v : prod3 A=prod3 B) (j : pair3 A≠pair3 B)
    (fv : prod3 (fun i => q+h*A i)=prod3 (fun i => q+h*B i)) : q=0 := by
  rw [(transformed_data A q h).2,(transformed_data B q h).2,s,v] at fv
  have z : q*(h^2*(pair3 A-pair3 B))=0 := by linear_combination fv
  exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero (pow_ne_zero _ hn) (sub_ne_zero.mpr j))

def project (a b c d x : F) : F := (a*x+b)/(c*x+d)

/-- A real or rational projective transformation between physical profiles
is a positive scaling on the entire affine line. -/
theorem positive_scale {A B : Fin 3 → F} {a b c d : F}
    (det : a*d-b*c≠0)
    (an : ∀ i, c*A i+d≠0) (bn : ∀ i, c*B i+d≠0)
    (ha : ∀ i, 0<A i ∧ A 0≤A i ∧ A i≤B 2)
    (ax : A 0<B 0) (xz : B 0<B 2)
    (fax : project a b c d (A 0)<project a b c d (B 0))
    (fxz : project a b c d (B 0)<project a b c d (B 2))
    (fpos : ∀ i, 0<project a b c d (A i))
    (s : sum3 A=sum3 B) (v : prod3 A=prod3 B) (j : pair3 A≠pair3 B)
    (fs : sum3 (project a b c d ∘ A)=sum3 (project a b c d ∘ B))
    (fv : prod3 (project a b c d ∘ A)=prod3 (project a b c d ∘ B)) :
    ∃ h : F, 0<h ∧ c=0 ∧ b=0 ∧ ∀ x, project a b c d x=h*x := by
  by_cases hc : c=0
  · subst c
    have dn : d≠0 := by simpa using an 0
    have az : a≠0 := by intro h; simp [h] at det
    have hproj (x : F) : project a b 0 d x=b/d+(a/d)*x := by
      unfold project
      field_simp [dn]
      <;> ring
    have fv' : prod3 (fun i => b/d+(a/d)*A i)=prod3 (fun i => b/d+(a/d)*B i) := by
      simpa only [prod3,Function.comp_apply,hproj] using fv
    have bz : b=0 := (div_eq_zero_iff.mp (affine_scale (div_ne_zero az dn) s v j fv')).resolve_right dn
    have hp : 0<(a/d) := by
      rw [hproj (A 0),hproj (B 0)] at fax
      have order := (add_lt_add_iff_left (b/d)).mp fax
      have t : 0<(a/d)*(B 0-A 0) := by rw [mul_sub]; exact sub_pos.mpr order
      exact pos_of_mul_pos_left t (sub_nonneg.mpr ax.le)
    exact ⟨a/d,hp,rfl,bz,fun x => by rw [hproj,bz,zero_div,zero_add]⟩
  · let p := -d/c
    let q := a/c
    let t := (a*d-b*c)/c^2
    have away {x : F} (hn : c*x+d≠0) : p≠x := by
      intro e
      apply hn
      have eq := (div_eq_iff hc).mp e
      linear_combination -eq
    have eq {x : F} (hn : c*x+d≠0) : project a b c d x=poleMap p q t x := by
      have hn' : x*c+d≠0 := by rw [mul_comm x c]; exact hn
      dsimp [project,poleMap,p,q,t]
      rw [show -d/c-x= -(c*x+d)/c by field_simp [hc]; ring]
      field_simp [hc,hn,hn']
      <;> ring
    rw [eq (an 0),eq (bn 0)] at fax
    rw [eq (bn 0),eq (bn 2)] at fxz
    rw [show project a b c d ∘ A=poleMap p q t ∘ A from funext (fun i => eq (an i)),
        show project a b c d ∘ B=poleMap p q t ∘ B from funext (fun i => eq (bn i))] at fs fv
    exact (no_finite_pole (fun i => away (an i)) (fun i => away (bn i))
      ha ax xz fax fxz (fun i => eq (an i) ▸ fpos i) s v j fs fv).elim

end OrderedField

theorem grid_order {g : Grid ℤ} (hg : g∈candidates) :
    (∀ i, 0<cubes (even g) i ∧ cubes (even g) 0≤cubes (even g) i ∧
        cubes (even g) i≤cubes (odd g) 2) ∧
    cubes (even g) 0<cubes (odd g) 0 ∧ cubes (odd g) 0<cubes (odd g) 2 := by
  obtain ⟨ap,ax,_,xb,_,xc,_,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have lift {u v : ℤ} (h : u<v) : (u:ℚ)^3<(v:ℚ)^3 :=
    (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (by exact_mod_cast h)
  have a0 := lift ap
  have ab := lift (ax.trans xb)
  have ac := lift (ax.trans xc)
  have az := lift ((ax.trans xb).trans bz)
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨by simpa [cubes,even] using a0,le_rfl,az.le⟩
    · exact ⟨a0.trans ab,ab.le,(lift bz).le⟩
    · exact ⟨a0.trans ac,ac.le,(lift cz).le⟩
  · exact lift ax
  · exact lift (xb.trans bz)

/-- All candidates, including both single ties, use a, x, and z as
strict anchors. The matrix may have real coefficients. -/
theorem grid_real_scale {g k : Grid ℤ} (hg : g∈candidates) (hk : k∈candidates)
    {a b c d : ℝ} (det : a*d-b*c≠0)
    (an : ∀ i, c*(cubes (even g) i:ℝ)+d≠0)
    (bn : ∀ i, c*(cubes (odd g) i:ℝ)+d≠0)
    (A : ∀ i, (cubes (even k) i:ℝ)=project a b c d (cubes (even g) i:ℝ))
    (B : ∀ i, (cubes (odd k) i:ℝ)=project a b c d (cubes (odd g) i:ℝ)) :
    ∃ h : ℝ, 0<h ∧ c=0 ∧ b=0 ∧ ∀ x, project a b c d x=h*x := by
  obtain ⟨p,ax,xz⟩ := grid_order hg
  obtain ⟨p',ax',xz'⟩ := grid_order hk
  obtain ⟨sg,vg,jg⟩ := physical_equations hg true
  obtain ⟨sk,vk,_⟩ := physical_equations hk true
  change total (cubes (even g))=total (cubes (odd g)) at sg
  change prod (cubes (even g))=prod (cubes (odd g)) at vg
  change pair (cubes (even g))-pair (cubes (odd g))=(SixGaps.gapProduct g:ℚ) at jg
  change total (cubes (even k))=total (cubes (odd k)) at sk
  change prod (cubes (even k))=prod (cubes (odd k)) at vk
  have j : pair (cubes (even g))≠pair (cubes (odd g)) := by
    intro eq
    rw [eq,sub_self] at jg
    exact (show 0<(SixGaps.gapProduct g:ℚ) by
      exact_mod_cast ResidualGapProduct.gapProduct_pos hg.1).ne jg
  apply positive_scale (A := fun i => (cubes (even g) i:ℝ))
    (B := fun i => (cubes (odd g) i:ℝ)) det an bn
  · intro i
    obtain ⟨u,v,w⟩ := p i
    exact ⟨by exact_mod_cast u,by exact_mod_cast v,by exact_mod_cast w⟩
  · exact_mod_cast ax
  · exact_mod_cast xz
  · rw [←A,←B]
    exact_mod_cast ax'
  · rw [←B,←B]
    exact_mod_cast xz'
  · intro i
    rw [←A]
    exact_mod_cast (p' i).1
  · dsimp [sum3,total] at *
    exact_mod_cast sg
  · dsimp [prod3,prod] at *
    exact_mod_cast vg
  · dsimp [pair3,pair] at *
    exact_mod_cast j
  · simp only [sum3,Function.comp_apply,←A,←B]
    unfold total at sk
    exact_mod_cast sk
  · simp only [prod3,Function.comp_apply,←A,←B]
    unfold prod at vk
    exact_mod_cast vk

#print axioms no_finite_pole
#print axioms positive_scale
#print axioms grid_real_scale
end OMA.SemiMagicCubes.WholeSquareScoreFramePositive
