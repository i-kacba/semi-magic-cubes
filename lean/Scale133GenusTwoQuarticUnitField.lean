import Scale133GenusTwoGlobalNormForm
import Scale133GenusTwoGlobalSignature
import Scale133GenusTwoQuarticUnitData

/-! The concrete ordinary unit in the actual division field, with the
integer coordinate triple from the marked-field descent. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitQuartic
open UnitImage CubicUnitData UnitCover Scale133Local
noncomputable section

def c₁ : F := 11840481/257908
def c₂ : F := 1315609/257908
def betaL : L := elem (-4588) c₁ c₂
def gammaL : L := -(1147*θ+betaL+3441)/4

def raw (a b c : F) : L := ι a+ι b*betaL+ι c*gammaL
def val (z : Triple) : L := raw z.x z.y z.z

theorem raw_expansion (a b c : F) :
    raw a b c=elem (a-4588*b+1147/4*c) (c₁*b-(1147+c₁)/4*c) (c₂*b-c₂/4*c) := by
  simp only [raw,betaL,gammaL,elem,map_add,map_sub,map_mul,map_div₀,map_neg,map_ofNat]
  ring

theorem raw_unique {a b c d e f : F} (h : raw a b c=raw d e f) : a=d ∧ b=e ∧ c=f := by
  rw [raw_expansion,raw_expansion] at h
  have H := congrArg cubicBasis.equivFun h
  rw [coordinates,coordinates] at H
  have A := congrFun H 0
  have B := congrFun H 1
  have C := congrFun H 2
  change a-4588*b+1147/4*c=d-4588*e+1147/4*f at A
  change c₁*b-(1147+c₁)/4*c=c₁*e-(1147+c₁)/4*f at B
  change c₂*b-c₂/4*c=c₂*e-c₂/4*f at C
  dsimp only [c₁,c₂] at B C
  have hc : c=f := by linear_combination (36*C-4*B)/1147
  have hb : b=e := by linear_combination (257908/1315609:F)*C+hc/4
  exact ⟨by linear_combination A+4588*hb-(1147/4:F)*hc,hb,hc⟩

theorem raw_spans (w : L) : ∃ a b c : F, raw a b c=w := by
  obtain ⟨a,b,c,h⟩ := exists_coordinates w
  let t := c/c₂
  let z := 4*(c₁*t-b)/1147
  let v := t+z/4
  refine ⟨a+4588*v-1147/4*z,v,z,?_⟩
  rw [h,raw_expansion]
  dsimp only [v,z,t,c₁,c₂]
  congr 1 <;> ring

theorem val_spec (z : Triple) : val z=(z.x:L)+(z.y:L)*betaL+(z.z:L)*gammaL := by
  simp only [val,raw,map_intCast]

theorem theta_poly : θ^3+9*θ^2-6*(257908/1147:L)*θ+(257908/1147:L)^2=0 := by
  have hk : ι (k F)=257908/1147 := by
    rw [show k F=257908/1147 by norm_num [k,N,D],map_div₀,map_ofNat,map_ofNat]
  simpa only [hk] using theta_equation

theorem beta_expression : betaL= -4588+(11840481/257908:L)*θ+(1315609/257908:L)*θ^2 := by
  simp only [betaL,elem,c₁,c₂,map_div₀,map_neg,map_ofNat]

theorem table :
    betaL^2=2631218-1147*betaL+4588*gammaL ∧
    betaL*gammaL=75270728+1147*gammaL ∧
    gammaL^2=37635364+16406*betaL := by
  simp only [gammaL,beta_expression]
  constructor
  · linear_combination ((1315609/257908:L)*(1315609/257908:L)*(θ-9)+(11840481/257908:L)*(1315609/257908:L)+(1315609/257908:L)*(11840481/257908:L))*theta_poly
  constructor
  · linear_combination ((1315609/257908:L)*(-(1315609/257908:L)/4)*(θ-9)+(11840481/257908:L)*(-(1315609/257908:L)/4)+(1315609/257908:L)*(-(1147+(11840481/257908:L))/4))*theta_poly
  · linear_combination ((-(1315609/257908:L)/4)*(-(1315609/257908:L)/4)*(θ-9)+(-(1147+(11840481/257908:L))/4)*(-(1315609/257908:L)/4)+(-(1315609/257908:L)/4)*(-(1147+(11840481/257908:L))/4))*theta_poly

theorem val_mul (x z : Triple) : val (mul x z)=val x*val z := by
  simp only [val_spec,mul]
  push_cast
  linear_combination -(x.y:L)*z.y*table.1-((x.y:L)*z.z+(x.z:L)*z.y)*table.2.1-(x.z:L)*z.z*table.2.2

theorem norm_val (z : Triple) : Algebra.norm F (val z)=(CubicUnitData.norm z:F) := by
  rw [val,raw_expansion,norm_elem]
  dsimp only [normForm,c₁,c₂,CubicUnitData.norm,mul,adj]
  push_cast
  norm_num [k,N,D]
  ring

theorem norm_u : Algebra.norm F (val u)=1 := by rw [norm_val,norm_one,Int.cast_one]

theorem u_ne : val u≠0 := by
  let : Module.Finite F L := Module.finite_of_finrank_pos (by rw [cubic_relative_degree]; decide)
  intro h; have n := norm_u; rw [h,Algebra.norm_zero] at n; exact zero_ne_one n

def fieldUnit : Lˣ := Units.mk0 (val u) u_ne
def unitClass : Classes L := (fieldUnit:Classes L)

theorem prior_frame : val small*(val prior)^2=(offset:L)^2*val u := by
  rw [pow_two,←val_mul,←val_mul,prior_certificate]
  simp only [val_spec,Int.cast_mul,Int.cast_pow]
  ring

theorem off_ne : (offset:L)≠0 := by exact_mod_cast (by decide +kernel : offset≠0)

theorem prior_nonzero : val prior≠0 := by
  intro h
  have H := prior_frame
  rw [h,zero_pow (by decide : 2≠0),mul_zero] at H
  exact mul_ne_zero (pow_ne_zero _ off_ne) u_ne H.symm

def adjust : L := val prior/(offset:L)

theorem adjust_ne : adjust≠0 := div_ne_zero prior_nonzero off_ne

theorem adjusted_unit : val u=val small*adjust^2 := by
  rw [adjust,div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ off_ne),mul_comm (val u)]
  exact prior_frame.symm

theorem neg_theta_square : (1+betaL/1147)^2= -θ := by
  have h := table.1
  dsimp only [gammaL] at h
  linear_combination h/1147^2

theorem soluble_iff_frame : unitClass∈solubleClasses ↔
    ∃ (x : F) (z : L), val small*z^2=ι x-θ := by
  rw [soluble_iff_image]
  change (∃ P : G, squareClass P=(fieldUnit:Classes L)) ↔ _
  rw [image_iff_quadrics fieldUnit ⟨1,by simpa only [fieldUnit,Units.val_mk0,one_pow] using norm_u⟩,←affine_quadrics]
  change ((∃ t : L, val u=t^2) ∨ ∃ (x : F) (z : L), val u*z^2=ι x-θ) ↔ _
  constructor
  · intro h
    obtain ⟨x,z,hz⟩ : ∃ (x : F) (z : L), val u*z^2=ι x-θ := by
      rcases h with ⟨t,ht⟩|h
      · have tn : t≠0 := by intro z; exact u_ne (by simp [ht,z])
        refine ⟨0,(1+betaL/1147)/t,?_⟩
        rw [ht,div_pow,map_zero,zero_sub,←neg_theta_square]
        field_simp
      · exact h
    exact ⟨x,adjust*z,by rw [mul_pow,←mul_assoc,←adjusted_unit,hz]⟩
  · rintro ⟨x,z,h⟩
    refine Or.inr ⟨x,z/adjust,?_⟩
    rw [adjusted_unit,div_pow,←h]
    field_simp [adjust_ne]

theorem class_identification (w : Lˣ) (B C : L) (hB : B=elem (-4588) c₁ c₂)
    (hC : C= -(1147*θ+B+3441)/4)
    (hw : (w:L)=(u.x:L)+(u.y:L)*B+(u.z:L)*C) : (w:Classes L)=unitClass := by
  have e : w=fieldUnit := Units.ext (by simp only [hw,hB,hC,fieldUnit,Units.val_mk0,val_spec,betaL,gammaL])
  rw [e]; rfl

#print axioms c₁
#print axioms c₂
#print axioms betaL
#print axioms gammaL
#print axioms raw
#print axioms val
#print axioms raw_expansion
#print axioms raw_unique
#print axioms raw_spans
#print axioms val_spec
#print axioms theta_poly
#print axioms beta_expression
#print axioms table
#print axioms val_mul
#print axioms norm_val
#print axioms norm_u
#print axioms u_ne
#print axioms fieldUnit
#print axioms unitClass
#print axioms prior_frame
#print axioms off_ne
#print axioms prior_nonzero
#print axioms adjust
#print axioms adjust_ne
#print axioms adjusted_unit
#print axioms neg_theta_square
#print axioms soluble_iff_frame
#print axioms class_identification

end
end OMA.SemiMagicCubes.Scale133Global.UnitQuartic
