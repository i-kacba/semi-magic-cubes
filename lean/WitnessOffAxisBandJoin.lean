import AdditiveGrid
import WitnessCubeClassJoin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A complete band and a scaled ordered triple from a distinct archived support. -/

namespace OMA.WitnessOffAxisBandJoin

abbrev I := Fin 3
abbrev Cell := I × I
abbrev Grid := I → I → ℚ
abbrev Triple := ℚ × ℚ × ℚ
abbrev Band := Triple × Triple

def archive : List Grid := [
  !![51,72,115; 162,165,178; 0,618,619], -- archive-1
  !![51,72,675; 162,165,678; 214,0,682], -- archive-2
  !![51,115,675; 162,178,678; 214,0,682], -- archive-3
  !![119,168,668; 222,241,0; 378,385,705], -- archive-4
  !![72,115,675; 165,178,678; 618,619,0], -- archive-5
  !![138,360,696; 415,487,0; 570,612,804], -- archive-6
  !![72,186,1191; 198,240,0; 326,344,1199], -- archive-7
  !![74,291,555; 333,394,592; 1221,0,1258], -- archive-8
  !![357,504,805; 666,723,0; 1134,1155,1246], -- archive-9
  !![70,630,915; 700,840,1035; 1366,0,1491], -- archive-10
  !![119,168,1575; 222,241,0; 378,385,1582], -- archive-11
  !![32,0,1004; 459,648,1035; 1458,1485,1602], -- archive-12
  !![8,332,674; 564,600,786; 0,1923,1947], -- archive-13
  !![396,590,0; 625,729,1080; 1840,1854,1935], -- archive-14
  !![26,117,429; 195,208,442; 0,2070,2076], -- archive-15
  !![59,176,1227; 762,765,1318; 2166,0,2290], -- archive-16
  !![59,699,1227; 762,922,1318; 2166,0,2290], -- archive-17
  !![204,438,621; 555,627,738; 0,2395,2404], -- archive-18
  !![60003802119744134793770469727836744947733351814353320049745230958210493674763314551463876846875,195803839799200991449605060909021154505327428921779482073839328381385832424306053296298536520625,3839119766031787262340924047819736753328204788789459734282273161759645546831498753277182347051953; 215438416636237364103810506893989439281921931788021812259368628565454436600147461246503709885625,258583056131056681059446978308944523218878601911035601029613423035709029022548020388225373634375,0; 1103000919577875276739186356272814462959030448189009934682999341591547511156098474885091158890575,1104994913753849160495480932142739839013183538618146903264788097346284740236421674286167692484325,3869227060731814144201228546485214104102968312266019868496814324373943307796719630986718581364453], -- R69
  !![1875594749361669089502980057035024227296523217195268603084676246720000,2947153342346402824105312094335116098838515986860276898208062272000000,5246649078029345540124525113018251718334437266550365846399190164800000; 6032605185274690970421190404049419695255719828611145881774722728187329,0,7096412134732781725529078481174025020312039647527861377198722728187329; 7995401384163868319473094905932105939996640179648647545346436246720000,8093270991077336226471002794734645467978613453318144434557539840000000,8657705159733669583096904001775945155951598515392472872434799764800000], -- R70-first
  !![1875594749361669089502980057035024227296523217195268603084676246720000,4058495591610551172799566802917373504385989935576805142328506880000000,5246649078029345540124525113018251718334437266550365846399190164800000; 6032605185274690970421190404049419695255719828611145881774722728187329,0,7096412134732781725529078481174025020312039647527861377198722728187329; 7995401384163868319473094905932105939996640179648647545346436246720000,8297974785068646244045590945713021758757415431434644630431425728000000,8657705159733669583096904001775945155951598515392472872434799764800000], -- R70-second
]

def row (g : Grid) (trans : Bool) (i : I) : Triple :=
  if trans then (g 0 i,g 1 i,g 2 i) else (g i 0,g i 1,g i 2)

def Ordered (r : Triple) : Prop := 0<r.1 ∧ r.1<r.2.1 ∧ r.2.1<r.2.2
instance (r : Triple) : Decidable (Ordered r) := by unfold Ordered; infer_instance

def gap (r : Triple) : ℚ := r.2.1^3-r.1^3
def span (r : Triple) : ℚ := r.2.2^3-r.1^3
def shape (r : Triple) : ℚ := gap r/span r

def IsBand (r s : Triple) : Prop :=
  Ordered r ∧ Ordered s ∧ gap r=gap s ∧ span r=span s
instance (r s : Triple) : Decidable (IsBand r s) := by unfold IsBand; infer_instance

def readBand (g : Grid) (trans : Bool) (i j : I) : Option Band :=
  let r := row g trans i
  let s := row g trans j
  if i<j ∧ IsBand r s then some (r,s) else none

def bands (g : Grid) : List Band :=
  [false,true].flatMap fun trans =>
    (List.finRange 3).flatMap fun i => (List.finRange 3).filterMap (readBand g trans i)

theorem bands_exact {g : Grid} {b : Band} :
    b∈bands g ↔ ∃ trans i j, readBand g trans i j=some b := by
  constructor
  · intro hm
    obtain ⟨trans,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨j,_,he⟩ := List.mem_filterMap.mp hm
    exact ⟨trans,i,j,he⟩
  · rintro ⟨trans,i,j,he⟩
    exact List.mem_flatMap.mpr ⟨trans,by cases trans <;> simp,List.mem_flatMap.mpr
      ⟨i,by simp,List.mem_filterMap.mpr ⟨j,by simp,he⟩⟩⟩

def cells : List Cell :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map (i,·)

theorem mem_cells (p : Cell) : p∈cells :=
  List.mem_flatMap.mpr ⟨p.1,by simp,List.mem_map.mpr ⟨p.2,by simp,rfl⟩⟩

def offAxis (a b c : Cell) : Prop :=
  ¬ (a.1=b.1 ∧ b.1=c.1) ∧ ¬ (a.2=b.2 ∧ b.2=c.2)
instance (a b c : Cell) : Decidable (offAxis a b c) := by unfold offAxis; infer_instance

def readTriple (g : Grid) (a b c : Cell) : Option Triple :=
  let t := (g a.1 a.2,g b.1 b.2,g c.1 c.2)
  if Ordered t ∧ offAxis a b c then some t else none

def triples (g : Grid) : List Triple :=
  cells.flatMap fun a => cells.flatMap fun b => cells.filterMap (readTriple g a b)

theorem triples_exact {g : Grid} {t : Triple} :
    t∈triples g ↔ ∃ a b c, readTriple g a b c=some t := by
  simp [triples,List.mem_flatMap,List.mem_filterMap,mem_cells]

theorem order_band {g : Grid} {b : Band} (h : b∈bands g) : Ordered b.1 := by
  obtain ⟨trans,i,j,he⟩ := bands_exact.mp h
  unfold readBand at he
  dsimp only at he
  split at he
  · rename_i ht
    cases he
    exact ht.2.1
  · cases he

theorem order_triple {g : Grid} {t : Triple} (h : t∈triples g) : Ordered t := by
  obtain ⟨a,b,c,he⟩ := triples_exact.mp h
  unfold readTriple at he
  dsimp only at he
  split at he
  · rename_i ht
    cases he
    exact ht.1
  · cases he

theorem scaled_shape {x y : Triple} {s : ℚ} (sp : 0<s) (hy : Ordered y)
    (h : gap x=s^3*gap y) (k : span x=s^3*span y) : shape x=shape y := by
  have hn : span y≠0 := sub_ne_zero.mpr
    (((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (hy.2.1.trans hy.2.2)).ne')
  unfold shape
  rw [h,k]
  field_simp [sp.ne',hn]

def bandKeys (i : Fin archive.length) := (bands (archive.get i)).map fun b => shape b.1
def tripleKeys (i : Fin archive.length) := (triples (archive.get i)).map shape

def pack (i : Fin archive.length) := (i,bandKeys i,tripleKeys i)
def bank := (List.finRange archive.length).map pack

theorem pack_mem (i : Fin archive.length) : pack i∈bank :=
  List.mem_map.mpr ⟨i,by simp,rfl⟩

def separate : Bool :=
  bank.all fun (i,bs,_) => bank.all fun (j,_,ts) =>
    (i==j) || bs.all (fun b => !(ts.contains b))

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem counts : archive.length=21 ∧
    archive.all (fun g => decide ((bands g).length=2 ∧ (triples g).length=52))=true := by
  decide +kernel

theorem separated : separate=true := by decide +kernel

theorem no_paste (i j : Fin archive.length) (hne : i≠j) (b : Band) (t : Triple)
    (hb : b∈bands (archive.get i)) (ht : t∈triples (archive.get j)) :
    ¬∃ s : ℚ, 0<s ∧ gap b.1=s^3*gap t ∧ span b.1=s^3*span t := by
  rintro ⟨s,sp,h,k⟩
  have he := scaled_shape sp (order_triple ht) h k
  have row := List.all_eq_true.mp separated (pack i) (pack_mem i)
  have both := List.all_eq_true.mp row (pack j) (pack_mem j)
  have all : (bandKeys i).all (fun b => !((tripleKeys j).contains b))=true := by
    simpa [pack,hne] using both
  have bm : shape b.1∈bandKeys i := List.mem_map.mpr ⟨b,hb,rfl⟩
  have tm : shape t∈tripleKeys j := List.mem_map.mpr ⟨t,ht,rfl⟩
  have bad := List.all_eq_true.mp all (shape b.1) bm
  rw [he,List.contains_iff_mem.mpr tm] at bad
  contradiction

def control : Grid := !![51,162,2004/7;72,165,618;115,178,619]

def controlDonor : Triple := (119,378,668)
def controlBand : Band := ((72,165,618),(115,178,619))

theorem control_setup :
    readBand (archive.get ⟨0,by decide⟩) true 1 2=some controlBand ∧
    readTriple (archive.get ⟨3,by decide⟩) (0,0) (2,0) (0,2)=some controlDonor ∧
    row control false 0=(3/7*controlDonor.1,3/7*controlDonor.2.1,3/7*controlDonor.2.2) ∧
    gap controlBand.1=gap (row control false 0) ∧
    span controlBand.1-span (row control false 0)=72827337141/343 ∧
    (∀ i j, 0<control i j) ∧ (Function.uncurry control).Injective := by
  decide +kernel

def controlSquare : Grid := fun i j =>
  let c := OMA.SemiMagicCubes.cell (i,j)
  control c.1 c.2 ^ 3

theorem control_sums :
    (∑ j, controlSquare 0 j)=(∑ j, controlSquare 1 j) ∧
    (∑ j, controlSquare 0 j)=(∑ i, controlSquare i 0) ∧
    (∑ i, controlSquare i 0)=(∑ i, controlSquare i 1) ∧
    (∑ j, controlSquare 2 j)=(∑ i, controlSquare i 2) ∧
    (∑ j, controlSquare 0 j)-(∑ j, controlSquare 2 j)=72827337141/343 := by
  decide +kernel

def pairLo : I → I := ![1,0,0]
def pairHi : I → I := ![2,2,1]

def ratio (g : Grid) (c : Cell) : ℚ :=
  g (pairLo c.1) (pairLo c.2)*g (pairHi c.1) (pairHi c.2)/
    (g (pairLo c.1) (pairHi c.2)*g (pairHi c.1) (pairLo c.2))

def radicand (g : Grid) (c : Cell) : ℕ :=
  let q := ratio g c
  q.num.natAbs^3+2*q.den^3

def primes : I → ℕ := ![5,11,29]
def places : I → Cell := ![(2,1),(0,1),(0,2)]

def controlMinor : Matrix I I (ZMod 3) :=
  fun i j => padicValNat (primes i) (radicand control (places j))

theorem control_rank :
    (∀ i, (primes i).Prime) ∧ controlMinor=(1:Matrix I I (ZMod 3)) := by
  decide +kernel

theorem det_two_columns (a b x y : I → ZMod 3) :
    (show Matrix I I (ZMod 3) from fun i j => a i*x j+b i*y j).det=0 := by
  rw [Matrix.det_fin_three]
  ring

theorem control_outside_plane :
    ¬∃ x y : I → ZMod 3, ∀ i, ∃ a b : ZMod 3, ∀ j, controlMinor i j=a*x j+b*y j := by
  rintro ⟨x,y,h⟩
  choose a b e using h
  have em : controlMinor=(show Matrix I I (ZMod 3) from fun i j => a i*x j+b i*y j) :=
    funext fun i => funext (e i)
  have hz : controlMinor.det=0 := by rw [em,det_two_columns]
  rw [control_rank.2,Matrix.det_one] at hz
  exact one_ne_zero hz

end OMA.WitnessOffAxisBandJoin

#print axioms OMA.WitnessOffAxisBandJoin.bands_exact
#print axioms OMA.WitnessOffAxisBandJoin.triples_exact
#print axioms OMA.WitnessOffAxisBandJoin.scaled_shape
#print axioms OMA.WitnessOffAxisBandJoin.counts
#print axioms OMA.WitnessOffAxisBandJoin.separated
#print axioms OMA.WitnessOffAxisBandJoin.no_paste
#print axioms OMA.WitnessOffAxisBandJoin.control_setup
#print axioms OMA.WitnessOffAxisBandJoin.control_sums
#print axioms OMA.WitnessOffAxisBandJoin.control_rank
#print axioms OMA.WitnessOffAxisBandJoin.control_outside_plane
