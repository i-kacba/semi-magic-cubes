import EdgeProductTwoAdic
import EdgeProductThreeControls
import EdgeProductFiveAdic
import EdgeProductSevenAdic

/-!
# One grid per mask, realized at 2, 3, 5 and 7 simultaneously

For each of the 25 labelled 9/27 patterns, `sims` gives six integer marks whose nine cells
`r i - c j` are positive, pairwise distinct and strictly increasing along rows and columns. With
these same cells there are cube roots in `ℤ_[2]`, `ℤ_[3]`, `ℤ_[5]` and `ℤ_[7]` whose nine rectangle
edge products lie in `D · ℚ_p^{*4}`, with one class table `D ∈ {9, 27}` at all four primes; its
class-27 rectangles run through the 25 patterns (`simultaneous_mask_controls`, `sims_cover`).
This is a statement about the four places `2, 3, 5, 7` only, not a global realization.

Construction: each grid is congruent, cell by cell modulo `p^(3k+K)`, to the certificate with the
same class table in `EdgeProductTwoAdic`, `EdgeProductThreeControls`, `EdgeProductFiveAdic` and
`EdgeProductSevenAdic` (CRT on the marks, then growth multiples of the product of the four
moduli for order and distinctness; `simultaneous_mask_controls.py`). `transfer` shows such a cell
satisfies the same certificate with the unit part `u` replaced by `cell / p^(3k)` and the same
approximate roots `w`; the four existing `grid_realize` theorems then apply unchanged. At 7 the
roots are therefore the branches fixed by the 7-adic certificate's `w` (listed per grid below,
in the convention of `edge_product_seven_adic.py`); at 2, 3 and 5 cube roots are unique.
-/

namespace OMA.SemiMagicCubes.SimultaneousMasks

open OMA.SemiMagicCubes

/-- Moving a certified cell by a multiple of `b^(3k+K)` keeps its certificate: the cell is still
`(b³)^k` times an integer `u'` with `w³ ≡ u' (mod b^K)`. -/
theorem transfer {b B old new u w : ℤ} {k K : ℕ} (hb : b ≠ 0) (hB : B = b ^ 3)
    (h1 : old = B ^ k * u) (h3 : (w ^ 3 - u) % b ^ K = 0)
    (hc : (new - old) % b ^ (3 * k + K) = 0) :
    new = B ^ k * (new / B ^ k) ∧ (w ^ 3 - new / B ^ k) % b ^ K = 0 := by
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hc
  have hBk : B ^ k ≠ 0 := pow_ne_zero _ (by rw [hB]; exact pow_ne_zero _ hb)
  have e : b ^ (3 * k + K) = B ^ k * b ^ K := by rw [hB, ← pow_mul, ← pow_add]
  have hnew : new = B ^ k * (u + b ^ K * t) := by
    rw [e] at ht; linear_combination ht + h1
  have hdiv : new / B ^ k = u + b ^ K * t := by
    rw [hnew, Int.mul_ediv_cancel_left _ hBk]
  refine ⟨by rw [hdiv]; exact hnew, ?_⟩
  rw [hdiv]
  apply Int.emod_eq_zero_of_dvd
  rw [show w ^ 3 - (u + b ^ K * t) = (w ^ 3 - u) - b ^ K * t by ring]
  exact dvd_sub (Int.dvd_of_emod_eq_zero h3) (dvd_mul_right _ _)

/-- Six marks and the positions of the four local certificates they are congruent to. -/
structure Sim where
  r : Fin 3 → ℤ
  c : Fin 3 → ℤ
  i2 : Fin TwoAdic.controls.length
  i3 : Fin ThreeControls.controls.length
  i5 : Fin FiveAdic.controls.length
  i7 : Fin SevenAdic.controls.length

def Sim.X2 (S : Sim) : TwoAdic.Control := TwoAdic.controls.get S.i2
def Sim.X3 (S : Sim) : ThreeControls.Control := ThreeControls.controls.get S.i3
def Sim.X5 (S : Sim) : FiveAdic.Control := FiveAdic.controls.get S.i5
def Sim.X7 (S : Sim) : SevenAdic.Control := SevenAdic.controls.get S.i7

/-- The common class table. -/
def Sim.D (S : Sim) : Fin 3 → Fin 3 → ℤ := S.X3.D

/-- Positive, increasing, distinct cells, congruent cell by cell to each local certificate
modulo `p^(3k+K)`, with one class table at all four primes. -/
def Sim.Valid (S : Sim) : Prop :=
  (∀ i j, 0 < S.r i - S.c j) ∧
  (∀ (i : Fin 3) (j : Fin 2), S.r i - S.c j.castSucc < S.r i - S.c j.succ) ∧
  (∀ (i : Fin 2) (j : Fin 3), S.r i.castSucc - S.c j < S.r i.succ - S.c j) ∧
  (∀ i j i' j', S.r i - S.c j = S.r i' - S.c j' → i = i' ∧ j = j') ∧
  (∀ i j, ((S.r i - S.c j) - (S.X2.r i - S.X2.c j)) % 2 ^ (3 * S.X2.k i j + S.X2.K) = 0) ∧
  (∀ i j, ((S.r i - S.c j) - (S.X3.r i - S.X3.c j)) % 3 ^ (3 * S.X3.k i j + S.X3.K) = 0) ∧
  (∀ i j, ((S.r i - S.c j) - (S.X5.r i - S.X5.c j)) % 5 ^ (3 * S.X5.k i j + S.X5.K) = 0) ∧
  (∀ i j, ((S.r i - S.c j) - (S.X7.r i - S.X7.c j)) % 7 ^ (3 * S.X7.k i j + S.X7.K) = 0) ∧
  (∀ R C, S.X2.D R C = S.D R C ∧ S.X5.D R C = S.D R C ∧ S.X7.D R C = S.D R C)

instance (S : Sim) : Decidable S.Valid := by unfold Sim.Valid; infer_instance

/-! ## The 25 grids (printed by `simultaneous_mask_controls.py --lean`) -/

def sims : List Sim := [
  -- mask 000000000 (bit 3R+C), 7-adic branches [[1, 2, 1], [1, 2, 1], [0, 1, 0]]
  { r := ![597593443361888870992090367293548812500125, 1186478062472126685331026161664128917187625, 1721866945219001387617714965594334112500125],
    c := ![15551026120525247809474487192535400390656, -137785257651654223124529304836364739890500, -286382519643148460655600311210815429687172],
    i2 := ⟨0, by decide⟩, i3 := ⟨0, by decide⟩, i5 := ⟨0, by decide⟩, i7 := ⟨0, by decide⟩ },
  -- mask 000011011 (bit 3R+C), 7-adic branches [[2, 2, 2], [1, 0, 0], [1, 0, 0]]
  { r := ![126281555588265539061259513310721851200320, 248833368977835360399358834636989289353216, 360075975466160200036492734749062823890944],
    c := ![1986094093941781681278699569705983672320, -24957197540658539204330113424711454248703, -68021977663090980394315306110195925647167],
    i2 := ⟨1, by decide⟩, i3 := ⟨9, by decide⟩, i5 := ⟨1, by decide⟩, i7 := ⟨1, by decide⟩ },
  -- mask 000101101 (bit 3R+C), 7-adic branches [[2, 2, 2], [0, 1, 0], [0, 1, 0]]
  { r := ![126281555588265539061259513310721851200320, 248833368977835360399358834636989289353216, 360075975466160200036492734749062823890944],
    c := ![1126933656780037266115478732518748631297, -24098037103496794789166892587524219207680, -68021977663090980394315306110195925647167],
    i2 := ⟨2, by decide⟩, i3 := ⟨7, by decide⟩, i5 := ⟨2, by decide⟩, i7 := ⟨2, by decide⟩ },
  -- mask 000110110 (bit 3R+C), 7-adic branches [[2, 2, 2], [0, 0, 1], [0, 0, 1]]
  { r := ![8654961045638839988867597320000320, 17292484376354929894170115330953216, 25553817495417755295533977665490944],
    c := ![652711073599302468751491625431297, -2374432525260744801045585396367167, -4381091718650947866962880553287680],
    i2 := ⟨3, by decide⟩, i3 := ⟨5, by decide⟩, i5 := ⟨3, by decide⟩, i7 := ⟨3, by decide⟩ },
  -- mask 011000011 (bit 3R+C), 7-adic branches [[1, 0, 0], [2, 2, 2], [1, 0, 0]]
  { r := ![90628376375934178783003935046690172982153216, 175817680535659312515232648329789631086400320, 265909198124377639425112314036813097435090944],
    c := ![2176920360504855100907742909549173350072320, -19503764089023014090518267818185875230248703, -43578657494158340405139129528831298568847167],
    i2 := ⟨4, by decide⟩, i3 := ⟨8, by decide⟩, i5 := ⟨4, by decide⟩, i7 := ⟨4, by decide⟩ },
  -- mask 011011000 (bit 3R+C), 7-adic branches [[1, 0, 0], [1, 0, 0], [2, 2, 2]]
  { r := ![90628376375934178783003935046690172982153216, 179584381218886789068183724022817417691090944, 262142497441150162872161238343785310830400320],
    c := ![2176920360504855100907742909549173350072320, -19503764089023014090518267818185875230248703, -43578657494158340405139129528831298568847167],
    i2 := ⟨7, by decide⟩, i3 := ⟨3, by decide⟩, i5 := ⟨7, by decide⟩, i7 := ⟨7, by decide⟩ },
  -- mask 101000101 (bit 3R+C), 7-adic branches [[0, 1, 0], [2, 2, 2], [0, 1, 0]]
  { r := ![90628376375934178783003935046690172982153216, 175817680535659312515232648329789631086400320, 265909198124377639425112314036813097435090944],
    c := ![8198956091667145625119711347116664975831297, -25525799820185304614730236255753366856007680, -43578657494158340405139129528831298568847167],
    i2 := ⟨5, by decide⟩, i3 := ⟨6, by decide⟩, i5 := ⟨5, by decide⟩, i7 := ⟨5, by decide⟩ },
  -- mask 101101000 (bit 3R+C), 7-adic branches [[0, 1, 0], [0, 1, 0], [2, 2, 2]]
  { r := ![90628376375934178783003935046690172982153216, 179584381218886789068183724022817417691090944, 262142497441150162872161238343785310830400320],
    c := ![8198956091667145625119711347116664975831297, -25525799820185304614730236255753366856007680, -43578657494158340405139129528831298568847167],
    i2 := ⟨8, by decide⟩, i3 := ⟨2, by decide⟩, i5 := ⟨8, by decide⟩, i7 := ⟨8, by decide⟩ },
  -- mask 110000110 (bit 3R+C), 7-adic branches [[0, 0, 1], [2, 2, 2], [0, 0, 1]]
  { r := ![9112961321231456302743239938953216, 16834484100762313580294472712000320, 25241555686997139422537430695890944],
    c := ![132143714126988224107020841431297, -2062170716840128928049038426767167, -4381091718650947866962880553287680],
    i2 := ⟨6, by decide⟩, i3 := ⟨4, by decide⟩, i5 := ⟨6, by decide⟩, i7 := ⟨6, by decide⟩ },
  -- mask 110110000 (bit 3R+C), 7-adic branches [[0, 0, 1], [0, 0, 1], [2, 2, 2]]
  { r := ![9112961321231456302743239938953216, 17374294440294281704107102273490944, 25534574515358101416365818888000320],
    c := ![132143714126988224107020841431297, -2062170716840128928049038426767167, -4381091718650947866962880553287680],
    i2 := ⟨9, by decide⟩, i3 := ⟨1, by decide⟩, i5 := ⟨9, by decide⟩, i7 := ⟨9, by decide⟩ },
  -- mask 000111111 (bit 3R+C), 7-adic branches [[1, 2, 0], [1, 1, 2], [2, 2, 0]]
  { r := ![319044340045038645278239169244244654458149637718200683593728, 644852628304795484816979284315440521342963614196653075308695, 951339465844893408913397096388611700820609476489915282339945],
    c := ![11941976418752389770567119794038221821503985900878896824320, -61920126967329471867284815302873825769417416133880615239680, -166232345036705116997058145808801542848182069396997071175680],
    i2 := ⟨13, by decide⟩, i3 := ⟨15, by decide⟩, i5 := ⟨13, by decide⟩, i7 := ⟨13, by decide⟩ },
  -- mask 011011011 (bit 3R+C), 7-adic branches [[1, 1, 2], [2, 1, 2], [0, 2, 0]]
  { r := ![130394255399972130679710507357152555774755644910016014099121103175680, 248401049657323923326698716486305832947021926725577416133880615239680, 360102438362578118143678645082207041230274822028982069396997071175680],
    c := ![5985741194377212822407445402371017240582133873370362281799316406272, -24077005322542056685362134436166502732593565986803614196653075308695, -62436724129653096297106881339085827773974031239809476489915282339945],
    i2 := ⟨10, by decide⟩, i3 := ⟨13, by decide⟩, i5 := ⟨10, by decide⟩, i7 := ⟨10, by decide⟩ },
  -- mask 101101101 (bit 3R+C), 7-adic branches [[1, 1, 2], [1, 2, 2], [2, 0, 0]]
  { r := ![130394255399972130679710507357152555774755644910016014099121103175680, 248401049657323923326698716486305832947021926725577416133880615239680, 360102438362578118143678645082207041230274822028982069396997071175680],
    c := ![2530662299949052929856490850131380041990923423756385803346924691305, -32553180206356620249936894628493883792486784337189637718200683593728, -62436724129653096297106881339085827773974031239809476489915282339945],
    i2 := ⟨11, by decide⟩, i3 := ⟨12, by decide⟩, i5 := ⟨11, by decide⟩, i7 := ⟨11, by decide⟩ },
  -- mask 110110110 (bit 3R+C), 7-adic branches [[1, 2, 1], [1, 2, 2], [2, 0, 0]]
  { r := ![1507254709078513087303094993002667180016444910016014099121103175680, 2965737581708555149297041632906764482220544325577416133880615239680, 4537531100654876622564642724650401641542713228982069396997071175680],
    c := ![45119545383489741408546968604695441071269023756385803346924691305, -364962786305827139261835837827420728677938629249476489915282339945, -773644348006546619961332542956529229095260947749637718200683593728],
    i2 := ⟨12, by decide⟩, i3 := ⟨11, by decide⟩, i5 := ⟨12, by decide⟩, i7 := ⟨12, by decide⟩ },
  -- mask 111000111 (bit 3R+C), 7-adic branches [[1, 1, 2], [1, 2, 0], [2, 2, 0]]
  { r := ![122564854480270885683879056416336670346549554507763614196653075308695, 249762689441394231597021440366566305056049720493349637718200683593728, 367836757526482572690861618316410981629939316820609476489915282339945],
    c := ![2377972247155762202510201377118260556896513021503985900878896824320, -28049317352760233687444851078601403742278369769417416133880615239680, -68223564958589766311607174390682606851999085248182069396997071175680],
    i2 := ⟨14, by decide⟩, i3 := ⟨14, by decide⟩, i5 := ⟨14, by decide⟩, i7 := ⟨14, by decide⟩ },
  -- mask 111111000 (bit 3R+C), 7-adic branches [[1, 1, 2], [2, 2, 0], [1, 2, 0]]
  { r := ![122564854480270885683879056416336670346549554507763614196653075308695, 240970339264517656047542865240769228305405265185409476489915282339945, 364697853925116424783214478697641040122099343328549637718200683593728],
    c := ![2377972247155762202510201377118260556896513021503985900878896824320, -28049317352760233687444851078601403742278369769417416133880615239680, -68223564958589766311607174390682606851999085248182069396997071175680],
    i2 := ⟨15, by decide⟩, i3 := ⟨10, by decide⟩, i5 := ⟨15, by decide⟩, i7 := ⟨15, by decide⟩ },
  -- mask 011111111 (bit 3R+C), 7-adic branches [[2, 1, 0], [2, 1, 0], [1, 1, 0]]
  { r := ![7872087057224529146251469037168488911761374541178542737057581543922424316416000, 15303007904130171372562653682740032408791726548387137727020472288145141923840000, 23113466774255421943729015457474124954997850928473976196861073376145141923840000],
    c := ![580347025154894187524937040402496790930532169490809660148881376145141923840000, -1839391181314938588790821076854574210303492016421920305769820511341094970687625, -4427097084079726312132592313868893553480242924348858020082050561904906076160000],
    i2 := ⟨16, by decide⟩, i3 := ⟨24, by decide⟩, i5 := ⟨16, by decide⟩, i7 := ⟨16, by decide⟩ },
  -- mask 101111111 (bit 3R+C), 7-adic branches [[1, 2, 0], [1, 2, 0], [1, 1, 0]]
  { r := ![7872087057224529146251469037168488911761374541178542737057581543922424316416000, 15303007904130171372562653682740032408791726548387137727020472288145141923840000, 23113466774255421943729015457474124954997850928473976196861073376145141923840000],
    c := ![72054157571712788794889322394011995545179752855314894230179488658905029312375, -2094698555539291491316819102498378583461143042986425539851118623854858076160000, -4427097084079726312132592313868893553480242924348858020082050561904906076160000],
    i2 := ⟨17, by decide⟩, i3 := ⟨23, by decide⟩, i5 := ⟨17, by decide⟩, i7 := ⟨17, by decide⟩ },
  -- mask 110111111 (bit 3R+C), 7-adic branches [[1, 0, 2], [1, 0, 2], [1, 0, 1]]
  { r := ![94677186962605707532484611080358491415969101178542737057581543922424316416000, 193276535608561781616647192330249152575958279587137727020472288145141923840000, 285258068233533012974756709044558509774544074073976196861073376145141923840000],
    c := ![1062012313870955645331435289664091034916456855314894230179488658905029312375, -19490914738793961709194891040220572382200019071622820082050561904906076160000, -48686839646279145106592172749433252676974620263660739851118623854858076160000],
    i2 := ⟨18, by decide⟩, i3 := ⟨22, by decide⟩, i5 := ⟨18, by decide⟩, i7 := ⟨18, by decide⟩ },
  -- mask 111011111 (bit 3R+C), 7-adic branches [[2, 1, 0], [2, 1, 0], [1, 1, 0]]
  { r := ![7924627741132271789851485453973859045149247940396353727020472288145141923840000, 16014067462029963030218683009586951443946856592369326737057581543922424316416000, 23294859211517542303652158076788496132238548170073976196861073376145141923840000],
    c := ![761739462417014547448079659716867968171229411090809660148881376145141923840000, -1657998744052818228867678457540203033062794774821920305769820511341094970687625, -4427097084079726312132592313868893553480242924348858020082050561904906076160000],
    i2 := ⟨19, by decide⟩, i3 := ⟨21, by decide⟩, i5 := ⟨19, by decide⟩, i7 := ⟨19, by decide⟩ },
  -- mask 111101111 (bit 3R+C), 7-adic branches [[1, 2, 0], [1, 2, 0], [1, 1, 0]]
  { r := ![7924627741132271789851485453973859045149247940396353727020472288145141923840000, 16014067462029963030218683009586951443946856592369326737057581543922424316416000, 23294859211517542303652158076788496132238548170073976196861073376145141923840000],
    c := ![253446594833833148718031941708383172785876994455314894230179488658905029312375, -1913306118277171131393676483184007406220445801386425539851118623854858076160000, -4427097084079726312132592313868893553480242924348858020082050561904906076160000],
    i2 := ⟨20, by decide⟩, i3 := ⟨20, by decide⟩, i5 := ⟨20, by decide⟩, i7 := ⟨20, by decide⟩ },
  -- mask 111110111 (bit 3R+C), 7-adic branches [[1, 0, 2], [1, 0, 2], [1, 0, 1]]
  { r := ![100082053474821542412992031363982379832052164396353727020472288145141923840000, 197298832575451308480041571350974513154233283569326737057581543922424316416000, 285258068233533012974756709044558509774544074073976196861073376145141923840000],
    c := ![797369639037753384900797219991526427235944855314894230179488658905029312375, -19755557413627163969625529109893136989880531071622820082050561904906076160000, -48686839646279145106592172749433252676974620263660739851118623854858076160000],
    i2 := ⟨21, by decide⟩, i3 := ⟨19, by decide⟩, i5 := ⟨21, by decide⟩, i7 := ⟨21, by decide⟩ },
  -- mask 111111011 (bit 3R+C), 7-adic branches [[2, 1, 0], [1, 1, 0], [2, 1, 0]]
  { r := ![7924627741132271789851485453973859045149247940396353727020472288145141923840000, 15735086611257522361017847228707951591355372320483192196861073376145141923840000, 23573840062289982972852993857667495984830032441960110737057581543922424316416000],
    c := ![761739462417014547448079659716867968171229411090809660148881376145141923840000, -1657998744052818228867678457540203033062794774821920305769820511341094970687625, -4427097084079726312132592313868893553480242924348858020082050561904906076160000],
    i2 := ⟨22, by decide⟩, i3 := ⟨18, by decide⟩, i5 := ⟨22, by decide⟩, i7 := ⟨22, by decide⟩ },
  -- mask 111111101 (bit 3R+C), 7-adic branches [[1, 2, 0], [1, 1, 0], [1, 2, 0]]
  { r := ![7924627741132271789851485453973859045149247940396353727020472288145141923840000, 15735086611257522361017847228707951591355372320483192196861073376145141923840000, 23573840062289982972852993857667495984830032441960110737057581543922424316416000],
    c := ![253446594833833148718031941708383172785876994455314894230179488658905029312375, -1913306118277171131393676483184007406220445801386425539851118623854858076160000, -4427097084079726312132592313868893553480242924348858020082050561904906076160000],
    i2 := ⟨23, by decide⟩, i3 := ⟨17, by decide⟩, i5 := ⟨23, by decide⟩, i7 := ⟨23, by decide⟩ },
  -- mask 111111110 (bit 3R+C), 7-adic branches [[1, 0, 2], [1, 0, 1], [1, 0, 2]]
  { r := ![100082053474821542412992031363982379832052164396353727020472288145141923840000, 191798943424959571510670910008619172422957446883192196861073376145141923840000, 290757957384024749944127370386913850505819910760110737057581543922424316416000],
    c := ![797369639037753384900797219991526427235944855314894230179488658905029312375, -19755557413627163969625529109893136989880531071622820082050561904906076160000, -48686839646279145106592172749433252676974620263660739851118623854858076160000],
    i2 := ⟨24, by decide⟩, i3 := ⟨16, by decide⟩, i5 := ⟨24, by decide⟩, i7 := ⟨24, by decide⟩ }
]

theorem sims_valid : ∀ S ∈ sims, S.Valid := by decide +kernel

theorem sims_cover : ThreeControls.threeAdicPatterns.length = 25 ∧
    ∀ m ∈ ThreeControls.threeAdicPatterns, ∃ S ∈ sims, ThreeControls.mask S.D = m := by
  decide +kernel

theorem at_two (S : Sim) (hS : S.Valid) :
    ∃ x : Fin 3 → Fin 3 → ℤ_[2], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[2])) ∧
      ∀ R C, ∃ s : ℚ_[2], s ≠ 0 ∧ ((TwoAdic.rectProd x R C : ℤ_[2]) : ℚ_[2]) = S.D R C * s ^ 4 := by
  obtain ⟨-, -, -, -, hc, -, -, -, hD⟩ := hS
  obtain ⟨-, -, -, -, hK, h1, h2, h3, h4, h5, h6⟩ :=
    TwoAdic.controls_valid S.X2 (List.get_mem _ _)
  have tr := fun i j => transfer (b := 2) (B := 8) (by norm_num) (by norm_num)
    (h1 i j) (h3 i j) (hc i j)
  obtain ⟨x, hx, hcls⟩ := TwoAdic.grid_realize S.r S.c S.X2.K S.X2.k
    (fun i j => (S.r i - S.c j) / 8 ^ S.X2.k i j) S.X2.w S.X2.v S.X2.o S.X2.D S.X2.q S.X2.e hK
    (fun i j => (tr i j).1) h2 (fun i j => (tr i j).2) h4 h5
    (fun R C => ⟨(h6 R C).2.1, by rw [Fin.prod_univ_four]; exact (h6 R C).2.2⟩)
  exact ⟨x, hx, fun R C => by rw [← (hD R C).1]; exact hcls R C⟩

theorem at_three (S : Sim) (hS : S.Valid) :
    ∃ x : Fin 3 → Fin 3 → ℤ_[3], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[3])) ∧
      ∀ R C, ∃ s : ℤ_[3], s ≠ 0 ∧ ThreeControls.rectProd x R C = S.D R C * s ^ 4 := by
  obtain ⟨-, -, -, -, -, hc, -, -, -⟩ := hS
  obtain ⟨-, -, -, -, hK, h1, h2, h3, h4, h5, h6⟩ :=
    ThreeControls.controls_valid S.X3 (List.get_mem _ _)
  have tr := fun i j => transfer (b := 3) (B := 27) (by norm_num) (by norm_num)
    (h1 i j) (h3 i j) (hc i j)
  exact ThreeControls.grid_realize S.r S.c S.X3.K S.X3.k
    (fun i j => (S.r i - S.c j) / 27 ^ S.X3.k i j) S.X3.w S.X3.v S.X3.o S.X3.D S.X3.e hK
    (fun i j => (tr i j).1) h2 (fun i j => (tr i j).2) h4 h5 h6

theorem at_five (S : Sim) (hS : S.Valid) :
    ∃ x : Fin 3 → Fin 3 → ℤ_[5], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[5])) ∧
      ∀ R C, ∃ s : ℚ_[5], s ≠ 0 ∧ ((FiveAdic.rectProd x R C : ℤ_[5]) : ℚ_[5]) = S.D R C * s ^ 4 := by
  obtain ⟨-, -, -, -, -, -, hc, -, hD⟩ := hS
  obtain ⟨-, -, -, -, hK, h1, h2, h3, h4, h5, h6⟩ :=
    FiveAdic.controls_valid S.X5 (List.get_mem _ _)
  have tr := fun i j => transfer (b := 5) (B := 125) (by norm_num) (by norm_num)
    (h1 i j) (h3 i j) (hc i j)
  obtain ⟨x, hx, hcls⟩ := FiveAdic.grid_realize S.r S.c S.X5.K S.X5.k
    (fun i j => (S.r i - S.c j) / 125 ^ S.X5.k i j) S.X5.w S.X5.v S.X5.o S.X5.D S.X5.q S.X5.e hK
    (fun i j => (tr i j).1) h2 (fun i j => (tr i j).2) h4 h5
    (fun R C => ⟨(h6 R C).2.1, by rw [Fin.prod_univ_four]; exact (h6 R C).2.2⟩)
  exact ⟨x, hx, fun R C => by rw [← (hD R C).2.1]; exact hcls R C⟩

theorem at_seven (S : Sim) (hS : S.Valid) :
    ∃ x : Fin 3 → Fin 3 → ℤ_[7], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[7])) ∧
      ∀ R C, ∃ s : ℚ_[7], s ≠ 0 ∧ ((SevenAdic.rectProd x R C : ℤ_[7]) : ℚ_[7]) = S.D R C * s ^ 4 := by
  obtain ⟨-, -, -, -, -, -, -, hc, hD⟩ := hS
  obtain ⟨-, -, -, -, hK, h1, h2, h3, h4, h5, h6⟩ :=
    SevenAdic.controls_valid S.X7 (List.get_mem _ _)
  have tr := fun i j => transfer (b := 7) (B := 343) (by norm_num) (by norm_num)
    (h1 i j) (h3 i j) (hc i j)
  obtain ⟨x, hx, hcls⟩ := SevenAdic.grid_realize S.r S.c S.X7.K S.X7.k
    (fun i j => (S.r i - S.c j) / 343 ^ S.X7.k i j) S.X7.w S.X7.v S.X7.o S.X7.D S.X7.q S.X7.e
    S.X7.a hK (fun i j => (tr i j).1) h2 (fun i j => (tr i j).2) h4 h5
    (fun R C => ⟨(h6 R C).2.1, (h6 R C).2.2.1, by rw [Fin.prod_univ_four]; exact (h6 R C).2.2.2⟩)
  exact ⟨x, hx, fun R C => by rw [← (hD R C).2.2]; exact hcls R C⟩

/-- **Simultaneous local realization of the 25 masks at 2, 3, 5 and 7.** Each grid of `sims` has
positive, pairwise distinct cells increasing along rows and columns, one class table `D` with
entries `9, 27`, and, at each of the four primes, cube roots of its nine cells whose rectangle
edge products are `D` times nonzero fourth powers (in `ℚ_p`; in `ℤ_[3]` at 3). By `sims_cover`
its class-27 masks are all 25 labelled patterns. -/
theorem simultaneous_mask_controls : ∀ S ∈ sims,
    (∀ i j, 0 < S.r i - S.c j) ∧
    (∀ (i : Fin 3) (j : Fin 2), S.r i - S.c j.castSucc < S.r i - S.c j.succ) ∧
    (∀ (i : Fin 2) (j : Fin 3), S.r i.castSucc - S.c j < S.r i.succ - S.c j) ∧
    (∀ i j i' j', S.r i - S.c j = S.r i' - S.c j' → i = i' ∧ j = j') ∧
    (∀ R C, S.D R C = 9 ∨ S.D R C = 27) ∧
    (∃ x : Fin 3 → Fin 3 → ℤ_[2], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[2])) ∧
      ∀ R C, ∃ s : ℚ_[2], s ≠ 0 ∧ ((TwoAdic.rectProd x R C : ℤ_[2]) : ℚ_[2]) = S.D R C * s ^ 4) ∧
    (∃ x : Fin 3 → Fin 3 → ℤ_[3], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[3])) ∧
      ∀ R C, ∃ s : ℤ_[3], s ≠ 0 ∧ ThreeControls.rectProd x R C = S.D R C * s ^ 4) ∧
    (∃ x : Fin 3 → Fin 3 → ℤ_[5], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[5])) ∧
      ∀ R C, ∃ s : ℚ_[5], s ≠ 0 ∧ ((FiveAdic.rectProd x R C : ℤ_[5]) : ℚ_[5]) = S.D R C * s ^ 4) ∧
    (∃ x : Fin 3 → Fin 3 → ℤ_[7], (∀ i j, x i j ^ 3 = ((S.r i - S.c j : ℤ) : ℤ_[7])) ∧
      ∀ R C, ∃ s : ℚ_[7], s ≠ 0 ∧ ((SevenAdic.rectProd x R C : ℤ_[7]) : ℚ_[7]) = S.D R C * s ^ 4) := by
  intro S hS
  have hV := sims_valid S hS
  obtain ⟨hpos, hrow, hcol, hdist, -⟩ := id hV
  have hD3 : ∀ R C, S.D R C = 9 ∨ S.D R C = 27 := fun R C => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h6⟩ := ThreeControls.controls_valid S.X3 (List.get_mem _ _)
    rcases (h6 R C).2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨hpos, hrow, hcol, hdist, hD3, at_two S hV, at_three S hV, at_five S hV, at_seven S hV⟩

/-- All four local edge products are the same function of the roots. -/
theorem rectProd_agree {α : Type*} [CommRing α] (x : Fin 3 → Fin 3 → α) (R C : Fin 3) :
    TwoAdic.rectProd x R C = ThreeControls.rectProd x R C ∧
    FiveAdic.rectProd x R C = ThreeControls.rectProd x R C ∧
    SevenAdic.rectProd x R C = ThreeControls.rectProd x R C := ⟨rfl, rfl, rfl⟩

end OMA.SemiMagicCubes.SimultaneousMasks

#print axioms OMA.SemiMagicCubes.SimultaneousMasks.transfer
#print axioms OMA.SemiMagicCubes.SimultaneousMasks.sims_valid
#print axioms OMA.SemiMagicCubes.SimultaneousMasks.sims_cover
#print axioms OMA.SemiMagicCubes.SimultaneousMasks.simultaneous_mask_controls
#print axioms OMA.SemiMagicCubes.SimultaneousMasks.rectProd_agree
