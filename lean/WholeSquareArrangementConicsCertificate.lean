import WholeSquareArrangementConicsData

/-! Kernel verification of the integer certificates. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementConics

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked1 : tableCheck 1 table1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked3 : tableCheck 3 table3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked7 : tableCheck 7 table7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked10 : tableCheck 10 table10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked14 : tableCheck 14 table14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked27 : tableCheck 27 table27 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked63 : tableCheck 63 table63 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked78 : tableCheck 78 table78 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked84 : tableCheck 84 table84 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked118 : tableCheck 118 table118 := by decide +kernel

private theorem table_sound {a : ℕ} {t : List Record} (h : tableCheck a t) :
    t.map (fun v => (v.1,v.2.1)) = keys a ∧
    ∀ v ∈ t, conflict a v.1 v.2.1 (witness (equations a v.1 v.2.1) v.2.2) := by
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨eq_of_beq h'.1,List.all_eq_true.mp h'.2⟩

/-- The expected keys and every witness are checked in the kernel. -/
theorem complete : Complete := by
  intro a ha
  simp [representatives] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨table1,table_sound checked1⟩
  · exact ⟨table3,table_sound checked3⟩
  · exact ⟨table7,table_sound checked7⟩
  · exact ⟨table10,table_sound checked10⟩
  · exact ⟨table14,table_sound checked14⟩
  · exact ⟨table27,table_sound checked27⟩
  · exact ⟨table63,table_sound checked63⟩
  · exact ⟨table78,table_sound checked78⟩
  · exact ⟨table84,table_sound checked84⟩
  · exact ⟨table118,table_sound checked118⟩

/-- A three-branch value conic in the normalized chart has no positive
pairwise distinct value vector. -/
theorem no_physical_conic {a b c : ℕ} (ha : a ∈ representatives)
    (hb : 0 < b ∧ b < 511) (hc : 0 < c ∧ c < 511)
    (hab : a < b) (hbc : b < c) (h : covers a b c) (x : Cell → ℂ) (s t : ℂ)
    (p : Cell → ℝ) (val : ∀ e, (p e:ℂ)=x e*quadratic (code a b c e) s t)
    (pos : ∀ e, 0<p e) (dist : Function.Injective p)
    (rect : ∀ S T : ℂ, ∀ b' ∈ boxes, rectangle (fun e => x e*quadratic (code a b c e) S T) b') :
    False := conic_normal_form_excluded complete ha hb hc hab hbc h x s t p val pos dist rect


/-- The six permutations of three row or column labels. -/
def axisPerm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

theorem axisPerm_injective : ∀ k, Function.Injective (axisPerm k) := by
  decide +kernel

def cellReindex (r c : Fin 6) (swap : Bool) (e : Cell) : Cell :=
  let i : Fin 3 := ⟨e.val/3,by omega⟩
  let j : Fin 3 := ⟨e.val%3,by omega⟩
  let u := if swap then axisPerm r j else axisPerm r i
  let v := if swap then axisPerm c i else axisPerm c j
  ⟨3*u.val+v.val,by omega⟩

theorem cellReindex_bijective : ∀ r c swap, Function.Bijective (cellReindex r c swap) := by
  decide +kernel

def encode (f : Cell → Bool) : ℕ := (List.finRange 9).foldl
  (fun z i => if f i then z+2^i.val else z) 0

def reindexMask (m : ℕ) (r c : Fin 6) (swap : Bool) : ℕ :=
  encode (fun e => bit m (cellReindex r c swap e))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem encode_bit : ∀ (f : Cell → Bool) e, bit (encode f) e=f e := by
  decide +kernel

theorem reindexMask_bit (m : ℕ) (r c : Fin 6) (swap : Bool) (e : Cell) :
    bit (reindexMask m r c swap) e=bit m (cellReindex r c swap e) :=
  encode_bit _ _

def smaller (m : ℕ) : Bool := (List.finRange 6).any fun r =>
  (List.finRange 6).any fun c =>
    decide (reindexMask m r c false < m) || decide (reindexMask m r c true < m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem representative_search : maskList.all (fun m => representatives.contains m || smaller m) := by
  decide +kernel

/-- Any valid mask outside the ten representatives has a strictly smaller
mask after a row/column permutation, possibly with transposition. -/
theorem smaller_or_representative {m : ℕ} (h : valid m) :
    m ∈ representatives ∨ ∃ (r c : Fin 6) (swap : Bool), reindexMask m r c swap < m := by
  have t := List.all_eq_true.mp representative_search m (mask_mem h)
  simp only [Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq] at t
  rcases t with ht|ht
  · exact Or.inl (by simpa using ht)
  · right
    simp only [smaller,List.any_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    obtain ⟨r,_,c,_,hr⟩ := ht
    exact hr.elim (fun h => ⟨r,c,false,h⟩) (fun h => ⟨r,c,true,h⟩)

/-- A nonempty collection of valid masks closed under the allowed
reindexings has a least mask among the ten representatives. -/
theorem minimum_mask {S : Set ℕ} (hne : S.Nonempty) (good : ∀ m ∈ S, valid m)
    (closed : ∀ m ∈ S, ∀ r c swap, reindexMask m r c swap ∈ S) :
    ∃ m ∈ S, m ∈ representatives ∧ ∀ n ∈ S, m≤n := by
  classical
  let a := Nat.find hne
  have am : a ∈ S := Nat.find_spec hne
  have minimal : ∀ n ∈ S, a≤n := fun n hn => Nat.find_min' hne hn
  refine ⟨a,am,?_,minimal⟩
  rcases smaller_or_representative (good a am) with ar|⟨r,c,swap,lt⟩
  · exact ar
  · exact (Nat.not_lt_of_ge (minimal _ (closed a am r c swap)) lt).elim

#print axioms complete
#print axioms no_physical_conic
#print axioms cellReindex_bijective
#print axioms reindexMask_bit
#print axioms smaller_or_representative
#print axioms minimum_mask

end OMA.SemiMagicCubes.WholeSquareArrangementConics
