import SavedSeedCompletion

/-! # The saved seed file is the encoding of `rows`

`seedFile` is the verbatim content of `seeds-20000.txt`, brought in by `include_str`. `file_eq`
checks in the kernel that this literal equals the canonical encoding of
`SavedSeedCompletion.rows`: decimal numbers without leading zeros, one pair per line, the two
numbers separated by one space, and every line ending in a newline.

The kernel expands the string literal to `String.ofList cs`. It compares the 160,395 characters
with the digits of `rows` one by one, and never forms UTF-8 byte arrays. Proved without
`decide`, this needs only a higher `maxRecDepth`.

`encodeRows_injective` shows that the encoding determines the list. As a result, `file_rows`
identifies every list encoded by the file with `rows`. `file_two_starts` and
`file_not_pairwise_coprime_div` restate the two main results of `SavedSeedCompletion` for the
pairs in the file. -/

namespace OMA.SemiMagicCubes.SavedSeedFile

open SavedSeedCompletion

open Lean Elab Tactic Meta in
/-- Close `a = b` with `Eq.refl a` and leave the check `a ≡ b` to the kernel alone. -/
elab "seed_file_refl" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (α, a, _) := ty.eq? | throwError "seed_file_refl: the goal is not an equality"
  let u ← getLevel α
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) α a)
  replaceMainGoal []

/-- The verbatim bytes of the saved file. -/
def seedFile : String := include_str "seeds-20000.txt"

/-- Decimal digits of `n` before `acc`, with fuel. -/
def digitsAux : ℕ → ℕ → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 10 then Char.ofNat (48 + n) :: acc
    else digitsAux fuel (n / 10) (Char.ofNat (48 + n % 10) :: acc)

/-- The decimal representation of `n`, without leading zeros. -/
def decimal (n : ℕ) : List Char := digitsAux (n + 1) n []

/-- One line `H K` per pair, each line ending with a newline. -/
def encodeRows : List (ℕ × ℕ) → List Char
  | [] => []
  | (h, k) :: l => decimal h ++ (' ' :: (decimal k ++ ('\n' :: encodeRows l)))

set_option maxRecDepth 1000000 in
/-- The kernel check of the whole file. -/
theorem file_eq : seedFile = String.ofList (encodeRows rows) := by seed_file_refl

/-! ## The encoding is injective -/

/-- The value of a list of decimal digits, read after the value `v`. -/
def val : List Char → ℕ → ℕ
  | [], v => v
  | c :: cs, v => val cs (10 * v + (c.toNat - 48))

theorem val_append (a b : List Char) (v : ℕ) : val (a ++ b) v = val b (val a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons c a ih => exact ih _

theorem charDigit : ∀ m, m < 10 →
    (Char.ofNat (48 + m)).toNat = 48 + m ∧ (Char.ofNat (48 + m)).isDigit = true := by
  decide

theorem digitsAux_acc (fuel : ℕ) : ∀ n acc, digitsAux fuel n acc = digitsAux fuel n [] ++ acc := by
  induction fuel with
  | zero => intro n acc; rfl
  | succ fuel ih =>
    intro n acc
    simp only [digitsAux]
    split_ifs
    · rfl
    · rw [ih _ (_ :: acc), ih _ [_], List.append_assoc]
      rfl

theorem val_digitsAux (fuel : ℕ) : ∀ n, n < fuel → val (digitsAux fuel n []) 0 = n := by
  induction fuel with
  | zero => intro n h; omega
  | succ fuel ih =>
    intro n hn
    simp only [digitsAux]
    split_ifs with h
    · simp only [val]
      rw [(charDigit n h).1]
      omega
    · rw [digitsAux_acc, val_append, ih (n / 10) (by omega)]
      simp only [val]
      rw [(charDigit (n % 10) (Nat.mod_lt _ (by norm_num))).1]
      omega

theorem decimal_injective {a b : ℕ} (h : decimal a = decimal b) : a = b := by
  have ha := val_digitsAux (a + 1) a (Nat.lt_succ_self a)
  have hb := val_digitsAux (b + 1) b (Nat.lt_succ_self b)
  unfold decimal at h
  rw [h] at ha
  exact ha.symm.trans hb

theorem isDigit_digitsAux (fuel : ℕ) : ∀ n, ∀ c ∈ digitsAux fuel n [], c.isDigit = true := by
  induction fuel with
  | zero => intro n c hc; simp [digitsAux] at hc
  | succ fuel ih =>
    intro n c hc
    simp only [digitsAux] at hc
    split_ifs at hc with h
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact (charDigit n h).2
    · rw [digitsAux_acc] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih _ c hc
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact (charDigit _ (Nat.mod_lt _ (by norm_num))).2

theorem isDigit_decimal (n : ℕ) : ∀ c ∈ decimal n, c.isDigit = true := isDigit_digitsAux _ n

/-- Digit blocks ending at a non-digit are determined by the whole list. -/
theorem split_unique {r₁ r₂ : List Char} {c₁ c₂ : Char} (hc₁ : c₁.isDigit = false)
    (hc₂ : c₂.isDigit = false) : ∀ {d₁ d₂ : List Char}, (∀ c ∈ d₁, c.isDigit = true) →
    (∀ c ∈ d₂, c.isDigit = true) → d₁ ++ c₁ :: r₁ = d₂ ++ c₂ :: r₂ → d₁ = d₂ ∧ r₁ = r₂ := by
  intro d₁
  induction d₁ with
  | nil =>
    intro d₂ _ h₂ h
    cases d₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | cons x d₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hx := h₂ x List.mem_cons_self
      rw [← h.1, hc₁] at hx
      exact absurd hx Bool.false_ne_true
  | cons x d₁ ih =>
    intro d₂ h₁ h₂ h
    cases d₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hx := h₁ x List.mem_cons_self
      rw [h.1, hc₂] at hx
      exact absurd hx Bool.false_ne_true
    | cons y d₂ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e, r⟩ := ih (fun c hc => h₁ c (List.mem_cons_of_mem _ hc))
        (fun c hc => h₂ c (List.mem_cons_of_mem _ hc)) h.2
      exact ⟨by rw [h.1, e], r⟩

theorem encodeRows_injective (l₁ : List (ℕ × ℕ)) :
    ∀ l₂, encodeRows l₁ = encodeRows l₂ → l₁ = l₂ := by
  induction l₁ with
  | nil =>
    rintro (_ | ⟨⟨h, k⟩, l⟩) e
    · rfl
    · simp [encodeRows] at e
  | cons p l₁ ih =>
    obtain ⟨h₁, k₁⟩ := p
    rintro (_ | ⟨⟨h₂, k₂⟩, l₂⟩) e
    · simp [encodeRows] at e
    · simp only [encodeRows] at e
      obtain ⟨eh, e'⟩ := split_unique (by decide) (by decide) (isDigit_decimal h₁)
        (isDigit_decimal h₂) e
      obtain ⟨ek, el⟩ := split_unique (by decide) (by decide) (isDigit_decimal k₁)
        (isDigit_decimal k₂) e'
      rw [decimal_injective eh, decimal_injective ek, ih l₂ el]

/-! ## Consequences for the file -/

/-- Any list of pairs encoded by the file is `rows`. -/
theorem file_rows {l : List (ℕ × ℕ)} (h : seedFile = String.ofList (encodeRows l)) : l = rows :=
  encodeRows_injective _ _ (String.ofList_injective (h.symm.trans file_eq))

theorem file_decodes : ∃! l : List (ℕ × ℕ), seedFile = String.ofList (encodeRows l) :=
  ⟨rows, file_eq, fun _ h => file_rows h⟩

theorem file_length {l : List (ℕ × ℕ)} (h : seedFile = String.ofList (encodeRows l)) :
    l.length = 6355 := by
  obtain rfl := file_rows h
  exact rows_length

/-- Every pair in the file has exactly two positive integral starts. -/
theorem file_two_starts {l : List (ℕ × ℕ)} (hl : seedFile = String.ofList (encodeRows l))
    {H K : ℕ} (h : (H, K) ∈ l) : ∃ a₁ a₂, a₁ < a₂ ∧ ∀ a, IsStart H K a ↔ a = a₁ ∨ a = a₂ := by
  obtain rfl := file_rows hl
  exact two_starts h

/-- For every pair in the file, two different positive integral columns divided by the joint gcd
of their six roots never give six pairwise coprime numbers. -/
theorem file_not_pairwise_coprime_div {l : List (ℕ × ℕ)}
    (hl : seedFile = String.ofList (encodeRows l)) {H K : ℕ} (h : (H, K) ∈ l)
    {u v : Fin 3 → ℕ} (hu1 : u 1 ^ 3 = u 0 ^ 3 + H) (hu2 : u 2 ^ 3 = u 0 ^ 3 + K)
    (hv1 : v 1 ^ 3 = v 0 ^ 3 + H) (hv2 : v 2 ^ 3 = v 0 ^ 3 + K)
    (hu0 : 0 < u 0) (hv0 : 0 < v 0) (huv : u ≠ v) :
    ¬ [u 0 / jointGcd u v, u 1 / jointGcd u v, u 2 / jointGcd u v,
      v 0 / jointGcd u v, v 1 / jointGcd u v, v 2 / jointGcd u v].Pairwise Nat.Coprime := by
  obtain rfl := file_rows hl
  exact not_pairwise_coprime_div h hu1 hu2 hv1 hv2 hu0 hv0 huv

#print axioms file_eq
#print axioms file_decodes
#print axioms file_two_starts
#print axioms file_not_pairwise_coprime_div

end OMA.SemiMagicCubes.SavedSeedFile
