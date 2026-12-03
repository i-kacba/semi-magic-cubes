import Mathlib

/-! A kernel-checked sparse coefficient test for the cubics' ideal identities.
The CAS supplies integer monomials after clearing rational denominators. -/
namespace OMA.SemiMagicCubes.TwistedCubicSparseCertificate

open scoped BigOperators

abbrev Powers := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Term := Powers × ℤ
abbrev Terms := List Term

def powerSum : Powers → Powers → Powers
  | (a,b,c,d,e,f), (g,h,i,j,k,l) => (a+g,b+h,c+i,d+j,e+k,f+l)

def sortKey : Powers → ℕ
  | (a,b,c,d,e,f) => a+64*(b+64*(c+64*(d+64*(e+64*f))))

def product (a b : Terms) : Terms :=
  a.flatMap fun p => b.map fun q => (powerSum p.1 q.1,p.2*q.2)

def scan (p : Powers) (z : ℤ) : Terms → Bool
  | [] => z == 0
  | (q,w)::tail => if q == p then scan p (z+w) tail else (z == 0 && scan q w tail)

def side (bit : ℕ) (p : Term) : Bool := (sortKey p.1).testBit bit

def buckets : ℕ → ℕ → Terms → Bool
  | 0, _, a => scan (0,0,0,0,0,0) 0 a
  | n+1, bit, a => if a.isEmpty then true else
      buckets n (bit+1) (a.filter (side bit)) &&
      buckets n (bit+1) (a.filter fun p => !side bit p)

def check (a : Terms) : Bool := buckets 36 0 a

variable {R : Type*} [CommRing R]

def value (x : R × R × R × R × R × R) : Powers → R
  | (a,b,c,d,e,f) =>
    x.1^a*x.2.1^b*x.2.2.1^c*x.2.2.2.1^d*x.2.2.2.2.1^e*x.2.2.2.2.2^f

def eval (x : R × R × R × R × R × R) (a : Terms) : R :=
  (a.map fun p => (p.2:R)*value x p.1).sum

@[simp] theorem eval_nil (x : R × R × R × R × R × R) : eval x [] = 0 := rfl

@[simp] theorem eval_cons (x : R × R × R × R × R × R) (t : Term) (a : Terms) :
    eval x (t::a) = (t.2:R)*value x t.1+eval x a := rfl

@[simp] theorem eval_append (x : R × R × R × R × R × R) (a b : Terms) :
    eval x (a++b)=eval x a+eval x b := by simp [eval]

private theorem value_add (x : R × R × R × R × R × R) (u v : Powers) :
    value x (powerSum u v)=value x u*value x v := by
  obtain ⟨a,b,c,d,e,f⟩ := u
  obtain ⟨g,h,i,j,k,l⟩ := v
  simp only [powerSum,value,pow_add]
  ring

@[simp] theorem eval_product (x : R × R × R × R × R × R) (a b : Terms) :
    eval x (product a b)=eval x a*eval x b := by
  have one (p : Term) (b : Terms) :
      eval x (b.map fun q => (powerSum p.1 q.1,p.2*q.2)) =
        ((p.2:R)*value x p.1)*eval x b := by
    induction b with
    | nil => simp
    | cons q b ih =>
      simp only [List.map_cons,eval_cons,ih,Int.cast_mul,value_add]
      ring
  induction a with
  | nil => simp [product]
  | cons p a ih =>
    simp only [product,List.flatMap_cons,eval_append,one,eval_cons] at ih ⊢
    rw [ih,add_mul]

private theorem scan_sound (x : R × R × R × R × R × R) (a : Terms) :
    ∀ p : Powers, ∀ z : ℤ, scan p z a=true → (z:R)*value x p+eval x a=0 := by
  induction a with
  | nil =>
    intro p z h
    have e : z=0 := by simpa [scan] using h
    simp [e]
  | cons term a ih =>
    obtain ⟨q,w⟩ := term
    intro p z h
    by_cases e : q=p
    · subst q
      simp only [scan,beq_self_eq_true,if_true] at h
      have hh := ih p (z+w) h
      simp only [eval_cons,Int.cast_add] at *
      linear_combination hh
    · simp [scan,e] at h
      obtain ⟨r,s⟩ := h
      simpa only [r,Int.cast_zero,zero_mul,zero_add,eval_cons] using ih q w s

private theorem buckets_sound (x : R × R × R × R × R × R) (n : ℕ) :
    ∀ bit a, buckets n bit a=true → eval x a=0 := by
  induction n with
  | zero =>
    intro bit a h
    simpa only [Int.cast_zero, zero_mul, zero_add] using
      scan_sound x a (0,0,0,0,0,0) 0 h
  | succ n ih =>
    intro bit a h
    cases a with
    | nil => simp
    | cons hd tl =>
      change (buckets n (bit+1) ((hd::tl).filter (side bit)) &&
        buckets n (bit+1) ((hd::tl).filter fun p => !side bit p))=true at h
      rw [Bool.and_eq_true] at h
      have l := ih (bit+1) _ h.1
      have r := ih (bit+1) _ h.2
      have p := List.filter_append_perm (side bit) (hd::tl)
      have ev := (p.map fun p : Term => (p.2:R)*value x p.1).sum_eq
      change eval x (((hd::tl).filter (side bit))++((hd::tl).filter fun p => !side bit p)) =
        eval x (hd::tl) at ev
      rw [eval_append,l,r,zero_add] at ev
      exact ev.symm

theorem check_sound (x : R × R × R × R × R × R) (a : Terms)
    (h : check a=true) : eval x a=0 := buckets_sound x 36 0 a h

/-- The generator tags small monomial blocks. The soundness argument
does not require the tags to agree with any exponent formula. -/
abbrev Tagged := List (ℕ × Terms)

def taggedEval (x : R × R × R × R × R × R) (a : Tagged) : R :=
  (a.map fun p => eval x p.2).sum

@[simp] theorem tagged_nil (x : R × R × R × R × R × R) :
    taggedEval x [] = 0 := rfl

@[simp] theorem tagged_cons (x : R × R × R × R × R × R) (t : ℕ × Terms) (a : Tagged) :
    taggedEval x (t::a)=eval x t.2+taggedEval x a := rfl

@[simp] theorem tagged_append (x : R × R × R × R × R × R) (a b : Tagged) :
    taggedEval x (a++b)=taggedEval x a+taggedEval x b := by simp [taggedEval]

def taggedProduct (a b : Tagged) : Tagged :=
  a.flatMap fun p => b.map fun q => (p.1+q.1, product p.2 q.2)

@[simp] theorem tagged_eval_product (x : R × R × R × R × R × R) (a b : Tagged) :
    taggedEval x (taggedProduct a b)=taggedEval x a*taggedEval x b := by
  have one (p : ℕ × Terms) (b : Tagged) :
      taggedEval x (b.map fun q => (p.1+q.1,product p.2 q.2)) =
        eval x p.2*taggedEval x b := by
    induction b with
    | nil => simp
    | cons q b ih => simp only [List.map_cons,tagged_cons, eval_product,ih,mul_add]
  induction a with
  | nil => simp [taggedProduct]
  | cons p a ih =>
    simp only [taggedProduct,List.flatMap_cons,tagged_append,one,tagged_cons] at ih ⊢
    rw [ih,add_mul]

def slot (m k : ℕ) (a : Tagged) : Terms :=
  (a.filter fun p => p.1 % m == k).flatMap Prod.snd

theorem slot_sum (x : R × R × R × R × R × R) {m : ℕ} (mp : 0 < m)
    (a : Tagged) : (∑ i : Fin m, eval x (slot m i.val a)) = taggedEval x a := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => eval x (slot m i a))]
  have sum_eval (a : Tagged) :
      (∑ k ∈ Finset.range m, eval x (slot m k a))=taggedEval x a := by
    induction a with
    | nil => simp [slot]
    | cons p a ih =>
      have step (k : ℕ) :
          eval x (slot m k (p::a))=
            (if p.1 % m = k then eval x p.2 else 0)+eval x (slot m k a) := by
        by_cases h : p.1 % m = k <;> simp [slot,h]
      simp only [step, Finset.sum_add_distrib, ih, tagged_cons]
      congr 1
      refine (Finset.sum_eq_single (p.1 % m) ?_ ?_).trans (if_pos rfl)
      · intro j _ hj
        exact if_neg hj.symm
      · intro hj
        exact (hj (Finset.mem_range.mpr (Nat.mod_lt _ mp))).elim
  exact sum_eval a

/-- Multiply only the coefficient blocks that contribute to the selected
residue. The tags may be arbitrary because the sum uses all residues. -/
def part {m : ℕ} [NeZero m] (a : Fin m → Terms) (b : Tagged) (k : Fin m) : Terms :=
  b.flatMap fun q => product (a (k - Fin.ofNat m q.1)) q.2

theorem part_sum (x : R × R × R × R × R × R) {m : ℕ} [NeZero m]
    (a : Fin m → Terms) (b : Tagged) :
    (∑ k : Fin m, eval x (part a b k)) = (∑ k : Fin m, eval x (a k)) * taggedEval x b := by
  induction b with
  | nil => simp [part]
  | cons q b ih =>
    change (∑ k : Fin m, eval x (product (a (k - Fin.ofNat m q.1)) q.2 ++ part a b k)) =
      (∑ k : Fin m, eval x (a k)) * taggedEval x (q::b)
    simp only [eval_append, eval_product, Finset.sum_add_distrib,
      ← Finset.sum_mul, tagged_cons, mul_add, ih]
    have translation : (∑ k : Fin m, eval x (a (k - Fin.ofNat m q.1))) =
        ∑ k : Fin m, eval x (a k) := by
      simpa only [Equiv.subRight_apply] using
        (Equiv.sum_comp (Equiv.subRight (Fin.ofNat m q.1)) (fun k : Fin m => eval x (a k)))
    rw [translation]

#print axioms eval_product
#print axioms check_sound
#print axioms slot_sum
#print axioms part_sum

end OMA.SemiMagicCubes.TwistedCubicSparseCertificate
