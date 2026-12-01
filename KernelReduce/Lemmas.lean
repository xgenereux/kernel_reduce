module

/-!
# The lemmas the generated proofs cite

`rawify` rewrites with the lemmas of the first three sections; the other steps of the conversion
are definitional. The proof of a packed `T.raw` also cites the last section. Only `Init` is
needed.
-/

public section

namespace KernelReduce

/-! ### Propositional rewrites -/

theorem decide_le_eq_ble (a b : Nat) : decide (a ≤ b) = Nat.ble a b := by
  cases h : Nat.ble a b
  · exact decide_eq_false (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h)
  · exact decide_eq_true (Nat.le_of_ble_eq_true h)

theorem decide_lt_eq_ble (a b : Nat) : decide (a < b) = Nat.ble (Nat.succ a) b :=
  decide_le_eq_ble (a + 1) b

theorem decide_ge_eq_ble (a b : Nat) : decide (a ≥ b) = Nat.ble b a := decide_le_eq_ble b a

theorem decide_gt_eq_ble (a b : Nat) : decide (a > b) = Nat.ble (Nat.succ b) a :=
  decide_lt_eq_ble b a

theorem decide_eq_eq_beq (a b : Nat) : decide (a = b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · exact decide_eq_false (Nat.ne_of_beq_eq_false h)
  · exact decide_eq_true (Nat.eq_of_beq_eq_true h)

theorem beq_eq_natBeq (a b : Nat) : (a == b) = Nat.beq a b := decide_eq_eq_beq a b

theorem bne_eq_natBeq (a b : Nat) : (a != b) = !(Nat.beq a b) :=
  congrArg not (beq_eq_natBeq a b)

theorem decide_bool_eq_true (b : Bool) : decide (b = true) = b := by cases b <;> rfl

/-! Equality of two Booleans, by cases on the first. The cases are functions of `b` (motive
`fun _ => Bool → Bool`) so that `b` occurs once: as `Bool.rec (!b) b a`, a chain
`a ^^ (b ^^ (c ^^ d))` would double at each level. -/

theorem decide_boolEq_eq_rec (a b : Bool) [Decidable (a = b)] :
    decide (a = b) =
      Bool.rec (motive := fun _ => Bool → Bool) (fun x => Bool.rec true false x)
        (fun x => x) a b := by
  cases a <;> cases b <;> first | exact decide_eq_true rfl | exact decide_eq_false Bool.noConfusion

theorem beq_bool_eq_rec (a b : Bool) :
    (a == b) =
      Bool.rec (motive := fun _ => Bool → Bool) (fun x => Bool.rec true false x)
        (fun x => x) a b := by
  cases a <;> cases b <;> rfl

/-- `a != b`, which is also `a ^^ b`. -/
theorem bne_bool_eq_rec (a b : Bool) :
    (a != b) =
      Bool.rec (motive := fun _ => Bool → Bool) (fun x => x)
        (fun x => Bool.rec true false x) a b := by
  cases a <;> cases b <;> rfl

/-! Equality with a Boolean constant: `b`, or its negation. -/

theorem decide_true_eq_bool (b : Bool) : decide (true = b) = b := by cases b <;> rfl

theorem decide_bool_eq_false (b : Bool) : decide (b = false) = Bool.rec true false b := by
  cases b <;> rfl

theorem decide_false_eq_bool (b : Bool) : decide (false = b) = Bool.rec true false b := by
  cases b <;> rfl

theorem beq_true_eq (b : Bool) : (b == true) = b := by cases b <;> rfl

theorem true_beq_eq (b : Bool) : (true == b) = b := by cases b <;> rfl

theorem beq_false_eq (b : Bool) : (b == false) = Bool.rec true false b := by cases b <;> rfl

theorem false_beq_eq (b : Bool) : (false == b) = Bool.rec true false b := by cases b <;> rfl

theorem decide_and_eq (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem decide_or_eq (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem decide_not_eq (p : Prop) [Decidable p] : decide (¬p) = !decide p := by
  by_cases hp : p <;> simp [hp]

theorem ite_eq_cond.{u} {α : Sort u} (p : Prop) [Decidable p] (t e : α) :
    ite p t e = cond (decide p) t e := by
  by_cases h : p <;> simp [h]

theorem dite_eq_cond.{u} {α : Sort u} (p : Prop) [Decidable p] (t e : α) :
    dite p (fun _ => t) (fun _ => e) = cond (decide p) t e := by
  by_cases h : p <;> simp [h]

/-! ### Divisibility, and relations seen after their instance is unfolded

Unfolding a `Nat` instance between two `Simp` passes can expose a relation already unfolded:
`min a b` becomes `if Nat.le a b then a else b`, and `a ∣ b` inside an instance becomes
`∃ c, b = Nat.mul a c`. The `Decidable` instance is an argument, so that the lemmas match
whichever instance is there. -/

/-- `decide_le_eq_ble`, for `≤` unfolded to `Nat.le`. -/
theorem decide_natLe_eq_ble (a b : Nat) [Decidable (Nat.le a b)] :
    decide (Nat.le a b) = Nat.ble a b :=
  (congrArg (@decide _) (Subsingleton.elim _ _)).trans (decide_le_eq_ble a b)

/-- `decide_lt_eq_ble`, for `<` unfolded to `Nat.lt`. -/
theorem decide_natLt_eq_ble (a b : Nat) [inst : Decidable (Nat.lt a b)] :
    decide (Nat.lt a b) = Nat.ble (Nat.succ a) b :=
  @decide_natLe_eq_ble (Nat.succ a) b inst

/-- Divisibility is a remainder test. For `a = 0` both sides say `b = 0` (`Nat.mod b 0 = b`). -/
theorem decide_dvd_eq_beq (a b : Nat) [Decidable (a ∣ b)] :
    decide (a ∣ b) = Nat.beq (Nat.mod b a) 0 := by
  cases h : Nat.beq (Nat.mod b a) 0
  · exact decide_eq_false (fun hd => Nat.ne_of_beq_eq_false h (Nat.mod_eq_zero_of_dvd hd))
  · exact decide_eq_true (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h))

/-- `decide_dvd_eq_beq`, for `a ∣ b` unfolded to `∃ c, b = Nat.mul a c`. -/
theorem decide_exists_mul_eq_beq (a b : Nat) [inst : Decidable (∃ c, b = Nat.mul a c)] :
    decide (∃ c, b = Nat.mul a c) = Nat.beq (Nat.mod b a) 0 :=
  @decide_dvd_eq_beq a b inst

/-! ### Bounded quantifiers

`∀ i < n, p i` becomes `Nat.rec true (fun i ih => allStep (decide (p i)) ih) n`, and likewise
for `∃`, `≤` and `∈ l`. The kernel tests `p (n - 1)`, `p (n - 2)`, … in turn and stops at the first
failure; `decide (p i)` is left for `Simp`. The `Decidable` instance of the quantified statement
is an argument, so that the lemmas match whichever instance is there (`Nat.decidableBallLT`, …). -/

/-- One step of the loop of a bounded `∀`: `Bool.rec false rest b`, which is `b && rest`.

A definition rather than inline, for the kernel's stack: on `∀ i < n, f i ≤ 10` checked by
`Eq.refl true` in the kernel alone, the inline step failed with "deep recursion" at `n = 2000`
(default `maxRecDepth`) and at `n = 10⁶` whatever the setting, while with this definition
`n = 3·10⁶` passed at the same 4 µs a step (observed, not read off the kernel's source).
`noncomputable`: the code generator does not compile `Bool.rec`. -/
@[expose] noncomputable def allStep (b rest : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false rest b

/-- One step of the loop of a bounded `∃`: `Bool.rec rest true b`, which is `b || rest`. A
definition for the same reason as `allStep`. -/
@[expose] noncomputable def anyStep (b rest : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) rest true b

/-- `decide P` is `b` when `P` holds exactly when `b` is `true`. -/
theorem decide_eq_of_iff {P : Prop} [Decidable P] {b : Bool} (h : P ↔ b = true) :
    decide P = b := by
  cases b
  · exact decide_eq_false fun hp => Bool.noConfusion (h.mp hp)
  · exact decide_eq_true (h.mpr rfl)

/-- The recursion that checks `p i` for all `i < n`. -/
theorem forall_lt_iff_rec (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    (∀ i, i < n → p i) ↔
      Nat.rec (motive := fun _ => Bool) true (fun i ih => allStep (decide (p i)) ih) n = true := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ i h => absurd h (Nat.not_lt_zero i)⟩
  | succ n ih =>
    show _ ↔ (decide (p n) && _) = true
    rw [Bool.and_eq_true, decide_eq_true_iff, ← ih]
    constructor
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩
    · intro ⟨hn, h⟩ i hi
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact h i hlt
      | inr heq => exact heq ▸ hn

/-- The recursion that looks for an `i < n` with `p i`. -/
theorem exists_lt_iff_rec (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    (∃ i, i < n ∧ p i) ↔
      Nat.rec (motive := fun _ => Bool) false (fun i ih => anyStep (decide (p i)) ih) n = true := by
  induction n with
  | zero => exact ⟨fun ⟨i, h, _⟩ => absurd h (Nat.not_lt_zero i), fun h => Bool.noConfusion h⟩
  | succ n ih =>
    show _ ↔ (decide (p n) || _) = true
    rw [Bool.or_eq_true, decide_eq_true_iff, ← ih]
    constructor
    · intro ⟨i, hi, hp⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact Or.inr ⟨i, hlt, hp⟩
      | inr heq => exact Or.inl (heq ▸ hp)
    · intro h
      cases h with
      | inl hn => exact ⟨n, Nat.lt_succ_self n, hn⟩
      | inr h => let ⟨i, hi, hp⟩ := h; exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩

/-- The recursion that checks `p x` for all `x ∈ l`, head first. -/
theorem forall_mem_iff_rec.{u} {α : Type u} (l : List α) (p : α → Prop) [DecidablePred p] :
    (∀ x, x ∈ l → p x) ↔
      List.rec (motive := fun _ => Bool) true (fun x _ ih => allStep (decide (p x)) ih) l =
        true := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ x h => absurd h List.not_mem_nil⟩
  | cons y l ih =>
    show _ ↔ (decide (p y) && _) = true
    rw [Bool.and_eq_true, decide_eq_true_iff, ← ih]
    constructor
    · exact fun h => ⟨h y List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem y hx)⟩
    · intro ⟨hy, h⟩ x hx
      cases List.mem_cons.mp hx with
      | inl heq => exact heq ▸ hy
      | inr hl => exact h x hl

/-- The recursion that looks for an `x ∈ l` with `p x`, head first. -/
theorem exists_mem_iff_rec.{u} {α : Type u} (l : List α) (p : α → Prop) [DecidablePred p] :
    (∃ x, x ∈ l ∧ p x) ↔
      List.rec (motive := fun _ => Bool) false (fun x _ ih => anyStep (decide (p x)) ih) l =
        true := by
  induction l with
  | nil => exact ⟨fun ⟨x, h, _⟩ => absurd h List.not_mem_nil, fun h => Bool.noConfusion h⟩
  | cons y l ih =>
    show _ ↔ (decide (p y) || _) = true
    rw [Bool.or_eq_true, decide_eq_true_iff, ← ih]
    constructor
    · intro ⟨x, hx, hp⟩
      cases List.mem_cons.mp hx with
      | inl heq => exact Or.inl (heq ▸ hp)
      | inr hl => exact Or.inr ⟨x, hl, hp⟩
    · intro h
      cases h with
      | inl hy => exact ⟨y, List.mem_cons_self, hy⟩
      | inr h => let ⟨x, hx, hp⟩ := h; exact ⟨x, List.mem_cons_of_mem y hx, hp⟩

/-- `∀ i < n, p i`. -/
theorem decide_forall_lt_eq_rec (n : Nat) (p : Nat → Prop) [DecidablePred p]
    [Decidable (∀ i, i < n → p i)] :
    decide (∀ i, i < n → p i) =
      Nat.rec (motive := fun _ => Bool) true (fun i ih => allStep (decide (p i)) ih) n :=
  decide_eq_of_iff (forall_lt_iff_rec n p)

/-- `∃ i < n, p i`. -/
theorem decide_exists_lt_eq_rec (n : Nat) (p : Nat → Prop) [DecidablePred p]
    [Decidable (∃ i, i < n ∧ p i)] :
    decide (∃ i, i < n ∧ p i) =
      Nat.rec (motive := fun _ => Bool) false (fun i ih => anyStep (decide (p i)) ih) n :=
  decide_eq_of_iff (exists_lt_iff_rec n p)

/-- `∀ i ≤ n, p i`: `∀ i < n + 1, p i`. -/
theorem decide_forall_le_eq_rec (n : Nat) (p : Nat → Prop) [DecidablePred p]
    [Decidable (∀ i, i ≤ n → p i)] :
    decide (∀ i, i ≤ n → p i) =
      Nat.rec (motive := fun _ => Bool) true (fun i ih => allStep (decide (p i)) ih) (Nat.succ n) :=
  decide_eq_of_iff <| Iff.trans
    ⟨fun h i hi => h i (Nat.le_of_lt_succ hi), fun h i hi => h i (Nat.lt_succ_of_le hi)⟩
    (forall_lt_iff_rec (Nat.succ n) p)

/-- `∃ i ≤ n, p i`: `∃ i < n + 1, p i`. -/
theorem decide_exists_le_eq_rec (n : Nat) (p : Nat → Prop) [DecidablePred p]
    [Decidable (∃ i, i ≤ n ∧ p i)] :
    decide (∃ i, i ≤ n ∧ p i) =
      Nat.rec (motive := fun _ => Bool) false (fun i ih => anyStep (decide (p i)) ih)
        (Nat.succ n) :=
  decide_eq_of_iff <| Iff.trans
    ⟨fun ⟨i, hi, hp⟩ => ⟨i, Nat.lt_succ_of_le hi, hp⟩,
      fun ⟨i, hi, hp⟩ => ⟨i, Nat.le_of_lt_succ hi, hp⟩⟩
    (exists_lt_iff_rec (Nat.succ n) p)

/-- `∀ x ∈ l, p x`. -/
theorem decide_forall_mem_eq_rec.{u} {α : Type u} (l : List α) (p : α → Prop) [DecidablePred p]
    [Decidable (∀ x, x ∈ l → p x)] :
    decide (∀ x, x ∈ l → p x) =
      List.rec (motive := fun _ => Bool) true (fun x _ ih => allStep (decide (p x)) ih) l :=
  decide_eq_of_iff (forall_mem_iff_rec l p)

/-- `∃ x ∈ l, p x`. -/
theorem decide_exists_mem_eq_rec.{u} {α : Type u} (l : List α) (p : α → Prop) [DecidablePred p]
    [Decidable (∃ x, x ∈ l ∧ p x)] :
    decide (∃ x, x ∈ l ∧ p x) =
      List.rec (motive := fun _ => Bool) false (fun x _ ih => anyStep (decide (p x)) ih) l :=
  decide_eq_of_iff (exists_mem_iff_rec l p)

/-! ### Packing several checks into one (`@[kernel_reduce pack]`)

Each check contributes natural numbers that vanish exactly when it holds (`a ≤ b` gives `a - b`,
`a = b` gives `a - b` and `b - a`, any other Boolean `c` gives `Bool.rec 1 0 c`); the packed check
is that their sum is `0`. -/

theorem pack_left {a b : Nat} (h : Nat.add a b = 0) : a = 0 := (Nat.add_eq_zero_iff.mp h).1

theorem pack_right {a b : Nat} (h : Nat.add a b = 0) : b = 0 := (Nat.add_eq_zero_iff.mp h).2

theorem ble_of_pack {a b : Nat} (h : Nat.sub a b = 0) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le (Nat.le_of_sub_eq_zero h)

theorem beq_of_pack {a b : Nat} (h₁ : Nat.sub a b = 0) (h₂ : Nat.sub b a = 0) :
    Nat.beq a b = true := by
  have e : a = b := Nat.le_antisymm (Nat.le_of_sub_eq_zero h₁) (Nat.le_of_sub_eq_zero h₂)
  subst e
  exact (decide_eq_eq_beq a a).symm.trans (decide_eq_true rfl)

theorem true_of_pack {c : Bool} (h : @Bool.rec (fun _ => Nat) 1 0 c = 0) : c = true := by
  cases c
  · exact absurd h (by decide)
  · rfl

end KernelReduce
