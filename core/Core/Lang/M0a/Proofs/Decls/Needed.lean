module

public import Core.Lang.M0a.CheckProg

/-
  The refusal for want of memory names the number the program needs: if any `memory` makes the checker of the body
  accept, the one named does, and no smaller one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- `F` asks for amounts of memory one after the other, at most `n`, and is refused at the first it does not get. -/
def Asks {α : Type} (F : Nat → Res α) (n : Nat) : Prop :=
  ∃ (l : List Nat) (r : Res α), l.length ≤ n ∧ ∀ m, F m = match l.find? fun t => !decide (t ≤ m) with
    | some t => .error (.memoryNeeded t)
    | none => r

namespace Asks

variable {α β : Type} {n n' : Nat}

theorem const (x : Res α) : Asks (fun _ => x) n := ⟨[], x, Nat.zero_le _, fun _ => rfl⟩

theorem mono {F : Nat → Res α} (h : Asks F n) (hn : n ≤ n') : Asks F n' := by
  obtain ⟨l, r, h1, h2⟩ := h
  exact ⟨l, r, Nat.le_trans h1 hn, h2⟩

theorem bind {F : Nat → Res α} {G : α → Nat → Res β} (h : Asks F n) (hG : ∀ x, Asks (G x) n') :
    Asks (fun m => F m >>= fun x => G x m) (n + n') := by
  obtain ⟨l, r, h1, h2⟩ := h
  cases r with
  | error e =>
    refine ⟨l, .error e, Nat.le_trans h1 (Nat.le_add_right _ _), fun m => ?_⟩
    show (F m >>= fun x => G x m) = _
    rw [h2]
    cases l.find? fun t => !decide (t ≤ m) <;> rfl
  | ok x =>
    obtain ⟨l', r', h3, h4⟩ := hG x
    refine ⟨l ++ l', r', by rw [List.length_append]; exact Nat.add_le_add h1 h3, fun m => ?_⟩
    show (F m >>= fun x => G x m) = _
    rw [h2, List.find?_append]
    cases l.find? fun t => !decide (t ≤ m) with
    | some t => rfl
    | none => exact h4 m

/-- A pass that does not look at the memory asks for none. -/
theorem step {x : Res α} {G : α → Nat → Res β} (hG : ∀ x, Asks (G x) n) :
    Asks (fun m => x >>= fun y => G y m) n := by
  have h := bind (n := 0) (const x) hG
  rwa [Nat.zero_add] at h

theorem one (b : Bool) (t : Nat) : Asks (fun m => need (b || decide (t ≤ m)) (.memoryNeeded t)) 1 := by
  cases b with
  | true => exact const (.ok ())
  | false =>
    refine ⟨[t], .ok (), Nat.le_refl _, fun m => ?_⟩
    show need (false || decide (t ≤ m)) _ = _
    rw [Bool.false_or, List.find?_cons]
    cases decide (t ≤ m) <;> rfl

end Asks

/-- Asking with the last amount refused, at most `n` times. -/
def raised {α : Type} (F : Nat → Res α) : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => match F m with
    | .error (.memoryNeeded m') => raised F n m'
    | _ => m

theorem raised_some {α : Type} {F : Nat → Res α} {n m t : Nat} (h : F m = .error (.memoryNeeded t)) :
    raised F (n + 1) m = raised F n t := by rw [raised, h]

theorem raised_ok {α : Type} {F : Nat → Res α} {n m : Nat} {x : α} (h : F m = .ok x) : raised F n m = m := by
  cases n with
  | zero => rfl
  | succ n => rw [raised, h]

/-- What asking `n` times ends with is enough, and is the first amount or one that was refused. -/
theorem raised_enough {α : Type} {F : Nat → Res α} {l : List Nat} {x : α}
    (h : ∀ m, F m = match l.find? fun t => !decide (t ≤ m) with
      | some t => .error (.memoryNeeded t)
      | none => .ok x) :
    ∀ (n m : Nat) (l₁ l₂ : List Nat), l = l₁ ++ l₂ → (∀ t ∈ l₁, t ≤ m) → l₂.length ≤ n →
      F (raised F n m) = .ok x ∧ (raised F n m = m ∨ raised F n m ∈ l) := by
  have skip : ∀ {l₁ l₂ : List Nat} {m : Nat}, l = l₁ ++ l₂ → (∀ t ∈ l₁, t ≤ m) →
      (l.find? fun t => !decide (t ≤ m)) = l₂.find? fun t => !decide (t ≤ m) := fun {l₁ l₂ m} h1 h2 => by
    have h3 : (l₁.find? fun t => !decide (t ≤ m)) = none := List.find?_eq_none.mpr fun t ht h => by
      rw [decide_eq_true (h2 t ht)] at h
      cases h
    rw [h1, List.find?_append, h3]
    rfl
  intro n
  induction n with
  | zero =>
    intro m l₁ l₂ h1 h2 h3
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h3)
    refine ⟨?_, .inl rfl⟩
    show F m = _
    rw [h, skip h1 h2]
    rfl
  | succ n ih =>
    intro m l₁ l₂ h1 h2 h3
    have h4 := h m
    rw [skip h1 h2] at h4
    cases h5 : l₂.find? fun t => !decide (t ≤ m) with
    | none =>
      rw [h5] at h4
      rw [raised_ok h4]
      exact ⟨h4, .inl rfl⟩
    | some t =>
      rw [h5] at h4
      obtain ⟨h6, as, bs, rfl, h7⟩ := List.find?_eq_some_iff_append.mp h5
      have h6 : m < t := by
        refine Nat.lt_of_not_le fun h8 => ?_
        rw [decide_eq_true h8] at h6
        cases h6
      rw [raised_some h4]
      obtain ⟨h8, h9⟩ := ih t (l₁ ++ as ++ [t]) bs (by rw [h1, List.append_assoc, List.append_assoc]; rfl) (by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · rcases List.mem_append.mp hu with hu | hu
            · exact Nat.le_trans (h2 u hu) (Nat.le_of_lt h6)
            · have h9 := h7 u hu
              refine Nat.le_trans (Nat.le_of_not_lt fun h10 => ?_) (Nat.le_of_lt h6)
              rw [decide_eq_false (Nat.not_le_of_lt h10)] at h9
              cases h9
          · exact Nat.le_of_eq (List.mem_singleton.mp hu))
        (by rw [List.length_append, List.length_cons] at h3; omega)
      refine ⟨h8, .inr (h9.elim (fun h => ?_) id)⟩
      rw [h, h1]
      exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)

/-- The amount named is enough wherever any is, and the least. -/
theorem raised_least {α : Type} {F : Nat → Res α} {n m₀ m M : Nat} {x : α} (h : Asks F n)
    (h0 : F m₀ = .error (.memoryNeeded m)) (hM : F M = .ok x) : F (raised F n m) = .ok x ∧ raised F n m ≤ M := by
  obtain ⟨l, r, h1, h2⟩ := h
  have h3 : (l.find? fun t => !decide (t ≤ M)) = none ∧ r = .ok x := by
    have h4 := (h2 M).symm.trans hM
    cases h5 : l.find? fun t => !decide (t ≤ M) with
    | none =>
      rw [h5] at h4
      exact ⟨rfl, h4⟩
    | some t =>
      rw [h5] at h4
      cases h4
  obtain ⟨h3, rfl⟩ := h3
  have hall : ∀ t ∈ l, t ≤ M := fun t ht => Nat.le_of_not_lt fun h => by
    refine List.find?_eq_none.mp h3 t ht ?_
    rw [decide_eq_false (Nat.not_le_of_lt h)]
    rfl
  have hm : m ∈ l := by
    have h4 := (h2 m₀).symm.trans h0
    cases h5 : l.find? fun t => !decide (t ≤ m₀) with
    | none =>
      rw [h5] at h4
      cases h4
    | some t =>
      rw [h5] at h4
      cases h4
      exact List.mem_of_find?_eq_some h5
  obtain ⟨h5, h6⟩ := raised_enough h2 n m [] l rfl (fun _ h => nomatch h) h1
  exact ⟨h5, hall _ (h6.elim (fun h => by rw [h]; exact hm) id)⟩

/-! ## The checker of a block asks once for every allocation -/

/-- The declarations with another `memory`. -/
def Decls.lent (g : Decls) (m : Nat) : Decls := { g with memory := m }

variable (g : Decls) (m : Nat)

theorem lent_uses : (g.lent m).usesMemory = g.usesMemory := rfl
theorem lent_channels : (g.lent m).channels = g.channels := rfl
theorem lent_questions : (g.lent m).questions = g.questions := rfl
theorem lent_workers : (g.lent m).workers = g.workers := rfl
theorem lent_locks : (g.lent m).locks = g.locks := rfl
theorem lent_memory : (g.lent m).memory = m := rfl
theorem lent_wrongName (vars : List Slot) (x : Name) : wrongName (g.lent m) vars x = wrongName g vars x := rfl
theorem lent_newName (vars : List Slot) (x : Name) : newName (g.lent m) vars x = newName g vars x := rfl
theorem lent_livingArray (vars : List Slot) (x : Name) : livingArray (g.lent m) vars x = livingArray g vars x := rfl
theorem lent_changeable (vars : List Slot) (x : Name) : changeable (g.lent m) vars x = changeable g vars x := rfl

theorem lent_ty (vars : List Slot) : ∀ e : Num, e.ty (g.lent m) vars = e.ty g vars
  | .lit _ | .var _ | .len _ => rfl
  | .paren e => lent_ty vars e
  | .cast e t => by rw [Num.ty, Num.ty, lent_ty vars e]
  | .bin o a b => by rw [Num.ty, Num.ty, lent_ty vars a, lent_ty vars b]

theorem lent_asked (vars : List Slot) (e : Num) (t : Ty) : e.asked (g.lent m) vars t = e.asked g vars t := by
  rw [Num.asked, Num.asked, lent_ty]

theorem lent_letTy (vars : List Slot) (e : Num) (t : Option Ty) : letTy (g.lent m) vars e t = letTy g vars e t := by
  cases t <;> simp only [letTy, lent_asked, lent_ty]

theorem lent_indexOk (vars : List Slot) (len : Term) (e : Num) (f : Facts) :
    indexOk (g.lent m) vars len e f = indexOk g vars len e f := by rw [indexOk, indexOk, lent_ty]

theorem lent_cond (vars : List Slot) (c : Cond) : c.ty (g.lent m) vars = c.ty g vars := by
  have h : Cmp.ty (g.lent m) vars = Cmp.ty g vars := by
    funext c
    simp only [Cmp.ty, lent_ty]
  rw [Cond.ty, Cond.ty, h]

theorem lent_loopHead (c : Cond) (invs : List Cond) (e : Num) (xs : List Name) (p : Place) :
    loopHead (g.lent m) c invs e xs p = loopHead g c invs e xs p := by
  simp only [loopHead, lent_cond, lent_ty]

theorem asks_body : ∀ (b : Body) (p : Place), Asks (fun m => b.check (g.lent m) p) b.allocs := by
  intro b
  induction b with
  | more f on xs es b e k ihb ih ih' =>
    intro p
    rcases f with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> first
      | exact .const (.error _)
      | skip
    · simp only [Body.check, lent_workers, lent_wrongName, lent_newName]
      refine .mono (n := e.allocs + k.allocs) ?_ (Nat.add_le_add_right (Nat.le_add_left _ _) _)
      exact .step fun _ => .step fun _ => .step fun _ => .bind (ih _) fun _ => .step fun _ => .step fun _ => ih' _
    · simp only [Body.check, lent_wrongName]
      refine .step fun _ => ?_
      rcases findSlot p.vars x with _ | ⟨_, _ | _ | _ | _ | _, _⟩ <;> first
        | exact .const (.error _)
        | exact .mono (.step fun _ => ih' _) (Nat.le_add_left _ _)
    · simp only [Body.check, lent_locks, lent_wrongName, lent_newName]
      refine .step fun _ => ?_
      generalize List.find? _ g.locks = q
      rcases q with _ | ⟨_, l⟩
      · exact .const (.error _)
      · refine .mono (n := b.allocs + k.allocs) ?_ (Nat.add_le_add_right (Nat.le_add_right _ _) _)
        refine .step fun _ => .step fun _ => .step fun _ => .bind (ihb _) fun ws => .step fun ws => ?_
        cases ws with
        | nil => exact .const _
        | cons w r =>
          refine .step fun _ => ?_
          cases k.isDone with
          | true => exact .const _
          | false => exact ih' _
  | done => exact fun p => .const _
  | ret => exact fun p => .const _
  | letNum x mu t e k ih =>
    intro p
    simp only [Body.check, lent_letTy, lent_newName]
    exact .step fun _ => .step fun _ => .step fun _ => ih _
  | setNum x e k ih =>
    intro p
    simp only [Body.check, lent_changeable, lent_asked]
    exact .step fun _ => .step fun _ => .step fun _ => ih _
  | letLoad x mu a e k ih =>
    intro p
    simp only [Body.check, lent_livingArray, lent_indexOk, lent_newName]
    exact .step fun _ => .step fun _ => .step fun _ => ih _
  | setLoad x a e k ih =>
    intro p
    simp only [Body.check, lent_changeable, lent_livingArray, lent_indexOk]
    exact .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih _
  | store a e v k ih =>
    intro p
    simp only [Body.check, lent_livingArray, lent_indexOk, lent_asked]
    exact .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih _
  | alloc a mu e h k ih ih' =>
    intro p
    simp only [Body.check, lent_uses, lent_memory, lent_asked, lent_newName]
    refine .mono (n := 1 + (h.allocs + k.allocs)) ?_ (Nat.le_of_eq (Nat.add_comm _ _))
    exact .step fun _ => .step fun _ => .step fun _ => .bind (.one _ _) fun _ => .bind (ih _) fun _ =>
      .step fun _ => .step fun _ => ih' _
  | free a k ih =>
    intro p
    simp only [Body.check, lent_livingArray]
    exact .step fun _ => ih _
  | send c e k ih =>
    intro p
    simp only [Body.check, lent_channels, lent_wrongName, lent_asked]
    exact .step fun _ => .step fun _ => .step fun _ => ih _
  | ask x q e k ih =>
    intro p
    simp only [Body.check, lent_questions, lent_wrongName, lent_asked, lent_newName]
    exact .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih _
  | poll x mu a n h k ih ih' =>
    intro p
    simp only [Body.check, lent_wrongName, lent_newName]
    rcases findSlot p.vars a with _ | ⟨_, _ | _ | _ | _ | _, _⟩ <;> first
      | exact .const (.error _)
      | exact .step fun _ => .step fun _ => .bind (ih _) fun _ => .step fun _ => .step fun _ => ih' _
  | ite c t k ih ih' =>
    intro p
    simp only [Body.check, lent_cond]
    refine .step fun _ => .step fun _ => .bind (ih _) fun _ => .step fun _ => .step fun _ => .step fun _ => ?_
    cases k.isDone with
    | true => exact .const _
    | false => exact ih' _
  | alt c t e k ih ih' ih'' =>
    intro p
    simp only [Body.check, lent_cond]
    refine .mono (n := t.allocs + (e.allocs + k.allocs)) ?_ (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
    refine .step fun _ => .step fun _ => .bind (ih _) fun ws => .step fun ws => .step fun _ => .bind (ih' _) fun vs =>
      .step fun vs => ?_
    cases ws ++ vs with
    | nil => exact .const _
    | cons w r =>
      refine .step fun _ => ?_
      cases k.isDone with
      | true => exact .const _
      | false => exact ih'' _
  | loop c invs e b k ih ih' =>
    intro p
    simp only [Body.check, lent_loopHead]
    exact .step fun _ => .step fun _ => .bind (ih _) fun _ => .step fun _ => .step fun _ => .step fun _ => ih' _
  | assert c k ih =>
    intro p
    simp only [Body.check, lent_cond]
    exact .step fun _ => .step fun _ => ih _

theorem needs_raised (p : Prog) (ls : List (LockDecl × Nat)) (b : Body) : ∀ n m,
    p.needs ls b n m = raised (fun m => b.check ((p.declsOf ls 0).lent m) .start) n m
  | 0, _ => rfl
  | n + 1, m => by
    rw [Prog.needs, raised]
    show (match b.check ((p.declsOf ls 0).lent m) .start with
      | .error (.memoryNeeded m') => p.needs ls b n m'
      | _ => m) = _
    split <;> rename_i h
    · rw [h]
      exact needs_raised p ls b n _
    · split <;> rename_i h'
      · exact absurd h' (h _)
      · rfl

/-- A program refused for want of memory is told the number it needs: with that `memory` the entry has `k` words beside
    the other contexts, the checker of its body accepts with those, if it does with any, and with less it does not. -/
theorem memory_needed {p : Prog} {n M : Nat} {ws : List Place} (h : p.ways = .error (.memoryNeeded n))
    (hM : p.main.check (p.declsOf p.latches M) .start = .ok ws) :
    ∃ k, n = k + p.crewRoom ∧ p.main.check (p.declsOf p.latches k) .start = .ok ws ∧ k ≤ M := by
  cases h0 : p.main.check p.decls .start with
  | ok ws =>
    rw [Prog.ways, h0] at h
    cases h
  | error e =>
    rw [Prog.ways, h0] at h
    cases e with
    | memoryNeeded m =>
      cases h
      refine ⟨_, rfl, ?_⟩
      rw [needs_raised]
      exact raised_least (m₀ := p.decls.memory) (asks_body p.decls p.main .start) h0 hM
    | _ => cases h

end Gabbro.Core.Lang.M0a
