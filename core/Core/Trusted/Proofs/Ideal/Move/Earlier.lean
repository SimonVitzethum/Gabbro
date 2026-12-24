module

public import Core.Trusted.Proofs.Ideal.Move.Hidden

/-
  A hidden instruction can run before a step of somebody else that acts on none of its words (`Exec.earlier`), and it
  makes the same edit there (`Before.edit`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The state `s` before a step of somebody else and the state `v` after it agree on what the hidden step `r` made in
    `v` acts on, and on the cells it meets. -/
structure Before (s v : State) (r : Step) : Prop where
  word : ∀ a, r.actsAt v a = true → s.word a = v.word a ∧ (a ∈ s.freshFree ↔ a ∈ v.freshFree)
  cells : ∀ b cell, v.cells b = some cell → s.cells b = some cell ∨
    (0 < cell.size ∧ ∀ a, b ≤ a ∧ a < b + cell.size → r.actsAt v a = false) ∨
    (cell.size = 0 ∧ ∃ cell', s.cells b = some cell' ∧ cell'.size = 0)

/-- A cell with a word the step acts on is the same before. -/
theorem Before.cell {s v : State} {r : Step} (h : Before s v r) {b a : Loc} {cell : Cell} (hc : v.cells b = some cell)
    (h1 : b ≤ a ∧ a < b + cell.size) (ha : r.actsAt v a = true) : s.cells b = some cell := by
  rcases h.cells b cell hc with h2 | ⟨-, h2⟩ | ⟨h2, -⟩
  · exact h2
  · exact absurd ((h2 a h1).symm.trans ha) Bool.false_ne_true
  · rw [h2] at h1
    exact absurd h1.2 (Nat.not_lt_of_le h1.1)

/-- A cell the step acts on as a whole has the same extent before. -/
theorem Before.size {s v : State} {r : Step} (h : Before s v r) {b : Loc} {cell : Cell} (hc : v.cells b = some cell)
    (ha : ∀ a, b ≤ a ∧ a < b + cell.size → r.actsAt v a = true) :
    ∃ cell', s.cells b = some cell' ∧ cell'.size = cell.size := by
  rcases h.cells b cell hc with h2 | ⟨h0, h2⟩ | ⟨h2, cell', h3, h4⟩
  · exact ⟨cell, h2, rfl⟩
  · have h1 : b ≤ b ∧ b < b + cell.size := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right h0⟩
    exact absurd ((h2 b h1).symm.trans (ha b h1)) Bool.false_ne_true
  · exact ⟨cell', h3, h4.trans h2.symm⟩

/-- The label of a word the step acts on, read through a cell that holds the word. -/
theorem Before.label {s v : State} {r : Step} (h : Before s v r) {cap : Cap} {a : Loc} {cell : Cell}
    (hc : v.cells cap.loc = some cell) (h1 : cap.loc ≤ a ∧ a < cap.loc + cell.size) (ha : r.actsAt v a = true) :
    s.wordLabel cap a = v.wordLabel cap a := by
  have hl : cellLabel s cap = cellLabel v cap := by unfold cellLabel; rw [hc, h.cell hc h1 ha]
  unfold State.wordLabel
  rw [hl]
  by_cases h2 : a ∈ v.freshFree
  · rw [if_pos h2, if_pos ((h.word a ha).2.mpr h2)]
  · rw [if_neg h2, if_neg fun h3 => h2 ((h.word a ha).2.mp h3)]

theorem acts_access {s : State} {c : Ctx} {via : Cap} {ev : Event} {auth : Option Msg} {dur : Nat} :
    (Step.access c via ev auth dur).actsAt s ev.loc = true := by
  change ((ev.loc == ev.loc) || false) = true
  rw [beq_self_eq_true]; rfl

theorem acts_left {s : State} {c : Ctx} {a b : Cap} {dur : Nat} {told : Option Nat} :
    (Step.ctEq c a b dur told).actsAt s a.loc = true := by
  change ((a.loc == a.loc || _) || false) = true
  rw [beq_self_eq_true]; rfl

theorem acts_right {s : State} {c : Ctx} {a b : Cap} {dur : Nat} {told : Option Nat} :
    (Step.ctEq c a b dur told).actsAt s b.loc = true := by
  change ((_ || b.loc == b.loc) || false) = true
  rw [beq_self_eq_true, Bool.or_true]; rfl

open Goal in
/-- A hidden instruction runs before the step of somebody else as after it. -/
theorem Exec.earlier {code : Code} {V : CSys} {hw : Hw} {w : Nat → List (Ctx × Nat) → Nat} {s : State} {c : Ctx}
    {l l' : Ctl}
    {d d₁ cell₁ w₁ : Nat} {vis rd : Bool} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step} (d' : Nat)
    (tl' : List (Ctx × Nat)) (hcode : code.instr (V.ctl c).pc = some i) (h : Exec (hw.under w) V.ref c l d tl i r l')
    (hv : visibleTo V.ref r = false) (hro : readsOthers code V (.act c r vis d₁ cell₁ w₁ rd) = false)
    (hi : (stepOf r).Inside V.ref) (hb : Before s V.ref (stepOf r)) :
    Hides r ∧ ∃ r', Exec (hw.under w) s c l d' tl' i r' l' ∧ r.map Step.plain = r'.map Step.plain := by
  cases h with
  | load r k off order ty width =>
      obtain ⟨cell, h1, h2⟩ := hi
      have h3 := (hb.word _ acts_access).1
      have h4 := hb.label h1 h2 acts_access
      dsimp only at h3 h4
      rw [← h3, ← h4]
      exact ⟨True.intro, _, .load r k off order ty width, rfl⟩
  | rmw op r k off v order ty width n hn =>
      obtain ⟨cell, h1, h2⟩ := hi
      have h3 := (hb.word _ acts_access).1
      have h4 := hb.label h1 h2 acts_access
      dsimp only at h3 h4
      rw [← h3, ← h4]
      exact ⟨True.intro, _, .rmw op r k off v order ty width n (by rw [h3]; exact hn), rfl⟩
  | rmwFail op r k off v order ty width g hn =>
      obtain ⟨cell, h1, h2⟩ := hi
      have h3 := (hb.word _ acts_access).1
      have h4 := hb.label h1 h2 acts_access
      dsimp only at h3 h4
      rw [← h3, ← h4]
      exact ⟨True.intro, _, .rmwFail op r k off v order ty width g (by rw [h3]; exact hn), rfl⟩
  | store k off v order ty width auth =>
      cases auth with
      | some q => cases hro
      | none =>
          have h3 := (hb.word _ acts_access).1
          dsimp only at h3
          rw [← h3]
          exact ⟨True.intro, _, .store k off v order ty width none, rfl⟩
  | ctEq r a b v h5 h6 =>
      obtain ⟨⟨ca, h1, h2⟩, cb, h3, h4⟩ := hi
      rw [← (hb.word _ acts_left).1, ← (hb.word _ acts_right).1] at h6
      rw [← hb.label h1 ⟨Nat.le_refl _, Nat.lt_add_of_pos_right h2⟩ acts_left,
        ← hb.label h3 ⟨Nat.le_refl _, Nat.lt_add_of_pos_right h4⟩ acts_right]
      exact ⟨True.intro, _, .ctEq r a b v h5 h6, rfl⟩
  | take m qid =>
      change (match code.instr (V.ctl c).pc with | some (.take ..) | some (.pick ..) => true | _ => false) = false
          at hro
      rw [hcode] at hro
      cases hro
  | pick k i =>
      change (match code.instr (V.ctl c).pc with | some (.take ..) | some (.pick ..) => true | _ => false) = false
          at hro
      rw [hcode] at hro
      cases hro
  | crypto key nonce purpose algo =>
      cases algo with
      | some q => cases hro
      | none => exact ⟨True.intro, _, .crypto key nonce purpose none, rfl⟩
  | const r n => exact ⟨True.intro, _, .const r n, rfl⟩
  | arith o r a b => exact ⟨True.intro, _, .arith o r a b, rfl⟩
  | jump t => exact ⟨True.intro, _, .jump t, rfl⟩
  | branchTaken r t h1 => exact ⟨True.intro, _, .branchTaken r t h1, rfl⟩
  | branchNext r t h1 => exact ⟨True.intro, _, .branchNext r t h1, rfl⟩
  | erase k => exact ⟨True.intro, _, .erase k, rfl⟩
  | hash r a b => exact ⟨True.intro, _, .hash r a b, rfl⟩
  | wrap key dest => exact ⟨True.intro, _, .wrap key dest, rfl⟩
  | assert r => exact ⟨True.intro, _, .assert r, rfl⟩
  | msgPayload r m => exact ⟨True.intro, _, .msgPayload r m, rfl⟩
  | msgPresent r m => exact ⟨True.intro, _, .msgPresent r m, rfl⟩
  | mac r key data purpose => exact ⟨True.intro, _, .mac r key data purpose, rfl⟩
  | flushTiming => exact ⟨True.intro, _, .flushTiming, rfl⟩
  | _ => first | (cases hv; done) | (cases hro; done)

/-- The words a hidden step acts on are the same before. -/
theorem Before.acts {s v : State} {r : Option Step} (hh : Hides r) (hi : (stepOf r).Inside v)
    (hb : Before s v (stepOf r)) : (stepOf r).actsAt s = (stepOf r).actsAt v := by
  have cover : ∀ {via : Cap} {b : Loc → Bool}, (∃ cell, v.cells via.loc = some cell) →
      (∀ a, (stepOf r).actsAt v a = ((match v.cells via.loc with
        | some cell => decide (via.loc ≤ a ∧ a < via.loc + cell.size)
        | none => false) || b a)) → ∀ a, (match s.cells via.loc with
        | some cell => decide (via.loc ≤ a ∧ a < via.loc + cell.size)
        | none => false) = (match v.cells via.loc with
        | some cell => decide (via.loc ≤ a ∧ a < via.loc + cell.size)
        | none => false) := by
    rintro via b ⟨cell, hc⟩ h a
    obtain ⟨cell', h1, h2⟩ := hb.size hc fun a ha => by
      rw [h a, hc]
      change (decide (via.loc ≤ a ∧ a < via.loc + cell.size) || b a) = true
      rw [decide_eq_true ha]; rfl
    rw [hc, h1]
    change decide (via.loc ≤ a ∧ a < via.loc + cell'.size) = decide (via.loc ≤ a ∧ a < via.loc + cell.size)
    rw [h2]
  funext a
  cases r with
  | none => rfl
  | some r =>
      cases r with
      | access c via ev auth dur => rfl
      | ctEq c x y dur told => rfl
      | clause c b => rfl
      | erase c via => exact congrArg (· || false) (cover (b := fun _ => false) hi (fun _ => rfl) a)
      | crypto c key nonce purpose auth dur =>
          exact congrArg (fun x => (x || (nonce == some a)) || false)
            (cover (via := key) (b := fun a => nonce == some a) hi (fun a => Bool.or_false _) a)
      | wrap c key dest =>
          exact congrArg (fun x => (x || (dest == a)) || false)
            (cover (via := key) (b := fun a => dest == a) hi (fun a => Bool.or_false _) a)
      | _ => exact hh.elim

/-- The cells a hidden step needs are there before. -/
theorem Before.inside {s v : State} {r : Option Step} (hh : Hides r) (hi : (stepOf r).Inside v)
    (hb : Before s v (stepOf r)) : (stepOf r).Inside s := by
  have cover : ∀ {via : Cap} {b : Loc → Bool}, (∃ cell, v.cells via.loc = some cell) →
      (∀ a, (stepOf r).actsAt v a = ((match v.cells via.loc with
        | some cell => decide (via.loc ≤ a ∧ a < via.loc + cell.size)
        | none => false) || b a)) → ∃ cell, s.cells via.loc = some cell := by
    rintro via b ⟨cell, hc⟩ h
    obtain ⟨cell', h1, -⟩ := hb.size hc fun a ha => by
      rw [h a, hc]
      change (decide (via.loc ≤ a ∧ a < via.loc + cell.size) || b a) = true
      rw [decide_eq_true ha]; rfl
    exact ⟨cell', h1⟩
  cases r with
  | none => exact True.intro
  | some r =>
      cases r with
      | access c via ev auth dur =>
          obtain ⟨cell, h1, h2⟩ := hi
          exact ⟨cell, hb.cell h1 h2 acts_access, h2⟩
      | ctEq c x y dur told =>
          obtain ⟨⟨ca, h1, h2⟩, cb, h3, h4⟩ := hi
          exact ⟨⟨ca, hb.cell h1 ⟨Nat.le_refl _, Nat.lt_add_of_pos_right h2⟩ acts_left, h2⟩,
            cb, hb.cell h3 ⟨Nat.le_refl _, Nat.lt_add_of_pos_right h4⟩ acts_right, h4⟩
      | clause c b => exact True.intro
      | erase c via => exact cover (b := fun _ => false) hi fun _ => rfl
      | crypto c key nonce purpose auth dur =>
          exact cover (via := key) (b := fun a => nonce == some a) hi fun a => Bool.or_false _
      | wrap c key dest => exact cover (via := key) (b := fun a => dest == a) hi fun a => Bool.or_false _
      | _ => exact hh.elim

/-- A hidden step makes the same edit before. -/
theorem Before.edit {s v : State} {r : Option Step} (hh : Hides r) (hi : (stepOf r).Inside v)
    (hb : Before s v (stepOf r)) (hd : ∀ r', r = some r' → s.dom r'.ctx = v.dom r'.ctx) : editOf s r = editOf v r := by
  cases r with
  | none => rfl
  | some r =>
      cases r with
      | access c via ev auth dur =>
          have h1 : s.word ev.loc = v.word ev.loc := (hb.word _ acts_access).1
          have h2 : s.dom c = v.dom c := hd _ rfl
          dsimp only [editOf]
          rw [h1, h2]
      | erase c via =>
          obtain ⟨cell, hc⟩ := hi
          have ha : ∀ a, via.loc ≤ a ∧ a < via.loc + cell.size → (Step.erase c via).actsAt v a = true :=
            fun a ha => covers_acts hc ⟨ha.1, by rw [hc]; exact ha.2⟩
          obtain ⟨cell', h1, h2⟩ := hb.size hc ha
          have hs : (s.cells via.loc).elim 1 Cell.size = (v.cells via.loc).elim 1 Cell.size := by rw [h1, hc]; exact h2
          have hw : ∀ n, n ≤ cell.size → (List.range n).map (fun k => (c, via.loc + k, s.word (via.loc + k), false)) =
              (List.range n).map fun k => (c, via.loc + k, v.word (via.loc + k), false) := fun n hn =>
            List.map_congr_left fun k hk => by
              rw [(hb.word _ (ha _ ⟨Nat.le_add_right .., Nat.add_lt_add_left
                (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hn) _⟩)).1]
          dsimp only [editOf]
          rw [hs, hw _ (by rw [hc]; exact Nat.le_refl _)]
      | crypto c key nonce purpose auth dur =>
          cases nonce with
          | none => rfl
          | some n =>
              have h1 : s.word n = v.word n := (hb.word n (by
                change ((_ || (some n == some n)) || false) = true
                rw [beq_self_eq_true, Bool.or_true]; rfl)).1
              dsimp only [editOf]
              rw [h1]
      | wrap c key dest => rfl
      | ctEq c a b dur told => rfl
      | clause c b => rfl
      | _ => exact hh.elim

theorem editOf_plain (s : State) (r : Option Step) : editOf s (r.map Step.plain) = editOf s r := by
  cases r with
  | none => rfl
  | some r => cases r <;> rfl

end Gabbro.Core.Ref
