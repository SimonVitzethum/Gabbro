module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.Refuted.ListB2
public import Core.Trusted.Proofs.AB.OnceCountsA

/-
  Executions of refused texts that break the legs of machine B one by one, each with a handle passed on, a cell made
  twice or a key.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw} {es : List (Option CEv)}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The events of a reading. -/
abbrev eventsOf (ds : List DeclLine) (es : List (Option CEv)) : List Axiomatic.Ev :=
  AB.readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)

/-- Every event between positions `s` and `i` of a kind that does not occur there. -/
theorem noEvBetween {p : Axiomatic.Ev → Bool} {s i : Nat}
    (hn : (((eventsOf ds es).take i).drop (s + 1)).any p = false) {k : Nat} {e : Axiomatic.Ev} (h1 : s < k) (h2 : k < i)
    (he : (readOf ds es).event k = some e) : p e = false := by
  refine Bool.eq_false_iff.mpr (List.any_eq_false.mp hn e (List.mem_of_getElem? (i := k - (s + 1)) ?_))
  rw [List.getElem?_drop, Nat.add_sub_cancel' h1, List.getElem?_take_of_lt h2]
  exact he

/-- What takes a handle or ends a cell. -/
def isLoss : Axiomatic.Ev → Bool
  | .grant .. | .free .. | .quarantine .. | .revoke .. | .protect .. | .endCtx .. | .crash | .crashWarm | .resetDev ..
  | .preempt .. | .switchDomain .. => true
  | _ => false

/-- A creation gives the handle that is passed on later, with nothing lost between. -/
theorem holds_made {s i b size g o l p du shp : Nat} {k : Axiomatic.CellKind} {ly : Nat → Option (Nat × Nat)}
    {e : Axiomatic.Ev} (hsi : s < i)
    (h1 : (readOf ds es).event s = some (.alloc 0 b size g o l k p du ly shp)) (h2 : (readOf ds es).event i = some e)
    (h3 : e.ctx = 0) (h4 : e.ofHw = false) (h5 : (((eventsOf ds es).take i).drop (s + 1)).any isLoss = false) :
    (readOf ds es).Holds 0 ⟨b, g, true⟩ i := by
  refine ⟨s, hbNext hsi h1 h2 h3.symm rfl h4, .inl ⟨_, _, _, _, _, _, _, _, h1, rfl⟩, fun t ht1 ht2 ht => ?_⟩
  have h6 : ∀ e', (readOf ds es).event t = some e' → isLoss e' = false := fun e' he =>
    noEvBetween h5 (AB.hb_lt_readX ht1) (AB.hb_lt_readX ht2) he
  rcases ht with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | h | h | h | ⟨_, _, _, h⟩ |
    ⟨_, _, h⟩ <;> cases h6 _ h

/-- The end of a cell. -/
def isEnd : Axiomatic.Ev → Bool
  | .free .. | .quarantine .. | .revoke .. => true
  | _ => false

theorem live_made {s i b size g o l p du shp : Nat} {k : Axiomatic.CellKind} {ly : Nat → Option (Nat × Nat)}
    {e : Axiomatic.Ev} (hsi : s < i)
    (h1 : (readOf ds es).event s = some (.alloc 0 b size g o l k p du ly shp)) (h2 : (readOf ds es).event i = some e)
    (h3 : e.ctx = 0) (h4 : e.ofHw = false) (h5 : (eventsOf ds es).any isCrash = false)
    (h6 : (eventsOf ds es).any isEnd = false) : (readOf ds es).LiveAt i b g :=
  ⟨s, _, _, _, _, _, .inl ⟨_, _, _, _, h1⟩, hbNext hsi h1 h2 h3.symm rfl h4, noCrash h5, fun f hf => by
    rcases hf with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases noEv h6 h⟩

/-- A handle of a new cell given to a context that does not run. -/
def giftText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false,
  .grant (.num 0) (.num 1) none, .stop]

theorem brokenB_22 : BrokenB 22 :=
  brokenB_pass [.budget 0 0] giftText false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.grant ..)
        (stepKept ⟨⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial, ⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial,
          trivial⟩)
        (.done _), fun i c d hd a shp he => by
        have hi : i = 5 := by
          rcases Nat.lt_trichotomy i 5 with h1 | h1 | h1
          · match i, he with
            | 0, he | 1, he | 2, he | 3, he | 4, he => cases he
          · exact h1
          · cases noEvAfter (p := isPass) (w := 5) rfl h1 he
        subst hi
        cases he
        exact ⟨holds_made (s := 2) (by omega) rfl rfl rfl rfl rfl,
          live_made (s := 2) (by omega) rfl rfl rfl rfl rfl rfl⟩,
      fun _ _ _ _ _ he => (by cases noEv (p := fun e => e matches .share ..) rfl he), fun h => by
        rcases (h.2.1 5 0 1 _ (.inl ⟨_, _, rfl⟩) S.inside (by field S) (by field S)).1 with h1 | ⟨_, _, _, h1, _⟩
        · cases h1
        · cases noEv (p := fun e => e matches .spawn ..) rfl h1⟩

/-- One lock taken at two ranks. -/
def twiceText : List Stmt := [.lock 0 0, .unlock 0, .lock 0 1, .const (.num 0) 0, .stop]

theorem brokenB_31 : BrokenB 31 :=
  brokenB [.budget 0 0] twiceText false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) (stepKept (kept_wait rfl)) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) (stepKept (kept_take rfl rfl)) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.unlock _)
        (stepKept ⟨trivial, trivial, trivial, trivial, ⟨_, rfl⟩, trivial, trivial⟩) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) (stepKept (kept_wait rfl)) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) (stepKept (kept_take rfl rfl)) (.done _), rfl,
      fun h => nomatch h 3 12 0 0 0 0 1 rfl rfl⟩

/-- The durable cell made, given back and made again for data of a lower level. -/
def againText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 1 0 0 false, .free (.num 0),
  .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false, .stop]

/-- The one cell of a state. -/
theorem only_cell {f : Nat → Option Cell} {cell x : Cell} {b : Nat} (hf : f = upd (fun _ => none) 0 (some cell))
    (h : f b = some x) : b = 0 ∧ x = cell := by
  rw [hf] at h
  unfold upd at h
  by_cases hb : b = 0
  · rw [if_pos hb] at h
    exact ⟨hb, (Option.some.inj h).symm⟩
  · rw [if_neg hb] at h
    cases h

theorem durable_one {b n : Nat} (h : (some (0, 1) : Option (Nat × Nat)) = some (b, n)) :
    0 + 1 ≤ b ∨ b + n ≤ 0 ∨ (0 = b ∧ 1 = n) := by
  cases h
  exact .inr (.inr ⟨rfl, rfl⟩)

theorem brokenB_33 : BrokenB 33 :=
  brokenB [.durable 0 1] againText false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl)
          (fun _ _ hb => durable_one hb) (Hw.inPool_none rfl))
        (stepKept ⟨⟨nofun, nofun, nofun, Nat.one_pos, Nat.le_of_ble_eq_true rfl, slots_ok 1,
            fun _ _ hb => durable_one hb⟩,
          trivial, trivial, trivial, trivial, trivial, trivial⟩) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.free _)
        (stepKept ⟨.inl ⟨⟨.head _, _, rfl, rfl, rfl⟩, .inl rfl⟩, trivial, trivial, trivial, trivial, trivial,
          trivial⟩) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl)
          (fun b x hb hx => (by
            by_cases h0 : b = 0
            · subst h0; cases hb; exact absurd rfl hx
            · exact .inr (Nat.one_le_iff_ne_zero.mpr h0)))
          (fun x hb => (by cases hb; rfl)) (Nat.le_of_ble_eq_true rfl)
          (fun _ _ hb => durable_one hb) (Hw.inPool_none rfl))
        (stepKept ⟨⟨fun b x hb hx => (by
            by_cases h0 : b = 0
            · subst h0; cases hb; exact absurd rfl hx
            · exact .inr (Nat.one_le_iff_ne_zero.mpr h0)), fun x hb => (by cases hb; rfl), nofun, Nat.one_pos,
          Nat.le_of_ble_eq_true rfl, slots_ok 1, fun _ _ hb => durable_one hb⟩,
          trivial, trivial, trivial, trivial, trivial, trivial⟩) (.done _), rfl, fun h => by
        obtain ⟨_, _, c, b, n, g, o, l, k, p, d, ly, shp, _, h1, h2⟩ := h.2 8 0 1 1 0 0 .data 0 0 1
          (.inl ⟨_, _, _, _, rfl⟩) S.durable Nat.one_pos Nat.one_pos
        rcases h1 with h1 | ⟨_, h1⟩
        · cases h1
          have h3 := (h2 2 _ _ _ _ _ _ _ _ _ _ (by omega) (.inl rfl) fun t _ _ _ _ _ _ _ _ _ _ h3 h4 =>
            ⟨fun he => (by cases noEvBetween (p := isUpdate) rfl h3 h4 he),
              fun _ he => (by cases noEvBetween (p := isUpdate) rfl h3 h4 he)⟩).1
          exact Nat.ne_of_beq_eq_false rfl h3
        · cases h1⟩

/-- A key wrapped into a cell that is read before it is written again. -/
def peekText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 1 0 false,
  .allocS (.num 5) (.num 6) (.num 1) 0 0 0 false, .wrap (.num 0) (.num 5),
  .load (.num 7) (.num 5) (.num 8) .na 0 1, .stop]

/-- What writes a whole word. -/
def isWrite : Axiomatic.Ev → Bool
  | .access _ e _ _ => e.kind.writes
  | .alloc .. | .allocFresh .. | .erase .. | .fault .. => true
  | _ => false

theorem brokenB_12 : BrokenB 12 :=
  brokenB [.budget 0 0] peekText false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 1 Nat.one_pos (fun _ h => nomatch h)
          (fun b x hb _ => (by obtain ⟨rfl, rfl⟩ := only_cell rfl hb; exact .inl (Nat.le_refl 1)))
          (fun x hb => nomatch hb) (Nat.le_of_ble_eq_true rfl) nofun (Hw.inPool_none rfl))
        (stepKept ⟨⟨fun b x hb _ => (by obtain ⟨rfl, rfl⟩ := only_cell rfl hb; exact .inl (Nat.le_refl 1)),
          fun x hb => (nomatch hb), nofun, Nat.one_pos, Nat.le_of_ble_eq_true rfl, slots_ok 1, nofun⟩,
          trivial, trivial, trivial, trivial, trivial, trivial⟩) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.wrap ..)
        (stepKept ⟨⟨⟨.tail _ (.head _), _, rfl, rfl, rfl⟩, _, rfl, rfl, Nat.one_pos, rfl, _,
          ⟨.head _, _, rfl, rfl, rfl⟩, rfl, rfl⟩, trivial, ⟨⟨_, rfl, rfl, Nat.one_pos⟩, _, rfl, rfl, rfl, _,
          ⟨.head _, _, rfl, rfl, rfl⟩, rfl, rfl⟩, trivial, trivial, trivial, trivial⟩) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.load ..)
        (stepKept (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl (Nat.lt_succ_self 1)
          (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl))
          rfl rfl rfl rfl fun _ => rfl))
        (.done _), rfl, fun h => by
        obtain ⟨k, h1, h2, h3⟩ := h.2.2.2.2.1 8 0 _ 1 11 _ _ _ _ rfl rfl (by omega) rfl nofun
        rcases h1 with ⟨_, _, _, _, h1, h4, _⟩ | (⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩) |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, h1⟩
        · have h5 := noEvBetween (p := isWrite) rfl h2 h3 h1
          exact Bool.noConfusion (h4.symm.trans h5)
        all_goals cases noEvBetween (p := isWrite) rfl h2 h3 h1⟩

end Gabbro.Core.Lang.M0a
