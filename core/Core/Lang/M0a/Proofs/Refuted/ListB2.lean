module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.Refuted.ListB
public import Core.Trusted.Proofs.Ref.TakeoverRules

/-
  Executions of refused texts that break the legs of machine B one by one, each with a cell or an answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The layout of the cells an allocation of the text makes. -/
theorem slots_ok (n : Nat) : LayoutOk n fun _ => some (0, 1) := fun off ty w ho h => by
  cases h
  exact ⟨Nat.one_pos, ho⟩

/-- A cell made where nothing is. -/
theorem kept_alloc {d : Decl} {s : State} {c base size label purpose dur shp : Nat} {kind : Kind}
    {ly : Nat → Option (Nat × Nat)} (h1 : ∀ b, s.cells b = none) (h2 : 0 < size) (h3 : base + size ≤ 2 ^ 64)
    (h4 : s.durRegion = none) (h5 : LayoutOk size ly) :
    KeptAt d s (.alloc c base size label kind purpose dur ly false shp) :=
  ⟨⟨fun b cell hb => (by rw [h1] at hb; cases hb), fun cell hb => (by rw [h1] at hb; cases hb), nofun, h2, h3, h5,
    fun b n hb => (by rw [h4] at hb; cases hb)⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- An access of a whole word through a handle that is held, whose event cites no answer and names no source. -/
theorem kept_access {d : Decl} {s : State} {c dur : Nat} {via : Cap} {ev : Event} {cell : Cell}
    (h1 : via ∈ s.held c) (h2 : s.cells via.loc = some cell) (h3 : cell.state = .live) (h4 : via.gen = cell.gen)
    (h5 : via.write = true) (h6 : cell.kind ≠ .key) (h7 : cell.exec = false) (h8 : via.loc ≤ ev.loc)
    (h9 : cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width)) (h10 : ev.loc < via.loc + cell.size)
    (h11 : ev.loc - via.loc + ev.width ≤ cell.size) (h12 : ev.loc < 2 ^ 64) (h13 : s.aliases = []) (h14 : ev.part = {})
    (h15 : ev.ctx = c) (h16 : ev.rf = none) (h17 : ev.kind = .read → ev.value = s.word ev.loc) :
    KeptAt d s (.access c via ev none dur) := by
  refine ⟨⟨⟨h1, cell, h2, h3, h4⟩, h12, cell, h2, h8, h10, fun _ => h5, h9, fun _ => h7, h11, fun _ _ _ hm => ?_, ?_⟩,
    trivial, fun x hx => ?_, trivial, trivial, ⟨h15, fun _ hi => ?_, fun _ hk => ?_, fun _ => ?_⟩, trivial⟩
  · rw [h13] at hm
    cases hm
  · rw [h14]
    exact ⟨.inr (.inr (.inr rfl)), rfl, Nat.le_refl 8⟩
  · rw [h2] at hx
    cases hx
    exact h6
  · rw [h16] at hi
    cases hi
  · rw [h14, h17 hk]
    rfl
  · rw [h14]
    rfl

/-- A use of a handle that is held. -/
theorem kept_revoke {d : Decl} {s : State} {c shp : Nat} {via : Cap} (h1 : Usable s c via) :
    KeptAt d s (.revoke c via shp) := ⟨h1, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- A cell of more words than the domain may hold. -/
def growText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false, .stop]

theorem brokenB_19 : BrokenB 19 :=
  brokenB [.memLimit 0 0] growText false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) (.done _), rfl,
      fun h => by
        have h1 := h 2 0 0 (by field S) [2] (List.nodup_singleton 2) fun a ha => by
          rcases List.mem_singleton.mp ha with rfl
          exact ⟨_, _, _, _, _, _, _, _, _, _, .inl rfl, domainZero rfl _ _, .inr rfl, noCrash rfl⟩
        exact Nat.not_succ_le_zero _ h1⟩

/-- A label with the compartment of level one does not flow to level zero. -/
theorem one_above {a b c : Nat} (h : Flows (joinLabel (joinLabel (joinLabel 1 a) b) c) 0) : False := by
  have h1 := congrArg (Nat.testBit · 0) h
  simp only [joinLabel, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, Bool.and_false] at h1
  rw [show Nat.testBit 1 0 = true from rfl, Bool.true_or, Bool.true_or, Bool.true_or] at h1
  cases h1

/-- A clock of level one stored into a cell of level zero. -/
def spillText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false, .clock (.num 3),
  .store (.num 0) (.num 4) (.num 3) .na 0 1 none, .stop]

theorem spill_breaks {h : Hw} (hh : PlainHw h) (hl : h.domLevel 0 = 1) (S : Solo (fullHead [.level 0 1]) spillText) :
    ∃ es u, TestRun (fullHead [.level 0 1]) spillText h (beginAt (fullHead [.level 0 1])) es u ∧
      (AB.readRun (State.empty (fun _ => 0) (durableIn (fullHead [.level 0 1]))) [] (emitted CEv.emit es)).any
        isPass = false ∧
      ¬ (stage.BList (refText (fullHead [.level 0 1]) spillText) h (readOf (fullHead [.level 0 1]) es)).getD 20 True :=
  ⟨_, _, S.goes hh rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
    S.goes hh rfl rfl rfl rfl
      (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none hh.pool))
      (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
    S.goes hh rfl rfl rfl rfl (.clock _ _ rfl) (stepMild rfl) <|
    S.goes hh rfl rfl rfl rfl (.store ..)
      (stepKept (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
        (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun)) (.done _), rfl, fun h1 => by
      have h1 := h1.1 8 _ _ _ _ rfl rfl 0
        (.inl ⟨2, 1, 0, .data, 0, .live, by omega, .inl ⟨_, _, _, _, rfl⟩, rfl, nofun⟩)
      have h1 : Flows (joinLabel (joinLabel (joinLabel (h.domLevel 0) _) _) _) 0 := h1
      rw [hl] at h1
      exact one_above h1⟩

theorem brokenB_20 : BrokenB 20 :=
  brokenB [.level 0 1] spillText false rfl fun S => spill_breaks (refHw_steady _ _) (S.level false) S

/-- What gives a word another value. -/
def isUpdate : Axiomatic.Ev → Bool
  | .alloc .. | .allocFresh .. | .erase .. | .fault .. => true
  | _ => false

theorem brokenB_13 : BrokenB 13 :=
  brokenB [.budget 0 0] leaveText false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.store ..)
        (stepKept (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun)) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.revoke ..)
        (stepKept (kept_revoke ⟨.head _, _, rfl, rfl, rfl⟩)) (.done _), rfl, fun h => by
        have h1 := h.2.2.2 8 _ (.inr (.inr ⟨_, _, rfl⟩)) 0 5 _ _ _ _ rfl rfl (.inl S.inside) (by omega) rfl rfl
          ⟨2, _, _, _, _, .inl ⟨_, _, _, _, rfl⟩, Nat.one_pos⟩
          (fun u _ _ _ _ _ _ _ _ _ _ hu _ he => by
            rcases he with he | ⟨_, he⟩ <;> cases noEvAfter (p := isUpdate) (w := 5) rfl hu he)
          ⟨2, _, _, _, _, _, _, _, _, _, _, by omega, .inl rfl, Nat.one_pos, rfl, Nat.one_pos,
            fun u _ _ _ _ _ _ _ _ _ _ hu _ => ⟨fun he => (by cases noEvAfter (p := isUpdate) (w := 2) rfl hu he),
              fun _ he => (by cases noEvAfter (p := isUpdate) (w := 2) rfl hu he)⟩⟩
        rcases h1 with ⟨z, h1, hz, _⟩ | ⟨⟨k, h1, _⟩, _⟩
        · rcases h1 with (⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩) |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, h1, _⟩ <;>
            cases noEvAfter (p := isUpdate) (w := 5) rfl hz h1
        · rcases h1 with h1 | h1 <;> cases noEv (p := isCrash) rfl h1⟩

theorem brokenB_39 : BrokenB 39 :=
  brokenB [.budget 0 0] deviceText false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocP _ _ _ _ _ 0 Nat.one_pos rfl nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.offPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) (Nat.succ_pos _) (Nat.le_of_ble_eq_true rfl) rfl (rawLayout_ok _))) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.rmw _ _ _ _ _ _ _ _ _ rfl)
        (stepKept (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl (Nat.succ_pos _)
          (Nat.le_of_ble_eq_true rfl) (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun)) (.done _), rfl, fun h =>
        (h 5 _ _ _ _ rfl).2 (S.device 0) S.inside (.inl rfl)
          ⟨2, _, _, _, _, _, _, _, _, by omega, .inl rfl⟩⟩

/-- A tag of a key for the purpose `n` released on a channel on which nobody may release. -/
def sealText (n : Nat) : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 1 n false,
  .mac (.num 1) (.num 0) (.num 0) n, .send (.num 0) (.num 1) 0 0 true none, .stop]

theorem brokenB_25_of {n : Nat} (hn : ¬ TagPurpose n) (ht : testText [.budget 0 0] (sealText n) = true) :
    BrokenB 25 :=
  brokenB [.budget 0 0] (sealText n) false ht fun S =>
    ⟨_, _, S.goes (refHw_steady _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl))
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.mac ..)
        (stepKept ⟨⟨⟨.head _, _, rfl, rfl, rfl⟩, nofun⟩, trivial,
          ⟨⟨_, rfl, rfl, rfl, Nat.one_pos⟩, rfl, nofun, fun _ => rfl, .inr ⟨nofun, fun _ => nofun⟩⟩,
          trivial, trivial, trivial, trivial⟩) <|
      S.goes (refHw_steady _ _) rfl rfl rfl rfl (.send ..) (stepMild rfl) (.done _), rfl, fun h => by
        have h1 : (stage.decl (refText (fullHead [.budget 0 0]) (sealText n))).release 0 0 = true := by
          refine h.1 8 0 ?_ 0 none (Eq.trans (b := some (.send 0 ⟨0, _, _⟩ 0 (decide (¬ TagPurpose n)) none)) rfl ?_)
          rotate_left
          · rw [decide_eq_true hn]
        rw [show (stage.decl (refText (fullHead [.budget 0 0]) (sealText n))).release 0 0 = false by field S] at h1
        cases h1⟩

theorem brokenB_25 : BrokenB 25 := brokenB_25_of notTag_zero rfl

/-- An effect that cites an answer to a question nobody asked. -/
def heedText : List Stmt := [.send (.num 0) (.num 0) 0 0 false (some (.num 0)), .stop]

theorem heed_breaks {h : Hw} (hh : PlainHw h) (S : Solo (fullHead [.budget 0 0]) heedText) :
    ∃ es u, TestRun (fullHead [.budget 0 0]) heedText h (beginAt (fullHead [.budget 0 0])) es u ∧
      (AB.readRun (State.empty (fun _ => 0) (durableIn (fullHead [.budget 0 0]))) [] (emitted CEv.emit es)).any
        isPass = false ∧
      ¬ (stage.BList (refText (fullHead [.budget 0 0]) heedText) h (readOf (fullHead [.budget 0 0]) es)).getD 9 True :=
  ⟨_, _, .env (r := .recv 0 ⟨0, 0, 0⟩)
      ⟨rfl, .symm (by
        show labelOfText _ _ = _
        unfold labelOfText channelOfText
        rw [S.lines]
        rfl), Nat.two_pow_pos 64, fun h => absurd (by field S) h⟩
      ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩ (kept_mild rfl) <|
    S.goes hh rfl rfl rfl rfl (.send ..)
      (stepKept ⟨trivial, ⟨rfl, .head _⟩, trivial, trivial, trivial, trivial, trivial⟩) (.done _), rfl, fun h => by
      obtain ⟨_, _, q, h1, _⟩ := h 1 _ 0 0 _ rfl rfl rfl
      cases noEv (p := fun e => e matches .ask ..) rfl h1⟩

theorem brokenB_9 : BrokenB 9 :=
  brokenB [.budget 0 0] heedText false rfl fun S => heed_breaks (refHw_steady _ _) S

end Gabbro.Core.Lang.M0a
