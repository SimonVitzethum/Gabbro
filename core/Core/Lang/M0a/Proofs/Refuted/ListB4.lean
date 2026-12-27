module

public import Core.Lang.M0a.Proofs.Refuted.ListB3
public import Core.Lang.M0a.Proofs.Refuted.Alone
public import Core.Lang.M0a.Proofs.Refuted.ListA3

/-
  Executions of refused texts that break the order legs of machine B: a cell shared with an outside party that writes it
  at any time. With them every leg of machine B that does not hold by construction is broken by a refused text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- What an access before it is synchronised with although it releases nothing. -/
def isGather : Axiomatic.Ev → Bool
  | .crash | .crashWarm | .revoke .. | .preempt .. => true
  | _ => false

/-- An access that releases nothing is synchronised with no such event. -/
theorem noSw_access {x : Axiomatic.Execution}
    (hh : ∀ i j, x.handoff i j → Axiomatic.canonicalHandoff x.event i j) {i j : Nat} {h : Axiomatic.Handle}
    {e : Ref.Event} {a : Option Nat} {d : Nat} {b : Axiomatic.Ev} (hi : x.event i = some (.access h e a d))
    (ho : e.order.releases = false) (hj : x.event j = some b) (hb : isGather b = false) : ¬ Axiomatic.Sw x i j := by
  have at_ : ∀ {b'}, x.event i = some b' → b' = .access h e a d := fun h1 => Option.some.inj (h1.symm.trans hi)
  have to_ : ∀ {b'}, x.event j = some b' → isGather b' = false := fun h1 => by
    rw [Option.some.inj (h1.symm.trans hj)]; exact hb
  rintro (⟨_, _, _, _, _, _, _, _, h1, -, -, h2, -⟩ | h1 | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
    ⟨-, ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩⟩ | ⟨_, _, _, _, _, _, _, -, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, h1, -⟩ | ⟨w, _, _, _, _, _, _, _, _, _, h1, -, -, -, -, -, -, -, h2, -⟩)
  · cases at_ h1
    rw [ho] at h2
    cases h2
  · obtain ⟨-, h1⟩ := hh i j h1
    rcases h1 with ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, h1, -⟩ | ⟨-, h1 | h1⟩ | ⟨_, _, _, _, _, h1, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨_, _, _, h1, -⟩ <;>
      first
      | cases to_ h1; done
      | cases at_ h1
  · cases at_ h1
  · cases at_ h1
  · cases to_ h1
  · cases at_ h1
  · cases to_ h1
  · cases at_ h1
  · cases at_ h1
  · cases at_ h1
  · cases at_ h1.1
  · cases at_ h1
  · cases at_ h1
  · rcases h2 with ⟨rfl, h2⟩ | ⟨-, h2⟩
    · cases at_ h1
      rw [h2] at ho
      cases ho
    · cases at_ h2

/-- Two neighbouring events are ordered by their context or by one synchronisation. -/
theorem hb_next {ds : List DeclLine} {es : List (Option CEv)} {i : Nat}
    (h : Axiomatic.Hb (readOf ds es) i (i + 1)) :
    (readOf ds es).po i (i + 1) ∨ Axiomatic.Sw (readOf ds es) i (i + 1) := by
  match h with
  | .po h => exact .inl h
  | .sw h => exact .inr h
  | .trans h1 h2 =>
    have h3 := AB.hb_lt_readX h1
    have h4 := AB.hb_lt_readX h2
    omega

/-- A cell shared with the outside party `1`, which then writes it, and the instruction `s` on it. -/
def openText (s : Stmt) : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false,
  .share (.num 0) (.num 1), s, .stop]

/-- The write of the outside party through the shared handle. -/
def openStep : Step := .access 1 ⟨0, 0, true⟩ raceEvent none 0

/-- That write is not ordered before the next event. -/
theorem open_unordered {es : List (Option CEv)} {b : Axiomatic.Ev} {d : Nat}
    (h1 : (readOf raceHead es).event 8 = some (.access ⟨0, 0, true⟩ raceEvent none d))
    (h2 : (readOf raceHead es).event 9 = some b) (h3 : b.ctx = 0) (h4 : isGather b = false) :
    ¬ (Axiomatic.Hb (readOf raceHead es) 8 9 ∨ Axiomatic.Hb (readOf raceHead es) 9 8) := by
  rintro (h | h)
  · rcases hb_next h with ⟨_, _, _, h5, h6, h7, _⟩ | h
    · cases h5.symm.trans h1
      cases h6.symm.trans h2
      rw [h3] at h7
      cases h7
    · exact noSw_access (fun _ _ h => h) h1 rfl h2 h4 h
  · exact Nat.not_lt.mpr (Nat.le_succ 8) (AB.hb_lt_readX h)

theorem brokenB_4 : BrokenB 4 :=
  brokenB_pass raceHead (openText (.store (.num 0) (.num 3) (.num 3) .na 0 1 none)) false false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun)
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.share ..)
        (stepKept ⟨⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial, ⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial,
          trivial⟩) <|
      .env (r := openStep)
        ⟨by field S, fun _ => rfl, nofun, rfl, .inl rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, Nat.two_pow_pos 64,
          nofun⟩
        ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
        (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.store ..)
        (stepKept (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun)) (.done _),
      fun _ _ _ _ _ _ he => (by cases noEv (p := fun e => e matches .grant ..) rfl he), fun i c d hd shp he => by
        have hi : i = 5 := by
          rcases Nat.lt_trichotomy i 5 with h1 | h1 | h1
          · match i, he with
            | 0, he | 1, he | 2, he | 3, he | 4, he => cases he
          · exact h1
          · cases noEvAfter (p := isPass) (w := 5) rfl h1 he
        subst hi
        cases he
        exact ⟨holds_made (s := 2) (by omega) rfl rfl rfl rfl rfl,
          live_made (s := 2) (by omega) rfl rfl rfl rfl rfl rfl⟩, fun h => by
        exact open_unordered rfl rfl rfl rfl
          (h.1 8 9 _ _ _ _ _ _ _ _ rfl rfl nofun rfl (.inl rfl) rfl (.inr (.inl rfl)))⟩

theorem brokenB_32 : BrokenB 32 :=
  brokenB_pass raceHead (openText (.ctEq (.num 3) (.num 0) (.num 0))) false false rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.const ..) (stepMild rfl) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun)
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.share ..)
        (stepKept ⟨⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial, ⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial,
          trivial⟩) <|
      .env (r := openStep)
        ⟨by field S, fun _ => rfl, nofun, rfl, .inl rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, Nat.two_pow_pos 64,
          nofun⟩
        ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
        (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.ctEq _ _ _ 1 (Nat.le_refl 1) fun _ => rfl)
        (stepKept ⟨⟨⟨.head _, _, rfl, rfl, rfl⟩, ⟨.head _, _, rfl, rfl, rfl⟩, ⟨_, rfl, Nat.one_pos⟩, _, rfl,
          Nat.one_pos⟩, trivial, ⟨fun x hx => (by cases hx; exact nofun), fun x hx => (by cases hx; exact nofun)⟩,
          trivial, trivial, trivial, trivial⟩) (.done _),
      fun _ _ _ _ _ _ he => (by cases noEv (p := fun e => e matches .grant ..) rfl he), fun i c d hd shp he => by
        have hi : i = 5 := by
          rcases Nat.lt_trichotomy i 5 with h1 | h1 | h1
          · match i, he with
            | 0, he | 1, he | 2, he | 3, he | 4, he => cases he
          · exact h1
          · cases noEvAfter (p := isPass) (w := 5) rfl h1 he
        subst hi
        cases he
        exact ⟨holds_made (s := 2) (by omega) rfl rfl rfl rfl rfl,
          live_made (s := 2) (by omega) rfl rfl rfl rfl rfl rfl⟩, fun h => by
        exact open_unordered rfl rfl rfl rfl (h.2.1 9 8 _ 0 _ _ _ _ rfl (.inl (.inl rfl)) rfl rfl (.inl rfl)).symm⟩

/-- Every leg of machine B that does not hold by construction is broken by an execution of a refused text. -/
theorem brokenB_all : ∀ j, j < (stage.BList "" hwZero (Axiomatic.Execution.ofList [] fun _ => 0)).length →
    j ∉ bBuiltIn → BrokenB j := by
  intro j hj hn
  have hj : j < 40 := hj
  match j, hj with
  | 1, _ => exact brokenB_1
  | 2, _ => exact brokenB_2
  | 4, _ => exact brokenB_4
  | 5, _ => exact brokenB_5
  | 6, _ => exact brokenB_6
  | 7, _ => exact brokenB_7
  | 8, _ => exact brokenB_8
  | 9, _ => exact brokenB_9
  | 11, _ => exact brokenB_11
  | 12, _ => exact brokenB_12
  | 13, _ => exact brokenB_13
  | 14, _ => exact brokenB_14
  | 15, _ => exact brokenB_15
  | 16, _ => exact brokenB_16
  | 19, _ => exact brokenB_19
  | 20, _ => exact brokenB_20
  | 21, _ => exact brokenB_21
  | 22, _ => exact brokenB_22
  | 23, _ => exact brokenB_23
  | 24, _ => exact brokenB_24
  | 25, _ => exact brokenB_25
  | 26, _ => exact brokenB_26
  | 27, _ => exact brokenB_27
  | 28, _ => exact brokenB_28
  | 29, _ => exact brokenB_29
  | 30, _ => exact brokenB_30
  | 31, _ => exact brokenB_31
  | 32, _ => exact brokenB_32
  | 33, _ => exact brokenB_33
  | 34, _ => exact brokenB_34
  | 39, _ => exact brokenB_39
  | 0, _ | 3, _ | 10, _ | 17, _ | 18, _ | 35, _ | 36, _ | 37, _ | 38, _ =>
    exact absurd (List.elem_iff.mp rfl) hn
  | n + 40, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left _ _))

end Gabbro.Core.Lang.M0a
