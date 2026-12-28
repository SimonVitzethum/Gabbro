module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.BoundsB
import Mathlib.Algebra.Order.Field.Basic

/-
  A refused text that sends on a private answer, on machine B: two answers that are to be equally likely for whoever
  sees what is sent are told apart by it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (Ev Fated playing_true playing_false playing_once history_last)

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The header of the text. -/
abbrev passHead : List DeclLine := fullHead [.label 0 1, .privacy 0 1 1]

/-- The answer `v`, taken and sent on, and after it answers nobody waits for. -/
def passed (v : Nat) : Nat → Ev
  | 0 => .recv 0 ⟨0, 1, v⟩
  | 1 => .tick 0 1 true
  | 2 | 4 => .touch 0 0 0
  | 3 => .tick 0 1 false
  | 5 => .send 0 ⟨0, 1, v % 2 ^ 64⟩ 0 false none
  | _ + 6 => .recv 0 ⟨9, 0, 0⟩

theorem passed_plain (v : Nat) : ∀ i, (passed v i).plain = true
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

/-- An answer in it is the first one or one to question `9`. -/
theorem passed_recv {v i : Nat} {c : Ctx} {m : Axiomatic.Message} (h : passed v i = .recv c m) :
    m = ⟨0, 1, v⟩ ∨ m = ⟨9, 0, 0⟩ := by
  match i, h with
  | 0, h => cases h; exact .inl rfl
  | _ + 6, h => cases h; exact .inr rfl

/-- What a `send` that releases nothing sends. -/
theorem send_as {x : Axiomatic.Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t : Axiomatic.TCtl}
    {q p : Reg} {label ch a l v : Nat} (h1 : t.reg q = a)
    (h2 : joinLabel (joinLabel (joinLabel label (t.lab q)) (t.lab p)) t.ctlLab = l) (h3 : t.reg p = v) :
    Axiomatic.Emits x hw dur c i t (.send q p label ch false none) (.send c ⟨a, l, v⟩ ch false none) t.next := by
  subst h1 h2 h3
  exact .send q p label ch false none none rfl

theorem passed_thread {code : Code} {dur : Option (Nat × Nat)} {h : Hw} (hh : PlainHw h)
    (h0 : code.instr (code.entry 0 + 0) = some (.take 0 0)) (h1 : code.instr (code.entry 0 + 1) = some (.msgPayload 1
        0))
    (h2 : code.instr (code.entry 0 + 2) = some (.send 0 1 0 0 false none)) (v n : Nat) :
    Axiomatic.Thread (Axiomatic.played (fun _ => 0) dur (passed v) n) code h 0 (Axiomatic.TCtl.init code 0)
      (Axiomatic.onward (passed v) 0 n) := by
  refine Axiomatic.follow_answer rfl (Axiomatic.follow_quiet (k := 1) (passed_plain v) hh rfl rfl h0
    (fun hk => Axiomatic.take_opening (passed_plain v) 0 0 rfl rfl Nat.one_pos hk fun i h3 h4 => ?_) rfl rfl
    (Axiomatic.follow_quiet (k := 3) (passed_plain v) hh rfl rfl h1 (fun _ => .msgPayload 1 0) rfl rfl
      (Axiomatic.follow_last (k := 5) (passed_plain v) hh rfl rfl h2
        (fun _ => send_as rfl
          (show ((0 ||| 0) ||| ((1 ||| (0 ||| 0)) ||| 0)) ||| 0 = 1 by rfl) rfl) fun i hi => ?_)))
  · obtain rfl : i = 1 := Nat.le_antisymm h4 h3
    exact ⟨nofun, nofun⟩
  · match i, hi with
    | _ + 6, _ => exact ⟨_, rfl⟩

theorem passed_sends (v : Nat) {dom : Ctx → Nat} {dur : Option (Nat × Nat)} :
    (Axiomatic.played dom dur (passed v) 6).sends = [(0, 0, 0, v % 2 ^ 64)] := rfl

/-- A message of context 0 is an action of the program. -/
theorem sent_seen {d : Decl} (h : d.outside 0 = false) {m : Axiomatic.Message} {ch : Nat} :
    Axiomatic.progCtx d (.send 0 m ch false none) ≠ none := by
  have h1 : Axiomatic.programEv d (.send 0 m ch false none) = true := by
    show (!d.outside 0 && true) = true
    rw [h]
    rfl
  rw [Axiomatic.progCtx, if_pos h1]
  exact nofun

/-- **On B what is sent tells two private answers apart.** -/
theorem privacy_brokenB : ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧ ProbOnly (stage.decl p) 3 ∧
    ¬ boundsB p h := by
  have F := full_of (ds := passHead) (ss := passOnText) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, rfl, ⟨fun _ => by field S, fun _ _ => by field S, fun _ _ => by field S,
    fun h => absurd rfl h, fun _ _ => by field S⟩, fun h => ?_⟩
  have hr : ∀ q, (stage.decl passOn).random q = [] := fun q => by field S
  have hp : (stage.decl passOn).privacy 0 = some (1, 1) := by field S
  have kept : timeKept passOn (refHw passOn false) := fun h1 => by
    unfold opensTiming at h1
    rw [S.lines] at h1
    cases h1
  unfold boundsB at h
  rw [S.dom] at h
  have fated : ∀ v, Fated (refHw passOn false).freshRandom (stage.decl passOn) (passed v) := fun _ _ _ _ _ => .inr
      (.inl (hr _))
  have val : ∀ v, v < 2 ^ 64 → (Axiomatic.playing (fun _ => 0) (durableIn passHead) (passed v)).ValidF
      (refHw passOn false).freshRandom
      (InEnvelopeB (stage.decl passOn) (stage.execsB passOn (refHw passOn false))) (stage.decl passOn)
      (fun _ => 0) := fun v hv => by
    refine Axiomatic.playing_valid (passed_plain v) (fated v) (S.plays (passed_plain v) (fun i c m h1 => ?_)
      (fun _ _ _ _ m _ _ h1 => absurd (hr m.qid) h1) fun n => passed_thread (refHw_steady _ _) (S.stands 0) (S.stands
          1) (S.stands 2) v n)
    rcases passed_recv h1 with rfl | rfl
    · exact ⟨(S.qlabel rfl rfl : (stage.decl passOn).qlabel 0 = 1).symm, hv⟩
    · exact ⟨(S.qlabel rfl rfl : (stage.decl passOn).qlabel 9 = 0).symm, Nat.two_pow_pos 64⟩
  have once : ∀ v, (Axiomatic.playing (fun _ => 0) (durableIn passHead) (passed v)).OncePerAskF
      (refHw passOn false).freshRandom
      (stage.decl passOn) (fun _ => 0) := fun v => playing_once fun _ _ _ _ => hr _
  have h1 := (h.2 _ (val 0 (Nat.two_pow_pos 64)) fun _ => once 0).2.2.2.1 0 1 1 _ hp kept
    (Axiomatic.playing_blind (passed_plain 0) (fated 0)) (val 1 (Nat.one_lt_two_pow (Nat.succ_ne_zero 63)))
    (fun _ => once 1) (Axiomatic.playing_blind (passed_plain 1) (fated 1))
    ⟨0, Axiomatic.playing_alike (passed_plain 0) (passed_plain 1) (fated 0) (fated 1) (fun k => ?_) fun k => ?_⟩ 6
    fun o => o.1 = [(0, 0, 0, 0)]
  · have sent : ∀ v, (Axiomatic.lastExec (fun _ => 0) (Axiomatic.history (fun _ => 0) (durableIn passHead) (passed v)
        6)).sends = [(0, 0, 0, v % 2 ^ 64)] := fun v => by
      rw [history_last (Nat.succ_pos 5)]
      exact passed_sends v
    refine absurd (h1.trans_eq ((congrArg _ (playing_false (fated 1) ?_)).trans (mul_zero _)))
      (not_le.mpr (one_pos.trans_eq (playing_true (fated 0) (sent 0)).symm))
    dsimp only
    rw [sent 1, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero 63))]
    exact nofun
  · match k with
    | 0 =>
        have h2 : ∀ v, Axiomatic.shapeOf (stage.decl passOn) (passed v 0) = .recv 0 ⟨0, 1, 0⟩ := fun v =>
          if_pos (.inr (by rw [hp]; rfl))
        exact ⟨rfl, fun _ => (h2 0).trans (h2 1).symm⟩
    | 5 => exact ⟨rfl, fun h2 => absurd h2 (sent_seen S.inside)⟩
    | 1 | 2 | 3 | 4 | _ + 6 => exact ⟨rfl, fun _ => rfl⟩
  · match k with
    | 0 => exact .inr ⟨rfl, 0, _, rfl, rfl⟩
    | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact .inl rfl

end Gabbro.Core.Lang.M0a
