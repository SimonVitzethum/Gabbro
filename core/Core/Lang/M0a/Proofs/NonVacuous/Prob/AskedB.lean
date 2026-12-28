module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.PassedB

/-
  A refused text that asks a question a secret answer names, on machine B: an observer below the secret sees which
  question it is, so the probabilities of what it sees depend on the secret.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (Ev Fated playing_true playing_false playing_once history_last)

/-- It takes the answer to question `1` and asks the question the answer names. -/
def namesText : List Stmt := [.const (.num 0) 1, .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1), .ask (.num 2),
  .stop]

/-- The answer `v` to question `1`, the way to the question it names, and after it answers nobody waits for. -/
def leaked (v : Nat) : Nat → Ev
  | 0 => .recv 0 ⟨1, 1, v⟩
  | 1 | 5 => .tick 0 1 false
  | 2 | 4 | 6 => .touch 0 0 0
  | 3 => .tick 0 1 true
  | 7 => .ask 0 (v % 2 ^ 64)
  | _ + 8 => .recv 0 ⟨9, 0, 0⟩

theorem leaked_plain (v : Nat) : ∀ i, (leaked v i).plain = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

theorem leaked_recv {v i : Nat} {c : Ctx} {m : Axiomatic.Message} (h : leaked v i = .recv c m) :
    m = ⟨1, 1, v⟩ ∨ m = ⟨9, 0, 0⟩ := by
  match i, h with
  | 0, h => cases h; exact .inl rfl
  | _ + 8, h => cases h; exact .inr rfl

theorem leaked_ask {v i : Nat} {c : Ctx} {q : Nat} (h : leaked v i = .ask c q) : q = v % 2 ^ 64 := by
  match i, h with
  | 7, h => cases h; rfl

theorem leaked_thread {code : Code} {dur : Option (Nat × Nat)} {h : Hw} (hh : PlainHw h)
    (h0 : code.instr (code.entry 0 + 0) = some (.const 0 1)) (h1 : code.instr (code.entry 0 + 1) = some (.take 1 0))
    (h2 : code.instr (code.entry 0 + 2) = some (.msgPayload 2 1)) (h3 : code.instr (code.entry 0 + 3) = some (.ask 2))
    (v n : Nat) :
    Axiomatic.Thread (Axiomatic.played (fun _ => 0) dur (leaked v) n) code h 0 (Axiomatic.TCtl.init code 0)
      (Axiomatic.onward (leaked v) 0 n) := by
  refine Axiomatic.follow_answer rfl (Axiomatic.follow_quiet (k := 1) (leaked_plain v) hh rfl rfl h0
    (fun _ => .const 0 1) rfl rfl (Axiomatic.follow_quiet (k := 3) (leaked_plain v) hh rfl rfl h1
    (fun hk => Axiomatic.take_opening (leaked_plain v) 1 0 rfl rfl (Nat.succ_pos 2) hk fun i h4 h5 => ?_) rfl rfl
    (Axiomatic.follow_quiet (k := 5) (leaked_plain v) hh rfl rfl h2 (fun _ => .msgPayload 2 1) rfl rfl
      (Axiomatic.follow_last (k := 7) (leaked_plain v) hh rfl rfl h3 (fun _ => .ask 2) fun i hi => ?_))))
  · match i, h4, h5 with
    | 1, _, _ | 2, _, _ | 3, _, _ => exact ⟨nofun, nofun⟩
  · match i, hi with
    | _ + 8, _ => exact ⟨_, rfl⟩

/-- A question of context 0 is an action of the program. -/
theorem ask_seen {d : Decl} (h : d.outside 0 = false) {q : Nat} : Axiomatic.progCtx d (.ask 0 q) ≠ none := by
  have h1 : Axiomatic.programEv d (.ask 0 q) = true := by
    show (!d.outside 0 && true) = true
    rw [h]
    rfl
  rw [Axiomatic.progCtx, if_pos h1]
  exact nofun

/-- **On B the probabilities of what an observer sees depend on a secret answer** where the answer names a question. -/
theorem open_leakB : ∃ p h ℓ, RefusedOn stage p h ∧ timeKept p h ∧
    ¬ Axiomatic.ProbNoninterferentB (stage.execsB p h.simulated) (stage.decl p) (stage.initDom p) ℓ
      (stage.lowObsB p h.simulated ℓ) h.freshRandom := by
  have F := full_of (ds := echoHead) (ss := namesText) rfl
  have S := F.solo
  refine ⟨_, _, 0, F.refused false, fun h => absurd (F.pin.time.symm.trans h) Bool.false_ne_true, fun h => ?_⟩
  have hr : ∀ q, (stage.decl (refText echoHead namesText)).random q = [] := fun q => by
    show (declLines (refText echoHead namesText)).foldl _ [] = []
    rw [S.lines]
    rfl
  generalize ho : stage.lowObsB (refText echoHead namesText) (refHw (refText echoHead namesText) false).simulated 0 =
      obs
    at h
  rw [S.dom] at h
  have fated : ∀ v, Fated (refHw (refText echoHead namesText) false).freshRandom
      (stage.decl (refText echoHead namesText)) (leaked v) := fun _ _ _ _ _ => .inr (.inl (hr _))
  have val : ∀ v, v < 2 ^ 64 → (Axiomatic.playing (fun _ => 0) (durableIn echoHead) (leaked v)).ValidF
      (refHw (refText echoHead namesText) false).freshRandom
      (stage.execsB (refText echoHead namesText) (refHw (refText echoHead namesText) false).simulated)
      (stage.decl (refText echoHead namesText)) (fun _ => 0) := fun v hv => by
    refine Axiomatic.playing_valid (leaked_plain v) (fated v) fun n => (S.plays (leaked_plain v) (fun i c m h1 => ?_)
      (fun _ _ _ _ m _ _ h1 => absurd (hr m.qid) h1)
      (fun n => leaked_thread ⟨rfl, rfl, rfl, rfl⟩ (S.stands 0) (S.stands 1) (S.stands 2) (S.stands 3) v n) n).1
    rcases leaked_recv h1 with rfl | rfl
    · exact ⟨(S.qlabel rfl rfl : (stage.decl (refText echoHead namesText)).qlabel 1 = 1).symm, hv⟩
    · exact ⟨(S.qlabel rfl rfl : (stage.decl (refText echoHead namesText)).qlabel 9 = 0).symm, Nat.two_pow_pos 64⟩
  have once : ∀ v, (Axiomatic.playing (fun _ => 0) (durableIn echoHead) (leaked v)).OncePerAskF
      (refHw (refText echoHead namesText) false).freshRandom (stage.decl (refText echoHead namesText))
      (fun _ => 0) := fun v => playing_once fun _ _ _ _ => hr _
  have blind : ∀ v, (Axiomatic.playing (fun _ => 0) (durableIn echoHead) (leaked v)).BlindAtF
      (refHw (refText echoHead namesText) false).freshRandom (stage.decl (refText echoHead namesText))
      (fun _ => 0) 0 obs := fun v => Axiomatic.playing_blindAt (leaked_plain v) (fated v) fun k _ _ _ =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
  have h1 : 1 < 2 ^ 64 := Nat.one_lt_two_pow (Nat.succ_ne_zero 63)
  have same := h.2 _ _ (val 0 (Nat.two_pow_pos 64)) (val 1 h1) (fun _ => once 0) (fun _ => once 1) (blind 0) (blind 1)
    (Axiomatic.playing_low (leaked_plain 0) (leaked_plain 1) (fated 0) (fated 1) fun k x x' => ?_) 8
    fun o => o = obs (Axiomatic.history (fun _ => 0) (durableIn echoHead) (leaked 0) 8)
  · refine one_ne_zero ((playing_true (fated 0) (P := fun o => obs o =
      obs (Axiomatic.history (fun _ => 0) (durableIn echoHead) (leaked 0) 8)) (Eq.refl _)).symm.trans (same.trans
          (playing_false (fated 1) fun h2 => ?_)))
    have h3 : ∀ v, (obs (Axiomatic.history (fun _ => 0) (durableIn echoHead) (leaked v) 8)).1 =
        (Axiomatic.played (fun _ => 0) (durableIn echoHead) (leaked v) 8).lowOutputs
          (refHw (refText echoHead namesText) false).simulated (stage.decl (refText echoHead namesText)).outside
          (refHw (refText echoHead namesText) false).simulated.confined (stage.decl (refText echoHead
              namesText)).clearance
          (stage.decl (refText echoHead namesText)).release (stage.decl (refText echoHead namesText)).channelLevel
          (stage.decl (refText echoHead namesText)).level
          (refHw (refText echoHead namesText) false).simulated.isolated 0 := fun v => by
      rw [← ho, ← history_last (Nat.succ_pos 7)]
      unfold CodeModel.lowObsB CodeModel.lowObsBFrom
      rw [S.dom]
    have h4 := asked_shown (x := Axiomatic.played (fun _ => 0) (durableIn echoHead) (leaked 0) 8) (i := 7)
      (hw := (refHw (refText echoHead namesText) false).simulated)
      (conf := (refHw (refText echoHead namesText) false).simulated.confined)
      (clearance := (stage.decl (refText echoHead namesText)).clearance)
      (release := (stage.decl (refText echoHead namesText)).release)
      (chan := (stage.decl (refText echoHead namesText)).channelLevel)
      (level := (stage.decl (refText echoHead namesText)).level)
      (iso := (refHw (refText echoHead namesText) false).simulated.isolated) (ℓ := 0) (c := 0) (q := 0 % 2 ^ 64)
      (Nat.lt_succ_self 7) rfl S.inside
    rw [← h3, ← h2, h3] at h4
    obtain ⟨i, h5⟩ := shown_asked h4
    have h6 := leaked_ask (Axiomatic.played_some h5).2
    rw [Nat.zero_mod, Nat.mod_eq_of_lt h1] at h6
    cases h6
  · match k with
    | 0 => exact ⟨rfl, fun _ => (if_neg no_flow).trans (if_neg no_flow).symm⟩
    | 7 => exact ⟨rfl, fun h2 => absurd h2 (ask_seen S.inside)⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | _ + 8 => exact ⟨rfl, fun _ => rfl⟩

end Gabbro.Core.Lang.M0a
