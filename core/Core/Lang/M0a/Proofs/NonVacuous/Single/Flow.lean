module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Plain
public import Core.Lang.M0a.Proofs.Flow.Fed

/-
  Refused texts of one context that break one property of machine A about where data goes: a word that leaves on a
  channel below its label, and a message that rests on an answer a later take has replaced.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- A context starts behind the header. -/
theorem Solo.entry (S : Solo ds ss) (c : Ctx) : (stage.code (refText ds ss)).entry c = ds.length :=
  congrArg (fun u => (u.ctl c).pc) S.init

/-- The code of the text is the list of its instructions behind the header. -/
theorem Solo.code (S : Solo ds ss) : stage.code (refText ds ss) = ⟨refInstr ds.length ss, fun _ => ds.length⟩ := by
  have h1 : ∀ k : Code, k.instr = refInstr ds.length ss → k.entry = (fun _ => ds.length) →
      k = ⟨refInstr ds.length ss, fun _ => ds.length⟩ := by
    rintro ⟨a, b⟩ rfl rfl
    rfl
  exact h1 _ (funext S.instr) (funext S.entry)

/-- A word of label one sent on a channel nobody declared. -/
def sayText : List Stmt := [.const (.num 0) 1, .send (.num 0) (.num 0) 1 0 false none, .stop]

/-- The text writes its one register first. -/
theorem say_writes (S : Solo [.budget 0 0] sayText) : (stage.code (refText [.budget 0 0] sayText)).WritesFirst := by
  refine writesFirst_of (fun pc => if pc ≤ 1 then [] else [(false, 0)]) (fun c => ?_) fun pc i hi => ?_
  · rw [S.entry]
    rfl
  · rw [S.instr] at hi
    match pc, hi with
    | 0, hi => cases hi
    | 1, hi =>
      cases hi
      refine ⟨List.nil_subset _, fun q _ x hx => ?_⟩
      dsimp only at hx
      split at hx
      · cases hx
      · exact List.mem_append_left _ hx
    | 2, hi =>
      cases hi
      refine ⟨fun x hx => ?_, fun q _ x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .head _
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .head _
          · cases hx
      · dsimp only at hx
        split at hx
        · cases hx
        · exact hx
    | 3, hi =>
      cases hi
      refine ⟨List.nil_subset _, fun q _ x hx => ?_⟩
      dsimp only at hx
      split at hx
      · cases hx
      · exact hx
    | n + 4, hi => cases hi

/-- **A word of label one leaves on a public channel, though every register is written before it is read.** -/
theorem flows_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ (stage.code p).WritesFirst ∧ ¬ FlowsKept (stage.step p h) (stage.code p) (stage.decl p).level
      (stage.decl p).channelLevel (stage.init p) := by
  have P : Unrowed [.budget 0 0] sayText := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.shaky false, rfl, rfl, say_writes S, fun h => ?_⟩
  have h := h.2
  rw [S.init, S.code] at h
  have h1 := h _ (.cons (S.act (shaky_plain _ false) (u := beginAt [.budget 0 0]) rfl rfl rfl rfl (.const 0 1)) <|
    .cons (S.act (shaky_plain _ false) rfl rfl rfl rfl (.send 0 0 1 0 false none)) (.nil _)) 1 0 _ _ _ _ _ _ _ rfl rfl
  have h2 : 1 &&& (stage.decl (refText [.budget 0 0] sayText)).channelLevel 0 = 1 := h1
  rw [show (stage.decl (refText [.budget 0 0] sayText)).channelLevel 0 = 0 by
    show (channelOfText _ 0).elim 0 Prod.snd = 0
    unfold channelOfText
    rw [S.lines]
    rfl] at h2
  cases h2

/-- A word that rests on the first answer, sent after the second one was taken. -/
def oldText : List Stmt := [.take (.num 0) (.num 0), .msgPayload (.num 1) (.num 0), .take (.num 1) (.num 0),
  .send (.num 0) (.num 1) 0 0 false none, .stop]

/-- An answer arrives. -/
theorem old_recv (S : Solo [.budget 0 0] oldText) {u : CSys} (h : u.ref.started 0 = true) :
    stage.step (refText [.budget 0 0] oldText) (shakyHw (refText [.budget 0 0] oldText) false) u
      (some (.env (.recv 0 ⟨0, 0, 0⟩))) ⟨(Step.recv 0 ⟨0, 0, 0⟩).apply u.ref, u.ctl, u.uarch, u.timeline⟩ :=
  .env (r := .recv 0 ⟨0, 0, 0⟩)
    ⟨h, .symm (by
      show labelOfText _ _ = _
      unfold labelOfText channelOfText
      rw [S.lines]
      rfl), Nat.two_pow_pos 64, fun h => absurd (by field S) h⟩
    ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩

/-- A question nobody asked is not open. -/
theorem unasked {s : State} (h : s.askedBy = []) (c : Ctx) (q : Nat) : ¬ openAsk s c q := by
  unfold openAsk
  rw [h]
  exact Nat.not_lt_zero _

/-- A take of a question nobody asked shows the newest answer. -/
theorem take_newest {h : Hw} {s : State} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} (m q : Reg) (o : Option Msg)
    (h1 : s.askedBy = []) (h2 : newestReceived s 0 (l.reg q) = o) :
    Exec h s 0 l d tl (.take m q) none { l with
      msg := upd l.msg m o, msgLab := upd l.msgLab m (joinLabel (l.lab q) l.ctlLab),
      taken := upd l.taken m s.received.length, pc := l.pc + 1 } := by
  have h3 : shownAnswer s 0 (l.reg q) = o := (if_neg (unasked h1 _ _)).trans h2
  rw [← h3]
  exact .take m q

/-- What a take shows is the newest answer. -/
theorem shown_newest {s : State} {ep : Nat} {c : Ctx} {q : Nat} {a : Ans} (h : shownTagged s ep c q = some a) :
    newestTagged s ep c q = some a := by
  unfold shownTagged at h
  split at h
  · cases h
  · exact h

/-- **A message that rests on the first of two answers, though the context has taken the second.** -/
theorem answers_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ ¬ AnswersCurrent (stage.step p h) (stage.code p) (stage.init p) (stage.decl p).outside := by
  have P : Unrowed [.budget 0 0] oldText := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.shaky false, rfl, rfl, fun h => ?_⟩
  rw [S.init, S.code] at h
  have H := shaky_plain (refText [.budget 0 0] oldText) false
  have h1 := h _ (.cons (old_recv S (u := beginAt [.budget 0 0]) rfl) <|
    .cons (S.act H rfl rfl rfl rfl (take_newest 0 0 (some ⟨0, 0, 0⟩) rfl rfl)) <|
    .cons (S.act H rfl rfl rfl rfl (.msgPayload 1 0)) <|
    .cons (old_recv S rfl) <|
    .cons (S.act H rfl rfl rfl rfl (take_newest 1 0 (some ⟨0, 0, 0⟩) rfl rfl)) <|
    .cons (S.act H rfl rfl rfl rfl (.send 0 1 0 0 false none)) (.nil _)) 5 0 _ _ _ _ _ _ _ rfl rfl
    (.receipt 0 0 0 ⟨0, 0, 0⟩) (List.elem_iff.mp rfl)
  rcases h1 with h1 | h1
  · cases h1
  · unfold takenBy at h1
    dsimp only at h1
    rw [S.inside, if_neg nofun] at h1
    have h2 : some (Ans.receipt 0 0 1 ⟨0, 0, 0⟩) = some (Ans.receipt 0 0 0 ⟨0, 0, 0⟩) := shown_newest (q := 0) h1
    cases h2

end Gabbro.Core.Lang.M0a
