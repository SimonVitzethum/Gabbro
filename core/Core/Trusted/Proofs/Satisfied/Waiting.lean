module

public import Core.Trusted.Proofs.Shown
public import Core.Trusted.Proofs.Satisfied.Hardware
public import Core.Trusted.Proofs.Platform.Drive
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Properties2

/-
  A question a thread of S waits for while signals may end its call. The core text asks one question and looks once;
  where no answer is there, or the answer `2 ^ 64 - 4`, it asks a second question and takes only its answer. The image
  waits at a blocking call for the first, takes `2 ^ 64 - 4` for no answer, whether a signal or the host left it, and
  looks for the second until one comes. An ask shows nothing until its own answer comes (`ask_shows_nothing`), and
  asking again before that breaks a guarantee (`ask_unanswered`); a run in which the first answer never comes stands
  still on both machines.
-/

@[expose] public section

namespace Gabbro.Core

namespace Ref

/-- A question asked again shows nothing until the next answer comes. -/
theorem ask_shows_nothing {s : State} {c : Ctx} {q : Nat}
    (h : s.received.countP (fun p => p.1 == c && p.2.qid == q) ≤ s.askedBy.count (c, q)) :
    shownAnswer (Step.apply s (.ask c q)) c q = none := by
  refine shown_open ?_
  show s.received.countP _ < (s.askedBy ++ [(c, q)]).count (c, q)
  rw [List.count_append, List.count_singleton_self]
  exact Nat.lt_succ_of_le h

/-- A text that asks once more before that answer comes breaks the provenance of its questions. -/
theorem ask_unanswered {s : State} {c : Ctx} {q : Nat}
    (h : s.askedBy.count (c, q) = s.received.countP (fun p => p.1 == c && p.2.qid == q)) :
    ¬ askProvenanceAt (Step.apply s (.ask c q)) (.ask c q) := by
  show ¬ (s.askedBy ++ [(c, q)]).count (c, q) ≤ s.received.countP _
  rw [List.count_append, h, List.count_singleton_self]
  exact Nat.not_succ_le_self _

end Ref

namespace Satisfied

open Gabbro.Core.Goal
open Gabbro.Core.Ref (DeclLine)
open Gabbro.Core.S (LoneAct Lone)

/-- The declarations of the text: no party outside and no device, so row 22 is not selected and signals may come. -/
def waitingDs : List DeclLine :=
  [.row 3, .row 7, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 31, .os 1]

/-- The text. -/
@[irreducible] def waitingText : String := Ref.printDeclText waitingDs

theorem waiting_lines : Ref.declLines waitingText = waitingDs := by
  unfold waitingText
  refine Ref.declLines_printDeclText fun d hd => ?_
  simp only [waitingDs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

/-- The core text. -/
def waitingInstrs : List Ref.Instr :=
  [.const 0 0, .ask 0, .take 1 0, .msgPresent 2 1, .branch 2 6, .jump 10,
    .msgPayload 3 1, .const 4 (2 ^ 64 - 4), .arith .sub 5 3 4, .branch 5 16,
    .const 0 1, .ask 0, .take 1 0, .msgPresent 2 1, .branch 2 16, .jump 12,
    .msgPayload 3 1, .stop]

/-- The code of S: the calls are `0` (wait for an answer), `9` (look for one) and `4` (end). -/
def waitingCode : List (S.SInstr × Option S.SOp) :=
  [(.movRI .rax 0, none), (.movRI .rdi 0, none), (.syscall, none), (.movRI .rcx (2 ^ 64 - 4), none),
    (.cmp .rax .rcx, none), (.jcc .ne 13, none),
    (.movRI .rax 9, none), (.movRI .rdi 1, none), (.movRI .rdx 1, none), (.syscall, none), (.movRI .rcx 0, none),
    (.cmp .rdx .rcx, none), (.jcc .e 6, none),
    (.movRR .rbx .rax, none), (.movRI .rax 4, none), (.syscall, none)]

/-- A model that accepts this text and carries its code and its image. -/
def waitingModel : CodeModel where
  elaborate _ := ⟨fun pc => waitingInstrs[pc]?, fun _ => 0⟩
  accepts p := p == waitingText
  siteOf _ _ := none
  srules := ⟨fun p => [p], fun _ => waitingCode⟩

theorem waiting_accepted : waitingModel.accepts waitingText = true := beq_self_eq_true _

theorem waiting_os : Ref.osOfText waitingText = 1 := by
  rw [Ref.osOfText, waiting_lines]
  rfl

theorem waiting_rows : Ref.rowsOfText waitingText = [3, 7, 18, 19, 24, 25, 26, 27, 31, 29, 30] := by
  rw [Ref.rowsOfText, waiting_lines]
  rfl

theorem waiting_kept : ∀ i ∈ Ref.rowsOfText waitingText, Kept i := by
  rw [waiting_rows]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨nofun, nofun, nofun⟩

/-- The host the witness runs under: signals may end a waiting call. -/
def waitingOs : S.Os := S.blindOs { S.blindContract with
  persistent := fun _ => false, freshRandom := false, fairSched := true, zeroesMaps := true, signals := true,
  clock := false, loaded := [] }

theorem waiting_contract : waitingModel.scontract waitingText = { S.blindContract with
    persistent := fun _ => false, freshRandom := false, fairSched := true,
    zeroesMaps := true, signals := true, clock := false, loaded := [] } := by
  have hl : waitingModel.loaded waitingText = [] := rfl
  have hd : Ref.durableOfText waitingText = none := by
    rw [Ref.durableOfText, waiting_lines]
    rfl
  have h1 : (S.osCatalogue 1).getD S.genericContract = S.blindContract := rfl
  have h2 : [3, 7, 18, 19, 24, 25, 26, 27, 31, 29, 30].contains 17 = false := rfl
  have h3 : [3, 7, 18, 19, 24, 25, 26, 27, 31, 29, 30].contains 19 = true := rfl
  have h4 : [3, 7, 18, 19, 24, 25, 26, 27, 31, 29, 30].contains 31 = true := rfl
  have h5 : [3, 7, 18, 19, 24, 25, 26, 27, 31, 29, 30].contains 22 = false := rfl
  have h6 : [3, 7, 18, 19, 24, 25, 26, 27, 31, 29, 30].contains 28 = false := rfl
  simp only [CodeModel.scontract, contractOf, waiting_os, waiting_rows, hd, hl, h1, h2, h3, h4, h5, h6,
    Bool.not_false]

theorem waiting_osOk : S.OsOk (waitingModel.scontract waitingText) waitingOs := by
  rw [waiting_contract]
  exact S.osOk_blindOs _ _ _ _ _ _ _

theorem waiting_hw {h : Ref.Hw} (hc : h.CryptoOk) : waitingModel.hwOkS waitingText (goodSHw h waitingText) := by
  refine hwOkS_good hc _ _ waiting_kept fun i hi => ?_
  have hi' : ((waitingCode[i]?).map Prod.fst).isSome = true := hi
  rcases Nat.lt_or_ge i waitingCode.length with h1 | h1
  · exact Nat.lt_of_lt_of_le h1 (Nat.le_of_ble_eq_true rfl)
  · rw [List.getElem?_eq_none h1] at hi'
    cases hi'

/-- What happens: the thread waits for the first answer, a signal ends the call, it looks for the second answer, finds
    none, looks again and gets `r`. -/
def waitingActs (r : Nat) : List LoneAct :=
  [.run (.movRI .rax 0), .run (.movRI .rdi 0), .wait, .offer, .intr, .run (.movRI .rcx (2 ^ 64 - 4)),
    .run (.cmp .rax .rcx), .run (.jcc .ne 13),
    .run (.movRI .rax 9), .run (.movRI .rdi 1), .run (.movRI .rdx 1), .miss, .run (.movRI .rcx 0),
    .run (.cmp .rdx .rcx),
    .run (.jcc .e 6),
    .run (.movRI .rax 9), .run (.movRI .rdi 1), .run (.movRI .rdx 1), .answer r, .run (.movRI .rcx 0),
    .run (.cmp .rdx .rcx), .run (.jcc .e 6),
    .run (.movRR .rbx .rax), .run (.movRI .rax 4), .answer 0]

/-- The thread at the start. -/
def waitingStart : Lone := ⟨S.Thread.start waitingOs.startRegs waitingOs.startFlags, [], []⟩

theorem waiting_goes (hw : S.SHw) {r : Nat} (hr : r < 2 ^ 64) :
    waitingStart.Goes (waitingModel.simage waitingText).code waitingOs hw (waitingActs r) := by
  have run : ∀ {l : Lone} {i : S.SInstr} {as : List LoneAct}, l.t.done = false → l.t.blocked = false → l.t.buf = [] →
      (waitingCode[l.t.rip]?).map Prod.fst = some i → i.encodable = true → i.plain = true →
      (l.next waitingOs hw (.run i)).Goes (waitingModel.simage waitingText).code waitingOs hw as →
      l.Goes (waitingModel.simage waitingText).code waitingOs hw (.run i :: as) :=
    fun h1 h2 h3 h4 h5 h6 h7 => ⟨⟨h1, h2, h3, h4, h5, h6⟩, rfl, h7⟩
  refine run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩)
  refine run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl
    (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl
    ⟨⟨rfl, rfl, rfl⟩, rfl, ?_⟩)))))
  refine run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl
    (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl
    ⟨⟨rfl, rfl, rfl, hr, nofun, rfl, rfl, rfl, rfl, rfl, rfl, hr⟩, rfl, ?_⟩)))))
  exact run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl
    (run rfl rfl rfl rfl rfl rfl (run rfl rfl rfl rfl rfl rfl
    ⟨⟨rfl, rfl, rfl, Nat.two_pow_pos 64, nofun, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, trivial⟩))))

/-- A signal ends a blocking call: the conjunct of `NonVacuous`, on a text and an image of the language's shape, under a
    host that keeps the contract the text selects. The host was asked for the second answer only once it was there, and
    the thread ends with that answer in `rbx`, whatever it is. -/
theorem waiting_signalled {h : Ref.Hw} (hc : h.CryptoOk) {r : Nat} (hr : r < 2 ^ 64) :
    ∃ (tr : S.STrace) (st : S.SState) (l : Lone), waitingModel.accepts waitingText ∧
      S.OsOk (waitingModel.scontract waitingText) waitingOs ∧
      waitingModel.hwOkS waitingText (goodSHw h waitingText) ∧ waitingOs.signals = true ∧
      S.Runs (waitingModel.simage waitingText) waitingOs (goodSHw h waitingText) tr ∧
      tr[4]? = some (st, S.SEv.intr 0) ∧
      S.SRun (waitingModel.simage waitingText) waitingOs (goodSHw h waitingText) (.start waitingOs) tr
        (l.state waitingOs) ∧ l.t.done = true ∧ l.t.reg .rbx = r ∧
      l.hist.filterMap (fun x => (S.blindContract.io.input x.2.1 x.2.2.1).map fun q => (q, x.2.2.2.1)) = [(1, r)] := by
  have h1 := Lone.run (waiting_goes (goodSHw h waitingText) hr)
  refine ⟨_, _, waitingStart.after waitingOs (goodSHw h waitingText) (waitingActs r), waiting_accepted, waiting_osOk,
    waiting_hw hc, rfl, ⟨⟨_, h1⟩, ?_⟩, rfl, h1, rfl, ?_, rfl⟩
  · exact ⟨fun i s p a v he => absurd rfl ((Lone.quiet (List.mem_of_getElem? he)).1 p a v),
      fun i s p a he => absurd rfl ((Lone.quiet (List.mem_of_getElem? he)).2 p a)⟩
  · show r % 2 ^ 64 % 2 ^ 64 % 2 ^ 64 = r
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hr]

end Satisfied

end Gabbro.Core
