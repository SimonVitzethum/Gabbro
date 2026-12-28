module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Flow
public import Core.Lang.M0a.Proofs.NonVacuous.Played
public import Core.Lang.M0a.Proofs.Refuted.Reading
public import Core.Trusted.Proofs.Runs.ThreadVisits

/-
  Refused texts of one context that break one property of machine B about where data goes, and a text whose effects stay
  within their levels though it reads a register nobody wrote.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic Gabbro.Core.AB

variable {ds : List DeclLine} {ss : List Stmt}

/-- A run of a refused text that passes no handle on is an execution of B, on hardware whose devices are coherent. -/
theorem Solo.executionOn (S : Solo ds ss) {hw : Hw} (hd : hw.dmaCoherent = true) {es : List (Option CEv)} {u : CSys}
    (h : TestRun ds ss hw (beginAt ds) es u)
    (hn : (readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)).any isPass = false) :
    stage.execsB (refText ds ss) hw (readOf ds es) := by
  have h9 := coupled_fit stage (p := refText ds ss) hd
    (by rw [S.init]; exact h.run) (by rw [S.start]; exact h.kept.keeps)
    (by rw [S.dom, S.durable]; exact fun _ _ _ _ _ _ he => (by cases noEv hn he))
    (by rw [S.dom, S.durable]; exact fun _ _ _ _ _ he => (by cases noEv hn he))
  rw [S.dom, S.durable] at h9
  exact h9

theorem Solo.execution (S : Solo ds ss) {es : List (Option CEv)} {u : CSys}
    (h : TestRun ds ss (refHw (refText ds ss) false) (beginAt ds) es u)
    (hn : (readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)).any isPass = false) :
    stage.execsB (refText ds ss) (refHw (refText ds ss) false) (readOf ds es) := S.executionOn rfl h hn

/-- A text that adds up a register nobody wrote, and jumps for ever. -/
def blankText : List Stmt := [.arith .add (.num 1) (.num 0) (.num 0), .jump 27]

theorem blank_code (S : Solo oneHead blankText) {pc : Nat} {i : Instr}
    (h : (stage.code (refText oneHead blankText)).instr pc = some i) : i = .arith .add 1 0 0 ∨ i = .jump 27 := by
  rw [S.instr] at h
  unfold refInstr at h
  split at h
  · cases h
  · generalize pc - oneHead.length = n at h
    match n, h with
    | 0, h => cases h; exact .inl rfl
    | 1, h => cases h; exact .inr rfl
    | _ + 2, h => cases h

/-- The text shows nothing, whatever the hardware and the levels. -/
theorem blank_flows (S : Solo oneHead blankText) {h : Hw} {level cl : Nat → Nat} {u : CSys} {outside : Ctx → Bool} :
    ¬ (stage.code (refText oneHead blankText)).WritesFirst ∧
      Ref.FlowsWithin (stage.step (refText oneHead blankText) h) (stage.code (refText oneHead blankText)) h level cl u ∧
      FlowsWithinB (stage.execsB (refText oneHead blankText) h) (stage.code (refText oneHead blankText)) h outside level
        cl := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · exact (h _ _ _ (.arith .add 1 0 0) (.entry 0) (by rw [S.entry]; exact (S.instr _).trans rfl)).1 0 (.head _) trivial
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h
    rcases blank_code S h with rfl | rfl <;> trivial
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _
    rcases blank_code S h with rfl | rfl <;> trivial
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    rcases blank_code S h with h | h <;> cases h

/-- **Every effect stays within its level, on A and on B, though the text reads a register nobody wrote.** -/
theorem written_needed : ∃ p h, RefusedOn stage p h ∧ ¬ (stage.code p).WritesFirst ∧
    Ref.FlowsWithin (stage.step p h) (stage.code p) h (stage.decl p).level (stage.decl p).channelLevel (stage.init p) ∧
    FlowsWithinB (stage.execsB p h) (stage.code p) h (stage.decl p).outside (stage.decl p).level
      (stage.decl p).channelLevel :=
  have F := full_of (ds := oneHead) (ss := blankText) rfl
  ⟨_, _, F.refused false, blank_flows F.solo⟩

/-- The event moves a context to another domain. -/
def moves : Axiomatic.Ev → Bool
  | .switchDomain .. | .spawn .. => true
  | _ => false

/-- Where no context changes its domain every context is in the one it starts in. -/
theorem stay_domain {es : List Axiomatic.Ev} (h : es.any moves = false) (c i : Nat) : (listX ds es).DomainAt c i 0 := by
  have no : ∀ {k : Nat} {e : Axiomatic.Ev}, (listX ds es).event k = some e → moves e = true → False := fun hk he => by
    have h1 := List.any_eq_false.mp h _ (List.mem_of_getElem? hk)
    exact h1 he
  exact .inr ⟨fun _ _ _ _ h => (no h rfl).elim, .inr ⟨fun _ _ _ h _ => (no h rfl).elim, rfl⟩⟩

theorem public_channel (S : Solo ds ss) (h : (ds.foldl
    (fun o d => match d with | .channel n' p l => if n' = 0 then some (p, l) else o | _ => o)
      (none : Option (Ctx × Nat))) = none) :
    (stage.decl (refText ds ss)).channelLevel 0 = 0 := by
  show (channelOfText _ 0).elim 0 Prod.snd = 0
  unfold channelOfText
  rw [S.lines]
  exact congrArg (fun o => Option.elim o 0 Prod.snd) h

section steps
variable {x : Execution} {code : Code} {hw : Hw} {o : Ctx → Bool} {t t' : TCtl} {i : Instr} {n : Nat}
  {evs : List (Nat × Axiomatic.Ev)}

/-- The shadow behind an instruction without an event. -/
noncomputable def shadeOf (x : Execution) (code : Code) (hw : Hw) (o : Ctx → Bool) (n : Nat) (t t' : TCtl) (i : Instr)
    (sh : Shadow Nat) : Shadow Nat :=
  ShadowVisits.clearFor x n 0 ((Shadow.plantTo x code hw o 0 n sh).step t.pc i (code.joinAt t.pc) t'.lab t'.capLab
    (fun m => ((t.msg m).map Prod.fst).toList) (tookB t t' i) (i.memWords (fun r => (t.cap r).base) t.addr)
    (freeLabB x n t i) (x.size + 1) (2 ^ 64)) i t t'

/-- An instruction without an event, its duration and the state it leaves the timing cell in. -/
theorem silent_visits (hh : PlainHw hw) (h1 : t.owed = none) (h2 : code.instr t.pc = some i)
    (h3 : Silent x hw.hash 0 n (t.atJoin code.joinAt) i t') (h4 : x.DomainAt 0 n 0) {sh su : Shadow Nat} {u : TCtl}
    {rest : List (Nat × Axiomatic.Ev)}
    (h : ShadowVisits x code hw o 0 { t' with owed := none } (shadeOf x code hw o n t t' i sh) evs u su rest) :
    ShadowVisits x code hw o 0 t sh ((n, .tick 0 1 i.readsArrival) :: (n + 1, .touch 0 0 0) :: evs) u su rest := by
  obtain ⟨a, b, c⟩ := hh
  have h5 := ShadowVisits.touch (x := x) (code := code) (hw := hw) (outside := o) (c := 0) (i := n + 1)
    (t := { t' with owed := some ⟨i, t.view x n i, t.touchOf x n t' i, hw.timingCell 0,
      x.uarchAt n (hw.timingCell 0), true⟩ }) rfl rfl h
  have h6 := ShadowVisits.tick (x := x) (code := code) (hw := hw) (outside := o) (c := 0) (i := n)
    (t := { t' with owed := some ⟨i, t.view x n i, t.touchOf x n t' i, hw.timingCell 0,
      x.uarchAt n (hw.timingCell 0), false⟩ }) rfl rfl h5
  have h7 : ShadowVisits x code hw o 0 t sh
      ((n, .tick 0 (hw.dur i (x.uarchAt n (hw.timingCell 0)) (t.view x n i)) i.readsArrival) ::
        (n + 1, .touch 0 (hw.timingCell 0) (hw.touch (x.uarchAt (n + 1) (hw.timingCell 0)) i (t.touchOf x n t' i))) ::
          evs) u su rest := .silent 0 _ h1 h2 h3 h4 rfl h6
  rw [a, b, c] at h7
  exact h7

/-- An instruction with an event as the last one of an execution. -/
theorem emits_last (hh : PlainHw hw) {e : Axiomatic.Ev} (h1 : t.owed = none) (h2 : code.instr t.pc = some i)
    (h3 : Emits x hw (fun _ => 1) 0 n (t.atJoin code.joinAt) i e t') (h4 : x.DomainAt 0 n 0) :
    Thread x code hw 0 t [(n, e), (n + 1, .tick 0 1 i.readsArrival), (n + 2, .touch 0 0 0)] := by
  obtain ⟨a, b, c⟩ := hh
  have h5 := Thread.touch (x := x) (code := code) (hw := hw) (c := 0) (i := n + 2)
    (t := { t' with owed := some ⟨i, t.view x n i, t.touchOf x n t' i, hw.timingCell 0,
      x.uarchAt n (hw.timingCell 0), true⟩ }) rfl rfl (.done _)
  have h6 := Thread.tick (x := x) (code := code) (hw := hw) (c := 0) (i := n + 1)
    (t := { t' with owed := some ⟨i, t.view x n i, t.touchOf x n t' i, hw.timingCell 0,
      x.uarchAt n (hw.timingCell 0), false⟩ }) rfl rfl h5
  have h7 : Thread x code hw 0 t [(n, e),
      (n + 1, .tick 0 (hw.dur i (x.uarchAt n (hw.timingCell 0)) (t.view x n i)) i.readsArrival),
      (n + 2, .touch 0 (hw.timingCell 0) (hw.touch (x.uarchAt (n + 2) (hw.timingCell 0)) i (t.touchOf x n t' i)))] :=
    .emit 0 _ h1 h2 (by rw [a]; exact h3) h4 rfl h6
  rw [a, b, c] at h7
  exact h7

end steps

/-- The code of the text that sends a word of label one, and the control of the context before it sends. -/
def sayCode : Code := ⟨refInstr 26 sayText, fun _ => 26⟩

def sayCtl : TCtl := ((TCtl.init sayCode 0).put 0 1 (TCtl.init sayCode 0).ctlLab).next

/-- What it sends. -/
def sayMsg : Message :=
  ⟨sayCtl.reg 0, joinLabel (joinLabel (joinLabel 1 (sayCtl.lab 0)) (if false && sayCtl.rel 0 then 0 else sayCtl.lab 0))
    sayCtl.ctlLab, sayCtl.reg 0⟩

/-- The events of the run. -/
def sayEvs : List Axiomatic.Ev :=
  [.tick 0 1 false, .touch 0 0 0, .send 0 sayMsg 0 (false && sayCtl.rel 0) none, .tick 0 1 false, .touch 0 0 0]

theorem say_runs (S : Solo oneHead sayText) :
    stage.execsB (refText oneHead sayText) (refHw (refText oneHead sayText) false)
      (listX oneHead sayEvs) :=
  have H := refHw_steady (refText oneHead sayText) false
  S.execution (S.goes H (u := beginAt oneHead) rfl rfl rfl rfl (.const 0 1) nofun <|
    S.goes H rfl rfl rfl rfl (.send 0 0 1 0 false none) (stepMild rfl) (.done _)) rfl

/-- The context comes to its send. -/
theorem say_visits {hw : Hw} (H : PlainHw hw) (o : Ctx → Bool) (sh : Shadow Nat) :
    ∃ su, ShadowVisits (listX oneHead sayEvs) sayCode hw o 0 (TCtl.init sayCode 0) sh (own 0 0 sayEvs) sayCtl su
      [(2, .send 0 sayMsg 0 (false && sayCtl.rel 0) none), (3, .tick 0 1 false), (4, .touch 0 0 0)] :=
  ⟨_, silent_visits H rfl rfl (.const 0 1) (stay_domain rfl _ _) (.here (emits_last H rfl rfl
    (.send 0 0 1 0 false none none rfl) (stay_domain rfl _ _)))⟩

/-- **A word of label one leaves on a public channel of B, though every register is written before it is read.** -/
theorem flows_brokenB : ∃ p h, RefusedOn stage p h ∧ (stage.code p).WritesFirst ∧
    ¬ FlowsKeptB (stage.execsB p h) (stage.code p) h (stage.decl p).outside (stage.decl p).level
      (stage.decl p).channelLevel := by
  have F := full_of (ds := oneHead) (ss := sayText) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, say_writes S, fun h => ?_⟩
  have h := h.2.1 _ (say_runs S) 0
  rw [S.code] at h
  obtain ⟨_, hv⟩ := say_visits (refHw_steady (refText oneHead sayText) false) (stage.decl _).outside (.start _ _)
  have h1 := h _ _ _ _ _ _ _ _ 0 _ S.inside (own_events 0) (.inr rfl) hv rfl rfl
    (.send 0 0 1 0 false none none rfl)
  have h1 : (1 ||| _ ||| _ ||| _) &&& (stage.decl (refText oneHead sayText)).channelLevel 0 = _ := h1
  rw [public_channel S rfl] at h1
  have h2 := (Nat.and_zero _).symm.trans h1
  exact nomatch (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp h2.symm).1).1).1

end Gabbro.Core.Lang.M0a
