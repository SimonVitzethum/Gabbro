module

public import Core.Trusted.Proofs.Ideal.Move.Commute

/-
  A step reads no more than the cells, handles, locks and messages of its state and the words it acts on. So it can be
  made in every state that agrees there (`Agree`), an instruction (`Exec.near`) as well as a step of the outside
  (`OutsideStep.near`). The clock is the exception: it shows a time, and the time differs. The refinement reads machine
  A under every clock, so the clock of the other state may show the same number.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- `s'` is `s` but for time, bookkeeping and memory, and has the same words where the step `r` acts. -/
structure Agree (s s' : State) (r : Step) : Prop where
  frame : Framed s s'
  word : ∀ a, r.actsAt s a = true → s'.word a = s.word a
  durable : ∀ a, r.actsAt s a = true → s'.durable a = s.durable a
  fresh : ∀ a, r.actsAt s a = true → (a ∈ s'.freshFree ↔ a ∈ s.freshFree)

theorem Alike.agree {s s' : State} (h : Alike s s') (r : Step) : Agree s s' r :=
  ⟨h.1, fun a _ => congrFun h.2.symm a, fun a _ => congrFun h.3.symm a, fun _ _ => h.4.1.mem_iff.symm⟩

theorem acts_plain (s : State) (r : Step) : r.plain.actsAt s = r.actsAt s := by cases r <;> rfl

/-- A step acts on the same words in every state with the same cells. -/
theorem Framed.acts {s s' : State} (h : Framed s s') (r : Step) : r.actsAt s' = r.actsAt s := by cases h; rfl

theorem Framed.label {s s' : State} (h : Framed s s') {cap : Cap} {a : Loc} (hf : a ∈ s'.freshFree ↔ a ∈ s.freshFree) :
    s'.wordLabel cap a = s.wordLabel cap a := by
  cases h
  change (if a ∈ _ then _ else _) = if a ∈ _ then _ else _
  by_cases h1 : a ∈ s.freshFree
  · rw [if_pos h1, if_pos (hf.mpr h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (hf.mp h2)]; rfl

/-- Machine A as the refinement reads it: the clock is `w`. -/
abbrev Hw.under (hw : Hw) (w : Nat → List (Ctx × Nat) → Nat) : Hw := { hw with clock := w }

/-- The step of an instruction, or one that acts on nothing. -/
def stepOf : Option Step → Step
  | some r => r
  | none => .require 0 0

/-- An instruction runs the same way in every state that agrees on the words it acts on, under some clock. -/
theorem Exec.near {hw : Hw} {w : Nat → List (Ctx × Nat) → Nat} {s s' : State} {c : Ctx} {l l' : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step} (d' : Nat) (tl' : List (Ctx × Nat))
    (h : Exec (hw.under w) s c l d tl i r l') (ha : Agree s s' (stepOf r)) (hdd : min d 1 = min d' 1) :
    ∃ w' r', Exec (hw.under w') s' c l d' tl' i r' l' ∧ r.map Step.plain = r'.map Step.plain := by
  obtain ⟨hf, hw', hd, hfr⟩ := ha
  have onLoc : ∀ {via : Cap} {ev : Event} {auth : Option Msg} {dur : Nat},
      (Step.access c via ev auth dur).actsAt s ev.loc = true := by
    intro via ev auth dur
    change ((ev.loc == ev.loc) || false) = true
    rw [beq_self_eq_true]; rfl
  cases h with
  | load r k off order ty width =>
      have h1 := hw' _ onLoc
      have h2 := hf.label (cap := l.cap k) (hfr _ onLoc)
      dsimp only at h1 h2
      rw [← h1, ← h2]
      exact ⟨w, _, .load r k off order ty width, rfl⟩
  | rmw op r k off v order ty width n hn =>
      have h1 := hw' _ onLoc
      have h2 := hf.label (cap := l.cap k) (hfr _ onLoc)
      dsimp only at h1 h2
      rw [← h1, ← h2]
      exact ⟨w, _, .rmw op r k off v order ty width n (by rw [h1]; exact hn), rfl⟩
  | rmwFail op r k off v order ty width g hn =>
      have h1 := hw' _ onLoc
      have h2 := hf.label (cap := l.cap k) (hfr _ onLoc)
      dsimp only at h1 h2
      rw [← h1, ← h2]
      exact ⟨w, _, .rmwFail op r k off v order ty width g (by rw [h1]; exact hn), rfl⟩
  | ctEq r a b v h1 h2 =>
      have ha : ∀ t, (Step.ctEq c (l.cap a) (l.cap b) d t).actsAt s (l.cap a).loc = true := by
        intro t
        change (((l.cap a).loc == (l.cap a).loc || _) || false) = true
        rw [beq_self_eq_true]; rfl
      have hb : ∀ t, (Step.ctEq c (l.cap a) (l.cap b) d t).actsAt s (l.cap b).loc = true := by
        intro t
        change ((_ || (l.cap b).loc == (l.cap b).loc) || false) = true
        rw [beq_self_eq_true, Bool.or_true]; rfl
      rw [← hw' _ (ha _), ← hw' _ (hb _)] at h2
      rw [← hf.label (hfr _ (ha _)), ← hf.label (hfr _ (hb _))]
      exact ⟨w, _, .ctEq r a b v h1 h2, rfl⟩
  | clock r v h1 =>
      cases hf
      exact ⟨fun _ _ => v, _, .clock r v rfl, rfl⟩
  | const r n => exact ⟨w, _, .const r n, rfl⟩
  | arith o r a b => exact ⟨w, _, .arith o r a b, rfl⟩
  | jump t => exact ⟨w, _, .jump t, rfl⟩
  | branchTaken r t h1 => exact ⟨w, _, .branchTaken r t h1, rfl⟩
  | branchNext r t h1 => exact ⟨w, _, .branchNext r t h1, rfl⟩
  | alloc k size label kind purpose layout exec base h1 h2 h3 h4 h5 h6 h7 =>
      cases hf; exact ⟨w, _, .alloc k size label kind purpose layout exec base h1 h2 h3 h4 h5 h6 h7, by rw
          [Option.map_some, Option.map_some, Step.plain, Step.plain, hdd]⟩
  | allocS k st size label kind purpose layout exec base h1 h2 h3 h4 h5 h6 h7 =>
      cases hf; exact ⟨w, _, .allocS k st size label kind purpose layout exec base h1 h2 h3 h4 h5 h6 h7, by rw
          [Option.map_some, Option.map_some, Step.plain, Step.plain, hdd]⟩
  | allocP k st pages label purpose base h1 h2 h3 h4 h5 h6 h7 =>
      cases hf; exact ⟨w, _, .allocP k st pages label purpose base h1 h2 h3 h4 h5 h6 h7, by rw [Option.map_some,
          Option.map_some, Step.plain, Step.plain, hdd]⟩
  | allocFail k size label kind purpose layout exec hno =>
      cases hf; exact ⟨w, _, .allocFail k size label kind purpose layout exec hno, rfl⟩
  | allocSFail k st size label kind purpose layout exec hno =>
      cases hf; exact ⟨w, _, .allocSFail k st size label kind purpose layout exec hno, rfl⟩
  | allocPFail k st pages label purpose => cases hf; exact ⟨w, _, .allocPFail k st pages label purpose, rfl⟩
  | allocFresh k size label kind purpose layout exec base content h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      cases hf
      exact ⟨w, _, .allocFresh k size label kind purpose layout exec base content h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, by rw
          [Option.map_some, Option.map_some, Step.plain, Step.plain, hdd]⟩
  | allocSFresh k st size label kind purpose layout exec base content h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      cases hf
      exact ⟨w, _,
        .allocSFresh k st size label kind purpose layout exec base content h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, by rw
            [Option.map_some, Option.map_some, Step.plain, Step.plain, hdd]⟩
  | allocPFresh k st pages label purpose base content h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      cases hf
      exact ⟨w, _, .allocPFresh k st pages label purpose base content h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, by rw
          [Option.map_some, Option.map_some, Step.plain, Step.plain, hdd]⟩
  | free k => cases hf; exact ⟨w, _, .free k, rfl⟩
  | store k off v order ty width auth =>
      have h1 := hw' _ onLoc
      dsimp only at h1
      rw [← h1]
      cases hf
      exact ⟨w, _, .store k off v order ty width auth, rfl⟩
  | fence order => exact ⟨w, _, .fence order, rfl⟩
  | send qid payload label channel released auth =>
      cases hf; exact ⟨w, _, .send qid payload label channel released auth, rfl⟩
  | ask qid => exact ⟨w, _, .ask qid, rfl⟩
  | take m qid => cases hf; exact ⟨w, _, .take m qid, rfl⟩
  | grant k dst auth => cases hf; exact ⟨w, _, .grant k dst auth, rfl⟩
  | pick k i => cases hf; exact ⟨w, _, .pick k i, rfl⟩
  | quarantine k => cases hf; exact ⟨w, _, .quarantine k, rfl⟩
  | revoke k => cases hf; exact ⟨w, _, .revoke k, rfl⟩
  | erase k => exact ⟨w, _, .erase k, rfl⟩
  | persist k => exact ⟨w, _, .persist k, rfl⟩
  | protect k => cases hf; exact ⟨w, _, .protect k, rfl⟩
  | spawn st r dom => cases hf; exact ⟨w, _, .spawn st r dom, rfl⟩
  | spawnFail st r dom => cases hf; exact ⟨w, _, .spawnFail st r dom, rfl⟩
  | join r h1 => cases hf; exact ⟨w, _, .join r h1, rfl⟩
  | stop => exact ⟨w, _, .stop, rfl⟩
  | switchDomain dom => exact ⟨w, _, .switchDomain dom, rfl⟩
  | hash r a b => exact ⟨w, _, .hash r a b, rfl⟩
  | crypto key nonce purpose algo => cases hf; exact ⟨w, _, .crypto key nonce purpose algo, rfl⟩
  | wrap key dest => exact ⟨w, _, .wrap key dest, rfl⟩
  | lock lk rank h1 h2 => cases hf; exact ⟨w, _, .lock lk rank h1 h2, rfl⟩
  | lockWait lk rank h1 => cases hf; exact ⟨w, _, .lockWait lk rank h1, rfl⟩
  | unlock lk => exact ⟨w, _, .unlock lk, rfl⟩
  | mark p => exact ⟨w, _, .mark p, rfl⟩
  | require p => exact ⟨w, _, .require p, rfl⟩
  | assert r => exact ⟨w, _, .assert r, rfl⟩
  | msgPayload r m => exact ⟨w, _, .msgPayload r m, rfl⟩
  | share k dst => cases hf; exact ⟨w, _, .share k dst, rfl⟩
  | msgPresent r m => exact ⟨w, _, .msgPresent r m, rfl⟩
  | mac r key data purpose => exact ⟨w, _, .mac r key data purpose, rfl⟩
  | flushTiming => exact ⟨w, _, .flushTiming, rfl⟩
  | preempt r h1 => cases hf; exact ⟨w, _, .preempt r h1, rfl⟩

/-- A step of the outside can be made in every state that agrees on the words it acts on. -/
theorem OutsideStep.near {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s s' : State} {r : Step}
    (h : OutsideStep decl hw conf faults crashes s r) (ha : Agree s s' r) :
    OutsideStep decl hw conf faults crashes s' r := by
  obtain ⟨hf, hw', hd, -⟩ := ha
  cases r with
  | access c cap ev auth dur =>
      have hl : (Step.access c cap ev auth dur).actsAt s ev.loc = true := by
        change ((ev.loc == ev.loc) || false) = true
        rw [beq_self_eq_true]; rfl
      have h1 := hw' _ hl
      have h2 := hd _ hl
      have hp : s'.devPending = s.devPending := by cases hf; rfl
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := h
      refine ⟨g1, g2, ?_, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, fun g => ⟨fun g' => ?_, fun g' => ?_⟩⟩
      · cases hf; exact g3
      · rw [h1]; exact (g14 g).1 g'
      · rw [h1, h2, hp]; exact (g14 g).2 g'
  | drainDevTo c via ev v =>
      have hl : (Step.drainDevTo c via ev v).actsAt s ev.loc = true := by
        change ((ev.loc == ev.loc) || false) = true
        rw [beq_self_eq_true]; rfl
      have h1 := hw' _ hl
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
      refine ⟨g1, ?_, g3, g4, g5, g6, fun g8 => ?_⟩
      · cases hf; exact g2
      · rw [h1]; exact g7 g8
  | _ => cases hf; exact h

end Gabbro.Core.Ref
