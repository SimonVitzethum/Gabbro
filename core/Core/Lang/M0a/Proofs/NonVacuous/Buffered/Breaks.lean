module

public import Core.Lang.M0a.Proofs.NonVacuous.Buffered.Text
public import Core.Lang.M0a.Proofs.NonVacuous.Buffered.Late
public import Core.Lang.M0a.Proofs.NonVacuous.Buffered.Apart
public import Core.Lang.M0a.Proofs.NonVacuous.Race.Runs

/-
  A refused text whose accesses are plain and race, and an execution of machine B of it that no run of machine A shows
  (`order_refuted`): the first context loads the other's word and then its own, older one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- The events of a run from the cold start. -/
abbrev coldEvents (es : List (Option CEv)) : List Axiomatic.Ev :=
  AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit es)

/-- The load of the shared word, with what it finds. -/
def wordRead (v : Nat) (rf : Option Nat) : Event :=
  { ctx := 0, kind := .read, loc := 0, order := .na, value := v, rf := rf, width := 1, ty := 0 }

def sharedHandle : Handle := ⟨0, 0, true⟩

/-- What the refuters read off the events of a run of the text up to the second load, `last`: context `0` stored `1` at
    event `13` and loaded `0` behind it, context `1` writes nothing but `0`, and beside the two only the party `2` acts,
    if `p` says so. -/
structure Stale (p : Bool) (run : List (Option CEv)) (last : Option CEv) : Prop where
  goesOn : ∃ rf N, coldEvents (run ++ [last]) = coldEvents run ++ .access sharedHandle (wordRead 0 rf) none 1 :: N ∧
    N.all Ev.resting = true
  ordinary : (coldEvents (run ++ [last])).all ordinary = true
  stored : ∃ e a, (coldEvents run)[13]? = some (.access sharedHandle e a 1) ∧ e.kind.writes = true ∧ e.loc = 0 ∧
    e.value = 1
  endmost : Endmost (coldEvents run) 0 13
  passed : PassedAt 26 (coldEvents run)
  passed' : PassedAt 26 (coldEvents (run ++ [last]))
  mine : ∃ A, threadOf 0 (coldEvents run) = A ++ [.access sharedHandle (wordRead 0 none) none 0]
  yours : (threadOf 1 (coldEvents run)).all (Ev.spares 0 0) = true
  two : (coldEvents run).all (fun e => e.ctx == 0 || e.ctx == 1 || p && e.ctx == 2) = true

/-- A property of every instruction behind the header. -/
theorem refInstr_all {n : Nat} {ss : List Stmt} (P : Instr → Bool)
    (h : (ss.all fun s => P (elaborateStmt [] s)) = true) {pc : Nat} {i : Instr} (hi : refInstr n ss pc = some i) :
    P i = true := by
  unfold refInstr at hi
  split at hi
  · cases hi
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact List.all_eq_true.mp h s (List.mem_of_getElem? hs)

/-- Another context of the program than the two shows nothing. -/
theorem Stale.others {p : Bool} {run : List (Option CEv)} {last : Option CEv} (D : Stale p run last) {c : Ctx}
    (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : p = true → c ≠ 2) : threadOf c (coldEvents run) = [] := by
  have : (coldEvents run).filter (Ev.inThread c) = [] := by
    refine List.filter_eq_nil_iff.mpr fun e he h => ?_
    have h3 := List.all_eq_true.mp D.two e he
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h3
    rcases Ev.inThread_iff.mp h with ⟨-, rfl | rfl | ⟨h, -⟩⟩
    · exact absurd rfl (List.any_eq_false.mp D.passed.crashed _ he)
    · exact absurd rfl (List.any_eq_false.mp D.passed.crashed _ he)
    · rcases h3 with (h3 | h3) | ⟨h3, h4⟩
      · exact h0 (h.symm.trans h3)
      · exact h1 (h.symm.trans h3)
      · exact h2 h3 (h.symm.trans h4)
  unfold threadOf
  rw [this]
  rfl

section
variable {ds : List DeclLine} {h : Hw} (B : Buff ds h)
include B

theorem Buff.cold_events (es : List (Option CEv)) : eventsOf ds es = coldEvents es := by
  unfold eventsOf; rw [B.cold]

/-- A run that keeps what the coupling needs is one of B. -/
theorem Buff.fits (hcoh : h.dmaCoherent = true) {es : List (Option CEv)} {u : CSys}
    (r : TestRun ds buffText h (beginAt ds) es u) (P : PassedAt 26 (coldEvents es)) :
    stage.execsB (refText ds buffText) h (readOf ds es) := by
  obtain ⟨c1, c2⟩ := PassedAt.confined (ds := ds) (es := es) (by omega) (B.cold_events es ▸ P)
  have h9 := AB.coupled_fit (hw := h) stage (p := refText ds buffText) hcoh (by rw [B.solo.init]; exact r.run)
    (by rw [B.solo.start]; exact r.kept.keeps) (by rw [B.solo.dom, B.solo.durable]; exact c1)
    (by rw [B.solo.dom, B.solo.durable]; exact c2)
  rw [B.solo.dom, B.solo.durable] at h9
  exact h9

/-- **B has an execution of the text that A does not show**: the first context loads the word the other stored, then
    the one it stored itself. Its events before that load are those of the run. -/
theorem Buff.apart (C : Axiomatic.Still h) {p : Bool} {run : List (Option CEv)} {last : Option CEv}
    (D : Stale p run last) (hp : p = true → (stage.decl (refText ds buffText)).outside 2 = true) {u v : CSys}
    (r : TestRun ds buffText h (beginAt ds) run u) (r' : TestRun ds buffText h (beginAt ds) (run ++ [last]) v)
    (hout : ∀ ev, ∀ es u, ReachesBy (stage.step (refText ds buffText) h) (beginAt ds) es u →
      (∀ c, (stage.decl (refText ds buffText)).outside c = false →
        threadOf c (eventsOf ds es) = threadOf c (coldEvents run ++ [.access sharedHandle ev none 1])) →
      ∀ (n : Nat) (r : Step), (emitted CEv.emit es)[n]? = some r →
        (stage.decl (refText ds buffText)).outside r.ctx = true → ¬ r.sets 0) :
    ∃ x, stage.execsB (refText ds buffText) h x ∧
      (∀ (n : Nat) e, (coldEvents run)[n]? = some e → x.event n = some e) ∧
      ∀ y, stage.execsA (refText ds buffText) h y →
        ¬ SameThreadsComm (stage.decl (refText ds buffText)).outside x y := by
  have hL := B.cold_events run
  obtain ⟨e', a', hw, hw', hl, hv⟩ := D.stored
  obtain ⟨rf, N, hN, hN'⟩ := D.goesOn
  obtain ⟨A, hA⟩ := D.mine
  have hx := late_fit B.solo (fun pc op r k off v o ty w g =>
      Bool.false_ne_true (refInstr_all (fun i => match i with | .rmw .. => false | _ => true) rfl g))
    (B.fits C.coherent r D.passed) (B.fits C.coherent r' D.passed') (k := sharedHandle) (ev := wordRead 0 rf) (d := 1)
    (N := N) (by rw [B.cold_events, hL]; exact hN) (by rw [B.cold_events]; exact D.ordinary) hN'
    (by rw [hL]; exact D.endmost) (by rw [hL]; exact hw) hw' hl rfl rfl rfl rfl rfl
  refine ⟨_, hx, fun n e hn => ?_, late_apart B.solo C (A := A) (k := sharedHandle) (e := wordRead 0 none)
    hx.1.2.2.1 ((congrArg (threadOf 0) hL).trans hA) rfl rfl rfl rfl rfl rfl rfl (by rw [hv]; exact Nat.one_ne_zero)
    (fun c hc ho z hz => ?_) fun es u hr hc =>
      hout { wordRead 0 rf with value := e'.value, rf := some 13 } es u hr fun c ho => ?_⟩
  · have hn : (eventsOf ds run)[n]? = some e := by rw [hL]; exact hn
    exact (snoc_event (x := readOf ds run) (List.getElem?_eq_some_iff.mp hn).1).trans hn
  · have hz : z ∈ threadOf c (coldEvents run) := congrArg (threadOf c) hL ▸ hz
    by_cases h1 : c = 1
    · subst h1
      exact List.all_eq_true.mp D.yours z hz
    · rw [D.others hc h1 fun g g' => ?_] at hz
      · cases hz
      · subst g'
        exact nomatch (hp g).symm.trans ho
  · exact (hc c ho).trans (congrArg (fun L => threadOf c (L ++ [_])) hL)
end

/-- The second load, as machine A does it. -/
def secondLoad : Option CEv := some (didByEv b13 0 (some (loadS b13 0)) false)

theorem buff_goes_on : coldEvents (buffRun ++ [secondLoad]) =
    coldEvents buffRun ++ .access sharedHandle (wordRead 0 (some 29)) none 1 :: [.tick 0 1 false, .touch 0 0 0] := rfl

theorem buff_mine : threadOf 0 (coldEvents buffRun) =
    (threadOf 0 (coldEvents buffRun)).dropLast ++ [.access sharedHandle (wordRead 0 none) none 0] := rfl

/-- Handles are passed at `10` and `26`, in the run and in the one that goes on. -/
theorem buff_passed (es : List (Option CEv)) (h : es = buffRun ∨ es = buffRun ++ [secondLoad]) :
    PassedAt 26 (coldEvents es) := by
  rcases h with rfl | rfl <;> exact
    { granted := rfl, crashed := rfl, ended := rfl, lost := rfl, before := rfl, between := rfl, after := rfl
      made := ⟨_, rfl⟩, passed := ⟨_, rfl⟩, again := fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩ }

theorem buff_stale : Stale false buffRun secondLoad where
  goesOn := ⟨_, _, buff_goes_on, rfl⟩
  ordinary := rfl
  stored := ⟨_, _, rfl, rfl, rfl, rfl⟩
  endmost := ⟨rfl, fun e h => by cases h; exact ⟨rfl, rfl⟩, rfl⟩
  passed := buff_passed _ (.inl rfl)
  passed' := buff_passed _ (.inr rfl)
  mine := ⟨_, buff_mine⟩
  yours := rfl
  two := rfl

def orderHead : List DeclLine := fullHead [.deterministic, .level 0 1]

/-- On quiet hardware, with every row an accepted text needs. -/
theorem order_refuted : ∃ p h, RefusedOn stage p h ∧ Code.ScOnly (stage.code p) ∧ Code.ClockFree (stage.code p) ∧
    ∃ x, stage.execsB p h x ∧ WithinEnvelopeB (stage.decl p) x ∧ x.NoOutsideWrites (stage.decl p).outside ∧
      ∀ y, stage.execsA p h y → ¬ SameThreadsComm (stage.decl p).outside x y := by
  have F : Full orderHead buffText := full_of rfl
  have S := F.solo
  have ho : ∀ c, (stage.decl (refText orderHead buffText)).outside c = false := fun c => by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  have hf : (stage.decl (refText orderHead buffText)).faults = none := by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  have B : Buff orderHead (fullHw (refText orderHead buffText)) := ⟨S, fullHw_plain _, rfl, rfl, ho 1⟩
  have r := B.runs (.done _)
  rw [List.append_nil] at r
  obtain ⟨x, h1, -, h2⟩ := B.apart ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ buff_stale nofun r
    (B.runs <| B.goes (u := b13) (k := 34) ⟨B.solo.inside, rfl, rfl, rfl, rfl⟩ rfl (.load ..)
      (stepKept (kept_buff B _ (.inr rfl))) (.done _)) fun _ _ _ _ _ _ _ _ g => by rw [ho] at g; cases g
  exact ⟨_, _, ⟨F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, F.holds, rfl⟩,
    fun pc i hi => refInstr_all Instr.scOnly rfl ((S.instr pc).symm.trans hi),
    fun pc r hi => Bool.false_ne_true
      (refInstr_all (fun i => match i with | .clock .. => false | _ => true) rfl ((S.instr pc).symm.trans hi)),
    x, h1, (fun _ _ h => nomatch hf.symm.trans h), fun _ _ _ _ _ _ _ => ho _, h2⟩

end Gabbro.Core.Lang.M0a
