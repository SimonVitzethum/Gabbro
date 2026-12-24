module

public import Core.Trusted.Proofs.AB.Run.Time
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Proofs.AB.Sim.EmitT
public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.AB.Run.Read.BypassRead

/-
  A transient run of A is a transient run of B at the event of its transient step: every instruction it runs
  is an instruction B runs there, silent or emitting the same step, with agreeing controls but for labels,
  and the same touches of the timing cell. An access of A reaches a
  usable cell, which B finds held, created before and not ended since: a cell that ended in a generation is
  never live in it again.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem touchAddr_rel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t)
    (i : Instr) : touchAddr l i = t.touchAddr i := by
  cases i <;> simp only [touchAddr, TCtl.touchAddr, Ctl.addr, TCtl.addr] <;> rw [← hrel.cap, ← hrel.reg] <;> rfl

theorem takenPayload_rel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t)
    (i : Instr) : takenPayload l i = t.takenPayload i := by
  cases i with
  | take m q =>
    show ((l.msg m).map (·.payload)).getD 0 = ((t.msg m).map (·.2.payload)).getD 0
    rcases hrel.msg m with ⟨h1, h2⟩ | ⟨msg, j, h1, h2, _⟩
    · rw [h1, h2]
      rfl
    · rw [h1, h2]
      rfl
  | _ => rfl

/-- B records, before event `n`, the size A's state holds for each base and as many handles for each context. -/
def SizeRel (s : State) (x : Execution) (n : Nat) : Prop :=
  (∀ b, (x.cellsAt n b).elim 0 Prod.fst = (s.cells b).elim 0 Cell.size) ∧
    ∀ c, (x.heldList c n).length = (s.held c).length

theorem sizeRel_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {n : Nat} (hn : n ≤ run.length) : SizeRel ((State.empty dom dR).after (run.take n)) (readX dom dR ua run) n := by
  have hr := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  refine ⟨fun b => ?_, fun c => ?_⟩
  · have h := cellsAt_after (ua := ua) (dR := dR) dom dom run hr n hn b
    show ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).cellsAt n b).elim 0 Prod.fst = _
    rw [h]
    cases ((State.empty dom dR).after (run.take n)).cells b <;> rfl
  · have h := heldList_read (ua := ua) (dR := dR) dom dom run c hr hn
    show ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).heldList c n).length = _
    rw [h, List.length_map]

theorem cellBases_rel {s : State} {x : Execution} {n : Nat} (hS : SizeRel s x n) {evs : List Ev} {c : Ctx} {τ : Nat}
    {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t) (i : Instr) : cellBases s l i = t.cellBases x n i := by
  cases i <;> simp only [cellBases, TCtl.cellBases, hS.1, hS.2, ← hrel.cap, hrel.reg] <;> rfl

/-- What an instruction shows the timing state is the same seen from A's controls and B's agreeing ones. -/
theorem touchOf_rel {s : State} {x : Execution} {n : Nat} (hS : SizeRel s x n) {evs evs' : List Ev} {c : Ctx} {τ τ' : Nat} {l l' : Ctl} {t t' : TCtl}
    (h : CtlRel evs c τ l t) (h' : CtlRel evs' c τ' l' t') (ins : Instr) :
    touchOf s l l' ins = t.touchOf x n t' ins := by
  show (⟨l.pc, l'.pc, touchAddr l ins, l.reg, l'.reg, cellBases s l ins, takenPayload l' ins⟩ : Touch) =
    ⟨t.pc, t'.pc, t.touchAddr ins, t.reg, t'.reg, t.cellBases x n ins, t'.takenPayload ins⟩
  rw [touchAddr_rel h ins, cellBases_rel hS h ins, takenPayload_rel h' ins, h.pc, h'.pc, h.reg, h'.reg]

/-- Agreeing controls show the same view to the hardware. -/
theorem view_rel {s : State} {x : Execution} {n : Nat} (hS : SizeRel s x n) {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl}
    (h : CtlRel evs c τ l t) (ins : Instr) : ctlView s l ins = t.view x n ins := by
  show (⟨l.pc, l.reg, touchAddr l ins, cellBases s l ins⟩ : View) =
    ⟨t.pc, t.reg, t.touchAddr ins, t.cellBases x n ins⟩
  rw [touchAddr_rel h ins, cellBases_rel hS h ins, h.pc, h.reg]

/-- The cell at `base` is past generation `g`, or in generation `g` and not live. -/
def Dead (base g : Nat) (s : State) : Prop :=
  ∃ cell, s.cells base = some cell ∧ g ≤ cell.gen ∧ (cell.gen = g → cell.state ≠ .live)

theorem apply_dead {base g : Nat} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap)
    (h : Dead base g s) : Dead base g (Step.apply s r) := by
  obtain ⟨cell, hc, hg, hl⟩ := h
  cases ht : touchesCells r with
  | false => exact ⟨cell, by rw [apply_cells_other s r ht]; exact hc, hg, hl⟩
  | true =>
    cases r with
    | alloc c b size label kind purpose dur layout exec shp =>
      unfold Dead
      rw [apply_alloc_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        refine ⟨_, rfl, ?_, fun he => absurd (show cell.gen + 1 = g from he) (by omega)⟩
        show g ≤ cell.gen + 1
        omega
      · exact ⟨cell, hc, hg, hl⟩
    | allocFresh c b size label kind purpose dur layout exec shp content =>
      unfold Dead
      rw [apply_allocFresh_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        refine ⟨_, rfl, ?_, fun he => absurd (show cell.gen + 1 = g from he) (by omega)⟩
        show g ≤ cell.gen + 1
        omega
      · exact ⟨cell, hc, hg, hl⟩
    | free c via dur shp =>
      unfold Dead
      rw [apply_free_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg, fun _ h => by cases h⟩
      · exact ⟨cell, hc, hg, hl⟩
    | quarantine c via =>
      unfold Dead
      rw [apply_quarantine_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg, fun _ h => by cases h⟩
      · exact ⟨cell, hc, hg, hl⟩
    | revoke c via =>
      unfold Dead
      rw [apply_revoke_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg, fun _ h => by cases h⟩
      · exact ⟨cell, hc, hg, hl⟩
    | crash =>
      unfold Dead
      rw [apply_crash_cells, hc]
      exact ⟨_, rfl, hg, fun _ h => by cases h⟩
    | crashWarm =>
      unfold Dead
      rw [apply_crashWarm_cells, hc]
      exact ⟨_, rfl, hg, fun _ h => by cases h⟩
    | restore snap => exact absurd rfl (hr snap)
    | _ => cases ht

theorem dead_stays (s₀ : State) (run : Run) {base g a : Nat} (h0 : Dead base g (s₀.after (run.take a)))
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ k, a + k ≤ run.length → Dead base g (s₀.after (run.take (a + k))) := by
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk
    rw [← Nat.add_assoc, after_succ _ run (by omega)]
    exact apply_dead _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem (show a + k < run.length by omega))) (ih (by omega))

/-- The step `r` ends the cell `(base, g)` in the reading. -/
theorem ends_step {dom : Ctx → Domain} {run : Run} {f base g : Nat} (h : (readX dom dR ua run).Ends f base g) :
    ∃ hf : f < run.length, ∃ c via, via.loc = base ∧ via.gen = g ∧
      ((∃ d shp, run[f] = .free c via d shp) ∨ (∃ shp, run[f] = .quarantine c via shp) ∨ (∃ shp, run[f] = .revoke c via shp)) := by
  rcases h with ⟨c, h, d, shp, he, hb, hg, -⟩ | ⟨c, h, shp, he, hb, hg⟩ | ⟨c, h, shp, he, hb, hg⟩
  all_goals
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[f]? = _)
    refine ⟨hk, ?_⟩
    cases hr : run[f] with
    | free c' via d' shp =>
      rw [hr] at hstep
      simp only [readStep] at hstep
      cases hstep
      all_goals exact ⟨_, via, hb, hg, Or.inl ⟨_, shp, rfl⟩⟩
    | quarantine c' via shp =>
      rw [hr] at hstep
      simp only [readStep] at hstep
      cases hstep
      all_goals exact ⟨_, via, hb, hg, Or.inr (Or.inl ⟨shp, rfl⟩)⟩
    | revoke c' via shp =>
      rw [hr] at hstep
      simp only [readStep] at hstep
      cases hstep
      all_goals exact ⟨_, via, hb, hg, Or.inr (Or.inr ⟨shp, rfl⟩)⟩
    | _ => rw [hr] at hstep; simp only [readStep] at hstep; cases hstep

/-- A cell live in generation `g` at point `τ` of a memory-safe run did not end in that generation before. -/
theorem noEnds (dom : Ctx → Domain) (run : Run) (hms : MemorySafe (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {τ : Nat}
    (hτ : τ ≤ run.length) {base g : Nat} {cell : Cell}
    (hc : ((State.empty dom dR).after (run.take τ)).cells base = some cell) (hg : cell.gen = g)
    (hl : cell.state = .live) : ∀ f, f < τ → ¬ (readX dom dR ua run).Ends f base g := by
  intro f hf hend
  obtain ⟨hk, c, via, hb, hgv, hr⟩ := ends_step hend
  have hsafe := allSteps_at hms hk
  have hdead : Dead base g ((State.empty dom dR).after (run.take (f + 1))) := by
    rw [after_succ _ run hk]
    subst hb hgv
    rcases hr with ⟨d, shp, hr⟩ | ⟨shp, hr⟩ | ⟨shp, hr⟩ <;> rw [hr] at hsafe ⊢
    · obtain ⟨cell', hc', hg'⟩ : ∃ cell', ((State.empty dom dR).after (run.take f)).cells via.loc = some cell' ∧
          via.gen = cell'.gen := by
        rcases hsafe with ⟨⟨_, cell', hc', _, hg'⟩, _⟩ | ⟨_, _, cell', hc', _, hg'⟩ <;> exact ⟨cell', hc', hg'⟩
      exact ⟨{ cell' with state := .freed }, by rw [apply_free_cells, if_pos rfl, hc']; try rfl,
        Nat.le_of_eq hg', fun _ h => by cases h⟩
    · obtain ⟨_, cell', hc', hl', hg'⟩ := hsafe
      exact ⟨{ cell' with state := .quarantined }, by rw [apply_quarantine_cells, if_pos rfl, hc']; try rfl,
        Nat.le_of_eq hg', fun _ h => by cases h⟩
    · obtain ⟨_, cell', hc', hl', hg'⟩ := hsafe
      exact ⟨{ cell' with state := .quarantined }, by rw [apply_revoke_cells, if_pos rfl, hc']; try rfl,
        Nat.le_of_eq hg', fun _ h => by cases h⟩
  have hd := dead_stays _ run hdead hres (τ - (f + 1)) (by omega)
  rw [show f + 1 + (τ - (f + 1)) = τ by omega, Dead, hc] at hd
  obtain ⟨cell', hc', _, hnl⟩ := hd
  cases hc'
  exact hnl hg hl

/-- A cell live at a point of a memory-safe run was not revoked before. -/
theorem not_revokedBefore (dom : Ctx → Domain) (run : Run) (hms : MemorySafe (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {τ : Nat} (hτ : τ ≤ run.length) {base g : Nat} {cell : Cell}
    (hc : ((State.empty dom dR).after (run.take τ)).cells base = some cell) (hg : cell.gen = g)
    (hl : cell.state = .live) : ¬ (readX dom dR ua run).RevokedBefore base g τ := fun ⟨k, c, h, shp, hk, he, h1, h2⟩ =>
  noEnds dom run hms hres hτ hc hg hl k hk (Or.inr (Or.inr ⟨c, h, shp, he, h1, h2⟩))

/-- A step's reading writes what the step writes. -/
theorem stores_read {s : State} {pre : List Ev} {st : Step} : (readStep s pre st).stores = Step.stores (some st) := by
  cases st <;> rfl

/-- What a step's reading reads from lies among the events before it. -/
theorem readStep_from_lt {s : State} {pre : List Ev} {r : Step} {w : Nat} (h : (readStep s pre r).ReadsFrom w) :
    w < pre.length := by
  cases r with
  | access c via ev a d =>
    rcases (h : (if ev.kind = .write then none else visibleUpdate s.durRegion pre ev.loc ev.part) = some w ∨
      (if ev.kind = .read ∨ ev.part = {} then none else visibleUpdate s.durRegion pre ev.loc) = some w) with
      h' | h'
    · by_cases hk : ev.kind = .write
      · rw [if_pos hk] at h'; cases h'
      · rw [if_neg hk] at h'; exact visibleUpdate_lt h'
    · by_cases hk : ev.kind = .read ∨ ev.part = {}
      · rw [if_pos hk] at h'; cases h'
      · rw [if_neg hk] at h'; exact visibleUpdate_lt h'
  | ctEq c a b d t =>
    rcases (h : visibleUpdate s.durRegion pre a.loc = some w ∨ visibleUpdate s.durRegion pre b.loc = some w) with
      h' | h'
    · exact visibleUpdate_lt h'
    · exact visibleUpdate_lt h'
  | crypto c key nonce p al d =>
    cases nonce with
    | none => cases (h : (none : Option Nat) = some w)
    | some n => exact visibleUpdate_lt (h : visibleUpdate s.durRegion pre n = some w)
  | _ => cases h

/-- An execution from the register-filled state is the same execution from the plain state:
    no instruction reads the filled register file. -/
theorem exec_of_withRegs {decl : Decl} {ctl : Ctx → Ctl} {hw : Hw} {s : State} {c : Ctx} {l : Ctl}
    {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step} {l' : Ctl}
    (h : Exec hw (s.withRegs decl ctl) c l d tl i r l') : Exec hw s c l d tl i r l' := by
  cases h <;> first
    | assumption
    | (constructor <;> assumption)

/-- The converse: an execution from the plain state is one from the register-filled state. -/
theorem exec_withRegs {decl : Decl} {ctl : Ctx → Ctl} {hw : Hw} {s : State} {c : Ctx} {l : Ctl}
    {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step} {l' : Ctl}
    (h : Exec hw s c l d tl i r l') : Exec hw (s.withRegs decl ctl) c l d tl i r l' := by
  cases h <;> first
    | assumption
    | (constructor <;> assumption)

end Gabbro.Core.AB
