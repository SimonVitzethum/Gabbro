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

variable {dR : Option (Nat × Nat)}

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

theorem cellBases_rel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t)
    (i : Instr) : cellBases l i = t.cellBases i := by
  cases i <;> simp only [cellBases, TCtl.cellBases, ← hrel.cap, hrel.reg] <;> rfl

/-- What an instruction shows the timing state is the same seen from A's controls and B's agreeing ones. -/
theorem touchOf_rel {evs evs' : List Ev} {c : Ctx} {τ τ' : Nat} {l l' : Ctl} {t t' : TCtl}
    (h : CtlRel evs c τ l t) (h' : CtlRel evs' c τ' l' t') (ins : Instr) : touchOf l l' ins = t.touchOf t' ins := by
  show (⟨l.pc, l'.pc, touchAddr l ins, l.reg, l'.reg, cellBases l ins, takenPayload l' ins⟩ : Touch) =
    ⟨t.pc, t'.pc, t.touchAddr ins, t.reg, t'.reg, t.cellBases ins, t'.takenPayload ins⟩
  rw [touchAddr_rel h ins, cellBases_rel h ins, takenPayload_rel h' ins, h.pc, h'.pc, h.reg, h'.reg]

/-- Agreeing controls show the same view to the hardware. -/
theorem view_rel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl}
    (h : CtlRel evs c τ l t) (ins : Instr) : ctlView l ins = t.view ins := by
  show (⟨l.pc, l.reg, touchAddr l ins, cellBases l ins⟩ : View) =
    ⟨t.pc, t.reg, t.touchAddr ins, t.cellBases ins⟩
  rw [touchAddr_rel h ins, cellBases_rel h ins, h.pc, h.reg]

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
theorem ends_step {dom : Ctx → Domain} {run : Run} {f base g : Nat} (h : (readX dom dR run).Ends f base g) :
    ∃ hf : f < run.length, ∃ c via, via.loc = base ∧ via.gen = g ∧
      ((∃ d shp, run[f] = .free c via d shp) ∨ (∃ shp, run[f] = .quarantine c via shp) ∨ (∃ shp, run[f] = .revoke c via shp)) := by
  rcases h with ⟨c, h, d, shp, he, hb, hg⟩ | ⟨c, h, shp, he, hb, hg⟩ | ⟨c, h, shp, he, hb, hg⟩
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
    (hl : cell.state = .live) : ∀ f, f < τ → ¬ (readX dom dR run).Ends f base g := by
  intro f hf hend
  obtain ⟨hk, c, via, hb, hgv, hr⟩ := ends_step hend
  have hsafe := allSteps_at hms hk
  have hdead : Dead base g ((State.empty dom dR).after (run.take (f + 1))) := by
    rw [after_succ _ run hk]
    subst hb hgv
    rcases hr with ⟨d, shp, hr⟩ | ⟨shp, hr⟩ | ⟨shp, hr⟩ <;> rw [hr] at hsafe ⊢
    · obtain ⟨⟨_, cell', hc', hl', hg'⟩, _⟩ := hsafe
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

/-- A step's reading writes what the step writes. -/
theorem stores_read {s : State} {pre : List Ev} {st : Step} : (readStep s pre st).stores = Step.stores (some st) := by
  cases st <;> rfl

/-- What a step's reading reads from lies among the events before it. -/
theorem readStep_from_lt {s : State} {pre : List Ev} {r : Step} {w : Nat} (h : (readStep s pre r).ReadsFrom w) :
    w < pre.length := by
  cases r with
  | access c via ev a d =>
    have h' : (if ev.kind = .write then none else visibleUpdate s.durRegion pre ev.loc) = some w := h
    split at h'
    · cases h'
    · exact visibleUpdate_lt h'
  | ctEq c a b d =>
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

/-- A transient run of context `c` of A at step `τ`, whose transient step is the event `e₀` of `c`, is a
    transient run of B there from an agreeing control. -/
theorem sim_transient {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c : Ctx} {τ : Nat} (hτl : τ < run.length) {e₀ : Ev}
    (he : (readRun (State.empty dom dR) [] run)[τ]? = some e₀) (hctx : e₀.ctx = c) (hhw : e₀.ofHw = false)
    (hst : ((State.empty dom dR).after (run.take τ)).started c = true) {tl : List (Ctx × Nat)}
    (htl : (readX dom dR run).timelineBefore τ = tl)
    (hF : ∀ k c' d _rd, k < τ → (readX dom dR run).event k = some (.tick c' d _rd) →
      (readX dom dR run).DomainAt c' k (tickDom dom dR run k))
    {ctlτ : Ctx → Ctl}
    (hfold : ∀ c', decl.outside c' = false → ∃ t' evs,
      CtrlFold (readX dom dR run) code hw c' (TCtl.init code c') evs t' ∧
      t'.reg = (ctlτ c').reg ∧ t'.lab = (ctlτ c').lab ∧
      (∀ p ∈ evs, p.1 < τ ∧ (readX dom dR run).event p.1 = some p.2 ∧
        ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, (readX dom dR run).event j = some e →
        ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs))
    (hfoldOut : ∀ c', decl.outside c' = true → ∃ t' evs,
      CtrlFold (readX dom dR run) code hw c' (TCtl.init code c') evs t' ∧
      t'.reg = (fun _ => 0) ∧ t'.lab = (fun _ => 0) ∧
      (∀ p ∈ evs, p.1 < τ ∧ (readX dom dR run).event p.1 = some p.2 ∧
        ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, (readX dom dR run).event j = some e →
        ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs)) :
    ∀ {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient code hw (((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ) c tl done fw n l w w' ds sc →
      ∀ t, CtlRel (readRun (State.empty dom dR) [] run) c τ l t → TransientB (readX dom dR run) code hw c τ done fw n t w w' ds sc := by
  intro done fw n l w w' ds sc htr
  have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
  have hev := evsFrom_mine (c := c) hτs he hctx hhw
  have E := emitCtx_of hR hτl he hctx hhw hst
  induction htr with
  | stop => exact fun _ _ => TransientB.done
  | @stale done fw n l w w' ds r k off order ty width v lb f c' a' sc i hins hsb hmem _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    change ((State.empty dom dR).after (run.take τ)).bypass[i]? = some (_, _, _, _) at hmem
    rw [bypass_read hR τ (Nat.le_of_lt hτl), List.getElem?_map] at hmem
    obtain ⟨⟨c'', l'', j, f'⟩, hp, hg⟩ := Option.map_eq_some_iff.mp hmem
    simp only [entryOf, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, hv, rfl⟩ := hg
    have hjτ : j < τ := bypassAt_lt _ τ _ (List.mem_of_getElem? hp)
    have hjl : j ≤ run.length := by omega
    obtain ⟨hvis, _⟩ := vis_run (dR := dR) dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) j hjl
    have huw : ∀ (l v i : Nat), (readRun (State.empty dom dR) [] (run.take j))[i]? ≠
        some (Ev.undWrite l v) := by
      intro l v i hi
      obtain ⟨hk, hread⟩ := reading_at hi
      have hmem : (run.take j)[i]'hk ∈ run := List.mem_of_mem_take (List.getElem_mem hk)
      cases hst : (run.take j)[i]'hk with
      | undWrite l'' v'' =>
        rw [hst] at hread hmem
        dsimp only [readStep] at hread
        injection hread with h1 h2
        subst h1
        subst h2
        exact not_mem_undWrite_of_memorySafe hR.guar.memorySafe l v hmem
      | _ =>
        rw [hst] at hread
        dsimp only [readStep] at hread
        cases hread
    have hrv := readValue_vis (dR := dR) (domB := dom) (evs := readRun (State.empty dom dR) [] run) hvis
      (fun k hk => (reading_get_prefix _ run hk hjl).symm) (readRun_take_length _ run hjl) huw l''
    rw [empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem)), ← upTo_readX (dR := dR) dom run hjl, hv] at hrv
    have hloc : l.addr k off = t.addr k off := by
      show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
      rw [hrel.reg, ← hrel.cap k]
      rfl
    have hsb' : (c'' = c ∧ l'' = t.addr k off ∧ hw.storeBypass = true ∧ (f' = true → hw.specBarrier = false)) ∨
        hw.bufferSampling = true := by
      rw [← hloc]
      exact hsb
    rw [congrArg (hw.dur (.load r k off order ty width) w) (view_rel hrel (.load r k off order ty width))]
    refine TransientB.stale (lb := lb) i hins' hsb' hp hrv ?_
    have hrel' := (hrel.set r v lb).next
    have h1 := ih _ hrel'
    rw [touchOf_rel hrel hrel' _, view_rel hrel (.load r k off order ty width)] at h1
    exact h1
  | @redirect done fw n l w w' ds sc pc' hfc _ ih =>
    intro t hrel
    refine TransientB.redirect pc' (fun h => ?_) (ih _ (hrel.jump pc'))
    rcases hfc h with ⟨r, tg, hins, htg⟩ | ⟨tg, hins, htg⟩
    · exact Or.inl ⟨r, tg, by rw [← hrel.pc]; exact hins, by rw [← hrel.pc]; exact htg⟩
    · exact Or.inr ⟨tg, by rw [← hrel.pc]; exact hins, by rw [← hrel.pc]; exact htg⟩
  | @forward done fw n l w w' ds r k off order ty width v lb a' sc i hins hfw haddr _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    have hloc : l.addr k off = t.addr k off := by
      show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
      rw [hrel.reg, ← hrel.cap k]
      rfl
    rw [congrArg (hw.dur (.load r k off order ty width) w) (view_rel hrel (.load r k off order ty width))]
    refine TransientB.forward (lb := lb) i hins' hfw (by rw [← hloc]; exact haddr) ?_
    have hrel' := (hrel.set r v lb).next
    have h1 := ih _ hrel'
    rw [touchOf_rel hrel hrel' _, view_rel hrel (.load r k off order ty width)] at h1
    exact h1
  | @pass done fw n l w w' ds i sc hins hkind _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some i := by rw [← hrel.pc]; exact hins
    rw [congrArg (hw.dur i w) (view_rel hrel i)]
    refine TransientB.pass hins' hkind ?_
    have hrel' := hrel.next
    have h1 := ih _ hrel'
    rw [touchOf_rel hrel hrel' i, view_rel hrel i] at h1
    exact h1
  | @squash done fw l w ch sc hnf =>
    intro t hrel
    refine TransientB.squash fun hB => hnf ?_
    cases ch with
    | step =>
      obtain ⟨ins, hins, htr, hp⟩ := hB
      exact ⟨ins, by rw [hrel.pc]; exact hins, htr, hp⟩
    | stale idx =>
      obtain ⟨r, k, off, order, ty, width, c', l', j, f, hins, hp, hg⟩ := hB
      have hloc : l.addr k off = t.addr k off := by
        show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
        rw [hrel.reg, ← hrel.cap k]
        rfl
      have hg' : (c' = c ∧ l' = l.addr k off ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨
          hw.bufferSampling = true := by
        rw [hloc]
        exact hg
      refine ⟨r, k, off, order, ty, width, c', l',
        ((State.empty dom dR).after (run.take j)).word l', f, by rw [hrel.pc]; exact hins, ?_, hg'⟩
      rw [bypass_read hR τ (Nat.le_of_lt hτl), List.getElem?_map, hp]
      rfl
    | redirect pc' =>
      intro hf
      rcases hB hf with ⟨r, tg, hins, htg⟩ | ⟨tg, hins, htg⟩
      · exact Or.inl ⟨r, tg, by rw [hrel.pc]; exact hins, by rw [hrel.pc]; exact htg⟩
      · exact Or.inr ⟨tg, by rw [hrel.pc]; exact hins, by rw [hrel.pc]; exact htg⟩
    | forward idx =>
      obtain ⟨r, k, off, order, ty, width, a', v, hins, hfw, haddr⟩ := hB
      have hloc : l.addr k off = t.addr k off := by
        show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
        rw [hrel.reg, ← hrel.cap k]
        rfl
      exact ⟨r, k, off, order, ty, width, a', v, by rw [hrel.pc]; exact hins, hfw, by rw [hloc]; exact haddr⟩
    | pass =>
      obtain ⟨ins, hins, hp⟩ := hB
      exact ⟨ins, by rw [hrel.pc]; exact hins, hp⟩
    | alloc base =>
      rcases hB with ⟨k, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hins⟩ | ⟨k, st, pages, label, purpose, hins⟩
      · exact Or.inl ⟨k, size, label, kind, purpose, layout, exec, by rw [hrel.pc]; exact hins⟩
      · exact Or.inr (Or.inl ⟨k, st, size, label, kind, purpose, layout, exec, by rw [hrel.pc]; exact hins⟩)
      · exact Or.inr (Or.inr ⟨k, st, pages, label, purpose, by rw [hrel.pc]; exact hins⟩)
    | current a =>
      obtain ⟨⟨r, k, off, order, ty, width, hins⟩, hs⟩ := hB
      exact ⟨⟨r, k, off, order, ty, width, by rw [hrel.pc]; exact hins⟩, hs⟩
    | regSample c' rr =>
      obtain ⟨⟨r, k, off, order, ty, width, hins⟩, hs⟩ := hB
      exact ⟨⟨r, k, off, order, ty, width, by rw [hrel.pc]; exact hins⟩, hs⟩
  | @current done fw n l w w' ds r k off order ty width lb sc a hins hsamp _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    have hτl' : τ ≤ run.length := Nat.le_of_lt hτl
    obtain ⟨hvis, _⟩ := vis_run (dR := dR) dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) τ hτl'
    have huw : ∀ (l v i : Nat), (readRun (State.empty dom dR) [] (run.take τ))[i]? ≠
        some (Ev.undWrite l v) := by
      intro l v i hi
      obtain ⟨hk, hread⟩ := reading_at hi
      have hmem : (run.take τ)[i]'hk ∈ run := List.mem_of_mem_take (List.getElem_mem hk)
      cases hst : (run.take τ)[i]'hk with
      | undWrite l'' v'' =>
        rw [hst] at hread hmem
        dsimp only [readStep] at hread
        injection hread with h1 h2
        subst h1
        subst h2
        exact not_mem_undWrite_of_memorySafe hR.guar.memorySafe l v hmem
      | _ =>
        rw [hst] at hread
        dsimp only [readStep] at hread
        cases hread
    have hrv := readValue_vis (dR := dR) (domB := dom) (evs := readRun (State.empty dom dR) [] run) hvis
      (fun kk hk => (reading_get_prefix _ run hk hτl').symm) (readRun_take_length _ run hτl') huw a
    rw [empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem)), ← upTo_readX (dR := dR) dom run hτl'] at hrv
    rw [congrArg (hw.dur (.load r k off order ty width) w) (view_rel hrel (.load r k off order ty width))]
    refine TransientB.current (lb := lb) a hins' hsamp hrv ?_
    have hrel' := (hrel.set r (((State.empty dom dR).after (run.take τ)).word a) lb).next
    have h1 := ih _ hrel'
    rw [touchOf_rel hrel hrel' _, view_rel hrel (.load r k off order ty width)] at h1
    exact h1
  | @regSample done fw n l w w' ds r k off order ty width v lb sc c' rr hins hsamp hv hlb _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    rw [congrArg (hw.dur (.load r k off order ty width) w) (view_rel hrel (.load r k off order ty width))]
    by_cases hout : decl.outside c' = false
    · obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold c' hout
      simp only [hout] at hv hlb
      refine TransientB.regSample (v := v) (lb := lb) c' rr hins' hsamp
        ⟨TCtl.init code c', t', evs, Or.inr rfl, hfold', ?_, ?_, hmem', hcomp'⟩ ?_
      · exact hv.trans (congrFun hreg' rr).symm
      · exact hlb.trans (congrFun hlab' rr).symm
      · have hrel' := (hrel.set r v lb).next
        have h1 := ih _ hrel'
        rw [touchOf_rel hrel hrel' _, view_rel hrel (.load r k off order ty width)] at h1
        exact h1
    · have hout' : decl.outside c' = true := by
        cases h : decl.outside c' with
        | false => exact absurd h hout
        | true => rfl
      obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfoldOut c' hout'
      have hv0 : v = 0 := by
        have h1 : v = ((((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ).regOf c' rr).1 := hv
        simp only [State.withRegs, hout'] at h1
        exact h1
      have hlb0 : lb = 0 := by
        have h2 : lb = ((((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ).regOf c' rr).2 := hlb
        simp only [State.withRegs, hout'] at h2
        exact h2
      refine TransientB.regSample (v := v) (lb := lb) c' rr hins' hsamp
        ⟨TCtl.init code c', t', evs, Or.inr rfl, hfold', ?_, ?_, hmem', hcomp'⟩ ?_
      · rw [hv0, congrFun hreg' rr]
      · rw [hlb0, congrFun hlab' rr]
      · have hrel' := (hrel.set r v lb).next
        have h1 := ih _ hrel'
        rw [touchOf_rel hrel hrel' _, view_rel hrel (.load r k off order ty width)] at h1
        exact h1
  | @alloc done fw n l w w' ds k size label kind purpose layout exec sc base hins _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.alloc k size label kind purpose layout exec) := by
      rw [← hrel.pc]; exact hins
    rw [congrArg (hw.dur (.alloc k size label kind purpose layout exec) w) (view_rel hrel (.alloc k size label kind purpose layout exec))]
    refine TransientB.alloc base hins' ?_
    have hrel' := hrel.withCap k ⟨base, 0, true⟩
    have h1 := ih _ hrel'
    rw [touchOf_rel hrel hrel' _, view_rel hrel (.alloc k size label kind purpose layout exec)] at h1
    exact h1
  | @allocS done fw n l w w' ds k st size label kind purpose layout exec sc base hins _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.allocS k st size label kind purpose layout exec) := by
      rw [← hrel.pc]; exact hins
    rw [congrArg (hw.dur (.allocS k st size label kind purpose layout exec) w) (view_rel hrel (.allocS k st size label kind purpose layout exec))]
    refine TransientB.allocS base hins' ?_
    have hrel' := (hrel.withCap k ⟨base, 0, true⟩).set st 1 0
    have h1 := ih _ hrel'
    rw [touchOf_rel hrel hrel' _, view_rel hrel (.allocS k st size label kind purpose layout exec)] at h1
    exact h1
  | @allocP done fw n l w w' ds k st pages label purpose sc base hins _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.allocP k st pages label purpose) := by
      rw [← hrel.pc]; exact hins
    rw [congrArg (hw.dur (.allocP k st pages label purpose) w) (view_rel hrel (.allocP k st pages label purpose))]
    refine TransientB.allocP base hins' ?_
    have hrel' := (hrel.withCap k ⟨base, 0, true⟩).set st 1 0
    have h1 := ih _ hrel'
    rw [touchOf_rel hrel hrel' _, view_rel hrel (.allocP k st pages label purpose)] at h1
    exact h1
  | @step done fw n l l' w w' ds i r sc hins htrans hpass hnc hx _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some i := by rw [← hrel.pc]; exact hins
    rw [congrArg (hw.dur i w) (view_rel hrel i)]
    cases r with
    | none =>
      obtain ⟨t', hs, hrel'⟩ := sim_silent hx hrel (takeFacts_of hR (Nat.le_of_lt hτl) hev rfl)
        (heldList_read dom dom run c (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hτl)) (shapeLab_after_take (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (Nat.le_of_lt hτl))
      refine TransientB.silent l'.lab hins' htrans hpass hs ?_
      have h1 := ih _ hrel'.lab'
      rw [touchOf_rel hrel hrel' i, view_rel hrel i] at h1
      exact h1
    | some st =>
      by_cases hstop : i = .stop
      · subst hstop
        cases hx
        refine TransientB.halt hins' ?_
        have h1 := ih t.cleared hrel.cleared
        rw [touchOf_rel hrel hrel.cleared .stop, view_rel hrel .stop] at h1
        exact h1
      · obtain ⟨t', e, hem, hsteq, hreads, hvisE, hrel'⟩ := sim_emitT (fun ins' => hw.dur ins' w (t.view ins')) (exec_of_withRegs hx)
          (congrArg (hw.dur i w) (view_rel hrel i)) hstop hrel E he hctx hhw htl
          hF (elapsed_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (Nat.le_of_lt hτl) _)
        have hvis : (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ))
            st).RfVisible (readX dom dR run).durRegion ((readX dom dR run).upTo τ) := by
          have := rfVisible_readStep ((State.empty dom dR).after (run.take τ))
            (readRun (State.empty dom dR) [] (run.take τ)) st
          rw [empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))] at this
          rw [upTo_readX dom run (Nat.le_of_lt hτl)]
          exact this
        refine TransientB.emit l'.lab hins' htrans hpass hnc hem
          (fun w hw => by have hl := readStep_from_lt ((hreads w).mp hw); rw [E.hlen] at hl; exact hl)
          ((hvisE _ _).mpr hvis) ?_
        · have h1 := ih _ hrel'
          have hsteq0 : e.stores = (readStep ((State.empty dom dR).after (run.take τ))
              (readRun (State.empty dom dR) [] (run.take τ)) st).stores := hsteq
          rw [touchOf_rel hrel hrel' i, view_rel hrel i, ← stores_read (s := (State.empty dom dR).after (run.take τ))
            (pre := readRun (State.empty dom dR) [] (run.take τ)), ← hsteq0] at h1
          exact h1
  | @clock done fw n l w w' ds cr v sc hins htrans hpass hv _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.clock cr) := by rw [← hrel.pc]; exact hins
    rw [congrArg (hw.dur (.clock cr) w) (view_rel hrel (.clock cr))]
    refine TransientB.clock (v := v) ((l.set cr v 0).next.lab) hins' htrans hpass ?_ ?_
    · refine ⟨((State.empty dom dR).after (run.take τ)).dom c, E.dom,
        fun hiso => by rw [htl]; exact hv.2 hiso,
        fun hiso => ⟨tickDom dom dR run, hF, by
          rw [elapsed_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (Nat.le_of_lt hτl) _]; exact hv.1 hiso⟩⟩
    · have h1 := ih _ ((hrel.set cr v 0).next.lab')
      rw [touchOf_rel hrel ((hrel.set cr v 0).next.lab') (.clock cr),
        view_rel hrel (.clock cr)] at h1
      exact h1

end Gabbro.Core.AB
