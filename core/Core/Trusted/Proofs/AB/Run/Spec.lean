module

public import Core.Trusted.Proofs.AB.Run.Time
public import Core.Trusted.Proofs.AB.Sim.EmitT
public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Read.Held

/-
  A transient run of A is a transient run of B at the event of its transient step: every instruction it runs
  is an instruction B runs there, silent or emitting the same step, with agreeing controls but for labels,
  and the same touches of the timing cell. When the hardware confines speculation, an access of A reaches a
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
  cases i <;> simp only [touchAddr, TCtl.touchAddr, Ctl.addr] <;> rw [← hrel.cap, ← hrel.reg] <;> rfl

/-- What an instruction shows the timing state is the same seen from A's controls and B's agreeing ones. -/
theorem touchOf_rel {evs evs' : List Ev} {c : Ctx} {τ τ' : Nat} {l l' : Ctl} {t t' : TCtl}
    (h : CtlRel evs c τ l t) (h' : CtlRel evs' c τ' l' t') (ins : Instr) : touchOf l l' ins = t.touchOf t' ins := by
  show (⟨l.pc, l'.pc, touchAddr l ins, l.reg, l'.reg⟩ : Touch) = ⟨t.pc, t'.pc, t.touchAddr ins, t.reg, t'.reg⟩
  rw [touchAddr_rel h ins, h.pc, h'.pc, h.reg, h'.reg]

/-- The cell at `base` is past generation `g`, or in generation `g` and not live. -/
def Dead (base g : Nat) (s : State) : Prop :=
  ∃ cell, s.cells base = some cell ∧ g ≤ cell.gen ∧ (cell.gen = g → cell.state ≠ .live)

theorem apply_dead {base g : Nat} (s : State) (r : Step) (h : Dead base g s) : Dead base g (Step.apply s r) := by
  obtain ⟨cell, hc, hg, hl⟩ := h
  cases ht : touchesCells r with
  | false => exact ⟨cell, by rw [apply_cells_other s r ht]; exact hc, hg, hl⟩
  | true =>
    cases r with
    | alloc c b size label kind purpose dur layout exec =>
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
    | free c via dur =>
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
    | _ => cases ht

theorem dead_stays (s₀ : State) (run : Run) {base g a : Nat} (h0 : Dead base g (s₀.after (run.take a))) :
    ∀ k, a + k ≤ run.length → Dead base g (s₀.after (run.take (a + k))) := by
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk
    rw [← Nat.add_assoc, after_succ _ run (by omega)]
    exact apply_dead _ _ (ih (by omega))

/-- The step `r` ends the cell `(base, g)` in the reading. -/
theorem ends_step {dom : Ctx → Domain} {run : Run} {f base g : Nat} (h : (readX dom dR run).Ends f base g) :
    ∃ hf : f < run.length, ∃ c via, via.loc = base ∧ via.gen = g ∧
      ((∃ d, run[f] = .free c via d) ∨ run[f] = .quarantine c via ∨ run[f] = .revoke c via) := by
  rcases h with ⟨c, h, d, he, hb, hg⟩ | ⟨c, h, he, hb, hg⟩ | ⟨c, h, he, hb, hg⟩
  all_goals
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[f]? = _)
    refine ⟨hk, ?_⟩
    cases hr : run[f] with
    | free c' via d' =>
      rw [hr] at hstep
      cases hstep
      all_goals exact ⟨_, via, hb, hg, Or.inl ⟨_, rfl⟩⟩
    | quarantine c' via =>
      rw [hr] at hstep
      cases hstep
      all_goals exact ⟨_, via, hb, hg, Or.inr (Or.inl rfl)⟩
    | revoke c' via =>
      rw [hr] at hstep
      cases hstep
      all_goals exact ⟨_, via, hb, hg, Or.inr (Or.inr rfl)⟩
    | _ => rw [hr] at hstep; cases hstep

/-- A cell live in generation `g` at point `τ` of a memory-safe run did not end in that generation before. -/
theorem noEnds (dom : Ctx → Domain) (run : Run) (hms : MemorySafe (State.empty dom dR) run) {τ : Nat}
    (hτ : τ ≤ run.length) {base g : Nat} {cell : Cell}
    (hc : ((State.empty dom dR).after (run.take τ)).cells base = some cell) (hg : cell.gen = g)
    (hl : cell.state = .live) : ∀ f, f < τ → ¬ (readX dom dR run).Ends f base g := by
  intro f hf hend
  obtain ⟨hk, c, via, hb, hgv, hr⟩ := ends_step hend
  have hsafe := allSteps_at hms hk
  have hdead : Dead base g ((State.empty dom dR).after (run.take (f + 1))) := by
    rw [after_succ _ run hk]
    subst hb hgv
    rcases hr with ⟨d, hr⟩ | hr | hr <;> rw [hr] at hsafe ⊢
    · obtain ⟨⟨_, cell', hc', hl', hg'⟩, _⟩ := hsafe
      exact ⟨{ cell' with state := .freed }, by rw [apply_free_cells, if_pos rfl, hc']; try rfl,
        Nat.le_of_eq hg', fun _ h => by cases h⟩
    · obtain ⟨_, cell', hc', hl', hg'⟩ := hsafe
      exact ⟨{ cell' with state := .quarantined }, by rw [apply_quarantine_cells, if_pos rfl, hc']; try rfl,
        Nat.le_of_eq hg', fun _ h => by cases h⟩
    · obtain ⟨_, cell', hc', hl', hg'⟩ := hsafe
      exact ⟨{ cell' with state := .quarantined }, by rw [apply_revoke_cells, if_pos rfl, hc']; try rfl,
        Nat.le_of_eq hg', fun _ h => by cases h⟩
  have hd := dead_stays _ run hdead (τ - (f + 1)) (by omega)
  rw [show f + 1 + (τ - (f + 1)) = τ by omega, Dead, hc] at hd
  obtain ⟨cell', hc', _, hnl⟩ := hd
  cases hc'
  exact hnl hg hl

/-- An access A makes through a usable handle inside its cell reaches, in B, a cell the context may reach. -/
theorem mayReach_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {τ : Nat} (hτ : τ ≤ run.length) {c : Ctx} {via : Cap} {loc : Nat}
    (hu : Usable ((State.empty dom dR).after (run.take τ)) c via)
    (hb : ∃ cell, ((State.empty dom dR).after (run.take τ)).cells via.loc = some cell ∧ via.loc ≤ loc ∧
      loc < via.loc + cell.size) :
    (readX dom dR run).MayReach c τ (toHandle via) loc := by
  obtain ⟨hheld, cell, hcell, hlive, hgen⟩ := hu
  obtain ⟨cell', hcell', hlo, hhi⟩ := hb
  rw [hcell] at hcell'
  cases hcell'
  obtain ⟨a, c', o, k, p, du, ha, hev⟩ := cells_created dom run τ hτ via.loc cell hcell
  refine ⟨?_, ⟨a, c', cell.size, o, cell.label, k, p, du, cell.layout, ha, ?_, hlo, hhi⟩,
    noEnds dom run hR.guar.memorySafe hτ hcell hgen.symm hlive⟩
  · rw [heldList_read dom dom run c hτ]
    exact List.mem_map_of_mem hheld
  · show (readRun (State.empty dom dR) [] run)[a]? = _
    rw [hev]
    show some (Ev.alloc c' via.loc cell.size cell.gen o cell.label k p du cell.layout) =
      some (Ev.alloc c' via.loc cell.size via.gen o cell.label k p du cell.layout)
    rw [hgen]

/-- Every word written since the last start was written by an access of the run with no crash since. -/
theorem writes_since (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ∀ p ∈ ((State.empty dom dR).after (run.take n)).writesThisStart,
      ∃ j c via ev a d, j < n ∧ run[j]? = some (.access c via ev a d) ∧ ev.kind.writes = true ∧ ev.loc = p.1 ∧
        ev.value = p.2 ∧ ∀ m, j < m → m < n → run[m]? ≠ some .crash := by
  intro n
  induction n with
  | zero => intro _ p hp; cases hp
  | succ n ih =>
    intro hn p hp
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at hp
    have hget : run[n]? = some run[n] := List.getElem?_eq_getElem hnl
    have keep : ∀ j c via ev a d, j < n → run[j]? = some (.access c via ev a d) → ev.kind.writes = true →
        ev.loc = p.1 → ev.value = p.2 → (∀ m, j < m → m < n → run[m]? ≠ some .crash) → run[n] ≠ .crash →
        ∃ j c via ev a d, j < n + 1 ∧ run[j]? = some (.access c via ev a d) ∧ ev.kind.writes = true ∧
          ev.loc = p.1 ∧ ev.value = p.2 ∧ ∀ m, j < m → m < n + 1 → run[m]? ≠ some .crash := by
      intro j c via ev a d hj hrj hw hl hv hnc hncr
      refine ⟨j, c, via, ev, a, d, by omega, hrj, hw, hl, hv, fun m h1 h2 hm => ?_⟩
      rcases Nat.lt_or_ge m n with h | h
      · exact hnc m h1 h hm
      · have hmn : m = n := by omega
        subst hmn
        rw [hget] at hm
        exact hncr (Option.some.inj hm)
    revert hp
    generalize hr : run[n] = st
    intro hp
    rw [hr] at hget
    cases st with
    | access c via ev a d =>
      by_cases hw : ev.kind.writes = true
      · have hp' : p ∈ (ev.loc, ev.value) ::
            ((State.empty dom dR).after (run.take n)).writesThisStart := by
          have h' : (Step.apply ((State.empty dom dR).after (run.take n)) (.access c via ev a d)).writesThisStart =
              (ev.loc, ev.value) :: ((State.empty dom dR).after (run.take n)).writesThisStart := by
            show (if ev.kind.writes then _ else _) = _
            rw [if_pos hw]
          rw [h'] at hp
          exact hp
        rcases List.mem_cons.mp hp' with rfl | hp''
        · exact ⟨n, c, via, ev, a, d, Nat.lt_succ_self n, hget, hw, rfl, rfl, fun m h1 h2 => absurd h2 (by omega)⟩
        · obtain ⟨j, c', via', ev', a', d', hj, hrj, hw', hl, hv, hnc⟩ := ih (by omega) p hp''
          exact keep j c' via' ev' a' d' hj hrj hw' hl hv hnc (fun h => by rw [hr] at h; cases h)
      · have hp' : p ∈ ((State.empty dom dR).after (run.take n)).writesThisStart := by
          have h' : (Step.apply ((State.empty dom dR).after (run.take n)) (.access c via ev a d)).writesThisStart =
              ((State.empty dom dR).after (run.take n)).writesThisStart := by
            show (if ev.kind.writes then _ else _) = _
            rw [if_neg hw]
          rw [h'] at hp
          exact hp
        obtain ⟨j, c', via', ev', a', d', hj, hrj, hw', hl, hv, hnc⟩ := ih (by omega) p hp'
        exact keep j c' via' ev' a' d' hj hrj hw' hl hv hnc (fun h => by rw [hr] at h; cases h)
    | crash => cases hp
    | _ =>
      obtain ⟨j, c', via', ev', a', d', hj, hrj, hw', hl, hv, hnc⟩ := ih (by omega) p hp
      exact keep j c' via' ev' a' d' hj hrj hw' hl hv hnc (fun h => by rw [hr] at h; cases h)

/-- A transient run of context `c` of A at step `τ`, whose transient step is the event `e₀` of `c`, is a
    transient run of B there from an agreeing control. -/
theorem sim_transient {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c : Ctx} {τ : Nat} (hτl : τ < run.length) {e₀ : Ev}
    (he : (readRun (State.empty dom dR) [] run)[τ]? = some e₀) (hctx : e₀.ctx = c) (hhw : e₀.ofHw = false)
    (hst : ((State.empty dom dR).after (run.take τ)).started c = true) {tl : List (Ctx × Nat)}
    (htl : (readX dom dR run).timelineBefore τ = tl)
    (hF : ∀ k c' d, k < τ → (readX dom dR run).event k = some (.tick c' d) →
      (readX dom dR run).DomainAt c' k (tickDom dom dR run k)) :
    ∀ {n : Nat} {l : Ctl} {w w' : Nat}, Transient code hw ((State.empty dom dR).after (run.take τ)) c tl n l w w' →
      ∀ t, CtlRel (readRun (State.empty dom dR) [] run) c τ l t → TransientB (readX dom dR run) code hw c τ n t w w' := by
  intro n l w w' htr
  have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
  have hev := evsFrom_mine (c := c) hτs he hctx hhw
  have E := emitCtx_of hR hτl he hctx hhw hst
  induction htr with
  | stop => exact fun _ _ => TransientB.done
  | @stale n l w w' r k off order ty width v lb hins hsb hmem _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    obtain ⟨j, c', via, ev, a, d, hj, hrj, hwr, hloc, hval, hnc⟩ :=
      writes_since (dR := dR) dom run τ (Nat.le_of_lt hτl) _ hmem
    have hev := reading_at_step (s₀ := State.empty dom dR) hrj
    refine TransientB.stale (lb := lb) hins' hsb hj ⟨_, _, _, _, hev, hwr, ?_, hval⟩
      (fun m h1 h2 hm => hnc m h1 h2 ((crash_reading (dR := dR) (dom := dom)).mpr hm)) ?_
    · show ev.loc = _
      rw [hloc]
      show (l.cap k).loc + l.reg off = (t.cap k).base + t.reg off
      rw [hrel.reg, ← hrel.cap k]
      rfl
    · have hrel' := (hrel.set r v lb).next
      have h1 := ih _ hrel'
      rw [touchOf_rel hrel hrel' _] at h1
      exact h1
  | @step n l l' w w' d i r hins htrans hx hconf hclk _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some i := by rw [← hrel.pc]; exact hins
    cases r with
    | none =>
      obtain ⟨t', hs, hrel'⟩ := sim_silent hx hrel (takeFacts_of hR (Nat.le_of_lt hτl) hev)
        (heldList_read dom dom run c (Nat.le_of_lt hτl))
      refine TransientB.silent l'.lab hins' htrans hs ?_
      have h1 := ih _ hrel'.lab'
      rw [touchOf_rel hrel hrel' i] at h1
      exact h1
    | some st =>
      by_cases hstop : i = .stop
      · subst hstop
        cases hx
        refine TransientB.halt hins' ?_
        have h1 := ih t hrel
        rw [touchOf_rel hrel hrel .stop] at h1
        exact h1
      · obtain ⟨t', hem, hrel'⟩ := sim_emitT (fun _ => d) hx rfl hstop hrel E he hctx hhw htl
          (fun v hv hiso => hclk v (by rw [hv]) hiso) hF (elapsed_read dom run τ (Nat.le_of_lt hτl) _)
        refine TransientB.emit (fun _ => d) l'.lab hins' htrans hem (fun hsc h ev a d' heq => ?_) ?_
        · cases st with
          | access c' via ev' a' d'' =>
            have hms := hconf hsc _ rfl rfl
            have hc' : c' = c := (exec_ctx hx).1
            subst hc'
            cases heq
            obtain ⟨hu, cell, hcell, hlo, hhi, _⟩ := hms
            exact mayReach_of hR (Nat.le_of_lt hτl) hu ⟨cell, hcell, hlo, hhi⟩
          | _ => cases heq
        · have h1 := ih _ hrel'
          rw [touchOf_rel hrel hrel' i] at h1
          exact h1

end Gabbro.Core.AB
