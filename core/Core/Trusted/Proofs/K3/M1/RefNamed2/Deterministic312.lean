module

public import Core.Trusted.Proofs.K3.M1.RefNamed2.Deterministic312Inv
public import Core.Trusted.Proofs.K3.A.StepsA
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The masked-faults refuter over A (NV:312): the deterministic program of NV:286 with a
  fault writing `9` between store and load. Its filtered course sends `9`, but every
  fault-free run sends the stored `1`, so no fault-free match exists.
-/

/-- Reading a run keeps the events already read. -/
theorem readRun_subset_acc : ∀ {s : State} {acc : List Ev} {rs : Run},
    acc ⊆ AB.readRun s acc rs := by
  intro s acc rs
  induction rs generalizing s acc with
  | nil => simp only [AB.readRun, List.Subset.refl]
  | cons r rs ih =>
    show acc ⊆ AB.readRun (r.apply s) (acc ++ [AB.readStep s acc r]) rs
    exact List.Subset.trans (List.subset_append_left acc _) ih

/-- A fault step in a run is read as a fault event. -/
theorem fault_mem_readRun {s : State} {acc : List Ev} {rs : Run} {l v : Nat}
    (h : Step.fault l v ∈ rs) : Ev.fault l v ∈ AB.readRun s acc rs := by
  induction rs generalizing s acc with
  | nil => cases h
  | cons a rs ih =>
    have hread : AB.readRun s acc (a :: rs) =
        AB.readRun (a.apply s) (acc ++ [AB.readStep s acc a]) rs := rfl
    rw [hread]
    rcases List.mem_cons.mp h with rfl | htail
    · have hstep : AB.readStep s acc (.fault l v) = Ev.fault l v := rfl
      have hmem : Ev.fault l v ∈ acc ++ [AB.readStep s acc (.fault l v)] := by
        rw [hstep]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      exact readRun_subset_acc hmem
    · exact ih htail

/-- A send event read off a run comes from a send step or was already read. -/
theorem send_mem_readRun {s : State} {acc : List Ev} {rs : Run} {c : Ctx} {m : Message}
    {ch : Nat} {rel : Bool} {a : Option Nat}
    (h : Ev.send c m ch rel a ∈ AB.readRun s acc rs) :
    Ev.send c m ch rel a ∈ acc ∨
      ∃ m' auth, AB.toMessage m' = m ∧ Step.send c m' ch rel auth ∈ rs := by
  induction rs generalizing s acc with
  | nil =>
    simp only [AB.readRun] at h
    exact Or.inl h
  | cons r rs ih =>
    have hread : AB.readRun s acc (r :: rs) =
        AB.readRun (r.apply s) (acc ++ [AB.readStep s acc r]) rs := rfl
    rw [hread] at h
    rcases ih h with hacc | ⟨m', auth, hm, hstep⟩
    · simp only [List.mem_append, List.mem_singleton] at hacc
      rcases hacc with hacc | hacc
      · exact Or.inl hacc
      · cases r <;> simp only [AB.readStep, Ev.send.injEq, Option.some.injEq,
          reduceCtorEq] at hacc
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hacc
        exact Or.inr ⟨_, _, rfl, List.mem_cons_self⟩
    · exact Or.inr ⟨m', auth, hm, List.mem_cons_of_mem _ hstep⟩

/-- A send step in an emitted run comes from an acting send or an environment send. -/
theorem send_emitted {esY : List (Option CEv)} {c : Ctx} {m : Msg} {ch : Nat} {rel : Bool}
    {auth : Option Msg}
    (h : Step.send c m ch rel auth ∈ emitted CEv.emit esY) :
    (∃ c' v d cell w rd, (some (.act c' (some (.send c m ch rel auth)) v d cell w rd)) ∈ esY) ∨
      (some (.env (.send c m ch rel auth))) ∈ esY := by
  simp only [emitted, List.mem_flatMap] at h
  obtain ⟨label, hlabel, hmem⟩ := h
  cases label with
  | none => simp only [CEv.emit, List.not_mem_nil] at hmem
  | some ev =>
    cases ev with
    | act c' r v d cell w rd =>
      simp only [CEv.emit, List.mem_append, Option.mem_toList, List.mem_cons,
        List.not_mem_nil] at hmem
      rcases hmem with h1 | h1 | h1 | h1
      · subst h1
        exact Or.inl ⟨c', v, d, cell, w, rd, hlabel⟩
      · cases h1
      · cases h1
      · cases h1
    | env r =>
      simp only [CEv.emit, List.mem_singleton, Option.some.injEq] at hmem
      subst hmem
      exact Or.inr hlabel
    | spec c' pc n cell w sc ds =>
      simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
    | noise cell w =>
      simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
    | glitch c' pc r' v' cap =>
      simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem

/-- A reached-by path is a trace with the same labels. -/
theorem reachesBy_trace {step : CSys → Option CEv → CSys → Prop} :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, ReachesBy step s es u →
      ∃ tr, Trace step s tr ∧ tr.map Prod.fst = es := by
  intro s es u hr
  induction hr with
  | refl s => exact ⟨[], Trace.nil s, rfl⟩
  | cons e hstep _ ih =>
    obtain ⟨tr, htr, hmap⟩ := ih
    refine ⟨(e, _) :: tr, Trace.cons hstep htr, ?_⟩
    simp only [List.map_cons, hmap]

/-- The thread of a context in a listed execution, untimed. -/
theorem threadIs_ofList_exists {evs : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} (c : Ctx) :
    ∃ es, (Execution.ofList evs dom dur).ThreadIs Ev.untimed c es := by
  classical
  refine ⟨((List.range evs.length).filter
    (fun i => (evs[i]?).elim false (fun e => e.ctx == c && !e.ofHw && !e.timing))).filterMap
      (fun i => (evs[i]?).map Ev.untimed), ?_⟩
  have hmem : ∀ i ∈ (List.range evs.length).filter
      (fun i => (evs[i]?).elim false (fun e => e.ctx == c && !e.ofHw && !e.timing)),
      ∃ e, evs[i]? = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
    intro i hi
    simp only [List.mem_filter, List.mem_range] at hi
    obtain ⟨-, hpi⟩ := hi
    cases hhi : evs[i]? with
    | none => simp only [hhi, Option.elim_none, Bool.false_eq_true] at hpi
    | some e =>
      simp only [hhi, Option.elim_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
        at hpi
      exact ⟨e, rfl, hpi.1.1, hpi.1.2, hpi.2⟩
  have hkey : ∀ l : List Nat, (∀ i ∈ l, (evs[i]?).isSome) →
      l.map (fun i => (evs[i]?).map Ev.untimed) =
        (l.filterMap (fun i => (evs[i]?).map Ev.untimed)).map some := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := hl a List.mem_cons_self
      have hl' : ∀ i ∈ l, (evs[i]?).isSome :=
        fun i hi => hl i (List.mem_cons_of_mem _ hi)
      cases hha : evs[a]? with
      | none => simp only [hha, Option.isSome_none, Bool.false_eq_true] at ha
      | some e =>
        simp only [List.map_cons, List.filterMap_cons, hha, Option.map_some,
          List.cons_append, List.nil_append, List.map_cons, ih hl']
  refine ⟨(List.range evs.length).filter
    (fun i => (evs[i]?).elim false (fun e => e.ctx == c && !e.ofHw && !e.timing)), ?_, ?_, ?_⟩
  · have hsorted : ((List.range evs.length).filter
        (fun i => (evs[i]?).elim false
          (fun e => e.ctx == c && !e.ofHw && !e.timing))).Pairwise (· < ·) :=
      (List.pairwise_lt_range).filter _
    refine hsorted.imp_of_mem (fun {a b} ha hb hab => ?_)
    obtain ⟨ea, hea, hca, hoa, _⟩ := hmem a ha
    obtain ⟨eb, heb, hcb, hob, _⟩ := hmem b hb
    exact ⟨hab, ea, eb, hea, heb, by rw [hca, hcb], hoa, hob⟩
  · intro i
    constructor
    · intro hi
      exact hmem i hi
    · rintro ⟨e, he, hctx, hof, htim⟩
      simp only [List.mem_filter, List.mem_range]
      refine ⟨(List.getElem?_eq_some_iff.mp he).1, ?_⟩
      have he' : evs[i]? = some e := he
      rw [he']
      simp only [Option.elim_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', hctx,
        hof, htim, true_and, and_true]
  · exact hkey _ (fun i hi => by
      obtain ⟨e, he, -, -, -⟩ := hmem i hi
      rw [he]
      exact Option.isSome_some)

/-- The execution of the fault trace. -/
noncomputable def r286X312 {M : CodeModel} : Execution :=
  Execution.ofList r286EvsX (M.initDom r286) (durableOfText r286)

/-- The course of context `0` in the fault trace, untimed and before any detection. -/
def r286EsBD : List Ev :=
  [.tick 0 0 false,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 0, .tick 0 0 false,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 9, none, 8, 0, 0⟩ none 0, .tick 0 0 false,
    .send 0 ⟨1, 0, 9⟩ 0 false none, .tick 0 0 false, .endCtx 0, .tick 0 0 false]

/-- The invariant and the step at index `k` of a fault-free trace. -/
theorem inv312_trace_step {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) (hcrash : h.crashes = false) :
    ∀ {u0 : CSys} {tr : List (Option CEv × CSys)},
      Inv312 u0 → Trace (M.step r286 h) u0 tr →
      (∀ p ∈ tr, ∀ l v, p.1 ≠ some (.env (.fault l v))) → ∀ k e v, tr[k]? = some (e, v) →
        M.step r286 h (preState u0 tr k) e v ∧ Inv312 (preState u0 tr k) ∧ Inv312 v := by
  intro u0 tr hu0 htr
  induction htr with
  | nil s =>
    intro _ k e v hk
    simp only [List.getElem?_nil] at hk
    cases hk
  | cons hstep _ ih =>
    rename_i s0 v0 e0 tr' htr'
    intro hexcl k e v hk
    have hv0 : Inv312 v0 := inv312_step hE hcpu hcrash hu0
      (fun l v => hexcl (e0, v0) List.mem_cons_self l v) hstep
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨hstep, hu0, hv0⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hk
      have hpre : preState s0 ((e0, v0) :: tr') (j + 1) = preState v0 tr' j :=
        preState_cons_succ s0 e0 v0 tr' j
      obtain ⟨hstep', hpreInv, hv⟩ := ih hv0
        (fun p hp l v => hexcl p (List.mem_cons_of_mem _ hp) l v) j e v hk
      rw [hpre]
      exact ⟨hstep', hpreInv, hv⟩


/-- The step of a constant execution is silent. -/
theorem exec_const_step {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {q n : Nat} {step : Option Step} {l' : Ctl}
    (hexec : Exec hw s c l d tl (.const q n) step l') : step = none := by
  cases hexec
  rfl

/-- The step of a store execution is an access. -/
theorem exec_store_step {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {k off v ty width : Nat} {o : Order} {a : Option Reg}
    {step : Option Step} {l' : Ctl}
    (hexec : Exec hw s c l d tl (.store k off v o ty width a) step l') :
    ∃ c' via ev au du, step = some (.access c' via ev au du) := by
  cases hexec
  exact ⟨_, _, _, _, _, rfl⟩

/-- The step of a load execution is an access. -/
theorem exec_load_step {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {r k off ty width : Nat} {o : Order}
    {step : Option Step} {l' : Ctl}
    (hexec : Exec hw s c l d tl (.load r k off o ty width) step l') :
    ∃ c' via ev au du, step = some (.access c' via ev au du) := by
  cases hexec
  exact ⟨_, _, _, _, _, rfl⟩

/-- The step of a stop execution ends the context. -/
theorem exec_stop_step {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {step : Option Step} {l' : Ctl}
    (hexec : Exec hw s c l d tl .stop step l') : step = some (.endCtx c) := by
  cases hexec
  rfl

/-- The payload of a send execution is the payload register of its control. -/
theorem exec_send_payload {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {q p lab ch : Nat} {m : Msg} {a : Option Msg} {l' : Ctl}
    (hexec : Exec hw s c l d tl (.send q p lab ch false none) (some (.send c m ch false a)) l') :
    m.payload = l.reg p := by
  cases hexec
  rfl

/-- NV:312: a refused well-formed text breaking masked faults over A. -/
theorem k3m1_nv312 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r286 = false) :
    ∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      (M.decl p).faults = some (k, pt) ∧
      ¬ FaultsMasked (M.execsA p h) (M.decl p).outside k pt := by
  obtain ⟨h0, hplat, -, hcpu, hcrashes0, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  set h : Hw := { h0 with faults := true } with hhdef
  have hplat' : h.PlatformOk :=
    platformOk_with hplat true h0.cpuFaults h0.crashes h0.mca h0.blindHost h0.confined
  have hfaults : h.faults = true := rfl
  have hdurEq' : h.dur = fun _ _ _ => 1 := hdurEq
  have htouchEq' : h.touch = fun _ _ _ => 0 := htouchEq
  have htcellEq' : h.timingCell = fun _ => 0 := htcellEq
  have hcpu' : h.cpuFaults = false := hcpu
  have hcrash' : h.crashes = false := hcrashes0
  have hrows : M.rowsHold r286 h := by
    refine ⟨?_, hplat', ?_⟩
    · intro i hi
      rw [r286_rowsOf hE] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      exact hcpu'
    · have hos : osOfText r286 = 0 := by
        show osOfText (printTextOf r286D r286S) = 0
        rw [osOfText_printTextOf r286_declPrintable r286_textOk r286_ne]
        simp only [r286D, List.foldl_cons, List.foldl_nil]
      have hblind : h.blindHost = false := hblindH
      rw [hblind, hos]
      rfl
  have hf286 : (M.decl r286).faults = some (1, none) := by
    show (Decl.ofText (printTextOf r286D r286S)).faults = some (1, none)
    rw [decl_faults_printTextOf r286_declPrintable r286_textOk r286_ne]
    simp only [r286D, List.foldl_cons, List.foldl_nil]
  refine ⟨r286, h, 1, none, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r286_wellFormed, hrows, hf286, ?_⟩
  intro hFM
  have hreachX : ReachesBy (M.step r286 h) (M.init r286) (r286LabelsX (M := M)) (r286XStop (M := M)) :=
    ReachesBy.cons _ (r286_step_const hE hdurEq' htouchEq' htcellEq')
      (ReachesBy.cons _ (r286_step_store hE hdurEq' htouchEq' htcellEq')
        (ReachesBy.cons _ (r286_step_fault hE hfaults)
          (ReachesBy.cons _ (r286_step_loadX hE hdurEq' htouchEq' htcellEq')
            (ReachesBy.cons _ (r286_step_sendX hE hdurEq' htouchEq' htcellEq')
              (ReachesBy.cons _ (r286_step_stop hE hdurEq' htouchEq' htcellEq')
                (ReachesBy.refl _))))))
  have hx : M.execsA r286 h (r286X312 (M := M)) := by
    refine ⟨r286LabelsX (M := M), r286XStop (M := M), hreachX, ?_⟩
    simp only [r286X312, r286_evsX hE]
  have hxFaults : (r286X312 (M := M)).FaultsAtMost 1 := by
    refine ⟨[0], by simp, ?_⟩
    intro i l v hi
    have hm : Ev.fault l v ∈ r286EvsX := List.mem_of_getElem? hi
    simp only [r286EvsX, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Ev.fault.injEq] at hm
    have hl : l = 0 := hm.1
    subst hl
    exact List.mem_singleton_self 0
  have hdetX : ∀ i, (r286X312 (M := M)).detects none i = false := fun i => rfl
  have hxBD : (r286X312 (M := M)).BeforeDetection Ev.untimed 0 none r286EsBD := by
    have hev : ∀ i, (r286X312 (M := M)).event i = r286EvsX[i]? := fun i => rfl
    refine ⟨[0, 2, 3, 6, 7, 9, 10, 12, 13], ?_, ?_, ?_⟩
    · have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → r286EvsX[a]? = some ea →
          r286EvsX[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
          (r286X312 (M := M)).po a b :=
        fun {a b ea eb} h1 h2 h3 h4 h5 h6 => ⟨h1, ea, eb, h2, h3, h4, h5, h6⟩
      apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
      · apply List.Pairwise.cons
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact hpo (by omega) rfl rfl rfl rfl rfl
        · apply List.Pairwise.cons
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hpo (by omega) rfl rfl rfl rfl rfl
            · exact hpo (by omega) rfl rfl rfl rfl rfl
            · exact hpo (by omega) rfl rfl rfl rfl rfl
            · exact hpo (by omega) rfl rfl rfl rfl rfl
            · exact hpo (by omega) rfl rfl rfl rfl rfl
            · exact hpo (by omega) rfl rfl rfl rfl rfl
          · apply List.Pairwise.cons
            · intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl
              · exact hpo (by omega) rfl rfl rfl rfl rfl
              · exact hpo (by omega) rfl rfl rfl rfl rfl
              · exact hpo (by omega) rfl rfl rfl rfl rfl
              · exact hpo (by omega) rfl rfl rfl rfl rfl
              · exact hpo (by omega) rfl rfl rfl rfl rfl
            · apply List.Pairwise.cons
              · intro p hp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · exact hpo (by omega) rfl rfl rfl rfl rfl
                · exact hpo (by omega) rfl rfl rfl rfl rfl
                · exact hpo (by omega) rfl rfl rfl rfl rfl
                · exact hpo (by omega) rfl rfl rfl rfl rfl
              · apply List.Pairwise.cons
                · intro p hp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl
                  · exact hpo (by omega) rfl rfl rfl rfl rfl
                  · exact hpo (by omega) rfl rfl rfl rfl rfl
                  · exact hpo (by omega) rfl rfl rfl rfl rfl
                · apply List.Pairwise.cons
                  · intro p hp
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl
                    · exact hpo (by omega) rfl rfl rfl rfl rfl
                    · exact hpo (by omega) rfl rfl rfl rfl rfl
                  · apply List.Pairwise.cons
                    · intro p hp
                      simp only [List.mem_singleton] at hp
                      subst hp
                      exact hpo (by omega) (ea := Ev.endCtx 0) (eb := Ev.tick 0 1 false)
                        rfl rfl rfl rfl rfl
                    · exact List.Pairwise.cons (fun p hp => absurd hp List.not_mem_nil)
                        List.Pairwise.nil
    · intro i
      by_cases hi : i < 15
      · interval_cases i <;> constructor <;> intro h <;>
          first
            | exact ⟨_, rfl, rfl, rfl, rfl⟩
            | exact absurd h (by decide)
            | decide
            | (obtain ⟨e, he, -, hof, htim⟩ := h
               simp only [hev, r286EvsX, List.getElem?_cons_succ, List.getElem?_cons_zero] at he
               simp only [Option.some.injEq] at he
               subst he
               simp only [Ev.ofHw, Ev.timing, Bool.true_eq_false, Bool.false_eq_true] at hof htim)
      · constructor
        · intro h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact absurd hi (by omega)
        · rintro ⟨e, he, -, -, -⟩
          have hi2 : i < 15 := (List.getElem?_eq_some_iff.mp he).1
          exact absurd hi2 hi
    · simp only [hdetX, Bool.not_false, List.takeWhile_cons, hev, r286EvsX, r286EsBD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Ev.untimed,
        List.map_cons, List.map_nil, List.takeWhile_nil, ↓reduceIte, Bool.false_eq_true]
  have hfilX : r286EsBD.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite ||
      e.isEffect) =
      [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 0,
        .send 0 ⟨1, 0, 9⟩ 0 false none, .endCtx 0] := by
    simp only [r286EsBD, List.filter_cons, List.filter_nil, Ev.isSend, Ev.isRecv,
      Ev.isAccessWrite, Ev.isEffect, AccessKind.writes, Bool.or_false, Bool.false_or,
      ↓reduceIte, Bool.false_eq_true]
  obtain ⟨y, hy, hyfree, -, hcomp⟩ := hFM.2 _ hx hxFaults
  obtain ⟨esY, uY, hreachY, hyEq⟩ := hy
  subst hyEq
  obtain ⟨es', hthY⟩ := threadIs_ofList_exists (evs :=
    AB.readRun (M.start r286) [] (emitted CEv.emit esY)) (dom := M.initDom r286)
    (dur := durableOfText r286) 0
  have heqfil := (hcomp 0 r286EsBD es' hxBD hthY).2
    (fun i e hi _ => by rw [hdetX i] at hi; cases hi)
  have hsendmem : Ev.send 0 ⟨1, 0, 9⟩ 0 false none ∈ es'.filter
      (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect) := by
    rw [← heqfil, hfilX]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hsendes' : Ev.send 0 ⟨1, 0, 9⟩ 0 false none ∈ es' :=
    (List.mem_filter.mp hsendmem).1
  obtain ⟨isY, -, hiffY, hmapY⟩ := hthY
  have hsomesend : some (Ev.send 0 ⟨1, 0, 9⟩ 0 false none) ∈
      isY.map (fun i => ((Execution.ofList
        (AB.readRun (M.start r286) [] (emitted CEv.emit esY)) (M.initDom r286)
        (durableOfText r286)).event i).map Ev.untimed) := by
    rw [hmapY]
    exact List.mem_map.mpr ⟨Ev.send 0 ⟨1, 0, 9⟩ 0 false none, hsendes', rfl⟩
  obtain ⟨i0, -, hi0ev⟩ := List.mem_map.mp hsomesend
  have hevi0 : ∃ e, (Execution.ofList (AB.readRun (M.start r286) [] (emitted CEv.emit esY))
      (M.initDom r286) (durableOfText r286)).event i0 = some e ∧
      e.untimed = Ev.send 0 ⟨1, 0, 9⟩ 0 false none := by
    cases h0 : (Execution.ofList (AB.readRun (M.start r286) [] (emitted CEv.emit esY))
        (M.initDom r286) (durableOfText r286)).event i0 with
    | none => simp only [h0, Option.map_none, reduceCtorEq] at hi0ev
    | some e =>
      refine ⟨e, rfl, ?_⟩
      simp only [h0, Option.map_some, Option.some.injEq] at hi0ev
      exact hi0ev
  have hsendstep : ∃ m' auth, AB.toMessage m' = ⟨1, 0, 9⟩ ∧
      Step.send 0 m' 0 false auth ∈ emitted CEv.emit esY := by
    obtain ⟨e0, hev0, huntu0⟩ := hevi0
    have hmemE : e0 ∈ AB.readRun (M.start r286) [] (emitted CEv.emit esY) :=
      List.mem_of_getElem? hev0
    cases e0 <;> simp only [Ev.untimed, Ev.send.injEq, reduceCtorEq] at huntu0
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := huntu0
    rcases send_mem_readRun hmemE with hacc | hstep
    · cases hacc
    · obtain ⟨m', auth, hm, hstep⟩ := hstep
      exact ⟨m', auth, hm, hstep⟩
  obtain ⟨m', auth, hm', hstepmem⟩ := hsendstep
  have hpayload9 : m'.payload = 9 := by
    have h2 := congrArg Message.payload hm'
    simp only [AB.toMessage] at h2
    exact h2
  obtain ⟨trY, htrY, hmapY⟩ := reachesBy_trace hreachY
  have htraceY : Trace (M.step r286 h) (M.init r286) trY := htrY
  have hNoFaultY : ∀ p ∈ trY, ∀ l v, p.1 ≠ some (.env (.fault l v)) := by
    intro p hp l v hp1
    have hp1mem : p.1 ∈ esY := by
      rw [← hmapY]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hstepmem : Step.fault l v ∈ emitted CEv.emit esY := by
      simp only [emitted, List.mem_flatMap]
      exact ⟨p.1, hp1mem, by rw [hp1]; simp only [CEv.emit, List.mem_singleton]⟩
    have hmem : Ev.fault l v ∈ AB.readRun (M.start r286) [] (emitted CEv.emit esY) :=
      fault_mem_readRun hstepmem
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
    exact hyfree j l v hj
  rcases send_emitted hstepmem with ⟨c', v, d, cell, w, rd, hlabel⟩ | hlabel
  · have hlabeltr : (some (.act c' (some (Step.send 0 m' 0 false auth)) v d cell w rd)) ∈
        trY.map Prod.fst := by
      rw [hmapY]
      exact hlabel
    obtain ⟨⟨lab, w'⟩, hpTr, hplab⟩ := List.mem_map.mp hlabeltr
    obtain ⟨k, hk⟩ : ∃ k, trY[k]? = some (lab, w') := List.mem_iff_getElem?.mp hpTr
    have hlab : lab = some (.act c' (some (Step.send 0 m' 0 false auth)) v d cell w rd) := hplab
    obtain ⟨hstepk, hpreInv, -⟩ := inv312_trace_step hE hcpu' hcrash' (inv312_init hE)
      htraceY hNoFaultY k lab w' hk
    rw [hlab] at hstepk
    simp only [CodeModel.step] at hstepk
    cases hstepk with
    | act _ _ hstarted _ hinstr hexec =>
      have hc0 : c' = 0 := hpreInv.1 c' hstarted
      subst hc0
      rcases r286_code_cases hE hinstr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hpc5, h2⟩ | ⟨h1, h2⟩
      · subst h2
        have hstepnone := exec_const_step hexec
        rw [hstepnone] at hlabel
        cases hlabel
      · subst h2
        obtain ⟨c', via, ev, au, du, hstepacc⟩ := exec_store_step hexec
        rw [hstepacc] at hlabel
        simp only [Option.some.injEq, reduceCtorEq] at hlabel
      · subst h2
        obtain ⟨c', via, ev, au, du, hstepacc⟩ := exec_load_step hexec
        rw [hstepacc] at hlabel
        simp only [Option.some.injEq, reduceCtorEq] at hlabel
      · subst h2
        have hreg1 : ((preState (M.init r286) trY k).ctl 0).reg 1 = 1 :=
          (hpreInv.2.2.2.2.2.2.2.2.2.2.2.1 hpc5).2.1
        have hpay := exec_send_payload hexec
        have haj : (((preState (M.init r286) trY k).ctl 0).atJoin (M.code r286)).reg 1 =
            ((preState (M.init r286) trY k).ctl 0).reg 1 :=
          (ctl_atJoin_fields hpreInv.2.2.2.1 (M.code r286)).2.1 1
        omega
      · subst h2
        have hstepstop := exec_stop_step hexec
        rw [hstepstop] at hlabel
        simp only [Option.some.injEq, reduceCtorEq] at hlabel
  · have hlabeltr : (some (.env (.send 0 m' 0 false auth))) ∈ trY.map Prod.fst := by
      rw [hmapY]
      exact hlabel
    obtain ⟨⟨lab, w'⟩, hpTr, hplab⟩ := List.mem_map.mp hlabeltr
    obtain ⟨k, hk⟩ : ∃ k, trY[k]? = some (lab, w') := List.mem_iff_getElem?.mp hpTr
    have hlab : lab = some (.env (.send 0 m' 0 false auth)) := hplab
    obtain ⟨hstepk, -, -⟩ := inv312_trace_step hE hcpu' hcrash' (inv312_init hE)
      htraceY hNoFaultY k lab w' hk
    rw [hlab] at hstepk
    simp only [CodeModel.step] at hstepk
    cases hstepk with
    | env _ houtstep =>
      simp only [OutsideStep] at houtstep

end Gabbro.Core.Goal.M1.RefNamed
