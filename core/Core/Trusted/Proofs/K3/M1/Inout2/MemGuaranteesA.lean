module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemCrashA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees for `p_mem` (assignment K3-W2b): every run keeps every guarantee.
  The emitted steps are allowed (`a_class_mem`): one allocation of the 512-word cell,
  a sequential store and load through its held handle, a send at label `0`, ticks and
  touches, a receive at label `0`, a crash, a write-back, a transient run or noise.
  Memory safety, downward flow, cryptographic hygiene, faithfulness, typing, stores
  within label, reads-from and crash scoping read the state and are proved in
  `MemPredA.lean` and `MemCrashA.lean`; disjointness reads the reference invariant
  after every prefix (`memRefInv_after_take_emitted`). No ask, wrap, comparison,
  cryptographic step, erasure, lock step, end, domain switch or requirement occurs,
  and the declarations read only defaults (`MemFacts` fields).
-/

/-- An access of an allowed step of `p_mem` is by context `0` with an event of
    context `0`. -/
theorem allowed_access_ctx_mem {c : Ctx} {v : Cap} {ev : Event} {a : Option Msg}
    {d : Nat} (hr : AllowedStepMem (.access c v ev a d)) : c = 0 ∧ ev.ctx = 0 := by
  rcases hr with ⟨b, d2, _, h, -⟩ | ⟨b, g, d2, h⟩ | ⟨b, g, d2, rf, h⟩ |
    ⟨d2, _rd, h⟩ | ⟨cell, w, h⟩ | h | ⟨m, h, -, -⟩ | h | ⟨l, h⟩ |
    ⟨pc, n, cell, w, sc, ds, h⟩ | ⟨cell, w, h⟩ | ⟨d, h⟩ | ⟨l', h⟩
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h

/-- An allowed step is no wrap. -/
theorem allowed_ne_wrap_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no constant-time comparison. -/
theorem allowed_ne_ctEq_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no cryptographic step. -/
theorem allowed_ne_crypto_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx} {key : Cap}
    {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no erasure. -/
theorem allowed_ne_erase_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no lock acquisition. -/
theorem allowed_ne_lockAcquire_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx} {l : Nat}
    {rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step ends no context. -/
theorem allowed_ne_endCtx_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx} :
    r ≠ .endCtx c := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step switches no domain. -/
theorem allowed_ne_switchDomain_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step requires no point. -/
theorem allowed_ne_require_mem {r : Step} (hr : AllowedStepMem r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step ends no cell. -/
theorem allowed_capEnded_none_mem {r : Step} (hr : AllowedStepMem r) :
    r.capEnded = none := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> rfl

/-- No step of an allowed run ends a cell. -/
theorem allowed_bind_capEnded_false_mem {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepMem r) {i : Nat} {uu : Cap}
    (h : (run[i]?).bind Step.capEnded = some uu) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [allowed_capEnded_none_mem hm] at h
    cases h

/-- An allowed step reads no word by comparison, nonce or wrap. -/
theorem allowed_not_readsMem_mem {r : Step} (hr : AllowedStepMem r) {l : Loc} :
    ¬ r.ReadsMem l := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> exact h

/-- An allowed step writes no word by wrapping. -/
theorem allowed_not_writesMem_mem {r : Step} (hr : AllowedStepMem r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> exact h

/-- Every step of a run satisfying a per-step predicate at every allowed step
    satisfies it in the run. -/
theorem allSteps_allowed_mem {init : State} {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepMem r) {P : State → Step → Prop}
    (hP : ∀ s r, AllowedStepMem r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- Disjointness of a `p_mem` run: after every prefix the reference invariant gives
    one live 512-word cell at most. -/
theorem disjointRun_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    DisjointRun (M.start txt) (emitted CEv.emit es) := by
  refine ⟨fun n hn b cell hcell => ?_, fun n hn b b' cell cell' hb hb' hne hst hst' => ?_⟩
  · have hinv := memRefInv_after_take_emitted F hf hc (memInv_init F) hr hn
    obtain ⟨hsize, -, -, -, -, -, -, hbound, -⟩ := hinv.2.2.2.2.2.1 b cell hcell
    exact ⟨by rw [hsize]; omega, by rw [hsize]; exact hbound⟩
  · have hinv := memRefInv_after_take_emitted F hf hc (memInv_init F) hr hn
    have h6 := hinv.2.2.2.2.2.1
    have h7 := hinv.2.2.2.2.2.2.1
    have hlive : cell.state = .live := by
      rcases (h6 b cell hb).2.2.2.2.2.2.2.2 with hstate | hstate
      · exact hstate
      · exact absurd hstate hst
    have hlive' : cell'.state = .live := by
      rcases (h6 b' cell' hb').2.2.2.2.2.2.2.2 with hstate | hstate
      · exact hstate
      · exact absurd hstate hst'
    exact absurd (h7 b b' cell cell' hb hlive hb' hlive') hne

/-- No question is asked in a `p_mem` run. -/
theorem askOnceRun_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    AskOnceRun (M.start txt) (emitted CEv.emit es) := by
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  exact allSteps_allowed_mem hallowed (by
    intro s r hr
    rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
      ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)

/-- Ask provenance in a `p_mem` run: no ask and no effect cites an answer. -/
theorem askProvenance_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    AskProvenance (M.start txt) (emitted CEv.emit es) := by
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  exact allSteps_allowed_mem hallowed (by
    intro s r hr
    rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
      ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)

/-- The A guarantees conjunct of `GabbroGoal` for `p_mem`: every run keeps every
    guarantee. -/
theorem k3m1_memFam_aGuarantees {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step txt h) (M.init txt) es u → M.AGuarantees txt h es := by
  intro h _ hf hc es u hr
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  have hask : AskOnceRun (M.start txt) (emitted CEv.emit es) :=
    askOnceRun_mem F hf hc hr
  have hdisj : DisjointRun (M.start txt) (emitted CEv.emit es) :=
    disjointRun_mem F hf hc hr
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨memorySafe_mem F hf hc hr,
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro),
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro),
      noDownFlow_mem F hf hc hr,
      ⟨cryptoHygienicAt_mem F hf hc hr,
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro),
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro),
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro),
      askProvenance_mem F hf hc hr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, faithful_mem F hf hc hr, ?_⟩
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_endCtx_mem (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowed_ne_switchDomain_mem (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e _ _ hj _ _ _ =>
        absurd rfl (allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_switchDomain_mem (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, hj, hconf, -, -, -⟩ |
        ⟨u1, e1, hu1, he1, -, -, -, -⟩ | ⟨c, key, dest, e1, hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e1, -, hj, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, hi, hri, -, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e1, hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e1, hi, -, -, -, -⟩ |
        ⟨ri, l, c', e1, -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, hfind, -, -, -⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, hfind, -, -, -⟩ |
        ⟨c, v, ev, c', e1, -, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e1, hi, hj, hfind, -, -, -, -, -⟩)
      · exact hconf.2.1 ((allowed_access_ctx_mem
          (hallowed _ (List.mem_of_getElem? hi))).2.trans
          (allowed_access_ctx_mem (hallowed _ (List.mem_of_getElem? hj))).2.symm)
      · exact allowed_bind_capEnded_false_mem hallowed he1
      · exact allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj)) rfl
      · rcases hri with hr1 | hr1
        · exact allowed_not_readsMem_mem (hallowed _ (List.mem_of_getElem? hi)) hr1
        · exact allowed_not_writesMem_mem (hallowed _ (List.mem_of_getElem? hi)) hr1
      · exact allowed_not_writesMem_mem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowed_ne_ctEq_mem (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_crypto_mem (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj)) rfl
      · have hlen := (List.getElem?_eq_some_iff.mp hj).1
        have hinv := memRefInv_after_take_emitted F hf hc (memInv_init F) hr (n := j) (by omega)
        have hpend : ((M.start txt).after ((emitted CEv.emit es).take j)).devPending = [] :=
          hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpend] at hfind
        cases hfind
      · have hlen := (List.getElem?_eq_some_iff.mp hi).1
        have hinv := memRefInv_after_take_emitted F hf hc (memInv_init F) hr (n := i) (by omega)
        have hpend : ((M.start txt).after ((emitted CEv.emit es).take i)).devPending = [] :=
          hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpend] at hfind
        cases hfind
      · exact allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj)) rfl
      · have hlen := (List.getElem?_eq_some_iff.mp hi).1
        have hinv := memRefInv_after_take_emitted F hf hc (memInv_init F) hr (n := i) (by omega)
        have hpend : ((M.start txt).after ((emitted CEv.emit es).take i)).devPending = [] :=
          hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpend] at hfind
        cases hfind
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require_mem
          (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> first | exact True.intro |
          exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (allowed_ne_lockAcquire_mem (hallowed _ (List.mem_of_getElem? hi)))
  · exact typed_mem F hf hc hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)
  · exact storesWithinLabel_mem F hf hc hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)
  · exact readsFromReal_mem F hf hc hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> first | exact True.intro |
        exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> first | exact True.intro |
        exact fun rr hr' => by
          change (M.decl txt).reach 0 = some rr at hr'
          rw [hreach 0] at hr'
          cases hr')
  · exact mem_crashScoped F hf hc hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact True.intro)

/-- The A guarantees conjunct of `GabbroGoal` at `p_mem`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_mem_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_mem h) (M.init p_mem) es u →
    M.AGuarantees p_mem h es :=
  k3m1_memFam_aGuarantees (memFacts_p_mem hE)

end Gabbro.Core.Goal.M1.Inout
