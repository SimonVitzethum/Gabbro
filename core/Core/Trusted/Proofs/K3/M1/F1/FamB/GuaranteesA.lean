module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees at a family program (assignment K3-W1b): every run of machine A keeps
  every guarantee, because every step it emits is allowed (`f1_a_class`), no allowed step
  is an access, a wrap, a comparison, a cryptographic step, an erasure, a lock acquisition,
  an end, a domain switch or a requirement, and the declarations carry no budgets or
  limits, recovery everywhere, and no protocol or reach. The send step owes `Flows lbl ch`
  (its label flows to its channel), which is the hypothesis `hndf`; it fails at `p_blind`.
  This is the `p0` proof (`GuaranteesA.lean`) over the classified steps.
-/

/-- An allowed step is no access. -/
theorem allowed_ne_access {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {cap : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step is no wrap. -/
theorem allowed_ne_wrap {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {key : Cap} {dest : Loc} :
    r ≠ .wrap c key dest := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step is no constant-time comparison. -/
theorem allowed_ne_ctEq {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {a b : Cap} {d : Nat} :
    r ≠ .ctEq c a b d := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step is no cryptographic step. -/
theorem allowed_ne_crypto {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {key : Cap} {n : Option Loc}
    {p : Nat} {al : Option Msg} {d : Nat} : r ≠ .crypto c key n p al d := by
  rcases hr with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, nn, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step is no erasure. -/
theorem allowed_ne_erase {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step is no lock acquisition. -/
theorem allowed_ne_lockAcquire {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {l : Nat} {rk : Nat} :
    r ≠ .lockAcquire c l rk := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step ends no context. -/
theorem allowed_ne_endCtx {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} : r ≠ .endCtx c := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step switches no domain. -/
theorem allowed_ne_switchDomain {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {d : Domain} :
    r ≠ .switchDomain c d := by
  rcases hr with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step requires no point. -/
theorem allowed_ne_require {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- An allowed step uses no handle. -/
theorem allowed_capUsed_none {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) : r.capUsed = none := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> rfl

/-- An allowed step writes no word by wrapping. -/
theorem allowed_not_writesMem {lbl ch : Nat} {qlab : Nat → Nat} {r : Step} (hr : f1AllowedStep lbl ch qlab r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> exact h

/-- No step of an allowed run uses a handle: a `capUsed` citation in such a run is impossible. -/
theorem allowed_bind_capUsed_false {lbl ch : Nat} {qlab : Nat → Nat} {run : Run} (hallowed : ∀ r ∈ run, f1AllowedStep lbl ch qlab r) {i : Nat}
    {u : Cap} (h : (run[i]?).bind Step.capUsed = some u) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [allowed_capUsed_none hm] at h
    cases h

/-- Every step of a run satisfying a per-step predicate at every allowed step satisfies it in
    the run. -/
theorem allSteps_allowed {lbl ch : Nat} {qlab : Nat → Nat} {init : State} {run : Run} (hallowed : ∀ r ∈ run, f1AllowedStep lbl ch qlab r)
    {P : State → Step → Prop} (hP : ∀ s r, f1AllowedStep lbl ch qlab r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed step creates a cell, and a crash maps no cell into being: after any allowed run
    from a cell-free state every cell is still absent. -/
theorem cells_none_after {lbl ch : Nat} {qlab : Nat → Nat} {init : State} (hinit : ∀ l, init.cells l = none) {run : Run}
    (hallowed : ∀ r ∈ run, f1AllowedStep lbl ch qlab r) : ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro x
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) = none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- The A guarantees of a family program: every run keeps every guarantee. -/
theorem f1_aGuarantees {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    (hproto : ∀ ch, (M.decl p).protocol ch = none)
    (hreach : ∀ c, (M.decl p).reach c = none)
    (hbudget : ∀ d, (M.decl p).budget d = none)
    (hmem : ∀ d, (M.decl p).memLimit d = none)
    (hhold : ∀ l, (M.decl p).holdLimit l = none)
    (hrecover : ∀ w, (M.decl p).recover w = true)
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none)
    (hndf : Flows lbl ch) {h : Hw} (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p h) (M.init p) es u) :
    M.AGuarantees p h es := by
  obtain ⟨-, -, hallowed⟩ := f1_a_class hc hInstr hentry hout hqlab (f1AInv_init hentry hdomains hdurable) hr
  have hdisj : DisjointRun (M.start p) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after (init := M.start p) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cells_none_after (init := M.start p) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> first | exact True.intro | exact hndf),
      ⟨allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, -, -, -, -⟩ |
        ⟨c, v, ev, c', e, hi, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e, hi, hj, -, -, -, -, -, -⟩)
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_bind_capUsed_false hallowed hu
      · exact allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro)
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro)
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro)⟩
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl p).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap), fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> exact True.intro)

end Gabbro.Core.Goal.M1.FamB
