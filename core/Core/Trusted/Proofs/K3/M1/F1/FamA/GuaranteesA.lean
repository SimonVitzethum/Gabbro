module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.DeclFacts
public import Core.Trusted.Proofs.K3.M1.F1.FamA.StepsA
public import Core.Trusted.Proofs.K3.M1.F1.FamA.EffectsA
public import Core.Trusted.Proofs.K3.M1.F1.FamA.EffectsProgA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees for the F1 family (assignment K3-W1a): every fault-free run keeps every
  guarantee, because every emitted step is fault-free allowed, no allowed step is an access,
  a wrap, a comparison, a cryptographic step, an erasure, a lock acquisition, an end, a
  domain switch or a requirement, and the declarations (no budgets or limits, recovery
  everywhere, no protocol or reach) discharge the rest.  Adapted from `Proofs/K3/GuaranteesA.lean`.
-/

theorem f1_class_progNF {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hcode : ∀ pc i, (M.code p).instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K))
    (hentry : ∀ c, (M.code p).entry c = K) (hout : ∀ c, (M.decl p).outside c = false)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p h) (M.init p) es u) :
    F1Inv (M.decl p) K u ∧ (∀ e ∈ es, ∃ s, @F1EvForm (M.decl p) K Ls Ch h s e) ∧
      (∀ st ∈ emitted CEv.emit es, F1AllowedNF (M.decl p) Ls Ch st) := by
  obtain ⟨hi, hev, -⟩ := f1_class_prog hcode hentry hout hdom hdur hc hstable hr
  refine ⟨hi, hev, ?_⟩
  intro st hst
  simp only [emitted, List.mem_flatMap] at hst
  obtain ⟨e, he, hst⟩ := hst
  obtain ⟨s, hsform⟩ := hev e he
  exact f1_allowedNF_emit hf hstable hsform st hst

/-- An allowed step is no access. -/
theorem f1_allowed_ne_access {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {cap : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no wrap. -/
theorem f1_allowed_ne_wrap {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {key : Cap} {dest : Loc} :
    r ≠ .wrap c key dest := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no constant-time comparison. -/
theorem f1_allowed_ne_ctEq {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {a b : Cap} {d : Nat} :
    r ≠ .ctEq c a b d := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no cryptographic step. -/
theorem f1_allowed_ne_crypto {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {key : Cap} {n : Option Loc}
    {p : Nat} {al : Option Msg} {d : Nat} : r ≠ .crypto c key n p al d := by
  rcases hr with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, nn, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no erasure. -/
theorem f1_allowed_ne_erase {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no lock acquisition. -/
theorem f1_allowed_ne_lockAcquire {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {l : Nat} {rk : Nat} :
    r ≠ .lockAcquire c l rk := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step ends no context. -/
theorem f1_allowed_ne_endCtx {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} : r ≠ .endCtx c := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step switches no domain. -/
theorem f1_allowed_ne_switchDomain {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {d : Domain} :
    r ≠ .switchDomain c d := by
  rcases hr with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step requires no point. -/
theorem f1_allowed_ne_require {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed step uses no handle. -/
theorem f1_allowed_capUsed_none {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) : r.capUsed = none := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> rfl

/-- An allowed step writes no word by wrapping. -/
theorem f1_allowed_not_writesMem {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNF decl Ls Ch r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> exact h

/-- No step of an allowed run uses a handle: a `capUsed` citation in such a run is impossible. -/
theorem f1_allowed_bind_capUsed_false {decl : Decl} {Ls Ch : Nat} {run : Run} (hallowed : ∀ r ∈ run, F1AllowedNF decl Ls Ch r) {i : Nat}
    {u : Cap} (h : (run[i]?).bind Step.capUsed = some u) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [f1_allowed_capUsed_none hm] at h
    cases h

/-- Every step of a run satisfying a per-step predicate at every allowed step satisfies it in
    the run. -/
theorem f1_allSteps_allowed {decl : Decl} {Ls Ch : Nat} {init : State} {run : Run} (hallowed : ∀ r ∈ run, F1AllowedNF decl Ls Ch r)
    {P : State → Step → Prop} (hP : ∀ s r, F1AllowedNF decl Ls Ch r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed step creates a cell, and a crash maps no cell into being: after any allowed run
    from a cell-free state every cell is still absent. -/
theorem f1_cells_none_after {decl : Decl} {Ls Ch : Nat} {init : State} (hinit : ∀ l, init.cells l = none) {run : Run}
    (hallowed : ∀ r ∈ run, F1AllowedNF decl Ls Ch r) : ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro x
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) = none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

theorem f1_aGuarantees {M : CodeModel} {p : String} {K Ls Ch : Nat} {qlab lev : Nat → Nat}
    (hE : ∀ q, M.elaborate q = elaborateText q) (hdev : devicesOfText p = [])
    (hcode : ∀ pc, (elaborateText p).instr pc =
      if pc = K then some (.send 0 0 Ls Ch false none)
      else if pc = K + 1 then some (.jump K) else none)
    (hentryE : ∀ c, (elaborateText p).entry c = K)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hdf : F1DeclFacts (M.decl p) qlab lev) (hFlow : Flows Ls Ch)
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p h) (M.init p) es u) :
    M.AGuarantees p h es := by
  have hcodeCases : ∀ pc i, (M.code p).instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K) :=
    fun pc i hi => f1_instr_cases_of_formula (code := M.code p) (K := K) (Ls := Ls)
      (by rw [f1_code_eq_elaborate hE hdev]; exact hcode) pc i hi
  have hentry : ∀ c, (M.code p).entry c = K :=
    fun c => by rw [f1_code_eq_elaborate hE hdev]; exact hentryE c
  obtain ⟨hout, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -, -, -, -, -, -, -, -⟩ :=
    hdf
  obtain ⟨-, -, hallowed⟩ := f1_class_progNF hcodeCases hentry hout hdom hdur hf hc hstable hr
  have hdisj : DisjointRun (M.start p) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := f1_cells_none_after (init := M.start p) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := f1_cells_none_after (init := M.start p) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
          first | exact True.intro | exact rfl | exact hFlow),
      ⟨f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (f1_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (f1_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (f1_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (f1_allowed_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (f1_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (f1_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (f1_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩)
      · exact f1_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1_allowed_bind_capUsed_false hallowed hu
      · exact f1_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1_allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact f1_allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact f1_allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1_allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1_allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (f1_allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
    · exact f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
    · exact f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (f1_allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)⟩
  · exact f1_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact f1_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl p).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact f1_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap), fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact f1_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)



/-- The A-guarantees leg for `p_det`. -/
theorem k3m1_p_det_aGuarantees {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_det h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_det h) (M.init p_det) es u) :
    M.AGuarantees p_det h es :=
  f1_aGuarantees hE pDet_devices pDet_instr pDet_entry pDet_domains pDet_text.2.2.2.2
    pDet_declFacts (by decide) hf hc (hrows.1 29 (by rw [pDet_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hr

/-- The A-guarantees leg for `p_fault`. -/
theorem k3m1_p_fault_aGuarantees {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_fault h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_fault h) (M.init p_fault) es u) :
    M.AGuarantees p_fault h es :=
  f1_aGuarantees hE pFault_devices pFault_instr pFault_entry pFault_domains
    pFault_text.2.2.2.2 pFault_declFacts (by decide) hf hc (hrows.1 29 (by rw [pFault_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hr

/-- The A-guarantees leg for `p_share`. -/
theorem k3m1_p_share_aGuarantees {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_share h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_share h) (M.init p_share) es u) :
    M.AGuarantees p_share h es :=
  f1_aGuarantees hE pShare_devices pShare_instr pShare_entry pShare_domains
    pShare_text.2.2.2.2 pShare_declFacts (by decide) hf hc (hrows.1 29 (by rw [pShare_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hr

/-- The A-guarantees leg for `p_secret`. -/
theorem k3m1_p_secret_aGuarantees {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_secret h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_secret h) (M.init p_secret) es u) :
    M.AGuarantees p_secret h es :=
  f1_aGuarantees hE pSecret_devices pSecret_instr pSecret_entry pSecret_domains
    pSecret_text.2.2.2.2 pSecret_declFacts (by decide) hf hc (hrows.1 29 (by rw [pSecret_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hr

/-- The A-guarantees leg for `p_blind`: its send carries label `1` on channel `1`, and
    `Flows 1 1` holds, so the no-down-flow component is kept as for the other programs. -/
theorem k3m1_p_blind_aGuarantees {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_blind h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_blind h) (M.init p_blind) es u) :
    M.AGuarantees p_blind h es :=
  f1_aGuarantees hE pBlind_devices pBlind_instr pBlind_entry pBlind_domains
    pBlind_text.2.2.2.2 pBlind_declFacts (by decide) hf hc (hrows.1 29 (by rw [pBlind_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) hr

/-!
  Course indices of a segment over machine A (assignment K3-W1a, determinism): the
  course of context `c` in start `n` of a list execution is the untimed candidate
  events after `n` crashes and before the next, read off at their indices.
-/
/-- A candidate course event of context `c`. -/
def f1CandEv (c : Ctx) (e : Ev) : Bool :=
  decide (e.ctx = c ∧ e.ofHw = false ∧ e.timing = false)
/-- The course events of a segment, untimed. -/
def f1SegCourse (c : Ctx) : Nat → List Ev → List Ev
  | _, [] => []
  | seg, e :: l =>
    if f1IsCrash e then
      match seg with
      | 0 => []
      | m + 1 => f1SegCourse c m l
    else if seg = 0 then
      (if f1CandEv c e then [e.untimed] else []) ++ f1SegCourse c 0 l
    else f1SegCourse c seg l
/-- The indices of a segment, from an offset. -/
def f1IdxFrom (c : Ctx) : Nat → Nat → List Ev → List Nat
  | _, _, [] => []
  | seg, bias, e :: l =>
    if f1IsCrash e then
      match seg with
      | 0 => []
      | m + 1 => f1IdxFrom c m (bias + 1) l
    else if seg = 0 then
      (if f1CandEv c e then [bias] else []) ++ f1IdxFrom c 0 (bias + 1) l
    else f1IdxFrom c seg (bias + 1) l

/-- The indices of a course segment. -/
def f1IdxList (evs : List Ev) (c n : Nat) : List Nat := f1IdxFrom c n 0 evs

/-- A crash event is a crash event. -/
theorem f1IsCrash_eq {e : Ev} : f1IsCrash e = true ↔ e = .crash := by
  cases e with
  | crash => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ =>
    constructor
    · intro h
      simp only [f1IsCrash] at h
      cases h
    · intro h
      cases h

/-- The segment course is the untimed events at its indices. -/
theorem f1SegCourse_eq_idxMap_aux (c : Ctx) :
    ∀ (seg bias : Nat) (pre l : List Ev), bias = pre.length →
      f1SegCourse c seg l =
        (f1IdxFrom c seg bias l).map
          (fun i => (((pre ++ l)[i]?).map Ev.untimed).getD .crash) := by
  intro seg bias pre l hbias
  induction l generalizing seg bias pre with
  | nil => rfl
  | cons e l ih =>
    cases hcrash : f1IsCrash e with
    | true =>
      have he : e = .crash := f1IsCrash_eq.mp hcrash
      subst he
      cases seg with
      | zero => simp only [f1SegCourse, f1IdxFrom, hcrash, ↓reduceIte, List.map_nil]
      | succ m =>
        simp only [f1SegCourse, f1IdxFrom, hcrash, ↓reduceIte]
        have hstep := ih (seg := m) (bias := bias + 1) (pre := pre ++ [.crash])
          (by simp only [List.length_append, List.length_singleton, ← hbias])
        rwa [List.append_assoc] at hstep
    | false =>
      cases seg with
      | zero =>
        cases hcand : f1CandEv c e with
        | true =>
          simp only [f1SegCourse, f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true,
            ite_false, List.map_append, List.map_cons, List.map_nil, List.nil_append,
            List.cons_append]
          have hstep := ih (seg := 0) (bias := bias + 1) (pre := pre ++ [e])
            (by simp only [List.length_append, List.length_singleton, ← hbias])
          rw [List.append_assoc] at hstep
          rw [hstep]
          congr 1
          simp only [hbias, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        | false =>
          simp only [f1SegCourse, f1IdxFrom, hcrash, hcand, ↓reduceIte, Bool.false_eq_true,
            ite_false, List.map_append, List.map_nil, List.nil_append]
          have hstep := ih (seg := 0) (bias := bias + 1) (pre := pre ++ [e])
            (by simp only [List.length_append, List.length_singleton, ← hbias])
          rwa [List.append_assoc] at hstep
      | succ m =>
        simp only [f1SegCourse, f1IdxFrom, hcrash, ↓reduceIte, Bool.false_eq_true, ite_false,
          show ¬ (m + 1 = 0) by omega]
        have hstep := ih (seg := m + 1) (bias := bias + 1) (pre := pre ++ [e])
          (by simp only [List.length_append, List.length_singleton, ← hbias])
        rwa [List.append_assoc] at hstep

/-- The segment course is the untimed events at its indices. -/
theorem f1SegCourse_eq_idxMap (c n : Nat) (evs : List Ev) :
    f1SegCourse c n evs =
      (f1IdxList evs c n).map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) :=
  f1SegCourse_eq_idxMap_aux c n 0 [] evs rfl
end Gabbro.Core.Goal.M1.FamA
