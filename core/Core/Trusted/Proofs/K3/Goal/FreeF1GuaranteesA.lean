module

public import Core.Trusted.Proofs.K3.Goal.FreeF1RunsA
public import Core.Trusted.Proofs.K3.M1.F1.FamA.DeclFacts

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees at F1 from a free start: every emitted step is fault-free allowed-free,
  no allowed step is an access, a wrap, a comparison, a cryptographic step, an erasure, a
  lock acquisition, an end, a domain switch or a requirement, and the declarations (no
  budgets or limits, recovery everywhere, no protocol or reach) discharge the rest. The
  send carries a free question and payload at the declared label, which no leg reads.
-/

/-- An allowed free-start step is no access. -/
theorem f1Free_allowed_ne_access {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNFFree decl Ls Ch r)
    {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no wrap. -/
theorem f1Free_allowed_ne_wrap {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNFFree decl Ls Ch r)
    {c : Ctx} {key : Cap} {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no constant-time comparison. -/
theorem f1Free_allowed_ne_ctEq {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNFFree decl Ls Ch r)
    {c : Ctx} {a b : Cap} {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no cryptographic step. -/
theorem f1Free_allowed_ne_crypto {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNFFree decl Ls Ch r)
    {c : Ctx} {key : Cap} {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with ⟨x, rfl⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, nn, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no erasure. -/
theorem f1Free_allowed_ne_erase {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNFFree decl Ls Ch r)
    {c : Ctx} {via : Cap} : r ≠ .erase c via := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no lock acquisition. -/
theorem f1Free_allowed_ne_lockAcquire {decl : Decl} {Ls Ch : Nat} {r : Step}
    (hr : F1AllowedNFFree decl Ls Ch r) {c : Ctx} {l : Nat} {rk : Nat} :
    r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step ends no context. -/
theorem f1Free_allowed_ne_endCtx {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNFFree decl Ls Ch r)
    {c : Ctx} : r ≠ .endCtx c := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step switches no domain. -/
theorem f1Free_allowed_ne_switchDomain {decl : Decl} {Ls Ch : Nat} {r : Step}
    (hr : F1AllowedNFFree decl Ls Ch r) {c : Ctx} {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step requires no point. -/
theorem f1Free_allowed_ne_require {decl : Decl} {Ls Ch : Nat} {r : Step} (hr : F1AllowedNFFree decl Ls Ch r)
    {c : Ctx} {p : Nat} : r ≠ .require c p := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step uses no handle. -/
theorem f1Free_allowed_capUsed_none {decl : Decl} {Ls Ch : Nat} {r : Step}
    (hr : F1AllowedNFFree decl Ls Ch r) : r.capUsed = none := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> rfl

/-- An allowed free-start step writes no word by wrapping. -/
theorem f1Free_allowed_not_writesMem {decl : Decl} {Ls Ch : Nat} {r : Step}
    (hr : F1AllowedNFFree decl Ls Ch r) {l : Loc} : ¬ r.WritesMem l := by
  rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> exact h

/-- No step of an allowed free-start run uses a handle. -/
theorem f1Free_allowed_bind_capUsed_false {decl : Decl} {Ls Ch : Nat} {run : Run}
    (hallowed : ∀ r ∈ run, F1AllowedNFFree decl Ls Ch r) {i : Nat} {u : Cap}
    (h : (run[i]?).bind Step.capUsed = some u) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [f1Free_allowed_capUsed_none hm] at h
    cases h

/-- Every step of a run satisfying a per-step predicate at every allowed free-start step
    satisfies it in the run. -/
theorem f1Free_allSteps_allowed {decl : Decl} {Ls Ch : Nat} {init : State} {run : Run}
    (hallowed : ∀ r ∈ run, F1AllowedNFFree decl Ls Ch r)
    {P : State → Step → Prop} (hP : ∀ s r, F1AllowedNFFree decl Ls Ch r → P s r) :
    AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed free-start step creates a cell, and a crash maps no cell into being: after
    any allowed run from a cell-free state every cell is still absent. -/
theorem f1Free_cells_none_after {decl : Decl} {Ls Ch : Nat} {init : State}
    (hinit : ∀ l, init.cells l = none) {run : Run}
    (hallowed : ∀ r ∈ run, F1AllowedNFFree decl Ls Ch r) : ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro loc
      rcases hr with ⟨q, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        first
          | exact hinit loc
          | (show (init.cells loc).map (fun cell => { cell with state := CellState.freed }) = none
             rw [hinit loc]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- The A guarantees conjunct of `GabbroGoal` at an F1 program, from a free start. -/
theorem f1_aGuaranteesFree {M : CodeModel} {p : String} {K Ls Ch : Nat} {qlab lev : Nat → Nat}
    (hE : ∀ q, M.elaborate q = elaborateText q) (hdev : devicesOfText p = [])
    (hcode : ∀ pc, (elaborateText p).instr pc =
      if pc = K then some (.send 0 0 Ls Ch false none)
      else if pc = K + 1 then some (.jump K) else none)
    (hentryE : ∀ c, (elaborateText p).entry c = K)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hdf : F1DeclFacts (M.decl p) qlab lev) (hFlow : Flows Ls Ch)
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdomS : ∀ c, s.dom c = 0) (hdurS : s.durRegion = none)
    (hctl : AdmissibleCtl (M.code p) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u) :
    M.AGuaranteesFrom p h s es := by
  have hcodeCases : ∀ pc i, (M.code p).instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K) :=
    fun pc i hi => f1_instr_cases_of_formula (code := M.code p) (K := K) (Ls := Ls)
      (by rw [f1_code_eq_elaborate hE hdev]; exact hcode) pc i hi
  have hentry : ∀ c, (M.code p).entry c = K :=
    fun c => by rw [f1_code_eq_elaborate hE hdev]; exact hentryE c
  obtain ⟨hout, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -, -, -, -, -, -, -, -⟩ :=
    hdf
  obtain ⟨-, hallowed⟩ := f1_class_free_progNF hcodeCases hentry hout hf hc hstable
    (f1InvFree_init hentry hs hdomS hdurS hctl) hr
  have hcells0 : ∀ l, s.cells l = none := fun l => congrFun hs.1 l
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := f1Free_cells_none_after (init := s) hcells0
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := f1Free_cells_none_after (init := s) hcells0
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
          first | exact True.intro | exact rfl | exact hFlow),
      ⟨f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (f1Free_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (f1Free_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (f1Free_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (f1Free_allowed_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (f1Free_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (f1Free_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (f1Free_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩)
      · exact f1Free_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1Free_allowed_bind_capUsed_false hallowed hu
      · exact f1Free_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1Free_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1Free_allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact f1Free_allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact f1Free_allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1Free_allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact f1Free_allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (f1Free_allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
    · exact f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
    · exact f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (f1Free_allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro),
      f1Free_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)⟩
  · exact f1Free_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact f1Free_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl p).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact f1Free_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap), fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact f1Free_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨x, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro)

/-- The free-start A-guarantees leg for `p_det`. -/
theorem k3m1_p_det_aGuaranteesFree {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_det h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (s : State) (ctl : Ctx → Ctl) (hs : AdmissibleStart s) (hdom : s.dom = M.initDom p_det)
    (hdurr : s.durRegion = durableOfText p_det) (hctl : AdmissibleCtl (M.code p_det) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_det h) ⟨s, ctl, fun _ => 0, []⟩ es u) :
    M.AGuaranteesFrom p_det h s es :=
  f1_aGuaranteesFree hE pDet_devices pDet_instr pDet_entry pDet_domains
    pDet_text.2.2.2.2 pDet_declFacts (by decide) hf hc (hrows.1 29 (by rw [pDet_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hs
    (fun c => (congrFun hdom c).trans (pDet_domains c))
    (hdurr.trans pDet_text.2.2.2.2) hctl hr

/-- The free-start A-guarantees leg for `p_fault`. -/
theorem k3m1_p_fault_aGuaranteesFree {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_fault h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (s : State) (ctl : Ctx → Ctl) (hs : AdmissibleStart s) (hdom : s.dom = M.initDom p_fault)
    (hdurr : s.durRegion = durableOfText p_fault) (hctl : AdmissibleCtl (M.code p_fault) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_fault h) ⟨s, ctl, fun _ => 0, []⟩ es u) :
    M.AGuaranteesFrom p_fault h s es :=
  f1_aGuaranteesFree hE pFault_devices pFault_instr pFault_entry pFault_domains
    pFault_text.2.2.2.2 pFault_declFacts (by decide) hf hc (hrows.1 29 (by rw [pFault_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hs
    (fun c => (congrFun hdom c).trans (pFault_domains c))
    (hdurr.trans pFault_text.2.2.2.2) hctl hr

/-- The free-start A-guarantees leg for `p_share`. -/
theorem k3m1_p_share_aGuaranteesFree {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_share h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (s : State) (ctl : Ctx → Ctl) (hs : AdmissibleStart s) (hdom : s.dom = M.initDom p_share)
    (hdurr : s.durRegion = durableOfText p_share) (hctl : AdmissibleCtl (M.code p_share) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_share h) ⟨s, ctl, fun _ => 0, []⟩ es u) :
    M.AGuaranteesFrom p_share h s es :=
  f1_aGuaranteesFree hE pShare_devices pShare_instr pShare_entry pShare_domains
    pShare_text.2.2.2.2 pShare_declFacts (by decide) hf hc (hrows.1 29 (by rw [pShare_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hs
    (fun c => (congrFun hdom c).trans (pShare_domains c))
    (hdurr.trans pShare_text.2.2.2.2) hctl hr

/-- The free-start A-guarantees leg for `p_secret`. -/
theorem k3m1_p_secret_aGuaranteesFree {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_secret h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (s : State) (ctl : Ctx → Ctl) (hs : AdmissibleStart s) (hdom : s.dom = M.initDom p_secret)
    (hdurr : s.durRegion = durableOfText p_secret) (hctl : AdmissibleCtl (M.code p_secret) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_secret h) ⟨s, ctl, fun _ => 0, []⟩ es u) :
    M.AGuaranteesFrom p_secret h s es :=
  f1_aGuaranteesFree hE pSecret_devices pSecret_instr pSecret_entry pSecret_domains
    pSecret_text.2.2.2.2 pSecret_declFacts (by decide) hf hc (hrows.1 29 (by rw [pSecret_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hs
    (fun c => (congrFun hdom c).trans (pSecret_domains c))
    (hdurr.trans pSecret_text.2.2.2.2) hctl hr

/-- The free-start A-guarantees leg for `p_blind`. -/
theorem k3m1_p_blind_aGuaranteesFree {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (hrows : M.rowsHold p_blind h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (s : State) (ctl : Ctx → Ctl) (hs : AdmissibleStart s) (hdom : s.dom = M.initDom p_blind)
    (hdurr : s.durRegion = durableOfText p_blind) (hctl : AdmissibleCtl (M.code p_blind) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_blind h) ⟨s, ctl, fun _ => 0, []⟩ es u) :
    M.AGuaranteesFrom p_blind h s es :=
  f1_aGuaranteesFree hE pBlind_devices pBlind_instr pBlind_entry pBlind_domains
    pBlind_text.2.2.2.2 pBlind_declFacts (by decide) hf hc (hrows.1 29 (by rw [pBlind_rowsOf hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) hs
    (fun c => (congrFun hdom c).trans (pBlind_domains c))
    (hdurr.trans pBlind_text.2.2.2.2) hctl hr

end Gabbro.Core.Goal.M1.FamA
