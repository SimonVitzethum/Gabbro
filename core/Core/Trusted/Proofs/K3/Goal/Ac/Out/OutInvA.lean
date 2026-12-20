module

public import Core.Trusted.Proofs.K3.Goal.Ac.BookA
public import Core.Trusted.Proofs.K3.M1.Model.OutShareNV

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  The free-start invariant of `p_out`: context `0` booked at an address of its body
  (`8` to `26`), every other context at its entry `8` booked and not ended, no domain
  ever leaves `0`, no durable region, no lock or ticket, the memory shape label `0`
  (every allocation asked for at label `0`: the program's page count is booked, the
  outside party `1` has clearance `0`), no secret write, question or answer bookkeeping
  beyond label-`0` answers to context `0`, no pending device write, and no spawner.
  Every entry of the device translation cache stands revoked: only a revoke of the
  program creates such an entry on these runs, and it revokes the same cell in the
  same step.

  Every cell is a data cell of a whole number of pages at a page-aligned base, not
  executable, at label `0`, with a raw layout and owner domain `0`; the cells that are
  not freed are pairwise disjoint and were created in the current start. A held handle
  is writable and names a live cell of its generation, or a quarantined cell whose
  generation stands revoked (a quarantine here comes only from a revoke).

  The program's own cells are tracked against the control of context `0`: after the
  first page allocation succeeds, handle register `1` holds the first cell (live, at
  one page) and the status register `9` is `1` until the following grant; on failure
  the handle is `noCap` and the status `0`, and the program jumps into the sending
  loop at `25` without ever using the handle. The first cell is granted to the outside
  party `1` at address `17` (afterwards it may be anywhere: the outside may grant,
  share or preempt with it in hand); the second cell, likewise allocated at `20`, is
  shared with `1` at `23` and revoked at `24`. The phase facts are conditional on
  context `0` not having been forced out, since an outside preemption moves its
  handles to the outside party. Register `3` is `1` from the first constant on (its
  only writes are the constants `1` at `9`, `16`, `18` and `22`), and at the store
  address `15` registers `0` and `2` hold `0` and `7` from the constants at `13`
  and `14`.
-/

/-- Every context enters `p_out` at its first body line `9`, under the elaboration. -/
theorem out_entry_elab : ∀ c, (elaborateText p_out).entry c = 9 := by
  intro c
  rw [p_out]
  have h := entry_printTextOf_default pOut_declPrintable pOut_textOk pOut_ne c
    (by simp only [pOutD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pOutD, List.length_cons, List.length_nil] at h
  exact h

/-- Answers to `p_out` are declared at label `0`. -/
theorem out_decl_qlabel : ∀ q, (Decl.ofText p_out).qlabel q = 0 := by
  intro q
  simp only [p_out, decl_qlabel_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- Recovery holds everywhere at `p_out`. -/
theorem out_decl_recover_true : ∀ w, (Decl.ofText p_out).recover w = true := by
  intro w
  simp only [p_out, decl_recover_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- No budget is declared at `p_out`. -/
theorem out_decl_budget_none : ∀ d, (Decl.ofText p_out).budget d = none := by
  intro d
  simp only [p_out, decl_budget_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- No memory limit is declared at `p_out`. -/
theorem out_decl_memLimit_none : ∀ d, (Decl.ofText p_out).memLimit d = none := by
  intro d
  simp only [p_out, decl_memLimit_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- No hold limit is declared at `p_out`. -/
theorem out_decl_holdLimit_none : ∀ l, (Decl.ofText p_out).holdLimit l = none := by
  intro l
  simp only [p_out, decl_holdLimit_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- No protocol is declared at `p_out`. -/
theorem out_decl_protocol_none : ∀ ch, (Decl.ofText p_out).protocol ch = none := by
  intro ch
  simp only [p_out, decl_protocol_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- No reach is declared at `p_out`. -/
theorem out_decl_reach_none : ∀ c, (Decl.ofText p_out).reach c = none := by
  intro c
  simp only [p_out, decl_reach_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- No context runs a device at `p_out`. -/
theorem out_decl_device_false : ∀ c, (Decl.ofText p_out).device c = false := by
  intro c
  simp only [p_out, decl_device_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD]
  rfl

/-- The hardware facts the selected rows of `p_out` carry: party `1` is confined
    (row `32`, which also gives a nonzero page size), pages have at most `512` words
    (row `304`), DMA is coherent (row `13`), a revoke flushes the translation
    cache (row `21`), and no outside stop of a single context occurs (row `22`). -/
theorem out_rowsFacts {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_out h) :
    h.confined 1 = true ∧ h.pageWords ≠ 0 ∧ h.pageWords ≤ 2 ^ 9 ∧
      h.dmaCoherent = true ∧ h.iommuFlushOnRevoke = true ∧ h.noSignals = true := by
  have hmem : ∀ i ∈ [32, 304, 7, 3, 18, 13, 21, 22], (catalogue i).holds h := by
    intro i hi
    exact hrows.1 i (by rw [out_rowsOf hE]; exact hi)
  have h32 := hmem 32 List.mem_cons_self
  have h304 := hmem 304 (List.mem_cons_of_mem 32 List.mem_cons_self)
  have h13 := hmem 13 (List.mem_cons_of_mem 32 (List.mem_cons_of_mem 304
    (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 3
      (List.mem_cons_of_mem 18 List.mem_cons_self)))))
  have h21 := hmem 21 (List.mem_cons_of_mem 32 (List.mem_cons_of_mem 304
    (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 3
      (List.mem_cons_of_mem 18 (List.mem_cons_of_mem 13 List.mem_cons_self))))))
  have h22 := hmem 22 (List.mem_cons_of_mem 32 (List.mem_cons_of_mem 304
    (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 3
      (List.mem_cons_of_mem 18 (List.mem_cons_of_mem 13
        (List.mem_cons_of_mem 21 List.mem_cons_self)))))))
  exact ⟨h32.1, h32.2, h304, h13, h21, h22⟩

/-- A program cell of `p_out`: the live one-page data cell at base `b` of generation
    `g` that a successful page allocation at label and purpose `0` created. -/
def ProgCell (hw : Hw) (s : State) (b g : Nat) : Prop :=
  ∃ cell, s.cells b = some cell ∧ cell.state = .live ∧ cell.gen = g ∧
    cell.size = hw.pageWords ∧ cell.kind = .data ∧ cell.label = 0 ∧
    cell.layout = rawLayout hw.pageWords ∧ cell.exec = false ∧ cell.purpose = 0 ∧
    cell.owner = 0 ∧ b % hw.pageWords = 0 ∧ b + hw.pageWords ≤ 2 ^ 64

/-- The reference-state invariant of a free-start run of `p_out`. -/
def OutRefInv (hw : Hw) (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  s.durRegion = none ∧ (∀ l, s.locks l = none) ∧ (∀ l, s.lockRank l = none) ∧
  (∀ c l, s.ticket c l = none) ∧ (∀ l, s.serving l = 0) ∧ (∀ l, s.nextTicket l = 0) ∧
  (∀ b cell, s.cells b = some cell → 0 < cell.size ∧ b + cell.size ≤ 2 ^ 64 ∧
    b % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0 ∧ cell.kind = .data ∧
    cell.exec = false ∧ cell.label = 0 ∧ cell.layout = rawLayout cell.size ∧
    cell.owner = 0) ∧
  (∀ b b' cell cell', s.cells b = some cell → s.cells b' = some cell' → b ≠ b' →
    cell.state ≠ .freed → cell'.state ≠ .freed → b + cell.size ≤ b' ∨ b' + cell'.size ≤ b) ∧
  (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b ∈ s.sinceStart) ∧
  (∀ c cap, cap ∈ s.held c → cap.write = true ∧ ∃ cell, s.cells cap.loc = some cell ∧
    cap.gen = cell.gen ∧ (cell.state = .live ∨
      (cell.state = .quarantined ∧ (cap.loc, cap.gen) ∈ s.revoked))) ∧
  s.shapeLab = 0 ∧ s.secretWrites = [] ∧ s.askedBy = [] ∧ s.asked = [] ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  s.prompted = [] ∧ s.marked = [] ∧ s.noncesSeen = [] ∧ s.keysUsed = [] ∧
  s.keysOnce = [] ∧ (∀ c, s.spawner c = none) ∧ s.devPending = [] ∧
  (∀ e ∈ s.devCache, (e.2.1, e.2.2.1) ∈ s.revoked)

/-- The phase facts of context `0` of `p_out`, while it has not been forced out. -/
def OutPhase (hw : Hw) (u : CSys) : Prop :=
  u.ref.ended 0 = false →
  ((u.ctl 0).pc = 11 → ((u.ctl 0).reg 9 = 1 ∧ ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
      ProgCell hw u.ref b g ∧ (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0) ∨
    ((u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).cap 1 = noCap)) ∧
  ((u.ctl 0).pc = 12 → (u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).cap 1 = noCap) ∧
  (((u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨ (u.ctl 0).pc = 16 ∨
      (u.ctl 0).pc = 17) → ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ (u.ctl 0).reg 9 = 1 ∧
      ProgCell hw u.ref b g ∧ (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0) ∧
  (((u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19) → ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
      ProgCell hw u.ref b g) ∧
  ((u.ctl 0).pc = 20 → ((u.ctl 0).reg 9 = 1 ∧ ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
      ProgCell hw u.ref b g ∧ (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0) ∨
    ((u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).cap 1 = noCap)) ∧
  ((u.ctl 0).pc = 21 → (u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).cap 1 = noCap) ∧
  (((u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24) →
    ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ ProgCell hw u.ref b g ∧
      (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0)

/-- The free-start invariant of `p_out`. -/
def InvOutFree (hw : Hw) (u : CSys) : Prop :=
  OutRefInv hw u.ref ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = 9 ∧ CtlBook (u.ctl c)) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧
  CtlBook (u.ctl 0) ∧
  ((u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨ (u.ctl 0).pc = 12 ∨
    (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨ (u.ctl 0).pc = 16 ∨
    (u.ctl 0).pc = 17 ∨ (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 ∨ (u.ctl 0).pc = 20 ∨
    (u.ctl 0).pc = 21 ∨ (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 ∨
    (u.ctl 0).pc = 25 ∨ (u.ctl 0).pc = 26) ∧
  ((u.ctl 0).pc ≠ 9 → (u.ctl 0).reg 3 = 1) ∧
  (((u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15) → (u.ctl 0).reg 0 = 0) ∧
  ((u.ctl 0).pc = 15 → (u.ctl 0).reg 2 = 7) ∧
  OutPhase hw u

/-- A context that has started in an invariant state of `p_out` is context `0`. -/
theorem out_started_eq_zero {hw : Hw} {u : CSys} (hu : InvOutFree hw u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- Putting a new handle and a status into a booked control at label `0` keeps the
    bookkeeping. -/
theorem ctlBook_allocP {l : Ctl} (hl : CtlBook l) {k st : Reg} {cap : Cap} {v lb : Nat}
    (hlb : lb = 0) :
    CtlBook ((((l.withCap k cap).withCapLab k lb).set st v lb)) := by
  obtain ⟨hlab, hcapLab, hmsgLab, hrel, hctlEntries, hmsgOther, hmsg1⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, hctlEntries, ?_, ?_⟩
  · intro x
    show upd l.lab st lb x = 0
    by_cases hx : x = st
    · rw [hx, updAtSelf, hlb]
    · rw [updAtOther _ _ hx]
      exact hlab x
  · intro x
    show upd l.capLab k lb x = 0
    by_cases hx : x = k
    · rw [hx, updAtSelf, hlb]
    · rw [updAtOther _ _ hx]
      exact hcapLab x
  · intro x
    exact hmsgLab x
  · intro x
    show upd l.rel st false x = false
    by_cases hx : x = st
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hrel x
  · intro r hr
    exact hmsgOther r hr
  · intro m hm
    exact hmsg1 m hm

/-- A free admissible start at `p_out` keeps the free-start invariant. -/
theorem invOutFree_init {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : s.dom = M.initDom p_out) (hdur : s.durRegion = durableOfText p_out)
    (hctl : AdmissibleCtl (M.code p_out) ctl) :
    InvOutFree hw ⟨s, ctl, fun _ => 0, []⟩ := by
  have hdom0 : ∀ c, s.dom c = 0 := by
    intro c
    have hdomT : domainsOfText p_out = fun _ => 0 := by
      funext c
      simp only [p_out, domainsOfText_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
      simp only [pOutD]
      rfl
    exact (congrFun hdom c).trans (congrFun hdomT c)
  have hentry : ∀ c, (ctl c).pc = 9 := by
    intro c
    rw [(hctl c).1, out_code_eq hE]
    exact out_entry_elab c
  have hended : ∀ c, s.ended c = false := fun c => congrFun hs.2.2.2.1 c
  have hdurn : s.durRegion = none := hdur.trans pOut_text.2.2.2.2
  obtain ⟨hcells, hword, hheld, hendedeq, hevents, helapsed, hnonces, hkeysUsed,
    hkeysOnce, hlocks, hasked, hmarked, hdurableS, hdirty, hreceived, hprompted, haskedBy,
    hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
    hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner,
    hforced, hshapeLab, harchElapsed, hdevCache, hdevPending⟩ := hs
  have hcellsNone : ∀ b, s.cells b = none := fun b => congrFun hcells b
  have hcellFact : ∀ b cell, s.cells b = some cell → 0 < cell.size ∧
      b + cell.size ≤ 2 ^ 64 ∧ b % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0 ∧
      cell.kind = .data ∧ cell.exec = false ∧ cell.label = 0 ∧
      cell.layout = rawLayout cell.size ∧ cell.owner = 0 := by
    intro b cell hb
    rw [hcellsNone b] at hb
    cases hb
  have hdisjFact : ∀ b b' cell cell', s.cells b = some cell → s.cells b' = some cell' →
      b ≠ b' → cell.state ≠ .freed → cell'.state ≠ .freed →
      b + cell.size ≤ b' ∨ b' + cell'.size ≤ b := by
    intro b b' cell cell' hb _ _ _ _
    rw [hcellsNone b] at hb
    cases hb
  have hsinceFact : ∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
      b ∈ s.sinceStart := by
    intro b cell hb _
    rw [hcellsNone b] at hb
    cases hb
  have hheldFact : ∀ c cap, cap ∈ s.held c → cap.write = true ∧
      ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧
      (cell.state = .live ∨ (cell.state = .quarantined ∧ (cap.loc, cap.gen) ∈ s.revoked)) := by
    intro c cap hcap
    rw [congrFun hheld c] at hcap
    cases hcap
  have hrecvFact : ∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧
      p.2.payload < 2 ^ 64 := by
    intro p hp
    rw [hreceived] at hp
    cases hp
  have hcacheRev : ∀ e ∈ s.devCache, (e.2.1, e.2.2.1) ∈ s.revoked :=
    fun e he => by rw [hdevCache] at he; cases he
  refine ⟨⟨fun c => congrFun hstarted c, hdom0, fun c => (congrFun hstartDom c).trans (hdom0 c),
    hdurn, fun l => congrFun hlocks l, fun l => congrFun hlockRank l,
    fun c l => congrFun (congrFun hticket c) l, fun l => congrFun hserving l,
    fun l => congrFun hnextTicket l, hcellFact, hdisjFact, hsinceFact, hheldFact,
    hshapeLab, hsecret, haskedBy, hasked, hrecvFact, hprompted, hmarked, hnonces,
    hkeysUsed, hkeysOnce, fun c => congrFun hspawner c, hdevPending.1, hcacheRev⟩,
    fun c _ => ⟨hentry c, ctlBook_of_admissible hctl c⟩, fun c _ => hended c,
    ctlBook_of_admissible hctl 0, Or.inl (hentry 0), fun h => by
      rw [hentry 0] at h
      exact absurd rfl h, fun h => by
      rcases h with h | h <;> rw [hentry 0] at h <;> omega, fun h => by
      rw [hentry 0] at h; omega, fun _ => ⟨fun h => by rw [hentry 0] at h; omega, fun h => by
      rw [hentry 0] at h; omega, fun h => by
      rcases h with h | h | h | h | h <;> rw [hentry 0] at h <;> omega,
      fun h => by rcases h with h | h <;> rw [hentry 0] at h <;> omega,
      fun h => by rw [hentry 0] at h; omega, fun h => by
      rw [hentry 0] at h; omega, fun h => by
      rcases h with h | h | h <;> rw [hentry 0] at h <;> omega⟩⟩

end Gabbro.Core.Goal.M1.Ac
