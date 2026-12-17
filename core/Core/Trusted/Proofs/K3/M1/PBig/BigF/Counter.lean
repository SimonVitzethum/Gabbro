module

public import Core.Trusted.Proofs.K3.M1.PBig.Big4.AGuaranteesCounter

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Counterexamples for the unconditioned A-classification of `p_big` (assignment K3-BA1):
  the escape disjunct of `pBig_a_class` cannot be removed for the current invariant and
  segment chain, for three independent reasons, each formalised below at one step.

  (1) An outside allocation by context `1` (for example `1024` words at base `0`, legal
      by `OutsideStep`) creates a cell violating the `cells` field of `PBigInv`, which
      bounds every cell by `512` words. Restricting that field to cells created by
      context `0` (via `State.creator`) repairs this step, but not (2).

  (2) An outside allocation of the whole address word, `2 ^ 64` words at base `0`, is a
      legal `OutsideStep` from the initial state (pageWords `512`). Afterwards no base
      for a `512`-word allocation is disjoint from every live cell, so the key
      allocation at program counter `pBigBase + 5` takes the `allocFail` branch,
      the handle register becomes `noCap`, and `CapLive` (which requires `write`) fails
      there. Every segment that assumes the key handle live from program counter
      `pBigBase + 6` on is therefore unreachable after such a step; an honest
      classification without the escape needs `noCap`-tolerant invariant fields and
      step forms through the whole segment chain, not only a creator restriction.

  (3) An outside access writes its value at `ev.loc`; where it writes a handle word the
      program later reads as `7` (or `0`), the `content` field of `PBigInv` fails after
      the step. The premises of `pBig_a_class` impose no confinement, so such an access
      is a legal `OutsideStep` with an arbitrary handle and location
      (`envAccess_outsideStep_of_unconfined` below); under confinement it is restricted
      to the pages context `1` holds. Away from the three handle words of context `0`
      an outside access does preserve `PBigInv` (proved below).
-/

/-- `noCap` is never a live writable handle, so `CapLive` fails for it at any kind. -/
theorem noCap_not_capLive {s : State} {kind : Kind} {purpose : Nat} :
    ¬ CapLive s noCap kind purpose := by
  intro hcap
  have hw : noCap.write = true := hcap.2.1
  have hfalse : noCap.write = false := rfl
  rw [hfalse] at hw
  cases hw

/-- An outside write access puts its value at `ev.loc` in the successor state. -/
theorem envAccess_word {s : State} {cap : Cap} {ev : Event} {a : Option Msg}
    {dur : Nat} (hk : ev.kind = .write) :
    (Step.apply s (.access 1 cap ev a dur)).word ev.loc = ev.value := by
  simp only [Step.apply]
  rw [hk]
  show (upd s.word ev.loc ev.value) ev.loc = ev.value
  exact updAtSelf _ _ _

/-- An outside write to a handle word that held `7` destroys that word fact. -/
theorem envAccess_breaks_seven {u : CSys} {cap : Cap} {ev : Event} {a : Option Msg}
    {dur : Nat} (hk : ev.kind = .write) (hloc : ev.loc = ((u.ctl 0).cap 1).loc)
    (hval : ev.value ≠ 7) (hseven : u.ref.word ((u.ctl 0).cap 1).loc = 7) :
    (Step.apply u.ref (.access 1 cap ev a dur)).word ((u.ctl 0).cap 1).loc ≠ 7 := by
  rw [← hloc, envAccess_word hk]
  exact hval

/-- An outside access away from the three handle words of context `0` preserves the
    current `PBigInv`: it changes only the word map (content), the event list, and
    bookkeeping the invariant does not read. -/
theorem pBigInv_envAccess {u : CSys} (hu : PBigInv u) {cap : Cap} {ev : Event}
    {a : Option Msg} {dur : Nat} (hk : ev.kind = .write)
    (h1 : ev.loc ≠ ((u.ctl 0).cap 1).loc) (h2 : ev.loc ≠ ((u.ctl 0).cap 2).loc)
    (h4 : ev.loc ≠ ((u.ctl 0).cap 4).loc) :
    PBigInv ⟨Step.apply u.ref (.access 1 cap ev a dur), u.ctl, u.uarch, u.timeline⟩ := by
  have hword : ∀ l, l ≠ ev.loc →
      (Step.apply u.ref (.access 1 cap ev a dur)).word l = u.ref.word l := by
    intro l hl
    simp only [Step.apply]
    rw [hk]
    show (upd u.ref.word ev.loc ev.value) l = u.ref.word l
    exact updAtOther _ _ hl
  refine ⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
    hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1,
    hu.capDistinct, ⟨?_, ?_⟩, hu.marked, hu.askedCount, hu.noncesWeak,
    hu.noncesStrict, hu.keysUsedWeak, hu.keysUsedStrict, hu.keysOnceWeak,
    hu.keysOnceStrict, hu.ticketLocks, hu.received, hu.msgFacts⟩
  · intro h
    have hw := hword _ (fun he => h1 he.symm)
    exact ⟨hw.trans (hu.content.1 h).1,
      fun hpc => (hword _ (fun he => h4 he.symm)).trans ((hu.content.1 h).2 hpc)⟩
  · intro h
    exact (hword _ (fun he => h2 he.symm)).trans (hu.content.2 h)

/-- An outside allocation creates its cell at the base, live, of the allocated size. -/
theorem envAlloc_cell {s : State} {size : Nat} :
    ∃ cell, (Step.apply s (.alloc 1 0 size 0 .data 0 0 (rawLayout size) false)).cells 0 =
        some cell ∧
      cell.size = size ∧ cell.state = .live ∧ cell.label = 0 ∧ cell.exec = false := by
  refine ⟨⟨size, s.dom 1, (s.cells 0).elim 0 (fun cell => cell.gen + 1), 0, .data, 0,
      .live, rawLayout size, false⟩, ?_, rfl, rfl, rfl, rfl⟩
  simp only [Step.apply, updAtSelf]

/-- The creator field records context `1` for a cell allocated over an empty base. -/
theorem envAlloc_creator {s : State} (h0 : s.cells 0 = none) {size : Nat} :
    (Step.apply s (.alloc 1 0 size 0 .data 0 0 (rawLayout size) false)).creator 0 0 = 1 := by
  have hg : (s.cells 0).elim 0 (fun cell : Cell => cell.gen + 1) = 0 := by
    rw [h0]
    rfl
  show (if (0 : Nat) = 0 ∧ (0 : Nat) = (s.cells 0).elim 0 (fun cell : Cell => cell.gen + 1)
      then 1 else s.creator 0 0) = 1
  rw [hg]
  exact if_pos ⟨rfl, rfl⟩

/-- After an outside allocation of more than `512` words at base `0`, the `cells` field
    of `PBigInv` (every cell at most `512` words) fails, whatever the rest of the state. -/
theorem not_pBigInv_envAlloc {s : State} {ctl : Ctx → Ctl} {uarch : Nat → Nat}
    {timeline : List (Ctx × Domain × Nat)} {size : Nat} (hsize : 512 < size) :
    ¬ PBigInv ⟨Step.apply s (.alloc 1 0 size 0 .data 0 0 (rawLayout size) false), ctl, uarch,
      timeline⟩ := by
  intro hInv
  obtain ⟨cell, hcell, hsz, -, -, -⟩ := envAlloc_cell (s := s) (size := size)
  have h := hInv.cells 0 cell hcell
  rw [hsz] at h
  have hle : size ≤ 512 := h.1.2
  omega

/-- The outside allocation of the whole address word at base `0` is a legal
    `OutsideStep` from the initial state of `p_big` on hardware with `512`-word pages:
    the initial state has no cell and no durable region, and the size is a whole
    number of pages within the address word. -/
theorem envAlloc_huge_outsideStep {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hpw : h.pageWords = 512) :
    OutsideStep (Decl.ofText p_big) h h.confined h.faults h.crashes (M.init p_big).ref
      (.alloc 1 0 (2 ^ 64) 0 .data 0 0 (rawLayout (2 ^ 64)) false) := by
  obtain ⟨hOutPair, -, -, -, -, -, -, -, -, -, -, -, -, hClr, -, -, -, -, -⟩ := pBig_declAt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable, -⟩ := pBig_declAt
  have hinit : M.init p_big =
      codeInit (elaborateText p_big) (domainsOfText p_big) none := by
    simp only [CodeModel.init, pBig_code_eq hM, CodeModel.initDom, hdurable]
  refine ⟨hOutPair.1, rfl, rfl, pow_pos (by omega) 64, rfl, (hClr 1).symm, ?_, ?_, ?_, rfl,
    ?_, ?_, by omega⟩
  · intro b n hb
    rw [hinit] at hb
    cases hb
  · intro b cell hb _
    rw [hinit] at hb
    cases hb
  · intro cell hb
    rw [hinit] at hb
    cases hb
  · simp only [Nat.zero_mod]
  · rw [hpw, show (2 ^ 64 : Nat) = 2 ^ 55 * 512 by
      rw [show (64 : Nat) = 55 + 9 from rfl, pow_add]; rfl]
    omega

/-- From the initial state of `p_big`, the legal whole-word outside allocation above
    leaves the invariant: the successor state does not keep `PBigInv`. -/
theorem pBigInv_init_envAlloc_huge {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hpw : h.pageWords = 512) :
    OutsideStep (Decl.ofText p_big) h h.confined h.faults h.crashes (M.init p_big).ref
        (.alloc 1 0 (2 ^ 64) 0 .data 0 0 (rawLayout (2 ^ 64)) false) ∧
      ¬ PBigInv ⟨Step.apply (M.init p_big).ref
        (.alloc 1 0 (2 ^ 64) 0 .data 0 0 (rawLayout (2 ^ 64)) false), (M.init p_big).ctl,
        (M.init p_big).uarch, (M.init p_big).timeline⟩ := by
  have h512 : 512 < 2 ^ 64 := by
    rw [show (2 ^ 64 : Nat) = 512 * 2 ^ 55 by
      rw [show (64 : Nat) = 9 + 55 from rfl, pow_add]; rfl]
    have hpos : 0 < 2 ^ 55 := pow_pos (by omega) 55
    omega
  exact ⟨envAlloc_huge_outsideStep hM hpw, not_pBigInv_envAlloc h512⟩

/-- Where a live cell of the whole address word stands at base `0`, no base admits a
    further positive allocation: every base overlaps that cell or runs past the word.
    This is the side condition of the `allocFail` execution rule, for the key
    allocation at program counter `pBigBase + 5` (size register `0`). -/
theorem exec_allocFail_of_cover {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {layout : Nat → Option (Nat × Nat)} {cell : Cell}
    (hcell : s.cells 0 = some cell) (hsize : cell.size = 2 ^ 64)
    (hlive : cell.state ≠ .freed) (hpos : 0 < l.reg 0) :
    Exec hw s c l d tl (.alloc 1 0 0 1 3 layout false)
      (some (.allocFail c (l.reg 0) 0 (kindOf 1) 3 d layout false))
      ((l.withCap 1 noCap).withCapLab 1 (joinLabel (l.lab 0) l.ctlLab)) := by
  apply Exec.allocFail
  refine Or.inr (fun hbase => ?_)
  obtain ⟨base, _, hdisj, _, hfit, _⟩ := hbase
  have h := hdisj 0 cell hcell hlive
  rw [hsize] at h
  rcases h with h | h
  · have hle1 : base + l.reg 0 ≤ 2 ^ 64 := hfit
    have hle2 : 2 ^ 64 ≤ base := h
    omega
  · have hle : base + l.reg 0 ≤ 0 := h
    omega

/-- The handle register `1` after that failed allocation holds `noCap`. -/
theorem allocFail_cap1 {l : Ctl} {x : Nat} :
    ((l.withCap 1 noCap).withCapLab 1 x).cap 1 = noCap := rfl

/-- Hence after that failed allocation the key handle of `p_big` is not live, so the
    `capLive1` clause of `PBigInv` at program counters `pBigBase + 6` to
    `pBigBase + 10` (and every clause reading it) cannot hold of the successor. -/
theorem allocFail_not_capLive {s : State} {ctl : Ctl} {x : Nat} :
    ¬ CapLive s (((ctl.withCap 1 noCap).withCapLab 1 x).cap 1) .key 3 := by
  rw [allocFail_cap1]
  exact noCap_not_capLive

/-- The instruction at program counter `pBigBase + 5` of `p_big` is the key allocation
    (register `1`, size register `0`, label `0`, kind `1`, purpose `3`). -/
theorem pBig_instr_alloc5 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    (M.code p_big).instr (pBigBase + 5) =
      some (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false) := by
  have hs : pBigS[5]? = some (.alloc (.num 1) (.num 0) 0 1 3 false) := by
    have h1 := pBigS_cryptoWrap (k := 1) (show 1 < 9 by omega)
    exact h1
  have hh := pBig_instr_at hM hs
  simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
  rw [pBig_code_eq hM]
  exact hh

/-- Without confinement of context `1`, an outside write access is a legal
    `OutsideStep` for every handle, location and value the event fields allow; the
    model imposes no further condition. The premises of `pBig_a_class` do not include
    confinement. -/
theorem envAccess_outsideStep_of_unconfined {decl : Decl} {hw : Hw} {conf : Ctx → Bool}
    {faults crashes : Bool} {s : State} {cap : Cap} {ev : Event} {a : Option Msg} {dur : Nat}
    (hout : decl.outside 1 = true) (hconf : conf 1 = false)
    (hctx : ev.ctx = 1) (hk : ev.kind = .write) (hord : ev.order = .rlx)
    (hrf : ev.rf = none) (hlab : ev.label = 0) (ha : a = none) (hdur : dur = 0)
    (hval : ev.value < 2 ^ 64) :
    OutsideStep decl hw conf faults crashes s (.access 1 cap ev a dur) := by
  simp only [OutsideStep]
  refine ⟨hout, ?_, hctx, hk, hord, hrf, hlab, ha, hdur, hval⟩
  intro hc
  rw [hconf] at hc
  cases hc

/-- Such an access to the first handle word of context `0`, at the program counters
    where `PBigInv` reads that word as `7`, destroys that `content` fact. -/
theorem envAccess_breaks_content1 {u : CSys} (hu : PBigInv u) {cap : Cap} {ev : Event}
    {a : Option Msg} {dur : Nat} (hk : ev.kind = .write)
    (hloc : ev.loc = ((u.ctl 0).cap 1).loc) (hval : ev.value ≠ 7)
    (hpc : pBigBase + 82 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 83) :
    (Step.apply u.ref (.access 1 cap ev a dur)).word ((u.ctl 0).cap 1).loc ≠ 7 :=
  envAccess_breaks_seven hk hloc hval (hu.content.1 hpc).1

end Gabbro.Core.Goal.M1
