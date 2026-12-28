module

public import Core.Lang.M0a.Proofs.NonVacuous.Hard.B2
public import Core.Lang.M0a.Proofs.Refuted.ListA

/-
  Hardware without a row breaks the leg of machine A the row protects: for each row a run of a refused text with the
  step of the row, by itself or before an access of the program that keeps no leg.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt} {hw : Hw}

/-- A step of the outside or the hardware. -/
theorem outer {u : CSys} {r : Step} (h : OutsideStep (stage.decl (refText ds ss)) hw hw.confined hw.faults hw.crashes
    u.ref r)
    (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm) : stage.step (refText ds ss) hw u (some (.env r))
      ⟨r.apply u.ref, afterOutside (stage.code (refText ds ss)) r u.ctl, u.uarch, u.timeline⟩ :=
  .env h ⟨fun h => h.elim (fun h => absurd h h1) fun h => absurd h h2, fun _ => rfl⟩

theorem Unrowed.run (P : Unrowed ds ss) {es : List (Option CEv)} {u : CSys}
    (h : ReachesBy (stage.step (refText ds ss) hw) (beginAt ds) es u) :
    ReachesBy (stage.step (refText ds ss) hw) (stage.init (refText ds ss)) es u := by
  rw [P.solo.init]
  exact h

theorem offHw_plain : PlainHw offHw := ⟨rfl, rfl, rfl, rfl⟩

/-- One step of the outside or the hardware is a run. -/
theorem Unrowed.outerRun (P : Unrowed ds ss) {r : Step}
    (h : OutsideStep (stage.decl (refText ds ss)) hw hw.confined hw.faults hw.crashes (beginAt ds).ref r)
    (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm) :
    ∃ u, ReachesBy (stage.step (refText ds ss) hw) (stage.init (refText ds ss)) [some (.env r)] u :=
  ⟨_, P.run (.cons _ (outer h h1 h2) (.refl _))⟩

theorem hardA_24 : ∃ p h es u, ¬ stage.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧
    h.noUndeclaredAccess = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    ¬ MemorySafe (stage.start p) (emitted CEv.emit es) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.outerRun (hw := { offHw with noUndeclaredAccess := false }) (r := .undRead 0) ⟨rfl, nought_word⟩
    nofun nofun
  exact ⟨_, _, _, _, P.no, P.well, P.hasNot rfl, rfl, h, fun h => h 0 _ rfl⟩

theorem hardA_25 : ∃ p h es u, ¬ stage.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧
    h.residentPrivate = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    ¬ MemorySafe (stage.start p) (emitted CEv.emit es) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.outerRun (hw := { offHw with residentPrivate := false }) (r := .copyOut 0) ⟨rfl, nought_word⟩
    nofun nofun
  exact ⟨_, _, _, _, P.no, P.well, P.hasNot rfl, rfl, h, fun h => h 0 _ rfl⟩

theorem hardA_26 : ∃ p h es u, ¬ stage.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧
    h.noPhysicalObservation = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    ¬ MemorySafe (stage.start p) (emitted CEv.emit es) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.outerRun (hw := { offHw with noPhysicalObservation := false }) (r := .physObs 0) ⟨rfl, nought_word⟩
    nofun nofun
  exact ⟨_, _, _, _, P.no, P.well, P.hasNot rfl, rfl, h, fun h => h 0 _ rfl⟩

/-- A snapshot of the start. -/
def startSnap : Snap := .ofState (State.empty (fun _ => 0)) (fun _ => ctlAt 1) (fun _ => 0)

/-- A run without a step uses no key. -/
theorem unkeyed_nil {s : State} : CryptoHygienic s [] := by
  have no : ∀ {i : Nat} {r : Step}, ([] : Ref.Run)[i]? = some r → False := fun h => nomatch h
  exact ⟨fun _ _ h => (no h).elim, fun _ _ _ _ _ _ _ _ _ _ h => (no h).elim, fun _ _ _ _ _ _ _ _ _ _ h => (no h).elim,
    fun _ _ _ _ _ _ _ h => (no h).elim⟩

theorem hardA_fork : ∃ p h es u snap, h.noRestore = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.env (.fork snap))] ++ post ∧
      CryptoHygienic (stage.start p) (emitted CEv.emit pre) ∧ ¬ CryptoHygienic (stage.start p) (emitted CEv.emit es))
      := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.outerRun (hw := { offHw with noRestore := false }) (r := .fork startSnap) rfl nofun nofun
  exact ⟨_, _, _, _, _, rfl, h, [], [], rfl, unkeyed_nil, fun h => h.1 0 _ rfl⟩

theorem hardA_27 : ∃ p h es u, ¬ stage.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ h.noRestore = false ∧
    ReachesBy (stage.step p h) (stage.init p) es u ∧ ¬ CryptoHygienic (stage.start p) (emitted CEv.emit es) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.outerRun (hw := { offHw with noRestore := false }) (r := .fork startSnap) rfl nofun nofun
  exact ⟨_, _, _, _, P.no, P.well, P.hasNot rfl, rfl, h, fun h => h.1 0 _ rfl⟩

theorem hardA_flip : ∃ p h es u k v, h.stableHw = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.env (.hwFlip k v))] ++ post ∧ MemorySafe (stage.start p) (emitted CEv.emit pre) ∧
      ¬ MemorySafe (stage.start p) (emitted CEv.emit es)) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.outerRun (hw := offHw) (r := .hwFlip 0 0) (.inl rfl) nofun nofun
  exact ⟨_, _, _, _, 0, 0, rfl, h, [], [], rfl, nofun, fun h => h 0 _ rfl⟩

theorem hardA_28 : ∃ p h es u c d, ¬ (catalogue 28).holds h ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    some (.clockJump c d) ∈ es :=
  ⟨refText idleHead storeText, backHw, _, _, 0, 0, fun ⟨_, _, h⟩ => Nat.not_succ_le_zero 0 (Nat.le_trans
      (Nat.le_min.mpr ⟨Nat.le_add_right 1 _, Nat.le_of_ble_eq_true rfl⟩) ((h 0).2.2 [] [(0, 0)])),
    .cons _ (.clockJump ⟨0, [], Nat.one_pos⟩) (.refl _), .head _⟩

/-- After any step of the hardware context `0` does the first instruction. -/
theorem Unrowed.then (P : Unrowed ds ss) (hh : PlainHw hw) {e : Option CEv} {u : CSys} {i : Instr} {r : Option Step} {l
    : Ctl}
    (h : stage.step (refText ds ss) hw (beginAt ds) e u) (h1 : u.ref.started 0 = true) (h2 : u.ref.ended 0 = false)
    (h3 : (u.ctl 0).ctl = []) (h4 : refInstr ds.length ss (u.ctl 0).pc = some i)
    (h5 : Exec hw u.ref 0 (u.ctl 0) 1 (u.ref.clockTicks hw.isolated 0) i r l) :
    ∃ v, ReachesBy (stage.step (refText ds ss) hw) (stage.init (refText ds ss))
      [e, some (didEv u r i.readsArrival)] v :=
  ⟨_, P.run (.cons _ h (.cons _ (P.solo.act hh h1 h2 h3 h4 h5) (.refl _)))⟩

theorem hardA_29 : ∃ p h es u c pc r v cap, h.stableHw = false ∧ h.cpuFaults = false ∧
    ReachesBy (stage.step p h) (stage.init p) es u ∧ (∃ pre post, es = pre ++ [some (.glitch c pc r v cap)] ++ post ∧
      MemorySafe (stage.start p) (emitted CEv.emit pre) ∧ ¬ MemorySafe (stage.start p) (emitted CEv.emit es)) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.then (hw := offHw) offHw_plain (.glitch (c := 0) (r := 0) (v := 0) (cap := ⟨0, 0, true⟩)
    (fun hf => by cases hf 0 rfl P.solo.inside) (.inr rfl) P.solo.inside rfl rfl) rfl rfl rfl rfl
    (.store 0 0 0 .na 0 1 none ..)
  exact ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, h, [], _, rfl, nofun, fun h => nomatch (h 1 _ rfl).1.1⟩

theorem hardA_skip : ∃ p h es u c pc r v cap npc, h.stableHw = false ∧ h.cpuFaults = false ∧
    ReachesBy (stage.step p h) (stage.init p) es u ∧ (∃ pre post, es = pre ++ [some (.glitchPc c pc r v cap npc)] ++
    post ∧
      MemorySafe (stage.start p) (emitted CEv.emit pre) ∧ ¬ MemorySafe (stage.start p) (emitted CEv.emit es)) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  obtain ⟨u, h⟩ := P.then (hw := offHw) offHw_plain (.glitchPc (c := 0) (r := 0) (v := 0) (cap := ⟨0, 0,
    true⟩) (npc := 1)
    (fun hf => by cases hf 0 rfl P.solo.inside) (.inr rfl) P.solo.inside rfl rfl
    (Nat.one_lt_two_pow (Nat.succ_ne_zero 63))) rfl rfl rfl rfl (.store 0 0 0 .na 0 1 none ..)
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, h, [], _, rfl, nofun, fun h => nomatch (h 1 _ rfl).1.1⟩

theorem hardA_30 : ∃ p h es u d, h.noPartialReset = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    (∃ pre post, es = pre ++ [some (.env (.resetDev d))] ++ post ∧ MemorySafe (stage.start p) (emitted CEv.emit pre) ∧
      ¬ MemorySafe (stage.start p) (emitted CEv.emit es)) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  have hc : Ctl.init (stage.code (refText idleHead storeText)) 0 = ctlAt 1 := congrArg (fun u => u.ctl 0) P.solo.init
  obtain ⟨u, h⟩ := P.then (hw := offHw) offHw_plain (outer (r := .resetDev 0) ⟨rfl, rfl⟩ nofun nofun) rfl rfl
    (congrArg Ctl.ctl hc) ((congrArg (fun c => refInstr 1 storeText c.pc) hc).trans rfl) (.store 0 0 0 .na 0 1 none ..)
  exact ⟨_, _, _, _, 0, rfl, h, [], _, rfl, nofun, fun h => nomatch (h 1 _ rfl).1.1⟩

theorem hardA_warm : ∃ p h es u, h.noPartialReset = false ∧ (h.crashes = true ∨ h.stableHw = false) ∧
    ReachesBy (stage.step p h) (stage.init p) es u ∧ (∃ pre post, es = pre ++ [some (.env .crashWarm)] ++ post ∧
      MemorySafe (stage.start p) (emitted CEv.emit pre) ∧ ¬ MemorySafe (stage.start p) (emitted CEv.emit es)) := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  have hc : Ctl.init (stage.code (refText idleHead storeText)) 0 = ctlAt 1 := congrArg (fun u => u.ctl 0) P.solo.init
  obtain ⟨u, h⟩ := P.then (hw := offHw) offHw_plain (.env (r := .crashWarm)
    (ctl' := Ctl.init (stage.code (refText idleHead storeText))) ⟨.inr rfl, rfl⟩
      ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.2⟩) rfl rfl
    (congrArg Ctl.ctl hc) ((congrArg (fun c => refInstr 1 storeText c.pc) hc).trans rfl) (.store 0 0 0 .na 0 1 none ..)
  exact ⟨_, _, _, _, rfl, .inr rfl, h, [], _, rfl, nofun, fun h => nomatch (h 1 _ rfl).1.1⟩

/-- A message of label one on a channel nobody declared, by a text with an outside party. -/
def leakText : List Stmt := [.send (.num 0) (.num 0) 1 0 false none, .stop]

theorem hardA_31 : ∃ p h es u c base size label kind purpose dur layout exec shape content, h.zeroesFresh = false ∧
    ReachesBy (stage.step p h) (stage.init p) es u ∧ (∃ pre post, emitted CEv.emit es =
      pre ++ [.allocFresh c base size label kind purpose dur layout exec shape content] ++ post ∧
      NoDownFlow (stage.decl p).channelLevel (stage.start p) pre ∧
        ¬ NoDownFlow (stage.decl p).channelLevel (stage.start p) (emitted CEv.emit es)) := by
  have P : Unrowed partyHead leakText := unrowed_of rfl
  have ho : OutsideStep (stage.decl (refText partyHead leakText)) offHw offHw.confined offHw.faults offHw.crashes
      (beginAt partyHead).ref (.allocFresh 1 0 1 0 .data 0 0 (rawLayout 1) false 0 fun _ => 0) :=
    ⟨party_outside P, rfl, rfl, rfl, rfl, .inl rfl, Nat.one_pos, rfl, (party_clearance P).symm, nofun, nofun, nofun,
    rfl,
      rfl, rfl, one_word, fun _ => nought_word, Nat.one_lt_two_pow (Nat.succ_ne_zero 63),
      fun _ hp => nomatch hp⟩
  obtain ⟨u, h⟩ := P.then (hw := offHw) offHw_plain (outer ho nofun nofun) rfl rfl rfl rfl (.send 0 0 1 0 false none ..)
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, h, [], _, rfl, nofun, fun h => ?_⟩
  have h1 : Flows 1 ((stage.decl (refText partyHead leakText)).channelLevel 0) := h 1 _ rfl
  rw [show (stage.decl (refText partyHead leakText)).channelLevel 0 = 0 by
    show ((stage.decl _).channel 0).elim 0 Prod.snd = 0
    rw [show (stage.decl (refText partyHead leakText)).channel 0 = none by
      show channelOfText _ _ = _
      unfold channelOfText
      rw [P.solo.lines]
      rfl]
    rfl] at h1
  cases h1

/-- A write of the outside queues, and a step of the interconnect lands it. -/
theorem queues {r : Step} (P : Unrowed partyHead storeText)
    (h : OutsideStep (stage.decl (refText partyHead storeText)) offHw offHw.confined offHw.faults offHw.crashes
      ((Step.devWrite 1 ⟨0, 0, false⟩ queued).apply (beginAt partyHead).ref) r) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm)
      :
    ∃ u, ReachesBy (stage.step (refText partyHead storeText) offHw) (stage.init (refText partyHead storeText))
      [some (.env (.devWrite 1 ⟨0, 0, false⟩ queued)), some (.env r)] u :=
  ⟨_, P.run (.cons _ (outer ⟨party_outside P, rfl, rfl, nofun, rfl, rfl, rfl, rfl, nought_word, rfl, rfl,
  rfl⟩ nofun nofun)
    (.cons _ (outer h h1 h2) (.refl _)))⟩

theorem hardA_drain : ∃ p h es u, h.dmaCoherent = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    (∃ c via ev, some (.env (.devWrite c via ev)) ∈ es) ∧ ∃ l, some (.env (.drainDev l)) ∈ es := by
  obtain ⟨u, h⟩ := queues (r := .drainDev 0) (unrowed_of rfl) ⟨rfl, _, _, _, .head _, rfl⟩ nofun nofun
  exact ⟨_, _, _, _, rfl, h, ⟨_, _, _, .head _⟩, _, .tail _ (.head _)⟩

theorem hardA_drainTo : ∃ p h es u, h.dmaCoherent = false ∧ ReachesBy (stage.step p h) (stage.init p) es u ∧
    ∃ c via ev v, some (.env (.devWrite c via ev)) ∈ es ∧ some (.env (.drainDevTo c via ev v)) ∈ es := by
  obtain ⟨u, h⟩ := queues (r := .drainDevTo 1 ⟨0, 0, false⟩ queued 0) (unrowed_of rfl)
    ⟨rfl, .head _, rfl, nought_word, nought_word, fun _ => rfl, nofun⟩ nofun nofun
  exact ⟨_, _, _, _, rfl, h, _, _, _, _, .head _, .tail _ (.head _)⟩

end Gabbro.Core.Lang.M0a
