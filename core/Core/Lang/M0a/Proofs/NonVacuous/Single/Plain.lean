module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.Refuted.ListA3
public import Core.Lang.M0a.Proofs.NonVacuous.Hard.Base
public import Core.Lang.M0a.Proofs.Place.Words

/-
  Refused texts of one context that break one property of machine A over all runs: whole units, progress, going on,
  declared shares, and the masking of faults.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

theorem shaky_plain (p : String) (f : Bool) : PlainHw (shakyHw p f) := ⟨rfl, rfl, rfl, rfl⟩

/-- A header with every row. -/
abbrev oneHead : List DeclLine := fullHead [.budget 0 0]

/-- A cell shared with the outside party `1`, and its word written by its number, through no handle. -/
def openStore : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false,
  .share (.num 0) (.num 1), .const (.num 4) 8, .store (.num 5) (.num 4) (.num 3) .na 0 1 none, .stop]

/-- **A plain store, and a write of the same word by an outside party before anything of the store shows: the words of
    a unit are met inside it.** -/
theorem openStore_met {D : List DeclLine} (hD : D = fullHead raceHead ∨ D = faultyHead (.faults 1 none :: raceHead))
    (S : Solo D openStore) (f : Bool) :
    ¬ stage.RefinesA (refText D openStore) (shakyHw (refText D openStore) f) (stage.init (refText D openStore)) := by
  intro h
  rw [S.init] at h
  have ho : (stage.decl (refText D openStore)).outside 1 = true := by
    unfold CodeModel.decl Decl.ofText
    dsimp only
    rw [S.lines]
    rcases hD with rfl | rfl <;> rfl
  have h3 : ∃ tr t, IdealRun.Path (impl stage (refText D openStore) (shakyHw (refText D openStore) f)) (beginAt D)
      tr t ∧ (∀ l v, some (.env (.fault l v)) ∉ tr.map fun x => x.2.map Prod.fst) ∧
      ¬ IdealRun.WholeUnits (impl stage (refText D openStore) (shakyHw (refText D openStore) f)) tr := by
    rcases hD with rfl | rfl
    all_goals
      refine ⟨_, _, .cons ⟨_, S.act (shaky_plain _ f) rfl rfl rfl rfl (.const ..), rfl⟩ <|
        .cons ⟨_, S.act (shaky_plain _ f) rfl rfl rfl rfl
          (.allocS _ _ _ _ _ _ _ _ 8 Nat.one_pos
            (fun _ h => absurd (show 1 % 512 = 0 from h) (by omega)) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
            (Hw.inPool_none rfl)),
          rfl⟩ <|
        .cons ⟨_, S.act (shaky_plain _ f) rfl rfl rfl rfl (.share ..), rfl⟩ <|
        .cons ⟨_, S.act (shaky_plain _ f) rfl rfl rfl rfl (.const ..), rfl⟩ <|
        .cons ⟨_, S.act (shaky_plain _ f) rfl rfl rfl rfl (.store ..), rfl⟩ <|
        .cons ⟨_, .env (r := .access 1 ⟨8, 0, true⟩ { raceEvent with loc := 8 } none 0)
          ⟨ho, fun _ => rfl, fun _ => open_reach rfl rfl rfl rfl nofun rfl rfl rfl (by omega) rfl rfl rfl,
          rfl, .inl rfl, rfl, rfl,
            rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, Nat.two_pow_pos 64, nofun⟩
          ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩, rfl⟩ (.nil _), ?_, fun h => ?_⟩
      · intro l v hm
        repeat (cases hm with | tail _ hm => ?_)
        cases hm
      · obtain ⟨k, z, _, h4, _⟩ := h 0 4 5 8 _ _ rfl rfl rfl rfl nofun nofun rfl rfl
        omega
  obtain ⟨tr, t, h4, h5, h6⟩ := h3
  exact h6 (h tr t h4 fun _ _ _ => ⟨[], Nat.zero_le _, fun l v hm => absurd hm (h5 l v)⟩)

theorem refines_broken : ∃ p h, RefusedOn stage p h ∧ ¬ stage.RefinesA p h (stage.init p) :=
  have F := full_of (ds := fullHead raceHead) (ss := openStore) rfl
  ⟨_, _, F.refused false, openStore_met (.inl rfl) F.solo false⟩

/-- The same on hardware on which a word of memory may change of its own. -/
theorem refines_shaky : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ Selects stage p ∧ stage.rowsHold p h ∧
    h.faults = true ∧ ¬ stage.RefinesA p h (stage.init p) :=
  have F := full_of (ds := faultyHead (.faults 1 none :: raceHead)) (ss := openStore) rfl
  ⟨_, _, F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, F.shaky rfl true, rfl, openStore_met (.inr rfl) F.solo true⟩

/-- A text that never leaves its first instruction. -/
def spinText : List Stmt := [.jump 26, .const (.num 0) 0, .stop]

/-- Hardware on which only the instructions of a context move its control. -/
structure Unmoved (h : Hw) : Prop where
  crashes : h.crashes = false
  stable : h.stableHw = true
  resets : h.noPartialReset = true
  registers : h.cpuFaults = false
  declared : h.noUndeclaredAccess = true
  restores : h.noRestore = true
  observed : h.noPhysicalObservation = true

theorem refHw_unmoved (p : String) : Unmoved (refHw p false) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Unmoved.outside {h : Hw} (H : Unmoved h) {d : Decl} {conf : Ctx → Bool} {f : Bool} {s : State} {r : Step}
    (h1 : OutsideStep d h conf f h.crashes s r) : r ≠ .crash ∧ r ≠ .crashWarm ∧ ∀ c, r ≠ .resetDev c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h1 : h.crashes = true ∨ h.stableHw = false := h1
    rw [H.crashes, H.stable] at h1
    rcases h1 with h1 | h1 <;> cases h1
  · rintro rfl
    have h1 : (h.crashes = true ∨ h.stableHw = false) ∧ h.noPartialReset = false := h1
    rw [H.resets] at h1
    cases h1.2
  · rintro c rfl
    have h1 : h.noPartialReset = false ∧ s.started c = true := h1
    rw [H.resets] at h1
    cases h1.1

/-- On such hardware a step leaves the control of a context as it is, or is an instruction of it. -/
theorem Unmoved.step {h : Hw} (H : Unmoved h) {code : Code} {decl : Decl} {u v : CSys}
    {e : Option CEv} (hs : CStep code decl h u e v) (c : Ctx) :
    v.ctl c = u.ctl c ∧ (∀ r a d cell w rd, e ≠ some (.act c r a d cell w rd)) ∨
      ∃ r a d cell w rd i, e = some (.act c r a d cell w rd) ∧ code.instr (u.ctl c).pc = some i ∧
        Exec h u.ref c ((u.ctl c).atJoin code) d (u.ref.clockTicks h.isolated c) i r (v.ctl c) := by
  have no : ∀ {b : Bool} {P : Prop}, b = false → b = true → P := fun h1 h2 => by rw [h1] at h2; cases h2
  cases hs with
  | @act c' i r l h1 h2 h3 h4 h5 h6 =>
    by_cases hc : c = c'
    · subst hc
      refine .inr ⟨_, _, _, _, _, _, i, rfl, h5, ?_⟩
      rw [show ∀ (a : State) b d, (CSys.mk a (upd u.ctl c l) b d).ctl c = l from fun _ _ _ => if_pos rfl]
      exact h6
    · refine .inl ⟨if_neg hc, fun _ _ _ _ _ _ he => ?_⟩
      cases he
      exact hc rfl
  | @env r ctl' h1 h2 =>
    refine .inl ⟨?_, fun _ _ _ _ _ _ he => (by injection he with he; cases he)⟩
    obtain ⟨h3, h4, h5⟩ := H.outside h1
    rw [h2.2 ⟨h3, h4⟩]
    cases r with
    | crash => exact (h3 rfl).elim
    | crashWarm => exact (h4 rfl).elim
    | resetDev d => exact (h5 d rfl).elim
    | _ => rfl
  | spec | noise | clockJump => exact .inl ⟨rfl, fun _ _ _ _ _ _ he => (by injection he with he; cases he)⟩
  | glitch _ h1 | glitchPc _ h1 => exact h1.elim (no H.registers) fun h => no h H.stable
  | undSet _ h1 => exact no h1 H.declared
  | restore h1 => exact no h1 H.restores
  | undRegRead h1 => exact no h1 H.declared
  | physObsCF h1 => exact no h1 H.observed

theorem spin_instr (S : Solo oneHead spinText) :
    (stage.code (refText oneHead spinText)).instr 26 = some (.jump 26) := S.instr 26

/-- The context stays where it is, and nothing it does shows. -/
theorem spin_stays (S : Solo oneHead spinText) {h : Hw} (H : Unmoved h) {u v : CSys} {e : Option CEv}
    (hs : stage.step (refText oneHead spinText) h u e v) (hp : (u.ctl 0).pc = 26) :
    (v.ctl 0).pc = 26 ∧ ∀ r a d cell w rd, e ≠ some (.act 0 (some r) a d cell w rd) := by
  rcases H.step hs 0 with ⟨h1, h2⟩ | ⟨r, a, d, cell, w, rd, i, rfl, h1, h2⟩
  · rw [h1]
    exact ⟨hp, fun _ => h2 _⟩
  · rw [hp, spin_instr S] at h1
    cases h1
    generalize v.ctl 0 = l at h2 ⊢
    cases h2
    refine ⟨rfl, fun _ _ _ _ _ _ h => ?_⟩
    injection h with h
    injection h with _ h
    cases h

theorem spin_reach (S : Solo oneHead spinText) {h : Hw} (H : Unmoved h) {u v : CSys} {es : List (Option CEv)}
    (hr : ReachesBy (stage.step (refText oneHead spinText) h) u es v) (hp : (u.ctl 0).pc = 26) :
    (v.ctl 0).pc = 26 := by
  induction hr with
  | refl => exact hp
  | cons _ h1 _ ih => exact ih (spin_stays S H h1 hp).1

/-- A context that stands at a jump waits for nobody. -/
theorem spin_waits (S : Solo oneHead spinText) {u : CSys} (hp : (u.ctl 0).pc = 26) (dev : Ctx → Bool) :
    ¬ Waiting (stage.code (refText oneHead spinText)) dev u 0 := by
  have hi := spin_instr S
  rw [← hp] at hi
  intro h
  cases h with
  | answer _ h1 | lock _ h1 | join _ h1 | poll _ h1 | pollAsked _ h1 | preempt _ h1 => cases h1.symm.trans hi

/-- **A context that jumps for ever goes on to nothing.** -/
theorem continues_broken : ∃ p h, RefusedOn stage p h ∧ ¬ stage.Continues p h := by
  have F := full_of (ds := oneHead) (ss := spinText) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, fun h => ?_⟩
  have h : stage.ContinuesFrom _ _ (stage.init _) := h
  rw [S.init] at h
  rcases h [] _ 0 (.refl _) (fun _ _ _ => ⟨[], Nat.zero_le _, fun _ _ h => nomatch h⟩) rfl S.inside (S.device 0)
    rfl with h1 | ⟨es, u', r, v, d, cell, w, rd, t, h1, _, _, _, _, _, h2, _⟩
  · exact spin_waits S rfl _ h1
  · exact (spin_stays S (refHw_unmoved _) h2 (spin_reach S (refHw_unmoved _) h1 rfl)).2 _ _ _ _ _ _ rfl

/-- The states of the run that jumps for ever. -/
def spinning : Nat → CSys
  | 0 => beginAt oneHead
  | n + 1 => (spinning n).did none { (spinning n).ctl 0 with pc := 26 } false

/-- What holds along it. -/
theorem spinning_at : ∀ n, (spinning n).ref.started = (State.empty (fun _ => 0) none).started ∧
    (spinning n).ref.ended 0 = false ∧ (spinning n).ref.devPending = [] ∧ (spinning n).ctl 0 = ctlAt 26
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := spinning_at n
    refine ⟨h1, h2, h3, ?_⟩
    show (upd (spinning n).ctl 0 { (spinning n).ctl 0 with pc := 26 }) 0 = _
    rw [show (upd (spinning n).ctl 0 { (spinning n).ctl 0 with pc := 26 }) 0 = _ from if_pos rfl, h4]
    rfl

theorem spinning_run (S : Solo ds spinText) (hl : ds.length = 26) (n : Nat) :
    stage.step (refText ds spinText) (refHw (refText ds spinText) false) (spinning n)
      (some (didEv (spinning n) none false)) (spinning (n + 1)) := by
  obtain ⟨h1, h2, _, h4⟩ := spinning_at n
  refine S.act (i := .jump 26) (refHw_steady _ _) (by rw [h1]; rfl) h2 (by rw [h4]; rfl) (by rw [hl, h4]; rfl) ?_
  exact .jump 26

/-- The run that jumps for ever is fair, and shows no fault. -/
theorem spinning_fair (S : Solo oneHead spinText) {p : String} (hp : p = refText oneHead spinText) :
    IsInfRun (stage.code p) (stage.decl p) (refHw p false) (stage.init p) spinning
      (fun n => some (didEv (spinning n) none false)) ∧
    FairRun (stage.code p) (stage.decl p) (refHw p false) spinning (fun n => some (didEv (spinning n) none false)) ∧
    ∀ n, WithinEnvelope (stage.decl p) ((List.range n).map fun n => some (didEv (spinning n) none false)) := by
  subst hp
  refine ⟨⟨S.init.symm, fun n => .inl (spinning_run S rfl n)⟩, ⟨fun _ _ _ _ _ => nofun, fun c _ hc n => ?_,
    fun _ _ h => nomatch h⟩, fun n k pt _ => ⟨[], Nat.zero_le _, fun l v hm => ?_⟩⟩
  · obtain ⟨m, _, r, v, d, cell, w, rd, t, h1⟩ := hc 0
    have h2 : (spinning m).ref.started c = true := by
      cases h1 with
      | act _ _ h => exact h
    rw [(spinning_at m).1] at h2
    have h3 : c = 0 := decide_eq_true_iff.mp h2
    subst h3
    exact ⟨n, Nat.le_refl _, _, _, _, _, _, _, rfl⟩
  · obtain ⟨_, _, h⟩ := List.mem_map.mp hm
    cases h

/-- **The run that jumps for ever is fair, and its context does not advance.** -/
theorem progress_broken : ∃ p h, RefusedOn stage p h ∧
    ∃ state label, IsInfRun (stage.code p) (stage.decl p) h (stage.init p) state label ∧
      FairRun (stage.code p) (stage.decl p) h state label ∧ ¬ stage.Progresses p state label := by
  have F := full_of (ds := oneHead) (ss := spinText) rfl
  have S := F.solo
  obtain ⟨hr, hf, he⟩ := spinning_fair S rfl
  refine ⟨_, _, F.refused false, _, _, hr, hf, fun h => ?_⟩
  obtain ⟨m, _, h1⟩ := h he ⟨0, fun _ _ => ⟨nofun, nofun, nofun, nofun, nofun⟩⟩ 0 0 rfl S.inside (S.device 0) rfl
  rcases h1 with (⟨_, _, _, _, _, _, h1, _⟩ | h1) | h1 | ⟨_, _, _, h1 | h1⟩
  · cases h1
  · exact spin_waits S (by rw [(spinning_at m).2.2.2]; rfl) _ h1
  · rw [(spinning_at m).2.1] at h1
    cases h1
  · cases h1
  · cases h1

/-- **The run that jumps for ever is fair, and its context never ends.** -/
theorem finishes_broken : ∃ p h, RefusedOn stage p h ∧
    ∃ state label, IsInfRun (stage.code p) (stage.decl p) h (stage.init p) state label ∧
      FairRun (stage.code p) (stage.decl p) h state label ∧ ¬ stage.Finishes p state label := by
  have F := full_of (ds := oneHead) (ss := spinText) rfl
  have S := F.solo
  obtain ⟨hr, hf, he⟩ := spinning_fair S rfl
  refine ⟨_, _, F.refused false, _, _, hr, hf, fun h => ?_⟩
  obtain ⟨m, _, h1⟩ := h he 0 (fun _ _ => ⟨nofun, nofun, nofun, nofun, nofun⟩) 0 0 (Nat.le_refl _) rfl
    S.inside (S.device 0) (by field S)
  rcases h1 with h1 | h1
  · rw [(spinning_at m).2.1] at h1
    cases h1
  · exact spin_waits S (by rw [(spinning_at m).2.2.2]; rfl) _ (h1 m (Nat.le_refl _))

/-- **A context whose share is one step, and whose first step shows nothing.** -/
theorem share_broken : ∃ p h, RefusedOn stage p h ∧
    ¬ SharesKept (stage.code p) (stage.decl p) h (stage.init p) (deviceCtx p) (WithinEnvelope (stage.decl p)) := by
  have F := full_of (ds := fullHead [.share 0 1]) (ss := [.const (.num 0) 0, .stop]) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, fun h => ?_⟩
  rw [S.init] at h
  have hi : (stage.code (refText (fullHead [.share 0 1]) [.const (.num 0) 0, .stop])).instr 26 = some (.const 0 0) :=
    S.instr 26
  rcases h.1 [] _ 0 1 (.refl _) (fun _ _ _ => ⟨[], Nat.zero_le _, fun _ _ h => nomatch h⟩) rfl S.inside (S.device 0) rfl
    (by field S) Nat.one_pos with h1 | ⟨es, u', st, v, d, cell, w, rd, t, h1, h2, _, h3, _⟩
  · cases h1 with
    | answer _ h1 | lock _ h1 | join _ h1 | poll _ h1 | pollAsked _ h1 | preempt _ h1 => cases h1.symm.trans hi
  · cases List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp h2)
    cases h1
    obtain ⟨i, l, h4, _, h5⟩ := acted h3
    cases h4.symm.trans hi
    cases h5

/-- **A text that marks the detection of a fault without one.** -/
theorem masked_broken : ∃ p h k pt, ¬ stage.accepts p ∧ WellFormedText p ∧ Selects stage p ∧ stage.rowsHold p h ∧
    (stage.decl p).faults = some (k, pt) ∧ ¬ Axiomatic.FaultsMasked (stage.execsA p h) (stage.decl p).outside k pt := by
  have F := full_of (ds := fullHead [.faults 1 (some 5)]) (ss := [.mark 5, .const (.num 0) 0, .stop]) rfl
  have S := F.solo
  refine ⟨_, _, 1, some 5, F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, F.crash false, by field S, fun h => ?_⟩
  have h1 := h.1 5 rfl _ ⟨_, _, by rw [S.init]; exact S.one (refHw_steady _ _) rfl (.mark 5), rfl⟩
  rw [S.start, S.dom, S.durable] at h1
  exact h1 (fun i l v he => by
    have := noEv (ds := fullHead [.faults 1 (some 5)])
      (p := fun e => match e with | .fault .. => true | _ => false) rfl he
    cases this) 0 0 rfl

end Gabbro.Core.Lang.M0a
