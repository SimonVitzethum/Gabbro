module

public import Core.Trusted.Proofs.K3.RefinesA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Steps of the ideal-construction machine at `p0`: classification of labels and program counters
  (`implStep_p0_class`), of paths, the steps that exist at the two program counters, being at
  the end of a unit, and the permutation and visible-count facts about hoists and units.
-/

/-- Classification of a step of the ideal-construction machine at `p0` from an invariant state:
    the successor keeps the invariant, the label is a classified label, a send stands at program
    counter `0` and moves to `1`, a jump stands at `1` and moves to `0`, a noise step has the
    constructor successor, the environment, transient and noise steps keep the program counter,
    and a crash resets it to `0`. -/
theorem implStep_p0_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {l : Option (CEv × Bool)} {v : CSys}
    (hstep : (impl M0 p0 h).step u l v) :
    P0Inv v ∧ P0LabelForm l ∧
    (l = some sendLabel → (u.ctl 0).pc = 0 ∧ (v.ctl 0).pc = 1) ∧
    (l = some jumpLabel → (u.ctl 0).pc = 1 ∧ (v.ctl 0).pc = 0) ∧
    (∃ cell w, l = some (noiseLabel cell w) ∧
      v = ⟨u.ref, u.ctl, upd u.uarch cell w, u.timeline⟩) ∧
    (((∃ m, l = some (.env (.recv 0 m), false)) ∨ (∃ x, l = some (.env (.writeBack x), false)) ∨
      (∃ pc n sc ds, l = some (.spec 0 pc n 0 0 sc ds, false)) ∨
      (∃ cell w, l = some (noiseLabel cell w))) → (v.ctl 0).pc = (u.ctl 0).pc) ∧
    (l = some (.env .crash, false) → (v.ctl 0).pc = 0) := by
  obtain ⟨e', w, hcstep, hl⟩ := hstep
  set hw' : Hw := { h with isolated := fun _ => false, wall := w } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  obtain ⟨hinv, -, -⟩ := cstep_p0_class hf' hc' hu hcstep
  cases hcstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := p0_ctx_eq_zero hu hstarted
    subst hc0
    obtain ⟨hregA, hlabA, hctlLabA⟩ := atJoin_reg0 hu
    have haj := ctl_atJoin_fields (hu.2.2.2 0 0).2.2.2.2.2.2.2.2 (M0.code p0)
    obtain (⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩) := p0_code_instr_cases _ _ hinstr
    · cases hexec
      have hro : ∀ (m : Msg) (au : Option Msg) (rel vv : Bool) (d cell w : Nat),
          readsOthers (M0.code p0) u (.act 0 (some (.send 0 m 0 rel au)) vv d cell w) = false :=
        fun m au rel vv d cell w => rfl
      have hsend : l = some sendLabel := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, sendLabel, hro]
        simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel_zero_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false]
      refine ⟨hinv, Or.inl hsend, ?_, fun hj => ?_, fun hn => ?_, fun he => ?_, fun hcr => ?_⟩
      · intro _
        refine ⟨hpc0, ?_⟩
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 1
        rw [haj.1, hpc0]
      · rw [hsend] at hj
        simp only [sendLabel, jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · obtain ⟨cell, w, hln, -⟩ := hn
        rw [hsend] at hln
        simp only [sendLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hsend] at hm <;>
          simp only [sendLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
      · rw [hsend] at hcr
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · cases hexec
      have hjump : l = some jumpLabel := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, Option.map_none, jumpLabel]
        simp only [visibleTo]
        have hinstr1 : (M0.code p0).instr 1 = some (.jump 0) := by
          rw [p0_code_instr]
        have hro : readsOthers (M0.code p0) u (.act 0 none false
            (hw'.dur (.jump 0) (u.uarch (hw'.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.jump 0))) (hw'.timingCell (u.ref.dom 0))
            (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump 0)
              (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 0 }) (.jump 0)))) =
            false := by
          simp only [readsOthers, hpc1, hinstr1]
        rw [hro]
      refine ⟨hinv, Or.inr (Or.inl hjump), fun hs2 => ?_,
        fun _ => ⟨hpc1, by simp only [upd, ↓reduceIte]⟩,
        fun hn => ?_, fun he => ?_, fun hcr => ?_⟩
      · rw [hjump] at hs2
        simp only [sendLabel, jumpLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · obtain ⟨cell, w, hln, -⟩ := hn
        rw [hjump] at hln
        simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hjump] at hm <;>
          simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
      · rw [hjump] at hcr
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
  | env hfin hout =>
    rcases outsideStep_p0_class hf' hu.1 hout with (⟨c, m, rfl, hc0, hl2, hp2⟩ | rfl | ⟨x, rfl⟩)
    · subst hc0
      have hrecv : l = some (.env (.recv 0 m), false) := by
        rw [hl]
        simp only [Option.map_some]
        have hro : readsOthers (M0.code p0) u (.env (.recv 0 m)) = false := rfl
        rw [hro]
      have hpcnext : ((⟨Step.apply u.ref (.recv 0 m), afterOutside (M0.code p0) (.recv 0 m) u.ctl,
          u.uarch, u.timeline⟩ : CSys)).ctl 0).pc = (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inl ⟨m, hrecv⟩)), fun hs2 => ?_, fun hj => ?_,
        fun hn => ?_, fun he => ?_, fun hcr => ?_⟩
      · rw [hrecv] at hs2
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · rw [hrecv] at hj
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · obtain ⟨cell, w, hln, -⟩ := hn
        rw [hrecv] at hln
        simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · rcases he with (⟨m', hm⟩ | ⟨x', hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩)
        · exact fun _ => hpcnext
        · rw [hrecv] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          cases hm.1
        · rw [hrecv] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          cases hm.1
        · rw [hrecv] at hm
          simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm
          cases hm.1
      · rw [hrecv] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · have hcrash : l = some (.env .crash, false) := by
        rw [hl]
        simp only [Option.map_some]
        have hro : readsOthers (M0.code p0) u (.env .crash) = false := rfl
        rw [hro]
      have hpcnext : ((⟨Step.apply u.ref .crash, afterOutside (M0.code p0) .crash u.ctl,
          u.uarch, u.timeline⟩ : CSys)).ctl 0).pc = 0 := by
        show (Ctl.init (M0.code p0) 0).pc = 0
        simp only [Ctl.init, p0_code_entry]
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inl hcrash))), fun hs2 => ?_, fun hj => ?_,
        fun hn => ?_, fun he => ?_, fun _ => hpcnext⟩
      · rw [hcrash] at hs2
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · rw [hcrash] at hj
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · obtain ⟨cell, w, hln, -⟩ := hn
        rw [hcrash] at hln
        simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hcrash] at hm <;>
          simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
    · have hwb : l = some (.env (.writeBack x), false) := by
        rw [hl]
        simp only [Option.map_some]
        have hro : readsOthers (M0.code p0) u (.env (.writeBack x)) = false := rfl
        rw [hro]
      have hpcnext : ((⟨Step.apply u.ref (.writeBack x),
          afterOutside (M0.code p0) (.writeBack x) u.ctl, u.uarch, u.timeline⟩ : CSys)).ctl 0).pc =
          (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hwb⟩)))), fun hs2 => ?_,
        fun hj => ?_, fun hn => ?_, fun he => ?_, fun hcr => ?_⟩
      · rw [hwb] at hs2
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · rw [hwb] at hj
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · obtain ⟨cell, w, hln, -⟩ := hn
        rw [hwb] at hln
        simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · rcases he with (⟨m, hm⟩ | ⟨x', hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩)
        · rw [hwb] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          cases hm.1
        · exact fun _ => hpcnext
        · rw [hwb] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          cases hm.1
        · rw [hwb] at hm
          simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm
          cases hm.1
      · rw [hwb] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := p0_ctx_eq_zero hu hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    have hspec : l = some (.spec 0 pcS nS 0 0 scS dsS, false) := by
      rw [hl]
      simp only [Option.map_some]
      have hro : readsOthers (M0.code p0) u (.spec 0 pcS nS
          (hw'.timingCell (u.ref.dom 0)) wS scS dsS) = false := rfl
      rw [hro]
    refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, scS, dsS, hspec⟩))))),
      fun hs2 => ?_, fun hj => ?_, fun hn => ?_, fun he => ?_, fun hcr => ?_⟩
    · rw [hspec] at hs2
      simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
      cases hs2.1
    · rw [hspec] at hj
      simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
      cases hj.1
    · obtain ⟨cell, w, hln, -⟩ := hn
      rw [hspec] at hln
      simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
      cases hln.1
    · rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩)
      · rw [hspec] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        cases hm.1
      · rw [hspec] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        cases hm.1
      · exact fun _ => rfl
      · rw [hspec] at hm
        simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm
        cases hm.1
    · rw [hspec] at hcr
      simp only [Option.some.injEq, Prod.mk.injEq] at hcr
      cases hcr.1
  | noise hfin htouches =>
    rename_i cell w
    have hnoise : l = some (noiseLabel cell w) := by
      rw [hl]
      simp only [Option.map_some, noiseLabel]
      have hro : readsOthers (M0.code p0) u (.noise cell w) = false := rfl
      rw [hro]
    refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, hnoise⟩))))),
      fun hs2 => ?_, fun hj => ?_, fun _ => ⟨cell, w, hnoise, rfl⟩, fun _ => rfl,
      fun hcr => ?_⟩
    · rw [hnoise] at hs2
      simp only [sendLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hs2
      cases hs2.1
    · rw [hnoise] at hj
      simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hj
      cases hj.1
    · rw [hnoise] at hcr
      simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hcr
      cases hcr.1
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc'] at hcpu
    cases hcpu

/-- Paths of machine A at `p0` from an invariant state keep the invariant and carry only
    classified labels. -/
theorem path_p0_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {ls : List (Option (CEv × Bool))} {t : CSys},
    Path (impl M0 p0 h) (fun _ _ => True) s ls t → P0Inv s →
    P0Inv t ∧ ∀ l ∈ ls, P0LabelForm l := by
  intro s ls t hp
  induction hp with
  | nil s =>
    intro hu
    refine ⟨hu, fun l hl => ?_⟩
    cases hl
  | cons hstep _ rest ih =>
    intro hu
    obtain ⟨h1, hf1, -, -, -, -, -⟩ := implStep_p0_class hf hc hu hstep
    obtain ⟨h2, hf2⟩ := ih h1
    refine ⟨h2, fun l hl => ?_⟩
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hf1
    · exact hf2 l hl

/-- A hoist preserves membership of labels. -/
theorem hoist_perm {M : Impl} {a b : List (Option M.Label)} (h : Hoist M a b) :
    a.Perm b := by
  induction h with
  | refl l => exact List.Perm.refl l
  | swap _ _ _ _ _ _ => exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  | late _ _ _ _ _ _ => exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  | probe _ _ _ _ _ _ _ _ => exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  | probe' _ _ _ _ _ _ _ _ => exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

/-- The visible count of a unit path at `p0` is the number of visible labels on it (the middle
    step field of machine A is constantly `none`). -/
theorem visCount_filter {h : Hw} {s : CSys} {ls : List (Option (CEv × Bool))} {n : Nat} :
    ∀ (hv : VisCount (impl M0 p0 h) 0 s ls n), n = (ls.filter (impl M0 p0 h).visible).length := by
  intro hv
  induction hv with
  | nil s => rfl
  | cons hstep _ ih =>
    rename_i u l ls n
    have hmid : (impl M0 p0 h).mid u l = none := rfl
    have hbeq : ((none : Option Nat) == some 0) = false := rfl
    rw [hmid]
    cases hvis : (impl M0 p0 h).visible l with
    | true =>
      simp only [hbeq, hvis, Bool.true_and, Bool.not_false, ↓reduceIte, List.filter_cons, hvis,
        ↓reduceIte, List.length_cons, ih]
    | false =>
      simp only [hbeq, hvis, Bool.false_and, ↓reduceIte, List.filter_cons, hvis,
        Bool.false_eq_true, ↓reduceIte, ih]

end Gabbro.Core.Goal
