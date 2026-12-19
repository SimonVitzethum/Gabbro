module

public import Core.Trusted.Proofs.K3.RefinesA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Steps of the ideal-construction machine at `p0`: classification of labels and program counters
  (`implStep_p0_class`), of paths, the steps that exist at the three program counters, being at
  the end of a unit, and the permutation and visible-count facts about hoists and units.
-/

/-- Classification of a step of the ideal-construction machine at `p0` from an invariant state:
    the successor keeps the invariant, the label is a classified label, a send stands at program
    counter `4` and moves to `5`, the write and the jump stand at the silent jump label (`3`
    to `4`, `5` to `3`), a noise step has the
    constructor successor, the environment, transient and noise steps keep the program counter,
    and a crash resets it to `0`. -/
theorem implStep_p0_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {l : Option (CEv × Bool)} {v : CSys}
    (hstep : (impl M0 p0 h).step u l v) :
    P0Inv v ∧ P0LabelForm l ∧
    (l = some sendLabel → (u.ctl 0).pc = 4 ∧ (v.ctl 0).pc = 5) ∧
    (l = some jumpLabel → ((u.ctl 0).pc = 3 ∧ (v.ctl 0).pc = 4) ∨
      ((u.ctl 0).pc = 5 ∧ (v.ctl 0).pc = 3)) ∧
    (∀ cell w, l = some (noiseLabel cell w) →
      v = ⟨u.ref, u.ctl, upd u.uarch cell w, u.timeline⟩) ∧
    (((∃ m, l = some (.env (.recv 0 m), false)) ∨ (∃ x, l = some (.env (.writeBack x), false)) ∨
      (∃ pc n sc ds, l = some (.spec 0 pc n 0 0 sc ds, false)) ∨
      (∃ cell w, l = some (noiseLabel cell w))) → (v.ctl 0).pc = (u.ctl 0).pc) ∧
    (l = some (.env .crash, false) → (v.ctl 0).pc = 3) := by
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
    obtain (⟨hpc0, rfl⟩ | ⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩) := p0_code_instr_cases _ _ hinstr
    · cases hexec
      have hconst : l = some jumpLabel := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, Option.map_none, jumpLabel, Instr.readsArrival]
        simp only [visibleTo]
        have hinstr3 : (M0.code p0).instr 3 = some (.const 0 0) := by
          rw [p0_code_instr]
          simp only [↓reduceIte]
        have hro : readsOthers (M0.code p0) u (.act 0 none false
            (hw'.dur (.const 0 0) (u.uarch (hw'.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.const 0 0))) (hw'.timingCell (u.ref.dom 0))
            (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.const 0 0)
              (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
                (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) (.const 0 0))) false) =
            false := by
          simp only [readsOthers, hpc0, hinstr3]
        rw [hro]
        rfl
      refine ⟨hinv, Or.inr (Or.inl hconst), ?_, ?_, ?_, ?_, ?_⟩
      · intro hs2
        rw [hconst] at hs2
        simp only [sendLabel, jumpLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro _
        refine Or.inl ⟨hpc0, ?_⟩
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 4
        rw [haj.1, hpc0]
      · intro cell w hln
        rw [hconst] at hln
        simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro he
        rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hconst] at hm <;>
          simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
      · intro hcr
        rw [hconst] at hcr
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · cases hexec
      have hro : ∀ (m : Msg) (au : Option Msg) (rel vv : Bool) (d cell w : Nat) (rd : Bool),
          readsOthers (M0.code p0) u (.act 0 (some (.send 0 m 0 rel au)) vv d cell w rd) = false :=
        fun m au rel vv d cell w rd => rfl
      have hsend : l = some sendLabel := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, sendLabel, hro, Instr.readsArrival]
        simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel_zero_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false]
      refine ⟨hinv, Or.inl hsend, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        refine ⟨hpc0, ?_⟩
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 5
        rw [haj.1, hpc0]
      · intro hj
        rw [hsend] at hj
        simp only [sendLabel, jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hsend] at hln
        simp only [sendLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro he
        rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hsend] at hm <;>
          simp only [sendLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
      · intro hcr
        rw [hsend] at hcr
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · cases hexec
      have hjump : l = some jumpLabel := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, Option.map_none, jumpLabel, Instr.readsArrival]
        simp only [visibleTo]
        have hinstr1 : (M0.code p0).instr 5 = some (.jump 3) := by
          rw [p0_code_instr]
          simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
            ↓reduceIte, ↓reduceIte]
        have hro : readsOthers (M0.code p0) u (.act 0 none false
            (hw'.dur (.jump 3) (u.uarch (hw'.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.jump 3))) (hw'.timingCell (u.ref.dom 0))
            (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump 3)
              (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) (.jump 3))) false) =
            false := by
          simp only [readsOthers, hpc1, hinstr1]
        rw [hro]
      refine ⟨hinv, Or.inr (Or.inl hjump), ?_, ?_, ?_, ?_, ?_⟩
      · intro hs2
        rw [hjump] at hs2
        simp only [sendLabel, jumpLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro _
        refine Or.inr ⟨hpc1, ?_⟩
        show (upd u.ctl 0 ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) 0).pc = 3
        rw [updAtSelf]
      · intro cell w hln
        rw [hjump] at hln
        simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro he
        rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hjump] at hm <;>
          simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
      · intro hcr
        rw [hjump] at hcr
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
  | env hout =>
    rcases outsideStep_p0_class hf' hu.1 hout with (⟨c, m, rfl, hc0, hl2, hp2⟩ | rfl | ⟨x, rfl⟩)
    · subst hc0
      have hrecv : l = some (.env (.recv 0 m), false) := by
        have hun : CEv.untimed (.env (.recv 0 m)) = .env (.recv 0 m) := rfl
        have hro : readsOthers (M0.code p0) u (.env (.recv 0 m)) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref (.recv 0 m), afterOutside (M0.code p0) (.recv 0 m) u.ctl,
          u.uarch, u.timeline⟩ : CSys).ctl 0).pc = (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inl ⟨m, hrecv⟩)), ?_, ?_, ?_, ?_, ?_⟩
      · intro hs2
        rw [hrecv] at hs2
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hrecv] at hj
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hrecv] at hln
        simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro _
        exact hpcnext
      · intro hcr
        rw [hrecv] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · have hcrash : l = some (.env .crash, false) := by
        have hun : CEv.untimed (.env .crash) = .env .crash := rfl
        have hro : readsOthers (M0.code p0) u (.env .crash) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref .crash, afterOutside (M0.code p0) .crash u.ctl,
          u.uarch, u.timeline⟩ : CSys).ctl 0).pc = 3 := by
        show (Ctl.init (M0.code p0) 0).pc = 3
        simp only [Ctl.init, p0_code_entry]
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inl hcrash))), ?_, ?_, ?_, ?_, fun _ => hpcnext⟩
      · intro hs2
        rw [hcrash] at hs2
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hcrash] at hj
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hcrash] at hln
        simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro he
        rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hcrash] at hm <;>
          simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
    · have hwb : l = some (.env (.writeBack x), false) := by
        have hun : CEv.untimed (.env (.writeBack x)) = .env (.writeBack x) := rfl
        have hro : readsOthers (M0.code p0) u (.env (.writeBack x)) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref (.writeBack x),
          afterOutside (M0.code p0) (.writeBack x) u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc =
          (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hwb⟩)))), ?_, ?_, ?_, ?_, ?_⟩
      · intro hs2
        rw [hwb] at hs2
        simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hwb] at hj
        simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hwb] at hln
        simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro _
        exact hpcnext
      · intro hcr
        rw [hwb] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := p0_ctx_eq_zero hu hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    have hspec : l = some (.spec 0 pcS nS 0 0 scS dsS, false) := by
      have hun : CEv.untimed (.spec 0 pcS nS (hw'.timingCell (u.ref.dom 0)) wS scS dsS) =
          .spec 0 pcS nS 0 0 scS dsS := rfl
      have hro : readsOthers (M0.code p0) u (.spec 0 pcS nS
          (hw'.timingCell (u.ref.dom 0)) wS scS dsS) = false := rfl
      rw [hl]
      simp only [Option.map_some, hun, hro]
    refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, scS, dsS, hspec⟩))))),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro hs2
      rw [hspec] at hs2
      simp only [sendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
      cases hs2.1
    · intro hj
      rw [hspec] at hj
      simp only [jumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
      cases hj.1
    · intro cell w hln
      rw [hspec] at hln
      simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
      cases hln.1
    · intro _
      rfl
    · intro hcr
      rw [hspec] at hcr
      simp only [Option.some.injEq, Prod.mk.injEq] at hcr
      cases hcr.1
  | noise htouches =>
    rename_i cell w
    have hnoise : l = some (noiseLabel cell w) := by
      have hun : CEv.untimed (.noise cell w) = .noise cell w := rfl
      have hro : readsOthers (M0.code p0) u (.noise cell w) = false := rfl
      rw [hl]
      simp only [Option.map_some, hun, hro, noiseLabel]
    refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, hnoise⟩))))),
      ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · intro hs2
      rw [hnoise] at hs2
      simp only [sendLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hs2
      cases hs2.1
    · intro hj
      rw [hnoise] at hj
      simp only [jumpLabel, noiseLabel, Option.some.injEq, Prod.mk.injEq] at hj
      cases hj.1
    · intro cell' w' hln
      rw [hnoise] at hln
      simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq, CEv.noise.injEq] at hln
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hln
      rfl
    · intro hcr
      rw [hnoise] at hcr
      simp only [noiseLabel, Option.some.injEq, Prod.mk.injEq] at hcr
      cases hcr.1
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc'] at hcpu
    cases hcpu

/-- Paths of machine A at `p0` from an invariant state keep the invariant and carry only
    classified labels. -/
theorem path_p0_class_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (CEv × Bool))) {s t : CSys},
    Path (impl M0 p0 h) (fun _ _ => True) s ls t → P0Inv s →
    P0Inv t ∧ ∀ l ∈ ls, P0LabelForm l := by
  intro ls
  induction ls with
  | nil =>
    intro s t hp hu
    rcases Path.inv hp with ⟨-, rfl⟩ | ⟨l', u, ms, hls, -, -, -⟩
    · exact ⟨hu, fun l hl => by cases hl⟩
    · cases hls
  | cons l ls ih =>
    intro s t hp hu
    rcases Path.inv hp with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hrest⟩
    · cases h1
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨h1, hf1, -, -, -, -, -⟩ := implStep_p0_class hf hc hu hstep
      obtain ⟨h2, hf2⟩ := ih hrest h1
      refine ⟨h2, fun l' hl' => ?_⟩
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact hf1
      · exact hf2 l' hl'

/-- Paths of machine A at `p0` from an invariant state keep the invariant and carry only
    classified labels. -/
theorem path_p0_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s : CSys} {ls : List (Option (CEv × Bool))} {t : CSys}
    (hp : Path (impl M0 p0 h) (fun _ _ => True) s ls t) (hu : P0Inv s) :
    P0Inv t ∧ ∀ l ∈ ls, P0LabelForm l :=
  path_p0_class_aux hf hc ls hp hu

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

/-- At `p0` no answer-reading instruction is reachable over successors: only the send (no answer
    cited) and the jump stand in the code. -/
theorem p0_not_reachReads {pc : Nat} (h : InstrReachReads (M0.code p0) pc) : False := by
  induction h with
  | here hi hr =>
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := p0_code_instr_cases _ _ hi <;>
        exact Bool.false_ne_true hr
  | step _ _ _ ih => exact ih
  | stepT _ _ ih => exact ih

/-- At program counter `3` of an invariant state, context `0` has an open unit: its writing
    step there is silent. -/
theorem openUnitA_p0_const {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 3) :
    openUnitA (M0.code p0) (M0.decl p0) h u 0 := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.const 0 0) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hexec := Exec.const (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M0.code p0))
    (d := hw'.dur (.const 0 0) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 0 0)))
    (tl := u.wallTimeline) 0 0
  have hstepC := CStep.act (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    (not_codeFinal_p0 hu) (p0_declAt.1 0) hstarted (hu.1.2.1 0) hinstr hexec
  have hinstr1 : (M0.code p0).instr 3 = some (.const 0 0) := by
    rw [p0_code_instr]
    simp only [↓reduceIte]
  refine ⟨some _, fun _ => 0, _, hstepC, none, false,
    hw'.dur (.const 0 0) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 0 0)),
    hw'.timingCell (u.ref.dom 0),
    hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.const 0 0)
      (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
        (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) (.const 0 0)), false, rfl, ?_⟩
  have hro : readsOthers (M0.code p0) u (.act 0 none false
      (hw'.dur (.const 0 0) (u.uarch (hw'.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 0))) (hw'.timingCell (u.ref.dom 0))
      (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.const 0 0)
        (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
          (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) (.const 0 0))) false) =
      false := by
    simp only [readsOthers, hpc, hinstr1]
  simp only [hro, Bool.false_or]

/-- Noise at program counter `1` of an invariant state is a middle step of context `0`. -/
theorem impl_mid_noise_pc1 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 3) {cell w : Nat} :
    (impl M0 p0 h).midCan u (some (noiseLabel cell w)) 0 = true := by
  classical
  have h1 : (impl M0 p0 h).midCan u (some (noiseLabel cell w)) 0 =
      decide (openUnitA (M0.code p0) (M0.decl p0) h u 0) := rfl
  rw [h1, decide_eq_true_eq]
  rcases hpc with hpc | hpc
  · exact openUnitA_p0_pc1 hf hc hu hpc
  · exact openUnitA_p0_const hf hc hu hpc

/-- The chosen receive at program counter `1` is a middle step of context `0`: from the silent jump
    there no answer-reading instruction is reachable over successors. -/
theorem impl_mid_recv_pc1 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 3) {m : Msg} :
    (impl M0 p0 h).midCan u (some (recvLabel m)) 0 = true := by
  classical
  have h1 : (impl M0 p0 h).midCan u (some (recvLabel m)) 0 =
      decide (0 = 0 ∧ openUnitA (M0.code p0) (M0.decl p0) h u 0 ∧
        ¬ InstrReachReads (M0.code p0) (u.ctl 0).pc ∧ (∀ r, (u.ctl 0).taken r = 0) ∧
        ((u.ref.received.filter fun p => decide (p.1 = 0)).length = 0 ∨
          ∀ pc i, (M0.code p0).instr pc = some i → instrCitesAnswer i = false)) := rfl
  rw [h1, decide_eq_true_eq]
  have hopen : openUnitA (M0.code p0) (M0.decl p0) h u 0 := by
    rcases hpc with hpc | hpc
    · exact openUnitA_p0_pc1 hf hc hu hpc
    · exact openUnitA_p0_const hf hc hu hpc
  refine ⟨rfl, hopen, fun hr => p0_not_reachReads hr,
    fun r => (hu.2.2.2 0 r).2.2.2.2.2.2.2.1, Or.inr ?_⟩
  intro pc i hi
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := p0_code_instr_cases pc i hi <;> rfl

/-- The chosen write-back at program counter `1` is a middle step of context `0`. -/
theorem impl_mid_writeBack_pc1 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 3) {x : Nat} :
    (impl M0 p0 h).midCan u (some (.env (.writeBack x), false)) 0 = true := by
  classical
  have h1 : (impl M0 p0 h).midCan u (some (.env (.writeBack x), false)) 0 =
      decide (openUnitA (M0.code p0) (M0.decl p0) h u 0) := rfl
  rw [h1, decide_eq_true_eq]
  rcases hpc with hpc | hpc
  · exact openUnitA_p0_pc1 hf hc hu hpc
  · exact openUnitA_p0_const hf hc hu hpc

/-- At program counter `4` of an invariant state, context `0` is at the end of a unit: its only
    step there is the visible send. -/
theorem done_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 4) :
    Done (impl M0 p0 h) 0 u := by
  intro l v hstep hactor
  obtain ⟨-, hform, -, hjumpPc, -, -, -⟩ := implStep_p0_class hf hc hu hstep
  rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ | ⟨pc, n, sc, ds, rfl⟩ |
    ⟨cell, w, rfl⟩
  · exact impl_visible_send
  · rcases hjumpPc rfl with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [hpc] at h1 <;> cases h1
  · cases (impl_actor_recv (h := h) (u := u) (m := m)).symm.trans hactor
  · cases (impl_actor_crash (h := h) (u := u)).symm.trans hactor
  · cases (impl_actor_writeBack (h := h) (u := u) (x := x)).symm.trans hactor
  · cases (impl_actor_spec (h := h) (u := u) (pc := pc) (n := n) (sc := sc) (ds := ds)).symm.trans
      hactor
  · cases (impl_actor_noise (h := h) (u := u) (cell := cell) (w := w)).symm.trans hactor

/-- At program counter `5` of an invariant state, context `0` is not at the end of a unit: its
    jump step there is invisible. -/
theorem not_done_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 5) :
    ¬ Done (impl M0 p0 h) 0 u := by
  intro hd
  obtain ⟨v, hstep, -, -, -⟩ := jump_step_exists hf hc hu hpc
  have hvis := hd (some jumpLabel) v hstep impl_actor_jump
  rw [impl_visible_jump] at hvis
  cases hvis

/-- At program counter `3` of an invariant state, context `0` is not at the end of a unit: its
    writing step there is invisible. -/
theorem not_done_p0_pc3 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 3) :
    ¬ Done (impl M0 p0 h) 0 u := by
  intro hd
  obtain ⟨v, hstep, -, -, -⟩ := const_step_exists hf hc hu hpc
  have hvis := hd (some jumpLabel) v hstep impl_actor_jump
  rw [impl_visible_jump] at hvis
  cases hvis

end Gabbro.Core.Goal
