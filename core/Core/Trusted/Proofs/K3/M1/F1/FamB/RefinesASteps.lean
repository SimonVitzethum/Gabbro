module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Steps of the ideal-construction machine at a family program: classification of labels
  and program counters (`implStep_f1_class`), of paths, the steps that exist at the two
  program counters, being at the end of a unit, and the permutation and visible-count
  facts about hoists and units. This is the `p0` file (`RefinesASteps.lean`) with the
  model, head, send label and declared labels as parameters, and with a fault label for
  `p_fault`.
-/

/-- Classification of a step of the ideal-construction machine at `p0` from an invariant state:
    the successor keeps the invariant, the label is a classified label, a send stands at program
    counter `0` and moves to `1`, a jump stands at `1` and moves to `0`, a noise step has the
    constructor successor, the environment, transient and noise steps keep the program counter,
    and a crash resets it to `0`. -/
theorem implStep_f1_class {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (houtD : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) {l : Option (CEv × Bool)} {v : CSys}
    (hstep : (impl M p h).step u l v) :
    f1AInv head qlab v ∧ f1LabelForm lbl ch l ∧
    (l = some (f1SendLabel lbl ch) → (u.ctl 0).pc = head ∧ (v.ctl 0).pc = head + 1) ∧
    (l = some f1JumpLabel → (u.ctl 0).pc = head + 1 ∧ (v.ctl 0).pc = head) ∧
    (∀ cell w, l = some (f1NoiseLabel cell w) →
      v = ⟨u.ref, u.ctl, upd u.uarch cell w, u.timeline⟩) ∧
    (((∃ m, l = some (.env (.recv 0 m), false)) ∨ (∃ x, l = some (.env (.writeBack x), false)) ∨
      (∃ pc n sc ds, l = some (.spec 0 pc n 0 0 sc ds, false)) ∨
      (∃ fl fv, l = some (.env (.fault fl fv), false)) ∨
      (∃ cell w, l = some (f1NoiseLabel cell w))) → (v.ctl 0).pc = (u.ctl 0).pc) ∧
    (l = some (.env .crash, false) → (v.ctl 0).pc = head) := by
  obtain ⟨e', w, hcstep, hl⟩ := hstep
  set hw' : Hw := { h with isolated := fun _ => false, wall := w } with hw'def
  have hc' : hw'.cpuFaults = false := hc
  obtain ⟨hinv, -, -⟩ := cstep_f1_class hc' hInstr hentry houtD hqlab hu hcstep
  cases hcstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := f1_ctx_eq_zero hu hstarted
    subst hc0
    obtain ⟨hregA, hlabA, hctlLabA⟩ := f1_atJoin_reg0 (C := M.code p) hu
    have haj := ctl_atJoin_fields (hu.2.2.2 0 0).2.2.2.2.2.2.2.2 (M.code p)
    obtain (⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩) := hInstr _ _ hinstr
    · cases hexec
      have hro : ∀ (m : Msg) (au : Option Msg) (rel vv : Bool) (d cell w : Nat) (rd : Bool),
          readsOthers (M.code p) u (.act 0 (some (.send 0 m ch rel au)) vv d cell w rd) = false :=
        fun m au rel vv d cell w rd => rfl
      have hsend : l = some (f1SendLabel lbl ch) := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, f1SendLabel, hro, Instr.readsArrival]
        simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel, Nat.or_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false]
      refine ⟨hinv, Or.inl hsend, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        refine ⟨hpc0, ?_⟩
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (M.code p)).pc + 1 = head + 1
        rw [haj.1, hpc0]
      · intro hj
        rw [hsend] at hj
        simp only [f1SendLabel, f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hsend] at hln
        simp only [f1SendLabel, f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro he
        rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨fl, fv, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hsend] at hm <;>
          simp only [f1SendLabel, f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
      · intro hcr
        rw [hsend] at hcr
        simp only [f1SendLabel, Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · cases hexec
      have hjump : l = some f1JumpLabel := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, Option.map_none, f1JumpLabel, Instr.readsArrival]
        simp only [visibleTo]
        have hinstr1 : (M.code p).instr (head + 1) = some (.jump head) := by
          rw [hInstrF]
          simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte]
        have hro : readsOthers (M.code p) u (.act 0 none false
            (hw'.dur (.jump head) (u.uarch (hw'.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.jump head))) (hw'.timingCell (u.ref.dom 0))
            (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump head)
              (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code p)) with pc := head }) (.jump head))) false) =
            false := by
          simp only [readsOthers, hpc1, hinstr1]
        rw [hro]
      refine ⟨hinv, Or.inr (Or.inl hjump), ?_, ?_, ?_, ?_, ?_⟩
      · intro hs2
        rw [hjump] at hs2
        simp only [f1SendLabel, f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro _
        refine ⟨hpc1, ?_⟩
        show (upd u.ctl 0 ({ ((u.ctl 0).atJoin (M.code p)) with pc := head }) 0).pc = head
        rw [updAtSelf]
      · intro cell w hln
        rw [hjump] at hln
        simp only [f1JumpLabel, f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro he
        rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨fl, fv, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hjump] at hm <;>
          simp only [f1JumpLabel, f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
      · intro hcr
        rw [hjump] at hcr
        simp only [f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
  | env hout =>
    rcases outsideStep_f1_class houtD hqlab hu.1 hout with (⟨c, m, rfl, hc0, hl2, hp2⟩ | rfl | ⟨x, rfl⟩ | ⟨fl, fv, rfl, hv⟩ | ⟨x, rfl⟩)
    · subst hc0
      have hrecv : l = some (.env (.recv 0 m), false) := by
        have hun : CEv.untimed (.env (.recv 0 m)) = .env (.recv 0 m) := rfl
        have hro : readsOthers (M.code p) u (.env (.recv 0 m)) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref (.recv 0 m), afterOutside (M.code p) (.recv 0 m) u.ctl,
          u.uarch, u.timeline⟩ : CSys).ctl 0).pc = (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inl ⟨m, hrecv⟩)), ?_, ?_, ?_, ?_, ?_⟩
      · intro hs2
        rw [hrecv] at hs2
        simp only [f1SendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hrecv] at hj
        simp only [f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hrecv] at hln
        simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro _
        exact hpcnext
      · intro hcr
        rw [hrecv] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · have hcrash : l = some (.env .crash, false) := by
        have hun : CEv.untimed (.env .crash) = .env .crash := rfl
        have hro : readsOthers (M.code p) u (.env .crash) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref .crash, afterOutside (M.code p) .crash u.ctl,
          u.uarch, u.timeline⟩ : CSys).ctl 0).pc = head := by
        show (Ctl.init (M.code p) 0).pc = head
        simp only [Ctl.init, hentry]
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inl hcrash))), ?_, ?_, ?_, ?_, fun _ => hpcnext⟩
      · intro hs2
        rw [hcrash] at hs2
        simp only [f1SendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hcrash] at hj
        simp only [f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hcrash] at hln
        simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro he
        rcases he with (⟨m, hm⟩ | ⟨x, hm⟩ | ⟨pc, n, sc, ds, hm⟩ | ⟨fl, fv, hm⟩ | ⟨cell, w, hm⟩) <;>
          rw [hcrash] at hm <;>
          simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hm <;>
          cases hm.1
    · have hwb : l = some (.env (.writeBack x), false) := by
        have hun : CEv.untimed (.env (.writeBack x)) = .env (.writeBack x) := rfl
        have hro : readsOthers (M.code p) u (.env (.writeBack x)) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref (.writeBack x),
          afterOutside (M.code p) (.writeBack x) u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc =
          (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hwb⟩)))), ?_, ?_, ?_, ?_, ?_⟩
      · intro hs2
        rw [hwb] at hs2
        simp only [f1SendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hwb] at hj
        simp only [f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hwb] at hln
        simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro _
        exact hpcnext
      · intro hcr
        rw [hwb] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · have hfault : l = some (.env (.fault fl fv), false) := by
        have hun : CEv.untimed (.env (.fault fl fv)) = .env (.fault fl fv) := rfl
        have hro : readsOthers (M.code p) u (.env (.fault fl fv)) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref (.fault fl fv),
          afterOutside (M.code p) (.fault fl fv) u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc =
          (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fl, fv, hfault⟩)))))),
        ?_, ?_, ?_, fun _ => hpcnext, ?_⟩
      · intro hs2
        rw [hfault] at hs2
        simp only [f1SendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hfault] at hj
        simp only [f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hfault] at hln
        simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro hcr
        rw [hfault] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
    · have hdrain : l = some (.env (.drainDev x), false) := by
        have hun : CEv.untimed (.env (.drainDev x)) = .env (.drainDev x) := rfl
        have hro : readsOthers (M.code p) u (.env (.drainDev x)) = false := rfl
        rw [hl]
        simp only [Option.map_some, hun, hro]
      have hpcnext : ((⟨Step.apply u.ref (.drainDev x),
          afterOutside (M.code p) (.drainDev x) u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc =
          (u.ctl 0).pc := rfl
      refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨x, hdrain⟩))))))), ?_, ?_, ?_, fun _ => hpcnext, ?_⟩
      · intro hs2
        rw [hdrain] at hs2
        simp only [f1SendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
        cases hs2.1
      · intro hj
        rw [hdrain] at hj
        simp only [f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
        cases hj.1
      · intro cell w hln
        rw [hdrain] at hln
        simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
        cases hln.1
      · intro hcr
        rw [hdrain] at hcr
        simp only [Option.some.injEq, Prod.mk.injEq] at hcr
        cases hcr.1
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := f1_ctx_eq_zero hu hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    have hspec : l = some (.spec 0 pcS nS 0 0 scS dsS, false) := by
      have hun : CEv.untimed (.spec 0 pcS nS (hw'.timingCell (u.ref.dom 0)) wS scS dsS) =
          .spec 0 pcS nS 0 0 scS dsS := rfl
      have hro : readsOthers (M.code p) u (.spec 0 pcS nS
          (hw'.timingCell (u.ref.dom 0)) wS scS dsS) = false := rfl
      rw [hl]
      simp only [Option.map_some, hun, hro]
    refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, scS, dsS, hspec⟩))))),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro hs2
      rw [hspec] at hs2
      simp only [f1SendLabel, Option.some.injEq, Prod.mk.injEq] at hs2
      cases hs2.1
    · intro hj
      rw [hspec] at hj
      simp only [f1JumpLabel, Option.some.injEq, Prod.mk.injEq] at hj
      cases hj.1
    · intro cell w hln
      rw [hspec] at hln
      simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hln
      cases hln.1
    · intro _
      rfl
    · intro hcr
      rw [hspec] at hcr
      simp only [Option.some.injEq, Prod.mk.injEq] at hcr
      cases hcr.1
  | noise htouches =>
    rename_i cell w
    have hnoise : l = some (f1NoiseLabel cell w) := by
      have hun : CEv.untimed (.noise cell w) = .noise cell w := rfl
      have hro : readsOthers (M.code p) u (.noise cell w) = false := rfl
      rw [hl]
      simp only [Option.map_some, hun, hro, f1NoiseLabel]
    refine ⟨hinv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, hnoise⟩)))))),
      ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · intro hs2
      rw [hnoise] at hs2
      simp only [f1SendLabel, f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hs2
      cases hs2.1
    · intro hj
      rw [hnoise] at hj
      simp only [f1JumpLabel, f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hj
      cases hj.1
    · intro cell' w' hln
      rw [hnoise] at hln
      simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq, CEv.noise.injEq] at hln
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hln
      rfl
    · intro hcr
      rw [hnoise] at hcr
      simp only [f1NoiseLabel, Option.some.injEq, Prod.mk.injEq] at hcr
      cases hcr.1
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc'] at hcpu
    cases hcpu

/-- Paths of machine A at `p0` from an invariant state keep the invariant and carry only
    classified labels. -/
theorem f1_path_class_aux {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q) :
    ∀ (ls : List (Option (CEv × Bool))) {s t : CSys},
    Path (impl M p h) (fun _ _ => True) s ls t → f1AInv head qlab s →
    f1AInv head qlab t ∧ ∀ l ∈ ls, f1LabelForm lbl ch l := by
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
      obtain ⟨h1, hf1, -, -, -, -, -⟩ := implStep_f1_class hc hInstrF hInstr hentry hout hqlab hu hstep
      obtain ⟨h2, hf2⟩ := ih hrest h1
      refine ⟨h2, fun l' hl' => ?_⟩
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact hf1
      · exact hf2 l' hl'

/-- Paths of machine A at `p0` from an invariant state keep the invariant and carry only
    classified labels. -/
theorem f1_path_class {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {s : CSys} {ls : List (Option (CEv × Bool))} {t : CSys}
    (hp : Path (impl M p h) (fun _ _ => True) s ls t) (hu : f1AInv head qlab s) :
    f1AInv head qlab t ∧ ∀ l ∈ ls, f1LabelForm lbl ch l :=
  f1_path_class_aux hc hInstrF hInstr hentry hout hqlab ls hp hu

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
theorem f1_not_reachReads {C : Code} {head lbl ch : Nat}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    {pc : Nat} (h : InstrReachReads C pc) : False := by
  induction h with
  | here hi hr =>
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hInstr _ _ hi <;> exact Bool.false_ne_true hr
  | step _ _ _ ih => exact ih
  | stepT _ _ ih => exact ih

/-- Noise at program counter `1` of an invariant state is a middle step of context `0`. -/
theorem f1_impl_mid_noise_pc1 {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head + 1) {cell w : Nat} :
    (impl M p h).midCan u (some (f1NoiseLabel cell w)) 0 = true := by
  classical
  have h1 : (impl M p h).midCan u (some (f1NoiseLabel cell w)) 0 =
      decide (openUnitA (M.code p) (M.decl p) h u 0) := rfl
  rw [h1, decide_eq_true_eq]
  exact f1_openUnitA_pc1 hc hInstrF hInstr hentry hout hqlab hu hpc

/-- The chosen receive at program counter `1` is a middle step of context `0`: from the silent jump
    there no answer-reading instruction is reachable over successors. -/
theorem f1_impl_mid_recv_pc1 {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head + 1) {m : Msg} :
    (impl M p h).midCan u (some (f1RecvLabel m)) 0 = true := by
  classical
  have h1 : (impl M p h).midCan u (some (f1RecvLabel m)) 0 =
      decide (0 = 0 ∧ openUnitA (M.code p) (M.decl p) h u 0 ∧
        ¬ InstrReachReads (M.code p) (u.ctl 0).pc ∧ (∀ r, (u.ctl 0).taken r = 0) ∧
        ((u.ref.received.filter fun p => decide (p.1 = 0)).length = 0 ∨
          ∀ pc i, (M.code p).instr pc = some i → instrCitesAnswer i = false)) := rfl
  rw [h1, decide_eq_true_eq]
  refine ⟨rfl, f1_openUnitA_pc1 hc hInstrF hInstr hentry hout hqlab hu hpc,
    fun hr => f1_not_reachReads hInstr hr, fun r => (hu.2.2.2 0 r).2.2.2.2.2.2.2.1, Or.inr ?_⟩
  intro pc i hi
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hInstr pc i hi <;> rfl

/-- The chosen write-back at program counter `1` is a middle step of context `0`. -/
theorem f1_impl_mid_writeBack_pc1 {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head + 1) {x : Nat} :
    (impl M p h).midCan u (some (.env (.writeBack x), false)) 0 = true := by
  classical
  have h1 : (impl M p h).midCan u (some (.env (.writeBack x), false)) 0 =
      decide (openUnitA (M.code p) (M.decl p) h u 0) := rfl
  rw [h1, decide_eq_true_eq]
  exact f1_openUnitA_pc1 hc hInstrF hInstr hentry hout hqlab hu hpc

/-- At program counter `0` of an invariant state, context `0` is at the end of a unit: its only
    step there is the visible send. -/
theorem f1_done {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head) :
    Done (impl M p h) 0 u := by
  intro l v hstep hactor
  obtain ⟨-, hform, -, hjumpPc, -, -, -⟩ := implStep_f1_class hc hInstrF hInstr hentry hout hqlab hu hstep
  rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ | ⟨pc, n, sc, ds, rfl⟩ |
    ⟨cell, w, rfl⟩ | ⟨fl, fv, rfl⟩
  · exact impl_visible_send
  · have hpc1 := (hjumpPc rfl).1
    exact absurd hpc1 (by omega)
  · cases (impl_actor_recv (h := h) (u := u) (m := m)).symm.trans hactor
  · cases (impl_actor_crash (h := h) (u := u)).symm.trans hactor
  · cases (impl_actor_writeBack (h := h) (u := u) (x := x)).symm.trans hactor
  · cases (impl_actor_spec (h := h) (u := u) (pc := pc) (n := n) (sc := sc) (ds := ds)).symm.trans
      hactor
  · cases (impl_actor_noise (h := h) (u := u) (cell := cell) (w := w)).symm.trans hactor
  · cases (impl_actor_fault (h := h) (u := u) (l := fl) (v := fv)).symm.trans hactor

/-- At program counter `1` of an invariant state, context `0` is not at the end of a unit: its
    jump step there is invisible. -/
theorem f1_not_done {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head + 1) :
    ¬ Done (impl M p h) 0 u := by
  intro hd
  obtain ⟨v, hstep, -, -, -⟩ := f1_jump_step_exists hc hInstrF hInstr hentry hout hqlab hu hpc
  have hvis := hd (some f1JumpLabel) v hstep impl_actor_jump
  rw [impl_visible_jump] at hvis
  cases hvis

end Gabbro.Core.Goal.M1.FamB
