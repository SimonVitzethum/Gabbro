module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Trusted.Proofs.Solo.Shade
public import Core.Trusted.Proofs.AB.Several.Kept.Public
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.Crew.Beside

/-
  The flow leg of B: a program has only public data, in every context, so every effect stays within its level
  (`flows_kept`, `goal_flowsB`, `goal_flowsBFrom`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl}

section Walk

variable (hp : p.Ok) (hs : Selected p.text hw)
include hp hs

/-- The control and the shadow of a context of the program see only public data, wherever its code goes. -/
theorem Ran.shaded (R : Ran p hw t0 x) {out : Ctx → Bool} {c : Ctx} {t u : TCtl} {sh sh' : Shadow Nat}
    {evs rest : List (Nat × Ev)} (h : ShadowVisits x (elaborateText p.text) hw out c t sh evs u sh' rest) :
    (∀ q ∈ evs, x.event q.1 = some q.2) → (∃ D K, Open (elaborateText p.text) t D K ∧ Axiomatic.Shade sh D K) →
      ∃ D K, Open (elaborateText p.text) u D K ∧ Axiomatic.Shade sh' D K := by
  obtain ⟨_, _, W⟩ := R.watch hp hs
  have K0 := hp.calm hs
  have hf := K0.cpuFaults
  have reads := (hp.rig hs).reads
  have anew : ∀ {t : TCtl} {sh : Shadow Nat}, RestartTCtlOk (elaborateText p.text) c t →
      Axiomatic.Shade sh (fun _ => True) (fun _ => True) → ∃ D K, Open (elaborateText p.text) t D K ∧
          Axiomatic.Shade sh D K :=
    fun h1 h2 => ⟨_, _, Open.fresh h1, h2⟩
  have post : ∀ {ins : Instr} {t : TCtl} {D K : Reg → Prop}, Open.After (elaborateText p.text) ins t D K →
      (∀ q ∈ ins.flow.1, t.lab q = 0) ∧ ∀ q ∈ ins.flow.2.2.1, t.capLab q = 0 := fun O =>
    ⟨fun q hq => O.lab q fun h => h.2 hq, fun q hq => O.cap q fun h => h.2 hq⟩
  induction h with
  | here => exact fun _ h => h
  | silent dm w _ hi h1 _ _ _ ih =>
    rintro hev ⟨D, K, O, C⟩
    have O' := O.quiet reads (fun i c m h => (R.msgs i c m h).1) hi (Prog.heldForm hi).team (fun _ _ _ => W.flat _) h1
    exact ih hev ⟨_, _, O'.same rfl rfl rfl rfl rfl rfl,
      ((C.plantTo _).step (reads _ _ _ _ O.way hi) (post O').1 (post O').2).clearFor⟩
  | emit dm w _ hi h1 _ _ _ ih =>
    rintro hev ⟨D, K, O, C⟩
    have he := hev _ List.mem_cons_self
    have O' := O.acts reads K0.zeroes K0.pool hi (Prog.heldForm hi).team h1 (W.flat _) (fun l => W.wordLabel _ l 0)
      (fun h ev a d lb h2 h3 => W.cellLabel (e := .access h ev a d) (c := c) (h2 ▸ he)
          (.inl ⟨rfl, (congrArg Ev.ctx h2).symm.trans h1.own.1⟩) h3)
    exact ih (fun q hq => hev q (List.mem_cons_of_mem _ hq)) ⟨_, _, O'.same rfl rfl rfl rfl rfl rfl,
      ((C.plantTo _).step (reads _ _ _ _ O.way hi) (post O').1 (post O').2).clearForEv⟩
  | tick _ _ _ ih | touch _ _ _ ih =>
    rintro hev ⟨D, K, O, C⟩
    exact ih (fun q hq => hev q (List.mem_cons_of_mem _ hq)) ⟨D, K, O.same rfl rfl rfl rfl rfl rfl, C⟩
  | spec _ _ _ _ _ _ ih | answer _ ih => exact fun hev => ih fun q hq => hev q (List.mem_cons_of_mem _ hq)
  | crash _ h0 _ ih =>
    exact fun hev _ => ih (fun q hq => hev q (List.mem_cons_of_mem _ hq)) (anew h0 (.keepDur _ _ _ _))
  | glitch h | glitchPc h => rw [hf] at h; cases h
  | stopCrash _ _ _ _ _ _ h0 _ ih =>
    exact fun hev _ => ih (fun q hq => hev q (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ hq)))) (anew h0 (.keepDur _ _ _ _))

/-- The flow leg over the executions of an accepted text, from any start. -/
theorem flows_kept {E : Execution → Prop} (hE : ∀ x, E x → ∃ t0, Ran p hw t0 x) (level chan : Nat → Nat) :
    FlowsKeptB E (elaborateText p.text) hw (Decl.ofText p.text).outside level chan := by
  have hfl : ∀ {a b : Nat}, a = 0 → Ref.Flows a b := fun {a b} ha => by
    show a &&& b = a
    rw [ha]
    exact Nat.zero_and b
  have reads := (hp.rig hs).reads
  have visits : ∀ {x c evs t0 u sh i e rest}, E x → x.EventsOf c evs → RestartTCtlOk (elaborateText p.text) c t0 →
      ShadowVisits x (elaborateText p.text) hw (Decl.ofText p.text).outside c t0 (.start t0.lab t0.capLab) evs u sh
        ((i, e) :: rest) →
      x.shapeAt i = 0 ∧ ∃ D K, Open (elaborateText p.text) u D K ∧ Axiomatic.Shade (sh.at u.pc) D K := by
    intro x c evs t0 u sh i e rest hx hev h0 hv
    obtain ⟨_, R⟩ := hE x hx
    obtain ⟨_, _, W⟩ := R.watch hp hs
    obtain ⟨D, K, O, C⟩ := R.shaded hp hs hv (fun q hq => (hev.2.1 q hq).1) ⟨_, _, Open.fresh h0, .start _ _⟩
    exact ⟨W.flat i, D, K, O, C.at _⟩
  refine ⟨reads, fun x hx c evs t0 u sh i e rest ins w t' ho hev h0 hv _ hi hem => ?_,
    fun x hx c evs t0 u sh i rest shp ho hev h0 hv _ hi => ?_⟩
  · obtain ⟨hz, D, K, O, C⟩ := visits hx hev h0 hv
    have hr := reads _ _ _ _ O.way hi
    have hin := C.inLab hr
    have hform := (Prog.heldForm hi).team
    cases ins with
    | send qid payload label ch released auth =>
      obtain ⟨rfl, rfl, rfl⟩ := hform
      refine hfl (or_zero (or_zero (or_zero rfl (C.lab qid (hr.1 qid List.mem_cons_self))) ?_) C.control)
      exact C.lab payload (hr.1 payload (List.mem_cons_of_mem qid List.mem_cons_self))
    | store => exact ⟨fun _ _ => ⟨hfl hin, True.intro⟩, .inl C.control⟩
    | allocS => exact hfl (or_zero hin ((Execution.roomAt_none hs.2.2 _ _).trans hz))
    | free | grant | share => exact fun _ _ => hfl hin
    | ask | stop | spawn | join | lock | unlock => exact or_zero C.course hin
    | const | arith | jump | branch | load | take | msgPresent | msgPayload | assert | pick | mark | require => trivial
    | _ => exact hform.elim
  · obtain ⟨-, D, K, O, C⟩ := visits hx hev h0 hv
    exact or_zero C.course (C.inLab (reads _ _ _ _ O.way hi))

end Walk

section Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include ha he

/-- Flows through control in B, from the canonical start. -/
theorem goal_flowsB : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    FlowsKeptB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level (M.decl p).channelLevel := by
  intro t h hac hr _ _
  obtain ⟨p, hp, rfl, hs, hc, h1, -⟩ := on_text M ha he hac hr
  rw [hc]
  exact flows_kept hp hs h1 _ _

/-- Flows through control in B, from every free start. -/
theorem goal_flowsBFrom : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
      FlowsKeptB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside (M.decl p).level
        (M.decl p).channelLevel := by
  intro t h hac hr _ _ t0 img ua0 _
  obtain ⟨p, hp, rfl, hs, hc, -, h1⟩ := on_text M ha he hac hr
  rw [hc]
  exact flows_kept hp hs (h1 t0 img ua0) _ _

end Goal

end Gabbro.Core.Lang.M0a
