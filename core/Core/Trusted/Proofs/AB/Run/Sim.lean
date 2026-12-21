module

public import Core.Trusted.Proofs.AB.Run.Point

/-
  Every context of the program follows its code in B through its events of the reading of a crash-free code
  run of A that keeps A's guarantees. Along the run, B follows the context up to the current point with a
  control that agrees with A's while it runs and has events ahead, or that stays where it was forced out
  (`SimInv`); a silent step of it is a silent step of B, a recorded step an emitting step, a stop a stop, an
  answer to it an answer, and every other step leaves it alone.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The reading of a run from the empty state as an execution of B. -/
abbrev readX (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) : Execution :=
  Execution.ofList (readRun (State.empty dom dR) [] run) dom dR

/-- Context `c` stopped at event `τs` from control `t` in domain `dm`: the tick and the touch of its stop
    follow, and then, up to `τ`, only answers, crashes, faults, touches of the outside and other contexts. -/
structure StopAt (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (τs : Nat) (t : TCtl) (dm τ : Nat) : Prop where
  own : t.owed = none
  ins : code.instr t.pc = some .stop
  dom : x.DomainAt c τs dm
  endc : x.event τs = some (.endCtx c (t.atJoin code.joinAt).ctlLab)
  tick : x.event (τs + 1) = some (.tick c (hw.dur .stop (x.uarchAt (τs + 1) (hw.timingCell dm)) (t.view .stop)) false)
  touch : x.event (τs + 2) =
    some (.touch c (hw.timingCell dm) (hw.touch (x.uarchAt (τs + 2) (hw.timingCell dm)) .stop (t.touchOf t.cleared .stop)))
  rest : Stopped x c (τs + 3) τ

/-- The simulation of context `c` at point `τ` of the run with A in `u`. -/
def SimInv (code : Code) (hw : Hw) (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (c : Ctx) (τ : Nat) (u : CSys) : Prop :=
  (∃ t, Upto (readX dom dR run) code hw c (TCtl.init code c) τ t ∧ t.owed = none ∧
      ((u.ref.ended c = false ∧ CtlRel (readRun (State.empty dom dR) [] run) c τ (u.ctl c) t) ∨
        evsFrom (readX dom dR run) c τ = [] ∨ u.ref.ended c = true)) ∨
  (u.ref.ended c = true ∧ ∃ τs t dm, τs + 2 < τ ∧
      Upto (readX dom dR run) code hw c (TCtl.init code c) τs t ∧ StopAt (readX dom dR run) code hw c τs t dm τ)

theorem simInv_init (code : Code) (hw : Hw) (dom : Ctx → Domain) (run : Run) (c : Ctx) :
    SimInv code hw dom dR run c 0 (codeInit code dom dR) :=
  Or.inl ⟨_, Upto.start, rfl, Or.inl ⟨rfl, ctlRel_init _ code c 0⟩⟩

theorem simInv_same {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    (href : u'.ref = u.ref) (hctl : u'.ctl c = u.ctl c) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c τ u' := by
  unfold SimInv
  rw [href, hctl]
  exact h

theorem simInv_other {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    (hev : ∀ e, (readX dom dR run).event τ = some e → ¬ Mine c e) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone | hpre⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · refine Or.inl ⟨t, Upto.other hup hev, hown, Or.inl ⟨by rw [hend]; exact he, ?_⟩⟩
    rw [hctl]
    refine hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_
    have hkτ : k = τ := by omega
    subst hkτ
    exact hev _ hk (Or.inr rfl)
  · exact Or.inl ⟨t, Upto.other hup hev, hown, Or.inr (Or.inl (by rw [← evsFrom_other hev]; exact hdone))⟩
  · exact Or.inl ⟨t, Upto.other hup hev, hown, Or.inr (Or.inr (by rw [hend]; exact hpre))⟩
  · exact Or.inr ⟨by rw [hend]; exact he, τs, t, dm, by omega, hup, { hS with rest := Stopped.other hS.rest hev }⟩

/-- Two events of other contexts in a row: a silent instruction of another context, its tick and its touch. -/
theorem simInv_other2 {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    (hev : ∀ e, (readX dom dR run).event τ = some e → ¬ Mine c e)
    (hev1 : ∀ e, (readX dom dR run).event (τ + 1) = some e → ¬ Mine c e) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1 + 1) u' :=
  simInv_other hev1 rfl rfl (simInv_other (u' := u') hev hctl hend h)

/-- Three events of other contexts in a row: an instruction of another context, its tick and its touch. -/
theorem simInv_other3 {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    (hev : ∀ e, (readX dom dR run).event τ = some e → ¬ Mine c e)
    (hev1 : ∀ e, (readX dom dR run).event (τ + 1) = some e → ¬ Mine c e)
    (hev2 : ∀ e, (readX dom dR run).event (τ + 1 + 1) = some e → ¬ Mine c e) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1 + 1 + 1) u' :=
  simInv_other hev2 rfl rfl (simInv_other2 (u' := u') hev hev1 hctl hend h)

/-- A fault of a register of context `c` at its address: the context in B changes the same register at the
    glitch event the reading records. -/
theorem simInv_glitch {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    {r : Reg} {v : Nat} {cap : Cap} (hcf : hw.cpuFaults = true ∨ hw.stableHw = false) (href : u'.ref = u.ref)
    (hctl : u'.ctl c = { (u.ctl c).set r v ((u.ctl c).lab r) with cap := upd (u.ctl c).cap r cap })
    (hnend : u.ref.ended c = false) (hτ : τ < (readX dom dR run).size)
    (hev : (readX dom dR run).event τ = some (.glitch c (u.ctl c).pc r v (toHandle cap)))
    (h : SimInv code hw dom dR run c τ u) : SimInv code hw dom dR run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone | hpre⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · rw [hrel.pc] at hev
    refine Or.inl ⟨_, Upto.glitch (r := r) (v := v) (h := toHandle cap) hup hcf hown hτ hev, hown,
      Or.inl ⟨by rw [href]; exact he, ?_⟩⟩
    have hrel' := hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => by
      have hkτ : k = τ := by omega
      subst hkτ
      have hev' : (readRun (State.empty dom dR) [] run)[k]? = some (.glitch c t.pc r v (toHandle cap)) := hev
      rw [hev'] at hk
      cases hk
    rw [hctl]
    exact ⟨hrel'.pc, by funext q; show (if q = r then v % 2 ^ 64 else (u.ctl c).reg q) = _; rw [hrel'.reg]; rfl,
      by funext q; show (if q = r then (u.ctl c).lab r else (u.ctl c).lab q) = (if q = r then t.lab r else t.lab q)
         rw [hrel'.lab],
      hrel'.capLab, hrel'.msgLab, hrel'.ctl,
      fun k => by
        show toHandle (if k = r then cap else (u.ctl c).cap k) = (if k = r then toHandle cap else t.cap k)
        split
        · rfl
        · exact hrel'.cap k,
      hrel'.msg,
      by funext q; show (if q = r then false else (u.ctl c).rel q) = (if q = r then false else t.rel q)
         rw [hrel'.rel]⟩
  · rw [evsFrom_mine (c := c) hτ hev rfl rfl] at hdone
    cases hdone
  · rw [hnend] at hpre
    cases hpre
  · rw [hnend] at he
    cases he

theorem simInv_glitchPc {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    {r : Reg} {v : Nat} {cap : Cap} {npc : Nat} (hcf : hw.cpuFaults = true ∨ hw.stableHw = false) (href : u'.ref = u.ref)
    (hctl : u'.ctl c = { (u.ctl c).set r v ((u.ctl c).lab r) with cap := upd (u.ctl c).cap r cap, pc := npc })
    (hnend : u.ref.ended c = false) (hnpc : npc < 2 ^ 64) (hτ : τ < (readX dom dR run).size)
    (hev : (readX dom dR run).event τ = some (.glitchPc c (u.ctl c).pc r v (toHandle cap) npc))
    (h : SimInv code hw dom dR run c τ u) : SimInv code hw dom dR run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone | hpre⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · rw [hrel.pc] at hev
    refine Or.inl ⟨_, Upto.glitchPc (r := r) (v := v) (h := toHandle cap) (npc := npc) hup hcf hown hnpc hτ hev, hown,
      Or.inl ⟨by rw [href]; exact he, ?_⟩⟩
    have hrel' := hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => by
      have hkτ : k = τ := by omega
      subst hkτ
      have hev' : (readRun (State.empty dom dR) [] run)[k]? = some (.glitchPc c t.pc r v (toHandle cap) npc) := hev
      rw [hev'] at hk
      cases hk
    rw [hctl]
    exact ⟨rfl, by funext q; show (if q = r then v % 2 ^ 64 else (u.ctl c).reg q) = _; rw [hrel'.reg]; rfl,
      by funext q; show (if q = r then (u.ctl c).lab r else (u.ctl c).lab q) = (if q = r then t.lab r else t.lab q)
         rw [hrel'.lab],
      hrel'.capLab, hrel'.msgLab, hrel'.ctl,
      fun k => by
        show toHandle (if k = r then cap else (u.ctl c).cap k) = (if k = r then toHandle cap else t.cap k)
        split
        · rfl
        · exact hrel'.cap k,
      hrel'.msg,
      by funext q; show (if q = r then false else (u.ctl c).rel q) = (if q = r then false else t.rel q)
         rw [hrel'.rel]⟩
  · rw [evsFrom_mine (c := c) hτ hev rfl rfl] at hdone
    cases hdone
  · rw [hnend] at hpre
    cases hpre
  · rw [hnend] at he
    cases he

theorem simInv_undSet {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    {r : Reg} {v : Nat} {cap : Cap} {npc : Nat} (hnd : hw.noUndeclaredAccess = false) (href : u'.ref = u.ref)
    (hctl : u'.ctl c = { (u.ctl c).set r v (1 <<< 64) with cap := upd (u.ctl c).cap r cap, pc := npc })
    (hnend : u.ref.ended c = false) (hτ : τ < (readX dom dR run).size)
    (hev : (readX dom dR run).event τ = some (.undSet c (u.ctl c).pc r v (toHandle cap) npc))
    (h : SimInv code hw dom dR run c τ u) : SimInv code hw dom dR run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone | hpre⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · rw [hrel.pc] at hev
    refine Or.inl ⟨_, Upto.undSet (r := r) (v := v) (h := toHandle cap) (npc := npc) hup hnd hown hτ hev, hown,
      Or.inl ⟨by rw [href]; exact he, ?_⟩⟩
    have hrel' := hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => by
      have hkτ : k = τ := by omega
      subst hkτ
      have hev' : (readRun (State.empty dom dR) [] run)[k]? = some (.undSet c t.pc r v (toHandle cap) npc) := hev
      rw [hev'] at hk
      cases hk
    rw [hctl]
    exact ⟨rfl, by funext q; show (if q = r then v % 2 ^ 64 else (u.ctl c).reg q) = _; rw [hrel'.reg]; rfl,
      by funext q; show (if q = r then 1 <<< 64 else (u.ctl c).lab q) = (if q = r then 1 <<< 64 else t.lab q)
         rw [hrel'.lab],
      hrel'.capLab, hrel'.msgLab, hrel'.ctl,
      fun k => by
        show toHandle (if k = r then cap else (u.ctl c).cap k) = (if k = r then toHandle cap else t.cap k)
        split
        · rfl
        · exact hrel'.cap k,
      hrel'.msg,
      by funext q; show (if q = r then false else (u.ctl c).rel q) = (if q = r then false else t.rel q)
         rw [hrel'.rel]⟩
  · rw [evsFrom_mine (c := c) hτ hev rfl rfl] at hdone
    cases hdone
  · rw [hnend] at hpre
    cases hpre
  · rw [hnend] at he
    cases he

theorem simInv_answer {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} {m : Message} (hτ : τ < (readX dom dR run).size)
    (hev : (readX dom dR run).event τ = some (.recv c m)) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone | hpre⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · refine Or.inl ⟨t, Upto.answer hup hτ hev, hown, Or.inl ⟨by rw [hend]; exact he, ?_⟩⟩
    rw [hctl]
    refine hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_
    have hkτ : k = τ := by omega
    subst hkτ
    have hev' : (readRun (State.empty dom dR) [] run)[k]? = some (.recv c m) := hev
    rw [hev'] at hk
    cases hk
  · rw [evsFrom_mine (c := c) hτ hev rfl rfl] at hdone
    cases hdone
  · exact Or.inl ⟨t, Upto.answer hup hτ hev, hown, Or.inr (Or.inr (by rw [hend]; exact hpre))⟩
  · exact Or.inr ⟨by rw [hend]; exact he, τs, t, dm, by omega, hup, { hS with rest := Stopped.answer hS.rest hev }⟩

theorem simInv_crash {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} {t' : TCtl} (hdom : ∀ i, ((readX dom dR run).event i).isSome = true ↔ i < (readX dom dR run).size)
    (hτ : τ < (readX dom dR run).size) (hev : (readX dom dR run).event τ = some .crash)
    (hr : RestartTCtlOk code c t')
    (hrel : CtlRel (readRun (State.empty dom dR) [] run) c (τ + 1) (u'.ctl c) t')
    (hend : u'.ref.ended c = false) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1) u' := by
  have howed : t'.owed = none := hr.elim (fun h => h.2.2.2) (fun h => by subst h; rfl)
  rcases h with ⟨t, hup, hown, ⟨he, _⟩ | hdone | _⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · exact Or.inl ⟨t', Upto.crash hup hτ hev hr, howed, Or.inl ⟨hend, hrel⟩⟩
  · rw [evsFrom_crash hτ hev] at hdone
    cases hdone
  · exact Or.inl ⟨t', Upto.crash hup hτ hev hr, howed, Or.inl ⟨hend, hrel⟩⟩
  · obtain ⟨L, hL, hLp⟩ := stopped_split hdom hS.rest
    have htouch : (readX dom dR run).event (τs + 1 + 1) = _ := hS.touch
    exact Or.inl ⟨t', Upto.restart dm hup hS.own hS.ins hS.dom (by omega) hS.endc hS.tick htouch hL hLp hτ hev hr, howed,
      Or.inl ⟨hend, hrel⟩⟩

theorem simInv_crashWarm {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} {t' : TCtl} (hdom : ∀ i, ((readX dom dR run).event i).isSome = true ↔ i < (readX dom dR run).size)
    (hτ : τ < (readX dom dR run).size) (hev : (readX dom dR run).event τ = some .crashWarm)
    (hr : RestartTCtlOk code c t')
    (hrel : CtlRel (readRun (State.empty dom dR) [] run) c (τ + 1) (u'.ctl c) t')
    (hend : u'.ref.ended c = false) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1) u' := by
  have howed : t'.owed = none := hr.elim (fun h => h.2.2.2) (fun h => by subst h; rfl)
  rcases h with ⟨t, hup, hown, ⟨he, _⟩ | hdone | _⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · exact Or.inl ⟨t', Upto.crashWarm hup hτ hev hr, howed, Or.inl ⟨hend, hrel⟩⟩
  · exact Or.inl ⟨t', Upto.crashWarm hup hτ hev hr, howed, Or.inl ⟨hend, hrel⟩⟩
  · exact Or.inl ⟨t', Upto.crashWarm hup hτ hev hr, howed, Or.inl ⟨hend, hrel⟩⟩
  · obtain ⟨L, hL, hLp⟩ := stopped_split hdom hS.rest
    have htouch : (readX dom dR run).event (τs + 1 + 1) = _ := hS.touch
    exact Or.inl ⟨t', Upto.stopCrashWarm dm hup hS.own hS.ins hS.dom (by omega) hS.endc hS.tick htouch hL hLp hτ hev hr, howed,
      Or.inl ⟨hend, hrel⟩⟩

theorem simInv_resetDev {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} (hdom : ∀ i, ((readX dom dR run).event i).isSome = true ↔ i < (readX dom dR run).size)
    (hτ : τ < (readX dom dR run).size) (hev : (readX dom dR run).event τ = some (.resetDev c))
    (hctl : u'.ctl c = Ctl.init code c) (hend : u'.ref.ended c = u.ref.ended c)
    (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, _⟩ | hdone | hpre⟩ | ⟨he, τs, t, dm, hlt, hup, hS⟩
  · exact Or.inl ⟨_, Upto.resetDev hup hτ hev, rfl, Or.inl ⟨by rw [hend]; exact he, by rw [hctl]; exact ctlRel_init _ code c _⟩⟩
  · rw [evsFrom_mine (c := c) hτ hev rfl rfl] at hdone
    cases hdone
  · exact Or.inl ⟨_, Upto.resetDev hup hτ hev, rfl, Or.inr (Or.inr (by rw [hend]; exact hpre))⟩
  · obtain ⟨L, hL, hLp⟩ := stopped_split hdom hS.rest
    have htouch : (readX dom dR run).event (τs + 1 + 1) = _ := hS.touch
    exact Or.inl ⟨_, Upto.stopResetDev dm hup hS.own hS.ins hS.dom (by omega) hS.endc hS.tick htouch hL hLp hτ hev, rfl,
      Or.inr (Or.inr (by rw [hend]; exact he))⟩

theorem readX_size (dom : Ctx → Domain) (run : Run) : (readX dom dR run).size = run.length := by
  show (readRun (State.empty dom dR) [] run).length = run.length
  rw [readRun_length]
  simp only [List.length_nil]
  omega

/-- At the end of the run, B's thread of the context exists. -/
theorem simInv_final {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c : Ctx} {τ : Nat} {u : CSys} (hτ : run.length ≤ τ)
    (h : SimInv code hw dom dR run c τ u) :
    Thread (readX dom dR run) code hw c (TCtl.init code c) (evsFrom (readX dom dR run) c 0) := by
  have hsz : (readX dom dR run).size ≤ τ := by rw [readX_size]; exact hτ
  have hdom := hR.wf.domain
  rcases h with ⟨t, hup, _⟩ | ⟨_, τs, t, dm, hlt, hup, hS⟩
  · apply upto_thread hup
    rw [evsFrom_ge hsz]
    exact Thread.done t
  · apply upto_thread hup
    have hτs : τs < (readX dom dR run).size := (hdom τs).mp (by rw [hS.endc]; rfl)
    have hτs1 : τs + 1 < (readX dom dR run).size := (hdom (τs + 1)).mp (by rw [hS.tick]; rfl)
    have hτs2 : τs + 1 + 1 < (readX dom dR run).size := (hdom (τs + 2)).mp (by rw [hS.touch]; rfl)
    have htouch : (readX dom dR run).event (τs + 1 + 1) = _ := hS.touch
    obtain ⟨L, hL, hLp⟩ := stopped_split hdom hS.rest
    rw [evsFrom_mine (c := c) hτs hS.endc rfl rfl, evsFrom_mine (c := c) hτs1 hS.tick rfl rfl,
      evsFrom_mine (c := c) hτs2 htouch rfl rfl, show τs + 1 + 1 + 1 = τs + 3 by omega, hL, evsFrom_ge hsz,
      List.append_nil]
    exact Thread.stop dm hS.own hS.ins hS.dom (stopTail_build hLp)

theorem exec_not_endCtx {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (hx : Exec hw s c l d tl i (some r) l') (hstop : i ≠ .stop) : ∀ c' shp, r ≠ .endCtx c' shp := by
  cases hx <;> first | exact absurd rfl hstop | (intro c' shp h; cases h)

theorem exec_not_crash {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (hx : Exec hw s c l d tl i (some r) l') : r ≠ .crash := by
  intro h
  subst h
  cases hx

theorem exec_not_crashWarm {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (hx : Exec hw s c l d tl i (some r) l') : r ≠ .crashWarm := by
  intro h
  subst h
  cases hx

theorem apply_ended_noend (s : State) (r : Step) (c : Ctx) (h : ∀ c' shp, r ≠ .endCtx c' shp) (hc : r ≠ .crash) (hcw : r ≠ .crashWarm)
    (hp : ∀ c₀ shp, r ≠ .preempt c₀ c shp) (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).ended c = s.ended c := by
  cases r with
  | endCtx c' shp => exact absurd rfl (h c' shp)
  | crash => exact absurd rfl hc
  | crashWarm => exact absurd rfl hcw
  | preempt c₀ c' shp =>
    show (if c = c' then true else s.ended c) = s.ended c
    rw [if_neg (fun he => hp c₀ shp (by subst he; rfl))]
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

theorem exec_not_preempt_self {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (hx : Exec hw s c l d tl i (some r) l') : ∀ c₀ shp, r ≠ .preempt c₀ c shp := by
  intro c₀ shp he
  cases hx with
  | preempt q hne =>
    cases he
    exact hne.1 rfl
  | _ => cases he

theorem apply_ended_ne (s : State) (r : Step) (c : Ctx) (h : r.ctx ≠ c) (hc : r ≠ .crash) (hcw : r ≠ .crashWarm)
    (hp : ∀ c₀ shp, r ≠ .preempt c₀ c shp) (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).ended c = s.ended c := by
  cases r with
  | crashWarm => exact absurd rfl hcw
  | endCtx c' shp =>
    show (if c = c' then true else s.ended c) = s.ended c
    rw [if_neg (fun he => h he.symm)]
  | crash => exact absurd rfl hc
  | preempt c₀ c' shp =>
    show (if c = c' then true else s.ended c) = s.ended c
    rw [if_neg (fun he => hp c₀ shp (by subst he; rfl))]
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

/-- Another context forces `c` out: the three events of its step are not `c`'s, and from then on `c` stays
    where it was, ended. -/
theorem simInv_preempted {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} (hev : ∀ e, (readX dom dR run).event τ = some e → ¬ Mine c e)
    (hev1 : ∀ e, (readX dom dR run).event (τ + 1) = some e → ¬ Mine c e)
    (hev2 : ∀ e, (readX dom dR run).event (τ + 1 + 1) = some e → ¬ Mine c e)
    (hend : u'.ref.ended c = true) (h : SimInv code hw dom dR run c τ u) :
    SimInv code hw dom dR run c (τ + 1 + 1 + 1) u' := by
  rcases h with ⟨t, hup, hown, _⟩ | ⟨_, τs, t, dm, hlt, hup, hS⟩
  · exact Or.inl ⟨t, Upto.other (Upto.other (Upto.other hup hev) hev1) hev2, hown, Or.inr (Or.inr hend)⟩
  · exact Or.inr ⟨hend, τs, t, dm, by omega, hup,
      { hS with rest := Stopped.other (Stopped.other (Stopped.other hS.rest hev) hev1) hev2 }⟩

theorem drop_cons {run : Run} {τ : Nat} {r : Step} {rest : Run} (h : run.drop τ = r :: rest) :
    ∃ hτ : τ < run.length, run[τ] = r ∧ run.drop (τ + 1) = rest := by
  have hτ : τ < run.length := by
    have := congrArg List.length h
    rw [List.length_drop, List.length_cons] at this
    omega
  rw [List.drop_eq_getElem_cons hτ] at h
  cases h
  exact ⟨hτ, rfl, rfl⟩

end Gabbro.Core.AB
