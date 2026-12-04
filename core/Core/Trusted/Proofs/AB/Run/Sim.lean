module

public import Core.Trusted.Proofs.AB.Run.Point

/-
  Every context of the program follows its code in B through its events of the reading of a crash-free code
  run of A that keeps A's guarantees. Along the run, B follows the context up to the current point with a
  control that agrees with A's while it runs and has events ahead (`SimInv`); a silent step of it is a silent
  step of B, a recorded step an emitting step, a stop a stop, an answer to it an answer, and every other step
  leaves it alone.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The reading of a run from the empty state as an execution of B. -/
abbrev readX (dom : Ctx → Domain) (run : Run) : Execution :=
  Execution.ofList (readRun (State.empty dom) [] run) dom

/-- The simulation of context `c` at point `τ` of the run with A in `u`. -/
def SimInv (code : Code) (hw : Hw) (dom : Ctx → Domain) (run : Run) (c : Ctx) (τ : Nat) (u : CSys) : Prop :=
  (∃ t, Upto (readX dom run) code hw.dur hw.hash hw.cpuFaults c (TCtl.init code c) τ t ∧ t.owed = none ∧
      ((u.ref.ended c = false ∧ CtlRel (readRun (State.empty dom) [] run) c τ (u.ctl c) t) ∨
        evsFrom (readX dom run) c τ = [])) ∨
  (u.ref.ended c = true ∧ ∃ τs t w, τs + 1 < τ ∧
      Upto (readX dom run) code hw.dur hw.hash hw.cpuFaults c (TCtl.init code c) τs t ∧ t.owed = none ∧
      code.instr t.pc = some .stop ∧ (readX dom run).event τs = some (.endCtx c) ∧
      (readX dom run).event (τs + 1) = some (.tick c (hw.dur .stop w ⟨t.pc, t.reg, t.touchAddr .stop⟩)) ∧
      Stopped (readX dom run) c (τs + 1 + 1) τ)

theorem simInv_init (code : Code) (hw : Hw) (dom : Ctx → Domain) (run : Run) (c : Ctx) :
    SimInv code hw dom run c 0 (codeInit code dom) :=
  Or.inl ⟨_, Upto.start, rfl, Or.inl ⟨rfl, ctlRel_init _ code c 0⟩⟩

theorem simInv_same {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    (href : u'.ref = u.ref) (hctl : u'.ctl c = u.ctl c) (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c τ u' := by
  unfold SimInv
  rw [href, hctl]
  exact h

theorem simInv_other {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    (hev : ∀ e, (readX dom run).event τ = some e → ¬ Mine c e) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone⟩ | ⟨he, τs, t, w, hlt, hup, hown, hins, hev', htk, hst⟩
  · refine Or.inl ⟨t, Upto.other hup hev, hown, Or.inl ⟨by rw [hend]; exact he, ?_⟩⟩
    rw [hctl]
    refine hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_
    have hkτ : k = τ := by omega
    subst hkτ
    exact hev _ hk (Or.inr rfl)
  · exact Or.inl ⟨t, Upto.other hup hev, hown, Or.inr (by rw [← evsFrom_other hev]; exact hdone)⟩
  · exact Or.inr ⟨by rw [hend]; exact he, τs, t, w, by omega, hup, hown, hins, hev', htk, Stopped.other hst hev⟩

/-- Two events of other contexts in a row: an instruction of another context and its tick. -/
theorem simInv_other2 {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    (hev : ∀ e, (readX dom run).event τ = some e → ¬ Mine c e)
    (hev1 : ∀ e, (readX dom run).event (τ + 1) = some e → ¬ Mine c e) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c (τ + 1 + 1) u' :=
  simInv_other hev1 rfl rfl (simInv_other (u' := u') hev hctl hend h)

/-- A fault of a register of context `c`: the context in B changes the same register without an event. -/
theorem simInv_glitch {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat} {u u' : CSys}
    {r : Reg} {v : Nat} {cap : Cap} (hcf : hw.cpuFaults = true) (href : u'.ref = u.ref)
    (hctl : u'.ctl c = { (u.ctl c).set r v ((u.ctl c).lab r) with cap := upd (u.ctl c).cap r cap })
    (h : SimInv code hw dom run c τ u) : SimInv code hw dom run c τ u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone⟩ | ⟨he, τs, t, w, hlt, hup, hown, hins, hev', htk, hst⟩
  · refine Or.inl ⟨_, Upto.glitch (r := r) (v := v) (h := toHandle cap) hup hcf, hown, Or.inl ⟨by rw [href]; exact he, ?_⟩⟩
    rw [hctl]
    exact ⟨hrel.pc, by funext q; show (if q = r then v else (u.ctl c).reg q) = _; rw [hrel.reg]; rfl,
      by funext q; show (if q = r then (u.ctl c).lab r else (u.ctl c).lab q) = (if q = r then t.lab r else t.lab q)
         rw [hrel.lab],
      fun k => by
        show toHandle (if k = r then cap else (u.ctl c).cap k) = (if k = r then toHandle cap else t.cap k)
        split
        · rfl
        · exact hrel.cap k,
      hrel.msg,
      by funext q; show (if q = r then false else (u.ctl c).rel q) = (if q = r then false else t.rel q)
         rw [hrel.rel]⟩
  · exact Or.inl ⟨t, hup, hown, Or.inr hdone⟩
  · exact Or.inr ⟨by rw [href]; exact he, τs, t, w, hlt, hup, hown, hins, hev', htk, hst⟩

theorem simInv_answer {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} {m : Message} (hτ : τ < (readX dom run).size)
    (hev : (readX dom run).event τ = some (.recv c m)) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone⟩ | ⟨he, τs, t, w, hlt, hup, hown, hins, hev', htk, hst⟩
  · refine Or.inl ⟨t, Upto.answer hup hτ hev, hown, Or.inl ⟨by rw [hend]; exact he, ?_⟩⟩
    rw [hctl]
    refine hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_
    have hkτ : k = τ := by omega
    subst hkτ
    have hev' : (readRun (State.empty dom) [] run)[k]? = some (.recv c m) := hev
    rw [hev'] at hk
    cases hk
  · rw [evsFrom_mine (c := c) hτ hev rfl] at hdone
    cases hdone
  · exact Or.inr ⟨by rw [hend]; exact he, τs, t, w, by omega, hup, hown, hins, hev', htk, Stopped.answer hst hev⟩

theorem simInv_fault {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} {l v : Nat} (hτ : τ < (readX dom run).size)
    (hev : (readX dom run).event τ = some (.fault l v)) (hc : 0 = c) (hctl : u'.ctl c = u.ctl c)
    (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, hrel⟩ | hdone⟩ | ⟨he, τs, t, w, hlt, hup, hown, hins, hev', htk, hst⟩
  · refine Or.inl ⟨t, Upto.fault hup hτ hev hc, hown, Or.inl ⟨by rw [hend]; exact he, ?_⟩⟩
    rw [hctl]
    refine hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_
    have hkτ : k = τ := by omega
    subst hkτ
    have hev' : (readRun (State.empty dom) [] run)[k]? = some (.fault l v) := hev
    rw [hev'] at hk
    cases hk
  · rw [evsFrom_mine (c := c) hτ hev hc] at hdone
    cases hdone
  · exact Or.inr ⟨by rw [hend]; exact he, τs, t, w, by omega, hup, hown, hins, hev', htk, Stopped.fault hst hev⟩

theorem simInv_crash {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run} {c : Ctx} {τ : Nat}
    {u u' : CSys} (hτ : τ < (readX dom run).size) (hev : (readX dom run).event τ = some .crash)
    (hctl : u'.ctl c = Ctl.init code c) (hend : u'.ref.ended c = u.ref.ended c) (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c (τ + 1) u' := by
  rcases h with ⟨t, hup, hown, ⟨he, _⟩ | hdone⟩ | ⟨he, τs, t, w, hlt, hup, hown, hins, hev', htk, hst⟩
  · exact Or.inl ⟨_, Upto.crash hup hτ hev, rfl, Or.inl ⟨by rw [hend]; exact he,
      by rw [hctl]; exact ctlRel_init _ code c _⟩⟩
  · rw [evsFrom_crash hτ hev] at hdone
    cases hdone
  · exact Or.inr ⟨by rw [hend]; exact he, τs, t, w, by omega, hup, hown, hins, hev', htk, Stopped.crash hst hev⟩

theorem readX_size (dom : Ctx → Domain) (run : Run) : (readX dom run).size = run.length := by
  show (readRun (State.empty dom) [] run).length = run.length
  rw [readRun_length]
  simp only [List.length_nil]
  omega

/-- At the end of the run, B's thread of the context exists. -/
theorem simInv_final {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom run) {c : Ctx} {τ : Nat} {u : CSys} (hτ : run.length ≤ τ)
    (h : SimInv code hw dom run c τ u) :
    Thread (readX dom run) code hw.dur hw.hash hw.cpuFaults c (TCtl.init code c) (evsFrom (readX dom run) c 0) := by
  have hsz : (readX dom run).size ≤ τ := by rw [readX_size]; exact hτ
  have hdom := hR.wf.domain
  rcases h with ⟨t, hup, _⟩ | ⟨_, τs, t, w, hlt, hup, hown, hins, hev, htk, hst⟩
  · apply upto_thread hup
    rw [evsFrom_ge hsz]
    exact Thread.done t
  · apply upto_thread hup
    have hτs : τs < (readX dom run).size := (hdom τs).mp (by rw [hev]; rfl)
    have hτs1 : τs + 1 < (readX dom run).size := (hdom (τs + 1)).mp (by rw [htk]; rfl)
    rw [evsFrom_mine (c := c) hτs hev rfl, evsFrom_mine (c := c) hτs1 htk rfl]
    have hrest : ∀ p ∈ evsFrom (readX dom run) c (τs + 1 + 1),
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ l v, p.2 = .fault l v := by
      intro p hp
      refine stopped_recv hdom hst p hp ?_
      have h2 := ((mem_evsFrom hdom _ _ rfl p).mp hp).2.1
      exact Nat.lt_of_lt_of_le ((hdom p.1).mp (by rw [h2]; rfl)) hsz
    have hnt : ∀ p ∈ evsFrom (readX dom run) c (τs + 1 + 1), ¬ ∃ d, p.2 = .tick c d := by
      rintro p hp ⟨d, hd⟩
      rcases hrest p hp with ⟨m, hm⟩ | hm | ⟨l, v, hm⟩ <;> rw [hm] at hd <;> cases hd
    refine Thread.stop w hown hins (fun p hp => ?_) (fun p hp q hq hpt hqt => ?_)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases hrest p hp with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
    · rcases List.mem_cons.mp hp with rfl | hp'
      · rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exact absurd hqt (hnt q hq')
      · exact absurd hpt (hnt p hp')

theorem exec_not_endCtx {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {i : Instr} {r : Step} {l' : Ctl}
    (hx : Exec hw s c l d i (some r) l') (hstop : i ≠ .stop) : ∀ c', r ≠ .endCtx c' := by
  cases hx <;> first | exact absurd rfl hstop | (intro c' h; cases h)

theorem apply_ended_noend (s : State) (r : Step) (h : ∀ c', r ≠ .endCtx c') : (Step.apply s r).ended = s.ended := by
  cases r with
  | endCtx c' => exact absurd rfl (h c')
  | _ => rfl

theorem apply_ended_ne (s : State) (r : Step) (c : Ctx) (h : r.ctx ≠ c) : (Step.apply s r).ended c = s.ended c := by
  cases r with
  | endCtx c' =>
    show (if c = c' then true else s.ended c) = s.ended c
    rw [if_neg (fun he => h he.symm)]
  | _ => rfl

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
