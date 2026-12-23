module

public import Core.Trusted.Proofs.Runs.Flow.Same.EmitsAlike
public import Core.Trusted.Axiomatic.Liveness

/-
  The control a context starts with on B changes nothing of what it does, in a text that writes every register
  before it reads it: along the same events it comes to the same place from every control a loader or a crash may
  leave, with the same values in all registers the next instruction reads (`Visits.from_any`). So the start control
  `Execution.WaitingB` names changes nothing: the waiting instruction and the question or lock it reads from its
  registers are the same from the control the context really started with.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {D K : Reg → Prop} {t u s : TCtl} {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {i : Nat}

theorem TCtl.Alike.refl (t : TCtl) (D K : Reg → Prop) : t.Alike D K t :=
  ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem TCtl.Alike.mono (h : t.Alike D K u) {D' K' : Reg → Prop} (hD : ∀ r, D r → D' r) (hK : ∀ k, K k → K' k) :
    t.Alike D' K' u :=
  ⟨⟨h.pc, h.msg, fun r hr => h.reg r fun hd => hr (hD r hd), fun k hk => h.cap k fun hd => hk (hK k hd)⟩,
    fun r hr => h.lab r fun hd => hr (hD r hd), fun r hr => h.rel r fun hd => hr (hD r hd),
    fun k hk => h.capLab k fun hd => hk (hK k hd), h.msgLab, h.ctl⟩

theorem TCtl.Alike.owing (h : t.Alike D K u) (p q : Option Pending) :
    ({ t with owed := p } : TCtl).Alike D K { u with owed := q } :=
  ⟨⟨h.pc, h.msg, h.reg, h.cap⟩, h.lab, h.rel, h.capLab, h.msgLab, h.ctl⟩

/-- What two controls owe comes to the same: the same tick and the same touch. -/
def OwesAlike (hw : Hw) : Option Pending → Option Pending → Prop
  | none, none => True
  | some p, some q => p.ins = q.ins ∧ p.cell = q.cell ∧ p.ticked = q.ticked ∧
      hw.dur p.ins p.w p.view = hw.dur q.ins q.w q.view ∧ ∀ w, hw.touch w p.ins p.touch = hw.touch w q.ins q.touch
  | _, _ => False

theorem OwesAlike.refl (hw : Hw) (p : Option Pending) : OwesAlike hw p p := by
  cases p with
  | none => exact trivial
  | some p => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem OwesAlike.of_none {q : Option Pending} (h : OwesAlike hw none q) : q = none := by
  cases q with
  | none => rfl
  | some q => exact h.elim

theorem OwesAlike.of_some {p : Pending} {q : Option Pending} (h : OwesAlike hw (some p) q) :
    ∃ q', q = some q' ∧ OwesAlike hw (some p) (some q') := by
  cases q with
  | none => exact h.elim
  | some q => exact ⟨q, rfl, h⟩

/-- From two controls that agree on what was written, along the same events, a context comes to the same place. -/
theorem Visits.alike (hc : code.WritesFirst) (hh : hw.ReadsOnly) (hf : FollowsText hw) (hg : hw.cpuFaults = false)
    {evs rest : List (Nat × Ev)} (hv : Visits x code hw c t evs u rest) : rest = [] → ∀ {D K : Reg → Prop} {s : TCtl},
      code.Unwritten D K t.pc → t.Alike D K s → OwesAlike hw t.owed s.owed →
      ∃ s' D' K', Visits x code hw c s evs s' rest ∧ code.Unwritten D' K' u.pc ∧ u.Alike D' K' s' ∧
        OwesAlike hw u.owed s'.owed := by
  have entry : ∀ {t0 : TCtl}, RestartTCtlOk code c t0 → t0.pc = code.entry c := fun h =>
    h.elim (fun h => h.1) fun h => h ▸ rfl
  induction hv with
  | here ht =>
    rintro rfl D K s hu hs ho
    exact ⟨s, D, K, .here (.done s), hu, hs, ho⟩
  | @silent t t' u ins evs rest dm w hn hi he hd hx _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    obtain ⟨s1, he1, hs1⟩ := he.alike (hs.atJoin code.joinAt) hr
    have hdur := hs.toSameBut.dur (x := x) (i := nextIndex x evs) hh hr hk w
    have htou := hs.toSameBut.touch (x := x) (i := nextIndex x evs) hh hr hk hs1.toSameBut
    obtain ⟨s', D', K', hv', h2, h3, h4⟩ := ih hrest (.next hu hi he.goes_on) (hs1.owing _ (some ⟨ins,
      s.view x (nextIndex x evs) ins, s.touchOf x (nextIndex x evs) s1 ins, hw.timingCell dm, w, false⟩))
      ⟨rfl, rfl, rfl, hdur, htou⟩
    exact ⟨s', D', K', .silent dm w (OwesAlike.of_none (hn ▸ ho)) (hs.pc ▸ hi) he1 hd hx hv', h2, h3, h4⟩
  | @emit t t' u ins i e evs rest dm w hn hi he hd hx _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hdur := hs.toSameBut.dur (x := x) (i := i) hh hr hk w
    obtain ⟨s1, he1, hs1⟩ := he.alike (dur' := fun ins' => hw.dur ins' w (s.view x i ins')) (hs.atJoin code.joinAt)
      hdur hr hk
    have htou := hs.toSameBut.touch (x := x) (i := i) hh hr hk hs1.toSameBut
    have hs2 := hs1.owing (some ⟨ins, t.view x i ins, t.touchOf x i t' ins, hw.timingCell dm, w, false⟩)
      (some ⟨ins, s.view x i ins, s.touchOf x i s1 ins, hw.timingCell dm, w, false⟩)
    obtain ⟨s', D', K', hv', h2, h3, h4⟩ : ∃ s' D' K', Visits x code hw c { s1 with owed := some ⟨ins, s.view x i ins,
        s.touchOf x i s1 ins, hw.timingCell dm, w, false⟩ } evs s' rest ∧ code.Unwritten D' K' u.pc ∧
        u.Alike D' K' s' ∧ OwesAlike hw u.owed s'.owed := by
      rcases he.goes_on with h | h
      · exact ih hrest (.next hu hi h) hs2 ⟨rfl, rfl, rfl, hdur, htou⟩
      · exact ih hrest (D := D) (K := K) (by rw [show _ = t.pc from h]; exact hu)
          (hs2.mono (fun _ h => h.1) fun _ h => h.1) ⟨rfl, rfl, rfl, hdur, htou⟩
    exact ⟨s', D', K', .emit dm w (OwesAlike.of_none (hn ▸ ho)) (hs.pc ▸ hi) he1 hd hx hv', h2, h3, h4⟩
  | @tick t u p i evs rest hp ht _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨q, hq, h1, h2, h3, h4, h5⟩ := OwesAlike.of_some (hp ▸ ho)
    obtain ⟨s', D', K', hv', h⟩ := ih hrest hu (hs.owing _ (some { q with ticked := true })) ⟨h1, h2, rfl, h4, h5⟩
    refine ⟨s', D', K', ?_, h⟩
    rw [h4, h1]
    exact .tick hq (h3 ▸ ht) hv'
  | @touch t u p i evs rest hp ht _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨q, hq, h1, h2, h3, h4, h5⟩ := OwesAlike.of_some (hp ▸ ho)
    obtain ⟨s', D', K', hv', h⟩ := ih hrest hu (hs.owing none none) trivial
    refine ⟨s', D', K', ?_, h⟩
    rw [h5, h2]
    exact .touch hq (h3 ▸ ht) hv'
  | @spec t u i pc n w ds sc evs rest dm hn hd hpc hl ht _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨s', D', K', hv', h⟩ := ih hrest hu hs ho
    refine ⟨s', D', K', .spec dm (OwesAlike.of_none (hn ▸ ho)) hd (hpc.trans hs.pc) hl ?_ hv', h⟩
    exact hc.transientOfB hh hf ht (D := D) (K := K) (by rw [hpc]; exact hu) ⟨rfl, hs.msg, hs.reg, hs.cap⟩
  | answer _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨s', D', K', hv', h⟩ := ih hrest hu hs ho
    exact ⟨s', D', K', .answer hv', h⟩
  | @crash t t0 u i e evs rest he h0 _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨s', D', K', hv', h⟩ := ih hrest (D := fun _ => True) (K := fun _ => True)
      (by rw [entry h0]; exact .entry c) (.refl t0 _ _) (.refl hw _)
    exact ⟨s', D', K', .crash he h0 hv', h⟩
  | glitch h => rw [hg] at h; cases h
  | glitchPc h => rw [hg] at h; cases h
  | @stopCrash t t0 u i k e evs rest rest' dm hn hi hd ht he h0 _ ih =>
    intro hrest D K s hu hs ho
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    obtain ⟨s', D', K', hv', h⟩ := ih hrest (D := fun _ => True) (K := fun _ => True)
      (by rw [entry h0]; exact .entry c) (.refl t0 _ _) (.refl hw _)
    refine ⟨s', D', K', ?_, h⟩
    rw [(hs.atJoin code.joinAt).ctlLab]
    refine .stopCrash dm (OwesAlike.of_none (hn ▸ ho)) (hs.pc ▸ hi) hd ⟨fun p hp => ?_, ht.2⟩ he h0 hv'
    rw [← hs.toSameBut.dur (x := x) (i := i) hh hr hk,
      ← hs.toSameBut.touch (x := x) (i := i) hh hr hk hs.cleared.toSameBut]
    exact ht.1 p hp

/-- Two controls a loader or a crash may leave agree on all but the registers. -/
theorem RestartTCtlOk.alike (h : RestartTCtlOk code c t) (h' : RestartTCtlOk code c s) :
    t.Alike (fun _ => True) (fun _ => True) s ∧ OwesAlike hw t.owed s.owed := by
  have h1 : ∀ {t : TCtl}, RestartTCtlOk code c t → t.pc = code.entry c ∧ t.msg = (fun _ => none) ∧
      t.msgLab = (fun _ => 0) ∧ t.ctl = [] ∧ t.owed = none := by
    rintro t (h | rfl)
    · exact ⟨h.1, funext fun r => (h.2.1 r).2.2.2.2.1, funext fun r => (h.2.1 r).2.2.1, h.2.2.1, h.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h1 h'
  rw [a5, b5]
  exact ⟨⟨⟨a1.trans b1.symm, a2.trans b2.symm, fun _ h => (h trivial).elim, fun _ h => (h trivial).elim⟩,
    fun _ h => (h trivial).elim, fun _ h => (h trivial).elim, fun _ h => (h trivial).elim, a3.trans b3.symm,
    a4.trans b4.symm⟩, trivial⟩

/-- Where the events of a context lead it from one start control, they lead it from every other: to the same
    instruction, with the same messages and the same values in all registers this instruction reads. -/
theorem Visits.from_any (hc : code.WritesFirst) (hh : hw.ReadsOnly) (hf : FollowsText hw) (hg : hw.cpuFaults = false)
    {evs : List (Nat × Ev)} {ins : Instr} (h0 : RestartTCtlOk code c t) (h1 : RestartTCtlOk code c s)
    (hv : Visits x code hw c t evs u []) (ho : u.owed = none) (hi : code.instr u.pc = some ins) :
    ∃ u', Visits x code hw c s evs u' [] ∧ u'.owed = none ∧ code.instr u'.pc = some ins ∧ u.msg = u'.msg ∧
      (∀ r ∈ ins.flow.2.1, u.reg r = u'.reg r) ∧ ∀ k ∈ ins.flow.2.2.2, u.cap k = u'.cap k := by
  obtain ⟨ha, hb⟩ := RestartTCtlOk.alike (hw := hw) h0 h1
  obtain ⟨u', D, K, hv', hu, h2, h3⟩ := hv.alike hc hh hf hg rfl
    (by rw [h0.elim (fun h => h.1) fun h => h ▸ rfl]; exact .entry c) ha hb
  obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
  exact ⟨u', hv', OwesAlike.of_none (ho ▸ h3), h2.pc ▸ hi, h2.msg, fun r h => h2.reg r (hr r h),
    fun k h => h2.cap k (hk k h)⟩

end Gabbro.Core.Axiomatic
