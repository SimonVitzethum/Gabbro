module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.OnA

/-!
  On hardware without speculation and faults every execution of B of a code that `Idles` is one of any other such code
  with the same declarations (`exec_alike`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Twin

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- The control of B stands at line `j`, and nothing in it has a label. -/
structure StandsB (F : Five) (n j : Nat) (t : TCtl) : Prop where
  pc : t.pc = n + j
  lab : ∀ r, t.lab r = 0
  ctl : ∀ e ∈ t.ctl, e.1 = 0
  regs : F.holds t.reg j

variable {F G : Five} {P Q code : Code} {n j : Nat} {t : TCtl} {hw : Hw} {x : Execution} {c : Ctx}

theorem StandsB.course (h : StandsB F n j t) : t.ctlLab = 0 := fold_zero h.ctl

theorem StandsB.join (h : StandsB F n j t) (f : Nat → Option Nat) : StandsB F n j (t.atJoin f) :=
  ⟨h.pc, h.lab, fun e he => h.ctl e (List.mem_filter.mp he).1, h.regs⟩

theorem StandsB.put (h : StandsB F n j t) (hj : j ≠ 5) {r : Reg} {v lb : Nat} (h0 : lb = 0)
    (hr : F.holds (fun q => if q = r then v % 2 ^ 64 else t.reg q) (j + 1)) :
    StandsB F n (following j) (t.put r v lb).next := by
  have hf : following j = j + 1 := by unfold following; split <;> first | exact absurd rfl hj | rfl
  rw [hf]
  refine ⟨congrArg (· + 1) h.pc, fun q => ?_, h.ctl, hr⟩
  show (if q = r then lb else t.lab q) = 0
  split
  · exact h0
  · exact h.lab q

/-- At every line but the last there is one silent step, and it goes to the line after it. -/
theorem Lines.doesB (L : Lines F code n) (h : StandsB F n j t) (hj : j ≠ 11) (h1 : j ≠ 10) {f : Nat → Nat → Nat}
    {m : Nat} : ∃ i t', code.instr t.pc = some i ∧ i.readsArrival = false ∧ Axiomatic.Silent x f c m t i t' ∧
      StandsB F n (following j) t' ∧ (∀ t'', Axiomatic.Silent x f c m t i t'' → t'' = t') ∧
      ∀ {d : Instr → Nat} {q : Nat} {e : Axiomatic.Ev} {t''}, ¬ Axiomatic.Emits x hw d c q t i e t'' := by
  have h0 := h.course
  have hh := h.regs
  rw [h.pc]
  match j, hh with
  | 0, hh =>
    refine ⟨_, _, L.l0, rfl, .const _ _, h.put nofun h0 ?_, fun _ h => by cases h; rfl, fun h => by cases h⟩
    show (if F.y = _ then _ else _) = 0
    split
    · rfl
    · exact hh
  | 1, hh =>
    refine ⟨_, _, L.l1, rfl, .arith .., h.put nofun ?_ ?_, fun _ h => by cases h; rfl, fun h => by cases h⟩
    · rw [h.lab, h0]; rfl
    · show (if F.x = F.x then _ else _) = 0
      have hh : t.reg F.y = 0 := hh
      rw [if_pos rfl, hh]
      rfl
  | 2, hh =>
    refine ⟨_, _, L.l2, rfl, .const _ _, h.put nofun h0 ⟨?_, ?_⟩, fun _ h => by cases h; rfl, fun h => by cases h⟩
    · exact (if_neg L.ne).trans hh
    · exact (if_pos rfl).trans rfl
  | 3, hh =>
    refine ⟨_, _, L.l3, rfl, .arith .., h.put nofun ?_ ?_, fun _ h => by cases h; rfl, fun h => by cases h⟩
    · rw [h.lab, h.lab, h0]; rfl
    · show (if F.s = F.s then _ else _) = 0
      rw [if_pos rfl, hh.1, hh.2]
      rfl
  | 4, hh =>
    refine ⟨_, _, L.l4, rfl, .branchNext _ _ hh, ⟨congrArg (· + 1) h.pc, h.lab, fun e he => ?_, trivial⟩,
      fun _ h => by cases h with
        | branchTaken _ _ h1 => exact absurd hh h1
        | branchNext => rfl, fun h => by cases h⟩
    rcases List.mem_cons.mp he with rfl | he
    · show t.lab _ ||| _ = 0
      rw [h.lab]
      cases hf : t.ctl.find? fun e => e.2 == t.pc with
      | none => rfl
      | some e => exact (Nat.zero_or _).trans (h.ctl e (List.mem_of_find?_eq_some hf))
    · exact h.ctl e (List.mem_filter.mp he).1
  | 5, _ =>
    exact ⟨_, _, L.l5, rfl, .jump _, ⟨rfl, h.lab, h.ctl, trivial⟩, fun _ h => by cases h; rfl, fun h => by cases h⟩
  | 10, _ => exact absurd rfl h1
  | 11, _ => exact absurd rfl hj

/-- What two contexts still owe the clock and the core after a step. -/
def Owes : Option Axiomatic.Pending → Option Axiomatic.Pending → Prop
  | none, none => True
  | some p, some q => p.ticked = q.ticked ∧ p.cell = q.cell ∧ p.ins.readsArrival = q.ins.readsArrival
  | _, _ => False

/-- What a stopped context may still show depends on the hardware alone where that is even. -/
theorem stopTail_alike (H : PlainHw hw) {dm i : Nat} {t t' : TCtl} {evs : List (Nat × Axiomatic.Ev)}
    (h : StopTail x hw c dm i t evs) : StopTail x hw c dm i t' evs := by
  refine ⟨fun p hp => (h.1 p hp).imp_right (Or.imp (fun h => ?_) fun h => ?_), h.2⟩
  · rw [H.dur] at h ⊢; exact h
  · rw [H.touch] at h ⊢; exact h

/-- **Every path of the one is a path of the other, with the same events.** -/
theorem thread_alike (H : Calm hw) (LP : Lines F P n) (LQ : Lines G Q n) {t : TCtl}
    {evs : List (Nat × Axiomatic.Ev)} (h : Thread x P hw c t evs)
    (hc : ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm ∧ ∀ d, p.2 ≠ .resetDev d) :
    ∀ {t' : TCtl} {j : Nat}, StandsB F n j t → StandsB G n j t' → Owes t.owed t'.owed → Thread x Q hw c t' evs := by
  have nospec : ¬ hw.stableHw = false := by rw [H.stable]; exact nofun
  have hcpu : ¬ (hw.cpuFaults = true ∨ hw.stableHw = false) := fun h =>
    h.elim (fun h => by rw [H.cpu] at h; cases h) nospec
  have none_of : ∀ {t t' : TCtl}, t.owed = none → Owes t.owed t'.owed → t'.owed = none := fun h1 h2 => by
    rw [h1] at h2
    revert h2
    generalize TCtl.owed _ = o
    cases o <;> first | exact fun _ => rfl | exact False.elim
  induction h with
  | done => exact fun {_ _} _ _ _ => .done _
  | @silent t u ins evs dm w h1 h2 h3 h4 h5 h6 _ ih =>
    intro t' j hj hk ho
    have h11 : j ≠ 11 := by
      rintro rfl
      rw [hj.pc, LP.l7] at h2
      cases h2
    have h10 : j ≠ 10 := by
      rintro rfl
      rw [hj.pc, LP.l6] at h2
      cases h2
      cases h3
    obtain ⟨i₁, t₁, a1, a2, -, a4, a5, -⟩ := LP.doesB (hw := hw) (x := x) (c := c) (f := hw.hash)
      (m := nextIndex x evs) (hj.join P.joinAt) h11 h10
    obtain ⟨i₂, t₂, b1, b2, b3, b4, -, -⟩ := LQ.doesB (hw := hw) (x := x) (c := c) (f := hw.hash)
      (m := nextIndex x evs) (hk.join Q.joinAt) h11 h10
    have hi : i₁ = ins := Option.some.inj (a1.symm.trans h2)
    subst hi
    cases a5 _ h3
    exact .silent dm w (none_of h1 ho) b1 b3 h4 h5 h6
      (ih hc ⟨a4.pc, a4.lab, a4.ctl, a4.regs⟩ ⟨b4.pc, b4.lab, b4.ctl, b4.regs⟩ ⟨rfl, rfl, a2.trans b2.symm⟩)
  | @emit t u ins i e evs dm w h1 h2 h3 =>
    intro t' j hj
    have h11 : j ≠ 11 := by
      rintro rfl
      rw [hj.pc, LP.l7] at h2
      cases h2
    by_cases h10 : j = 10
    · subst h10
      rw [hj.pc, LP.l6] at h2
      cases h2
      cases h3
    · obtain ⟨i₁, t₁, a1, -, -, -, -, a6⟩ := LP.doesB (hw := hw) (x := x) (c := c) (f := hw.hash)
        (m := nextIndex x evs) (hj.join P.joinAt) h11 h10
      have hi : i₁ = ins := Option.some.inj (a1.symm.trans h2)
      subst hi
      exact absurd h3 a6
  | @tick t p i evs h1 h2 _ ih =>
    intro t' j hj hk ho
    rw [h1] at ho
    cases h3 : t'.owed with
    | none => rw [h3] at ho; exact ho.elim
    | some q =>
      rw [h3] at ho
      have h4 := Thread.tick (x := x) (code := Q) (hw := hw) (c := c) (i := i) h3 (ho.1.symm.trans h2)
        (ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) (t' := { t' with owed := some { q with ticked := true } })
          ⟨hj.pc, hj.lab, hj.ctl, hj.regs⟩ ⟨hk.pc, hk.lab, hk.ctl, hk.regs⟩ ⟨rfl, ho.2⟩)
      rw [H.plain.dur] at h4 ⊢
      rw [ho.2.2]
      exact h4
  | @touch t p i evs h1 h2 _ ih =>
    intro t' j hj hk ho
    rw [h1] at ho
    cases h3 : t'.owed with
    | none => rw [h3] at ho; exact ho.elim
    | some q =>
      rw [h3] at ho
      have h4 := Thread.touch (x := x) (code := Q) (hw := hw) (c := c) (i := i) h3 (ho.1.symm.trans h2)
        (ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) (t' := { t' with owed := none })
          ⟨hj.pc, hj.lab, hj.ctl, hj.regs⟩ ⟨hk.pc, hk.lab, hk.ctl, hk.regs⟩ trivial)
      rw [H.plain.touch] at h4 ⊢
      rw [ho.2.1]
      exact h4
  | @spec t i pc m w ds sc evs dm h1 h2 h3 h4 h5 _ ih =>
    intro t' j hj hk ho
    rw [H.window] at h4
    cases Nat.le_zero.mp h4
    have hn : near j = true := by
      have h := hj.regs
      match j, h with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 10, _ | 11, _ => rfl
    rcases h5 with h5 | ⟨h5, -⟩
    · obtain ⟨rfl, rfl, h8⟩ := guess_alikeB H.follows LP LQ h5 rfl j hn (h3.trans hj.pc)
      exact .spec dm (none_of h1 ho) h2 (h3.trans (hj.pc.trans hk.pc.symm)) (Nat.zero_le _)
        (.inl (h8 (h3.trans hj.pc))) (ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) hj hk ho)
    · exact absurd h5 nospec
  | @stop t i evs dm h1 h2 h3 h4 =>
    intro t' j hj hk ho
    have h10 : j = 10 := by
      by_contra h10
      have h11 : j ≠ 11 := by
        rintro rfl
        rw [hj.pc, LP.l7] at h2
        cases h2
      obtain ⟨i₁, t₁, a1, -, a3, -⟩ := LP.doesB (hw := hw) (x := x) (c := c) (f := hw.hash) (m := 0) hj h11 h10
      cases a1.symm.trans h2
      cases a3
    subst h10
    have h5 := Thread.stop (x := x) (code := Q) (hw := hw) (c := c) (t := t') (i := i) (evs := evs) dm (none_of h1 ho)
      (by rw [hk.pc]; exact LQ.l6) h3 (stopTail_alike H.plain h4)
    rw [(hj.join P.joinAt).course]
    rw [(hk.join Q.joinAt).course] at h5
    exact h5
  | crash => exact ((hc _ List.mem_cons_self).1 rfl).elim
  | crashWarm => exact ((hc _ List.mem_cons_self).2.1 rfl).elim
  | resetDev => exact ((hc _ List.mem_cons_self).2.2 _ rfl).elim
  | stopCrash => exact ((hc _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).1 rfl).elim
  | stopCrashWarm => exact ((hc _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).2.1 rfl).elim
  | stopResetDev => exact ((hc _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).2.2 _ rfl).elim
  | answer _ ih =>
    intro t' j hj hk ho
    exact .answer (ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) hj hk ho)
  | glitch h => exact (hcpu h).elim
  | undSet h => rw [H.access] at h; cases h
  | glitchPc h => exact (hcpu h).elim

theorem init_stands (L : Lines F code n) (c : Ctx) : StandsB F n 0 (TCtl.init code c) :=
  ⟨L.entry c, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩

/-- **Every execution of the one is one of the other.** -/
theorem exec_alike (H : Calm hw) (LP : Lines F P n) (LQ : Lines G Q n) {o d : Ctx → Bool} {cl dom : Ctx → Nat}
    (h : ExecutionOf P hw o d cl dom x) : ExecutionOf Q hw o d cl dom x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27,
    h1, h2⟩ := h
  have b1 : ∀ i, x.event i = some .crash → hw.crashes = true ∨ hw.stableHw = false := by assumption
  have b2 : ∀ i, x.event i = some .crashWarm → (hw.crashes = true ∨ hw.stableHw = false) ∧
      hw.noPartialReset = false := by
    assumption
  have b3 : ∀ i d, x.event i = some (.resetDev d) → hw.noPartialReset = false := by assumption
  have b4 : ¬ (hw.crashes = true ∨ hw.stableHw = false) := fun h => h.elim (fun h => by rw [H.crashes] at h; cases h)
    fun h => by rw [H.stable] at h; cases h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27,
    fun c => ?_, h2⟩
  obtain ⟨evs, h3, h4, h5⟩ := h1 c
  refine ⟨evs, h3, fun ho => ⟨?_, (h4 ho).2⟩, h5⟩
  refine thread_alike H LP LQ (h4 ho).1 (fun p hp => ?_) (init_stands LP c) (init_stands LQ c) trivial
  have h6 := (h3.2.1 p hp).1
  refine ⟨fun h => b4 (b1 _ (h ▸ h6)), fun h => b4 (b2 _ (h ▸ h6)).1, fun d h => ?_⟩
  have h7 := b3 _ d (h ▸ h6)
  rw [H.reset] at h7
  cases h7

end Gabbro.Core.Lang.M0a.Twin
