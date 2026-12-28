module

public import Core.Trusted.Proofs.Satisfied.Raise.Ask
public import Core.Trusted.Proofs.Satisfied.Raise.Timer

/-
  The whole run: after the timer the driver reads the line. The run uses the row `messageOrdered`: what the timer did
  before its raise is ordered before what the driver does after its look (`tick_ordered`).
-/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The four accesses of the run: the request `e₀` of the driver, its taking `e₁`, the raise `e₂` of the timer and the
    look `e₃` of the driver, which reads the raise. -/
structure TickEvents (e₀ e₁ e₂ e₃ : Event) : Prop where
  asks : e₀.ctx = 0 ∧ (e₀.kind = .write ∧ e₀.exch = none) ∧ e₀.loc = 0 ∧ e₀.order = .beforeDevice ∧ e₀.part = {}
  takes : e₁.ctx = 1 ∧ e₁.kind = .rmw ∧ e₁.loc = 0 ∧ e₁.order = .afterDevice ∧ e₁.part = {}
  raises : e₂.ctx = 1 ∧ (e₂.kind = .write ∧ e₂.exch = none) ∧ e₂.loc = 512 ∧ e₂.order = .beforeDevice ∧ e₂.part = {} ∧
    e₂.value = 1
  looks : e₃.ctx = 0 ∧ (e₃.kind = .read ∧ e₃.exch = none) ∧ e₃.loc = 512 ∧ e₃.order = .afterDevice ∧ e₃.part = {} ∧
    e₃.rf = some 2

/-- The steps of the whole run. -/
@[expose] def tickRun (s₀ s₁ s₂ s₃ n : Nat) (e₀ e₁ e₂ e₃ : Event) : List Step :=
  askRun s₀ s₁ s₂ s₃ e₀ ++ (takeRun e₁ ++ (clockRun n ++ (lookRun ++ (lineRun e₂ ++
    ((.access 0 linePage e₃ none 1 :: beat 0 0) ++ [])))))

/-- The last write to the line is the raise. -/
theorem line_read {s : State} {e₀ e₁ e₂ : Event} (he : s.events = [e₀, e₁, e₂]) (hw : s.word 512 = 1)
    (h : e₂.ctx = 1 ∧ (e₂.kind = .write ∧ e₂.exch = none) ∧ e₂.loc = 512 ∧ e₂.order = .beforeDevice ∧ e₂.part = {} ∧
      e₂.value = 1) :
    readsFrom s 512 {} = some 2 := by
  obtain ⟨c, k, l, o, v, rf, w, t, lb, p, b, x⟩ := e₂
  obtain ⟨-, ⟨rfl, -⟩, rfl, -, rfl, rfl⟩ := h
  rw [readsFrom, he, hw]
  rfl

/-- **The driver reads the raise.** -/
theorem driver_looks {code : Code} {decl : Decl} (D : Ticks code decl) (h : Hw) (blind : Bool) (lvl rev : Nat → Nat)
    {u : CSys} {e₀ e₁ e₂ : Event} (hr : Runs u) (hd : u.ref.dom 0 = 0) (he : u.ref.events = [e₀, e₁, e₂])
    (hw : u.ref.word 512 = 1) (hc : (u.ctl 0).pc = 14 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).cap 1 = linePage)
    (h2 : e₂.ctx = 1 ∧ (e₂.kind = .write ∧ e₂.exch = none) ∧ e₂.loc = 512 ∧ e₂.order = .beforeDevice ∧ e₂.part = {} ∧
      e₂.value = 1) :
    ∃ es v e, ReachesBy (CStep code decl (goodHw h blind lvl rev)) u es v ∧
      emitted CEv.emit es = (.access 0 linePage e none 1 :: beat 0 0) ++ [] ∧
      e.ctx = 0 ∧ (e.kind = .read ∧ e.exch = none) ∧ e.loc = 512 ∧ e.order = .afterDevice ∧ e.part = {} ∧
      e.rf = some 2 := by
  obtain ⟨⟨h0, h1⟩, -, -⟩ := hr
  obtain ⟨s, ctl, ua, tl⟩ := u
  have hs : s = { s with dom := upd s.dom 0 0 } := by rw [upd_at_same hd]
  obtain ⟨l, hl⟩ : ∃ l, ctl 0 = l := ⟨_, rfl⟩
  have hc : ctl = upd ctl 0 { l with pc := 14, reg := upd l.reg 3 0, cap := upd l.cap 1 linePage } := by
    subst hl
    refine (upd_at_same ?_).symm
    show ctl 0 = _
    have hp' : (ctl 0).pc = 14 := hc.1
    rw [upd_at_same (f := (ctl 0).reg) hc.2.1, upd_at_same (f := (ctl 0).cap) hc.2.2, ← hp']
  have hf := line_read (s := { s with dom := upd s.dom 0 0 }) he hw h2
  rw [hs, hc]
  exact ⟨_, _, _, .cons _ (.act (c := 0)
    (fun hf => Bool.false_ne_true (h1.symm.trans (hf 0 h0 D.program.1))) D.program.1 h0 h1 (D.starts 14 (by omega))
      (.load 4 1 3 .afterDevice 0 1)) (.refl _), emitted_step rfl rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, hf⟩

/-- **The driver and its timer, whole.** -/
theorem tick_run {code : Code} {decl : Decl} (D : Ticks code decl) (h : Hw) (hP : h.pool = none) (blind : Bool)
    (lvl rev : Nat → Nat) (dom : Ctx → Domain) (hd : dom 0 = 0) :
    ∃ es u, ReachesBy (CStep code decl (goodHw h blind lvl rev)) (codeInit code dom) es u ∧
      ∃ s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃, emitted CEv.emit es = tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃ ∧ TickEvents e₀ e₁ e₂ e₃ := by
  obtain ⟨es, u, hr, s₀, s₁, s₂, s₃, e₀, hs, A, h0⟩ := tick_asked D h hP blind lvl rev dom hd
  obtain ⟨es1, u1, e₁, hr1, hs1, h1, A1, hv1, hc1, hd1⟩ := timer_takes D h blind lvl rev A
  obtain ⟨es2, u2, hr2, A2, hv2, hc2, hd2, n, hs2⟩ := timer_reads D h blind lvl rev A1
  obtain ⟨es3, u3, hr3, hs3, A3, hv3, hc3, hd3⟩ := timer_looks D h blind lvl rev A2
  obtain ⟨es4, u4, e₂, hr4, hs4, h2, A4, hw4, hv4, hc4, hd4⟩ := timer_raises D h blind lvl rev A3
  have hc : u4.ctl 0 = u.ctl 0 := by rw [hc4, hc3, hc2, hc1]
  have hv : u4.ref.events = [e₀, e₁, e₂] := by rw [hv4, hv3, hv2, hv1, A.events]; rfl
  obtain ⟨es5, u5, e₃, hr5, hs5, h3⟩ := driver_looks D h blind lvl rev A4 (by rw [hd4, hd3, hd2, hd1]; exact A.dom.1)
    hv hw4 (by rw [hc]; exact A.driver) h2
  refine ⟨es ++ (es1 ++ (es2 ++ (es3 ++ (es4 ++ es5)))), u5,
    hr.append (hr1.append (hr2.append (hr3.append (hr4.append hr5)))),
    s₀, s₁, s₂, s₃, n, e₀, e₁, e₂, e₃, ?_, h0, h1, h2, h3⟩
  rw [tickRun, ← hs, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5]
  simp only [emitted, List.flatMap_append]

/-- **What the timer did before its raise comes before what the driver does after its look.** -/
theorem tick_ordered {s₀ s₁ s₂ s₃ n : Nat} {e₀ e₁ e₂ e₃ : Event} (E : TickEvents e₀ e₁ e₂ e₃) :
    deviceSync (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃) 58 61 := by
  refine ⟨58, 61, 1, linePage, e₂, none, 1, 0, linePage, e₃, none, 1, rfl, rfl, by omega, ⟨7, by omega, rfl, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, .inl ⟨rfl, E.raises.2.2.2.1⟩, .inl ⟨rfl, E.looks.2.2.2.1⟩⟩
  · intro k hk hk' kd h
    have hall : (((tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃).drop 8).take 50).all fun s => (Step.allocKind s).isNone := rfl
    obtain ⟨s, hs, hs'⟩ := Option.bind_eq_some_iff.mp h
    have hm : s ∈ ((tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃).drop 8).take 50 := by
      refine List.mem_iff_getElem?.mpr ⟨k - 8, ?_⟩
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, show 8 + (k - 8) = k by omega, hs]
    have := List.all_eq_true.mp hall s hm
    rw [hs'] at this
    cases this
  · rw [E.raises.2.1.1]
    rfl
  · rw [E.looks.2.1.1]
    nofun
  · exact E.looks.2.2.2.2.2
  · exact E.raises.2.2.1.trans E.looks.2.2.1.symm
  · exact E.raises.2.2.2.2.1.trans E.looks.2.2.2.2.1.symm
  · intro k hk hk' s hs
    obtain rfl | rfl : k = 59 ∨ k = 60 := by omega
    all_goals
      cases hs
      rfl

end Gabbro.Core.Goal
