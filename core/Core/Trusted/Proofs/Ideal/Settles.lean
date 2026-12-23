module

public import Core.Trusted.Axiomatic.Thread

/-
  No pending part of an instruction bars an extension of a B execution. An instruction reads its timing cell once, when
  it runs; its tick charges that reading and its touch changes whatever state it finds. So wherever the events of a
  context stop, its tick and its touch can follow at any later indices, whatever other contexts, the hardware and the
  outside did to the cell in between, and the context then owes nothing (`Thread.settles`, `Ended.tick`,
  `Ended.touch`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

/-- What an owed instruction still adds: its tick at `i` and its touch at `j`, or the touch alone after the tick. -/
def dues (x : Execution) (hw : Hw) (c : Ctx) (i j : Nat) : Option Pending → List (Nat × Ev)
  | none => []
  | some p =>
      (if p.ticked then [] else [(i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival)]) ++
        [(j, .touch c p.cell (hw.touch (x.uarchAt j p.cell) p.ins p.touch))]

/-- The context ended in `evs` and no crash or reset started it again. -/
def StoppedIn (c : Ctx) (evs : List (Nat × Ev)) : Prop :=
  ∃ pre i shp tail, evs = pre ++ (i, .endCtx c shp) :: tail ∧
    ∀ p ∈ tail, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm ∧ ∀ d, p.2 ≠ .resetDev d

theorem StoppedIn.append {evs : List (Nat × Ev)} (pre : List (Nat × Ev)) (h : StoppedIn c evs) :
    StoppedIn c (pre ++ evs) := by
  obtain ⟨p, i, shp, tail, rfl, ht⟩ := h
  exact ⟨pre ++ p, i, shp, tail, by rw [List.append_assoc], ht⟩

/-- A context that owes an instruction pays its tick and its touch at any indices, in any graph. -/
theorem Thread.pay {t : TCtl} (i j : Nat) {rest : List (Nat × Ev)}
    (h : Thread x code hw c { t with owed := none } rest) :
    Thread x code hw c t (dues x hw c i j t.owed ++ rest) := by
  obtain ⟨owed, ht⟩ : ∃ o, t.owed = o := ⟨_, rfl⟩
  rw [ht]
  cases owed with
  | none =>
      have he : { t with owed := none } = t := by rw [← ht]
      rw [he] at h
      exact h
  | some p =>
      obtain ⟨ins, view, tch, cell, w, ticked⟩ := p
      cases ticked with
      | false =>
          exact .tick (p := ⟨ins, view, tch, cell, w, false⟩) ht rfl
            (.touch (p := ⟨ins, view, tch, cell, w, true⟩) rfl rfl h)
      | true => exact .touch (p := ⟨ins, view, tch, cell, w, true⟩) ht rfl h

/-- Wherever the events of a context stop, it has ended, or it continues: with the tick and the touch it owes, at any
    indices `i` and `j`, and then with everything a context can do from a control `t'` that owes nothing. The execution
    records nothing the environment decided unseen (`Execution.free`): a record at `i` would bound what comes there. -/
theorem Thread.settles (hfree : ∀ k, x.free k = none) {t : TCtl} {evs : List (Nat × Ev)}
    (h : Thread x code hw c t evs) :
    StoppedIn c evs ∨ ∃ o t', t'.owed = none ∧
      ∀ i j rest, Thread x code hw c t' rest → Thread x code hw c t (evs ++ (dues x hw c i j o ++ rest)) := by
  have stops : ∀ {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)}, Ended x hw c dm n t evs →
      ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm ∧ ∀ d, p.2 ≠ .resetDev d := by
    intro dm n t evs he p hp
    rcases he.1 p hp with ⟨m, h1⟩ | h1 | h1 <;> rw [h1] <;>
      exact ⟨fun h2 => (by cases h2), fun h2 => (by cases h2), fun d h2 => (by cases h2)⟩
  have shift : ∀ (a b d : List (Nat × Ev)) (e e' : Nat × Ev),
      e :: (a ++ e' :: b) ++ d = e :: (a ++ e' :: (b ++ d)) := by
    intro a b d e e'
    rw [List.cons_append, List.append_assoc, List.cons_append]
  induction h with
  | done t => exact Or.inr ⟨t.owed, { t with owed := none }, rfl, fun i j rest h => Thread.pay i j h⟩
  | silent dm w h1 h2 h3 h4 h5 hl h6 ih =>
      rename_i t0 t1 ins evs0
      cases evs0 with
      | nil => exact Or.inr ⟨none, t0, h1, fun i j rest h => h⟩
      | cons e es =>
          rcases ih with ih | ⟨o, t', ho, ih⟩
          · exact Or.inl ih
          · exact Or.inr ⟨o, t', ho, fun i j rest h => .silent dm w h1 h2 h3 h4 h5
              (fun _ k _ _ _ _ _ _ _ h => nomatch (hfree k).symm.trans h) (ih i j rest h)⟩
  | emit dm w h1 h2 h3 h4 h5 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .emit dm w h1 h2 h3 h4 h5 (ih i j rest h)⟩
  | tick h1 h2 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .tick h1 h2 (ih i j rest h)⟩
  | touch h1 h2 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .touch h1 h2 (ih i j rest h)⟩
  | spec dm h1 h2 h3 h4 h5 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .spec dm h1 h2 h3 h4 h5 (ih i j rest h)⟩
  | stop dm h1 h2 h3 h4 => exact Or.inl ⟨[], _, _, _, rfl, stops h4⟩
  | stopCrash dm h1 h2 h3 h4 h5 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl ((ih.append [_]).append (_ :: _))
      · exact Or.inr ⟨o, t', ho, fun i j rest h => by
          rw [shift]; exact .stopCrash dm h1 h2 h3 h4 h5 (ih i j rest h)⟩
  | answer _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .answer (ih i j rest h)⟩
  | crash h1 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .crash h1 (ih i j rest h)⟩
  | glitch h1 h2 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .glitch h1 h2 (ih i j rest h)⟩
  | undSet h1 h2 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .undSet h1 h2 (ih i j rest h)⟩
  | stopResetDev dm h1 h2 h3 h4 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl ((ih.append [_]).append (_ :: _))
      · exact Or.inr ⟨o, t', ho, fun i j rest h => by
          rw [shift]; exact .stopResetDev dm h1 h2 h3 h4 (ih i j rest h)⟩
  | resetDev _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .resetDev (ih i j rest h)⟩
  | crashWarm h1 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .crashWarm h1 (ih i j rest h)⟩
  | stopCrashWarm dm h1 h2 h3 h4 h5 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl ((ih.append [_]).append (_ :: _))
      · exact Or.inr ⟨o, t', ho, fun i j rest h => by
          rw [shift]; exact .stopCrashWarm dm h1 h2 h3 h4 h5 (ih i j rest h)⟩
  | glitchPc h1 h2 h3 _ ih =>
      rcases ih with ih | ⟨o, t', ho, ih⟩
      · exact Or.inl (ih.append [_])
      · exact Or.inr ⟨o, t', ho, fun i j rest h => .glitchPc h1 h2 h3 (ih i j rest h)⟩

/-- The tick of a stop can follow at any index. -/
theorem Ended.tick {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm n t evs)
    (hno : ∀ p ∈ evs, ∀ d r, p.2 ≠ .tick c d r) (i : Nat) :
    Ended x hw c dm n t (evs ++ [(i, .tick c (hw.dur .stop (x.uarchAt n (hw.timingCell dm))
      (t.view x n .stop)) false)]) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpt hqt => ?_, fun p hp q hq hpt hqt => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact h.1 p hp
    · cases List.mem_singleton.mp hp
      exact Or.inr (Or.inl rfl)
  · obtain ⟨d, r, hpt⟩ := hpt
    obtain ⟨d', r', hqt⟩ := hqt
    rcases List.mem_append.mp hp with hp | hp
    · exact absurd hpt (hno p hp d r)
    · rcases List.mem_append.mp hq with hq | hq
      · exact absurd hqt (hno q hq d' r')
      · rw [List.mem_singleton.mp hp, List.mem_singleton.mp hq]
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hq with hq | hq
      · exact h.2.2 p hp q hq hpt hqt
      · cases List.mem_singleton.mp hq
        obtain ⟨_, _, h1⟩ := hqt
        cases h1
    · cases List.mem_singleton.mp hp
      obtain ⟨_, _, h1⟩ := hpt
      cases h1

/-- The touch of a stop can follow at any index. -/
theorem Ended.touch {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm n t evs)
    (hno : ∀ p ∈ evs, ∀ a b, p.2 ≠ .touch c a b) (i : Nat) :
    Ended x hw c dm n t (evs ++ [(i, .touch c (hw.timingCell dm) (hw.touch (x.uarchAt i (hw.timingCell dm)) .stop
      (t.touchOf x n t.cleared .stop)))]) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpt hqt => ?_, fun p hp q hq hpt hqt => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact h.1 p hp
    · cases List.mem_singleton.mp hp
      exact Or.inr (Or.inr rfl)
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hq with hq | hq
      · exact h.2.1 p hp q hq hpt hqt
      · cases List.mem_singleton.mp hq
        obtain ⟨_, _, h1⟩ := hqt
        cases h1
    · cases List.mem_singleton.mp hp
      obtain ⟨_, _, h1⟩ := hpt
      cases h1
  · obtain ⟨a, b, hpt⟩ := hpt
    obtain ⟨a', b', hqt⟩ := hqt
    rcases List.mem_append.mp hp with hp | hp
    · exact absurd hpt (hno p hp a b)
    · rcases List.mem_append.mp hq with hq | hq
      · exact absurd hqt (hno q hq a' b')
      · rw [List.mem_singleton.mp hp, List.mem_singleton.mp hq]

end Gabbro.Core.Axiomatic
