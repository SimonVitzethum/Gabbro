module

public import Core.Lang.M0a.Proofs.Port.Seen
public import Core.Lang.M0a.Proofs.Port.World
public import Core.Trusted.Reading

/-
  Portability on machine A: a run of a program of the stage on one hardware is a run of it on every other one with the
  same rows, without the first one's transient runs and touches of the outside and at the second one's durations; each
  context does the same in both.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB

/-- A step at another duration is read as the same event but for indices and durations. -/
theorem Retimed.read {s s' : State} (h : ButClock s s') {r r' : Step} (hr : Retimed r r') (evs evs' : List Ev) :
    Alike₁ (readStep s evs r) (readStep s' evs' r') := by
  cases h with
  | mk e a =>
    cases hr with
    | same r h => cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩
    | _ => exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every context has done the same so far. -/
def AllSeen (evs evs' : List Ev) : Prop := ∀ c, thread c evs = thread c evs'

theorem AllSeen.step {evs evs' : List Ev} (h : AllSeen evs evs') {e e' : Ev} (he : Alike₁ e e') :
    AllSeen (evs ++ [e]) (evs' ++ [e']) := fun c => by
  rw [thread_append, thread_append, h c, he.thread c]

theorem AllSeen.drop {evs evs' : List Ev} (h : AllSeen evs evs') {e : Ev} (he : e.timing = true ∨ e.ofHw = true) :
    AllSeen (evs ++ [e]) evs' := fun c => by
  rw [thread_append, h c]
  rcases he with he | he
  · rw [thread_timing he, List.append_nil]
  · rw [thread_ofHw he, List.append_nil]

theorem AllSeen.add {evs evs' : List Ev} (h : AllSeen evs evs') {e : Ev} (he : e.timing = true) :
    AllSeen evs (evs' ++ [e]) := fun c => by
  rw [thread_append, h c, thread_timing he, List.append_nil]

theorem reachesBy_append {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v w : Sys}
    {es es' : List (Option Ev)} (h : ReachesBy step u es v) (h' : ReachesBy step v es' w) :
    ReachesBy step u (es ++ es') w := by
  induction h with
  | refl => exact h'
  | cons e h _ ih => exact .cons e h (ih h')

section
variable {code : Code} {decl : Decl} {hw hw' : Hw} (W : SameWorld hw hw')
  (hi : ∀ pc i, code.instr pc = some i → InstrForm i) (hq : ∀ q, decl.random q = [])
include W hi hq

/-- One step on the one hardware is one or none on the other. -/
theorem port_step {u v : CSys} {e : Option CEv} (h : CStep code decl hw u e v) {u' : CSys}
    (hs : ButClock u.ref u'.ref) (hc : u.ctl = u'.ctl) {evs evs' : List Ev} (hv : AllSeen evs evs') :
    ∃ es' v' evs₁ evs₁', ReachesBy (CStep code decl hw') u' es' v' ∧ ButClock v.ref v'.ref ∧ v.ctl = v'.ctl ∧
      AllSeen evs₁ evs₁' ∧
      (∀ rs, readRun u.ref evs (CEv.emit e ++ rs) = readRun v.ref evs₁ rs) ∧
      ∀ rs, readRun u'.ref evs' (emitted CEv.emit es' ++ rs) = readRun v'.ref evs₁' rs := by
  obtain ⟨s, ctl, ua, tl⟩ := u
  obtain ⟨s', ctl', ua', tl'⟩ := u'
  cases hc
  have A := W.here
  cases h with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
    dsimp only at hs h1 h3 h4 h5 h6 ⊢
    obtain ⟨r', h7, h8⟩ := W.exec hs (hi _ _ h5) h6
      (hw'.dur i (ua' (hw'.timingCell (s'.dom c))) (ctlView s' (ctl c) i)) (CSys.wallTimeline ⟨s', ctl, ua', tl'⟩)
    have hfin : ¬ CodeFinal decl ⟨s', ctl, ua', tl'⟩ ∧ s'.started c = true ∧ s'.ended c = false := by
      cases hs
      exact ⟨h1, h3, h4⟩
    have h9 := CStep.act (code := code) (decl := decl) (hw := hw') (u := ⟨s', ctl, ua', tl'⟩) hfin.1 h2 hfin.2.1
      hfin.2.2 h5 h7
    cases h8 with
    | none =>
      exact ⟨[_], _, _, _, .cons _ h9 (.refl _), hs.apply (.tick ..), rfl,
        ((hv.step (Retimed.read hs (.tick ..) _ _)).drop (.inl rfl)).add rfl, fun rs => rfl, fun rs => rfl⟩
    | @some r₁ r₂ h8 =>
      have h10 := hs.apply h8
      have h11 := fun d d' => (hv.step (h8.read hs evs evs')).step (Retimed.read h10 (.tick c d d' i.readsArrival)
        (evs ++ [readStep s evs r₁]) (evs' ++ [readStep s' evs' r₂]))
      refine ⟨[_], _, _, _, ReachesBy.cons _ h9 (.refl _), h10.apply (.tick ..), rfl,
        ((h11 _ _).drop (e := .touch c _ _) (.inl rfl)).add (e := .touch c _ _) rfl, fun rs => rfl, fun rs => rfl⟩
  | @env r ctl₁ h1 h2 =>
    dsimp only at hs h1 h2 ⊢
    have h3 := W.outside hq hs h1
    have h4 : ∀ c l rank, r ≠ .lockAcquire c l rank := by
      rintro c l rank rfl
      exact h1.elim
    have h5 := CStep.env (code := code) (u := ⟨s', ctl, ua', tl'⟩) h3 h2
    exact ⟨[_], _, _, _, .cons _ h5 (.refl _), hs.apply (.same r h4), rfl,
      hv.step (Retimed.read hs (.same r h4) _ _), fun rs => rfl, fun rs => rfl⟩
  | @spec c pc n w ds sc =>
    exact ⟨[], _, _, _, .refl _, hs.drop (r := .spec c pc n (hw.timingCell (s.dom c)) w sc ds) rfl, rfl,
      hv.drop (.inl rfl), fun rs => rfl, fun rs => rfl⟩
  | noise => exact ⟨[], _, _, _, .refl _, hs, rfl, hv.drop (.inl rfl), fun rs => rfl, fun rs => rfl⟩
  | clockJump => exact ⟨[], _, _, _, .refl _, hs, rfl, hv.drop (.inr rfl), fun rs => rfl, fun rs => rfl⟩
  | glitch _ h =>
    rcases h with h | h
    · exact nomatch h.symm.trans A.cpu
    · exact nomatch h.symm.trans A.stable
  | glitchPc _ h =>
    rcases h with h | h
    · exact nomatch h.symm.trans A.cpu
    · exact nomatch h.symm.trans A.stable
  | undSet _ h => exact nomatch h.symm.trans A.undeclared
  | restore h => exact nomatch h.symm.trans A.restore
  | undRegRead h => exact nomatch h.symm.trans A.undeclared
  | physObsCF h => exact nomatch h.symm.trans A.physical

theorem port_run {u v : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v) :
    ∀ {u' : CSys}, ButClock u.ref u'.ref → u.ctl = u'.ctl → ∀ {evs evs' : List Ev}, AllSeen evs evs' →
      ∃ es' v', ReachesBy (CStep code decl hw') u' es' v' ∧
        AllSeen (readRun u.ref evs (emitted CEv.emit es)) (readRun u'.ref evs' (emitted CEv.emit es')) := by
  induction h with
  | refl u => exact fun _ _ _ _ hv => ⟨[], _, .refl _, hv⟩
  | @cons u₁ u₂ u₃ e es h1 _ ih =>
    intro u' hs hc evs evs' hv
    obtain ⟨es₁, v₁, evs₁, evs₁', h2, h3, h4, h5, h6, h7⟩ := port_step W hi hq h1 hs hc hv
    obtain ⟨es₂, v₂, h8, h9⟩ := ih h3 h4 h5
    refine ⟨es₁ ++ es₂, v₂, ?_, ?_⟩
    · exact reachesBy_append h2 h8
    · rw [emitted, List.flatMap_cons, h6, emitted, List.flatMap_append, ← emitted, ← emitted, h7]
      exact h9

end

end Gabbro.Core.Lang.M0a.Port
