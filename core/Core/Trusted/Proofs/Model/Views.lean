module

public import Core.Trusted.Proofs.Model.InvStep
public import Core.Trusted.Model.Accept

/-
  How the views of `Accept` relate to the steps of `MStep`: every step of a context is the step its view
  shows (or the view is bad), and every acting view with admitted guarantees is a step.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

theorem eventOk_guard {p : Program} {k : Book} {s : Sys} {r : Step}
    (h : eventOk p k s (some (.visible r)) = true) : guardB k p.ctDuration p.budget s.ref r = true := by
  simp only [eventOk, Bool.and_eq_true] at h
  exact h.1

theorem mem_views {p : Program} {s : Sys} {c : Ctx} (hc : c < s.next) : (c, ctxView p s c) ∈ views p s :=
  List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩

theorem actors_mem {vs : List (Ctx × View)} {c : Ctx} {e : Option Ev} {t : Sys}
    (h : (c, View.acts e t) ∈ vs) : (c, e, t) ∈ actors vs := by
  induction vs with
  | nil => cases h
  | cons v rest ih =>
      rcases List.mem_cons.mp h with h1 | h1
      · subst h1
        exact List.Mem.head _
      · obtain ⟨c', w⟩ := v
        cases w <;> first | exact ih h1 | exact List.Mem.tail _ (ih h1)

theorem actors_sound {vs : List (Ctx × View)} {c : Ctx} {e : Option Ev} {t : Sys}
    (h : (c, e, t) ∈ actors vs) : (c, View.acts e t) ∈ vs := by
  induction vs with
  | nil => cases h
  | cons v rest ih =>
      obtain ⟨c', w⟩ := v
      cases w with
      | acts e' t' =>
          rcases List.mem_cons.mp h with h | h
          · cases h
            exact List.Mem.head _
          · exact List.Mem.tail _ (ih h)
      | _ => exact List.Mem.tail _ (ih h)

theorem anyBad_of_mem {vs : List (Ctx × View)} {c : Ctx} (h : (c, View.bad) ∈ vs) : anyBad vs = true :=
  List.any_eq_true.mpr ⟨_, h, rfl⟩

theorem idle_of_allIdle {vs : List (Ctx × View)} {c : Ctx} {v : View} (h : allIdle vs = true)
    (hm : (c, v) ∈ vs) : v = .idle := by
  have hv := List.all_eq_true.mp h _ hm
  cases v <;> first | rfl | cases hv

theorem view_internal {p : Program} {s : Sys} {c : Ctx} {cs cs' : CtxState} {i : Instr}
    (hr : s.Runnable c cs) (hi : p.code[cs.pc]? = some i) (hl : stepLocal cs i = some cs') :
    ctxView p s c = .acts none { s with ctxs := upd s.ctxs c (some cs') } := by
  obtain ⟨_, hc, hd, _⟩ := hr
  cases i with
  | op o => cases hl
  | _ => simp only [ctxView, hc, hd, hi, hl, Bool.false_eq_true, ↓reduceIte]

theorem view_go {p : Program} {s : Sys} {c : Ctx} {cs : CtxState} {o : Op} {r : Step}
    {ctxs : Ctx → Option CtxState} {next : Ctx} (hr : s.Runnable c cs) (hi : p.code[cs.pc]? = some (.op o))
    (ho : opOutcome s c cs (p.inputs s.taken) o = .go r ctxs next) :
    ctxView p s c = .acts (some (.visible r))
      { ref := Step.apply s.ref r, ctxs := ctxs, next := next, halted := false, taken := s.taken + o.inputs } := by
  obtain ⟨_, hc, hd, _⟩ := hr
  simp only [ctxView, hc, hd, hi, ho, Bool.false_eq_true, ↓reduceIte]

theorem view_fail {p : Program} {s : Sys} {c : Ctx} {cs : CtxState} {o : Op} (hr : s.Runnable c cs)
    (hi : p.code[cs.pc]? = some (.op o)) (ho : opOutcome s c cs (p.inputs s.taken) o = .fail) :
    ctxView p s c = .bad := by
  obtain ⟨_, hc, hd, _⟩ := hr
  simp only [ctxView, hc, hd, hi, ho, Bool.false_eq_true, ↓reduceIte]

theorem view_fellOff {p : Program} {s : Sys} {c : Ctx} {cs : CtxState} (hr : s.Runnable c cs)
    (hi : p.code[cs.pc]? = none) : ctxView p s c = .bad := by
  obtain ⟨_, hc, hd, _⟩ := hr
  simp only [ctxView, hc, hd, hi, Bool.false_eq_true, ↓reduceIte]

/-- A started context that has not ended is not idle. -/
theorem view_not_idle {p : Program} {s : Sys} {c : Ctx} {cs : CtxState} (hc : s.ctxs c = some cs)
    (hd : cs.done = false) : ctxView p s c ≠ .idle := by
  intro hv
  simp only [ctxView, hc, hd, Bool.false_eq_true, ↓reduceIte] at hv
  split at hv
  · cases hv
  · split at hv <;> cases hv
  · split at hv <;> cases hv

/-- An acting view of a running machine whose visible step keeps the guarantees is a step. -/
theorem step_of_view {p : Program} {s : Sys} {c : Ctx} {e : Option Ev} {t : Sys}
    (hh : s.halted = false) (hc : c < s.next) (hv : ctxView p s c = .acts e t)
    (hg : ∀ r, e = some (.visible r) → stepGuarantees p.ctDuration p.budget s.ref r) : MStep p s e t := by
  cases hcs : s.ctxs c with
  | none => (simp only [ctxView, hcs] at hv; cases hv)
  | some cs =>
      cases hd : cs.done with
      | true => (simp only [ctxView, hcs, hd, ↓reduceIte] at hv; cases hv)
      | false =>
          have hr : s.Runnable c cs := ⟨hh, hcs, hd, hc⟩
          simp only [ctxView, hcs, hd, Bool.false_eq_true, ↓reduceIte] at hv
          cases hi : p.code[cs.pc]? with
          | none => (simp only [hi] at hv; cases hv)
          | some i =>
              cases i with
              | op o =>
                  simp only [hi] at hv
                  split at hv
                  · next r ctxs nxt heq =>
                      cases hv
                      exact .visible hr hi heq (hg r rfl)
                  · cases hv
                  · cases hv
              | _ =>
                  simp only [hi] at hv
                  split at hv
                  · next cs' heq =>
                      cases hv
                      exact .internal hr hi heq
                  · cases hv

end Gabbro.Core.Model
