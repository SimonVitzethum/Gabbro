module

public import Core.Trusted.Proofs.AB.Agree.StepHb
public import Core.Trusted.Proofs.AB.Run.Spec
public import Core.Trusted.Proofs.AB.Run.Theorem

/-
  A and B agree on the life of cells. A step that uses a handle uses one its context holds, of a live cell:
  B finds the handle held, the cell created before the step in happens-before (the handle reached the
  context from the creation through grants, shares and shrinkings, each of which the giver could make
  only holding the handle), and every end of the cell after the step in happens-before (A's race freedom
  orders every end of a cell after every earlier use of it, and a memory-safe run ends no cell before a
  use of it).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The context of a step that uses a handle has not ended. -/
theorem notEnded_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    ((State.empty dom).after (run.take k)).ended r.ctx = false := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have ho := allSteps_at hR.origin hk
  rw [hr] at ho
  rcases ho with ⟨c0, _, hend, _, hc, _⟩ | ho | ⟨hT, _⟩
  · rw [hc]
    exact hend
  · cases r with
    | access c v ev a d => exact outside_not_ended hR ho.1 k (Nat.le_of_lt hk)
    | grant c d cap' a => exact outside_not_ended hR ho.1 k (Nat.le_of_lt hk)
    | share c d cap' => exact outside_not_ended hR ho.1 k (Nat.le_of_lt hk)
    | _ => first | exact (ho : False).elim | (simp only [Step.capUsed, reduceCtorEq] at hu; done)
  · cases r <;> first | (simp only [Step.capUsed, reduceCtorEq] at hu; done) | cases hT

/-- A step that uses a handle uses a usable one of its context. -/
theorem usable_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    Usable ((State.empty dom).after (run.take k)) r.ctx cap := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have hs := allSteps_at hR.guar.memorySafe hk
  have hc := allSteps_at hR.guar.confinement hk
  rw [hr] at hs hc
  cases r with
  | access c v ev a d => cases hu; exact hs.1
  | free c v d => cases hu; exact hs.1
  | quarantine c v => cases hu; exact hs
  | protect c v rr => cases hu; exact hs
  | crypto c key n p al d => cases hu; exact hs
  | wrap c key dest => cases hu; exact hs.1
  | erase c v => cases hu; exact hs
  | persist c v => cases hu; exact hs
  | revoke c v => cases hu; exact hs
  | grant c d cap' a => cases hu; exact hc
  | share c d cap' => cases hu; exact hc
  | _ => cases hu

/-- B finds the handle a step of A uses held by the step's context. -/
theorem holds_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    (readX dom run).Holds r.ctx (toHandle cap) k := by
  have hk : k < run.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom k (Nat.le_of_lt hk) r.ctx cap (usable_of_use hR h hu).1
    (notEnded_of_use hR h hu)
  have hhw : (readStep ((State.empty dom).after (run.take k)) (readRun (State.empty dom) [] (run.take k)) r).ofHw =
      false := by
    rw [readStep_ofHw]
    cases r <;> first | rfl | cases hu
  exact holds_of_given hR.sw (Nat.le_refl k) (ev_of_run h) (Or.inl ⟨ctx_of_run hR h, hhw⟩)
    (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone

theorem run_grant_of {dom : Ctx → Domain} {run : Run} {k : Nat} {d c : Ctx} {h : Handle} {a : Option Nat}
    (he : (readX dom run).event k = some (.grant d c h a)) :
    ∃ cap a', run[k]? = some (.grant d c cap a') ∧ toHandle cap = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | grant d' c' cap' a' =>
    injection hs with h1 h2 h3 _
    subst h1 h2
    exact ⟨cap', a', rfl, h3.symm⟩
  | _ => cases hs

theorem run_share_of {dom : Ctx → Domain} {run : Run} {k : Nat} {d c : Ctx} {h : Handle}
    (he : (readX dom run).event k = some (.share d c h)) :
    ∃ cap, run[k]? = some (.share d c cap) ∧ toHandle cap = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | share d' c' cap' =>
    injection hs with h1 h2 h3
    subst h1 h2
    exact ⟨cap', rfl, h3.symm⟩
  | _ => cases hs

theorem run_protect_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle} {r : Nat}
    (he : (readX dom run).event k = some (.protect c h r)) :
    ∃ via, run[k]? = some (.protect c via r) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | protect c' via r' =>
    injection hs with h1 h2 h3
    subst h1 h3
    exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

/-- The cell of a handle a step of A uses was created before the step in B's happens-before. -/
theorem created_hb {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run) :
    ∀ n k, k < n → ∀ r cap, run[k]? = some r → r.capUsed = some cap →
      ∃ a size o lb kd p, (readX dom run).Created a cap.loc size cap.gen o lb kd p ∧ Hb (readX dom run) a k := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk r cap hr hu
    obtain ⟨s, hsk, hgives, _⟩ := holds_of_use hR hr hu
    have hsk' := hR.hb s k hsk
    rcases hgives with ⟨size, o, lb, kd, p, du, ly, hes, _⟩ | ⟨d, a, hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩
    · exact ⟨s, size, o, lb, kd, p, ⟨r.ctx, du, ly, hes⟩, hsk⟩
    · obtain ⟨cap', a', hrs, hcap⟩ := run_grant_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ cap' hrs rfl
      have hl : cap'.loc = cap.loc := congrArg Handle.base hcap
      have hg : cap'.gen = cap.gen := congrArg Handle.gen hcap
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨cap', hrs, hcap⟩ := run_share_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ cap' hrs rfl
      have hl : cap'.loc = cap.loc := congrArg Handle.base hcap
      have hg : cap'.gen = cap.gen := congrArg Handle.gen hcap
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ via hrs rfl
      have hl : via.loc = cap.loc := (congrArg Handle.base hvia).trans hb0
      have hg : via.gen = cap.gen := (congrArg Handle.gen hvia).trans hg0
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩

/-- The cell of a handle a step of A uses is alive at the step as B reads life. -/
theorem live_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    (readX dom run).LiveAt k cap.loc cap.gen := by
  have hk : k < run.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨a, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap h hu
  refine ⟨a, size, o, lb, kd, p, hcr, hb, fun f hf => ?_⟩
  obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR h hu
  rcases Nat.lt_trichotomy f k with hlt | heq | hgt
  · exact (noEnds dom run hR.guar.memorySafe (Nat.le_of_lt hk) hcell hgen.symm hlive f hlt hf).elim
  · exact Or.inl heq
  · right
    obtain ⟨hfl, c', via, hb', hg', hr'⟩ := ends_step hf
    have hend : (run[f]?).bind Step.capEnded = some via := by
      rw [List.getElem?_eq_getElem hfl]
      rcases hr' with ⟨d, hr'⟩ | hr' | hr' <;> rw [hr'] <;> rfl
    have huse : (run[k]?).bind Step.capUsed = some cap := by rw [h]; exact hu
    by_cases hkf : StepHb run k f
    · exact stepHb_read hR hkf
    · exact (hR.guar.raceFree.1 k f (Or.inr (Or.inl ⟨cap, via, huse, hend, hb'.symm, hg'.symm, hgt, hkf⟩))).elim

end Gabbro.Core.AB
