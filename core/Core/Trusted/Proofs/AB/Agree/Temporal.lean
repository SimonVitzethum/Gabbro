module

public import Core.Trusted.Proofs.AB.Agree.Life

/-
  A and B agree on temporal safety and on confinement: every event of the reading that uses, grants or
  shares a handle comes from a step of A that uses it, so the handle is held and its cell alive; a cell
  ends at most once, since an end needs a live cell and a memory-safe run never revives an ended one; and
  every cell is created once.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- An event of the reading that uses a handle is the reading of a step of A that uses it. -/
theorem use_of_ev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {ev : Ev} {c : Ctx} {h : Handle} (he : (readX dom dR run).event i = some ev) (hu : ev.Uses c h) :
    ∃ r cap, run[i]? = some r ∧ r.capUsed = some cap ∧ toHandle cap = h ∧ r.ctx = c := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hr : run[i]? = some run[i] := List.getElem?_eq_getElem hk
  have hctx := ctx_of_run hR hr
  subst hs
  revert hr hctx hu
  generalize run[i] = st
  intro hr hctx hu
  cases st with
  | access c0 v E a d =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h1.symm, hctx.symm.trans h2⟩
  | free c0 v d =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | quarantine c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | protect c0 v rr =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | crypto c0 key n p al d =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, key, hr, rfl, h2.symm, h1.symm⟩
  | wrap c0 key dest =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, key, hr, rfl, h2.symm, h1.symm⟩
  | erase c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | persist c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | revoke c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | _ => exact hu.elim

/-- A step that ends a cell uses its handle. -/
theorem end_used {dom : Ctx → Domain} {run : Run} {f base g : Nat} (h : (readX dom dR run).Ends f base g) :
    ∃ r cap, run[f]? = some r ∧ r.capUsed = some cap ∧ cap.loc = base ∧ cap.gen = g := by
  obtain ⟨hfl, c, via, hb, hg, hr⟩ := ends_step h
  refine ⟨run[f], via, List.getElem?_eq_getElem hfl, ?_, hb, hg⟩
  rcases hr with ⟨d, hr⟩ | hr | hr <;> rw [hr] <;> rfl

/-- The reading of a run of A is temporally safe. -/
theorem agree_temporal {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Temporal (readX dom dR run) := by
  refine ⟨fun i ev c h he hu => ?_, fun f g base gen hf hg => ?_, fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_⟩
  · obtain ⟨r, cap, hr, hcu, hcap, hc⟩ := use_of_ev hR he hu
    subst hcap hc
    exact ⟨holds_of_use hR hr hcu, live_of_use hR hr hcu⟩
  · have once : ∀ f g, f < g → (readX dom dR run).Ends f base gen → (readX dom dR run).Ends g base gen → False := by
      intro f g hfg hf hg
      obtain ⟨r, cap, hr, hcu, hl, hgn⟩ := end_used hg
      have hgl : g < run.length := (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR hr hcu
      rw [hl] at hcell
      exact noEnds dom run hR.guar.memorySafe (Nat.le_of_lt hgl) hcell (hgen.symm.trans hgn) hlive f hfg hf
    rcases Nat.lt_trichotomy f g with h | h | h
    · exact (once f g h hf hg).elim
    · exact h
    · exact (once g f h hg hf).elim
  · by_cases hab : a = b
    · exact hab
    · obtain ⟨c1, d1, y1, ha'⟩ := ha
      obtain ⟨c2, d2, y2, hb'⟩ := hb
      exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab ha' hb').elim

/-- Every grant of the reading of a run of A passes a handle its context holds, of a live cell. -/
theorem agree_confined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Confined (readX dom dR run) := by
  intro i c d h a he
  obtain ⟨cap, a', hr, hcap⟩ := run_grant_of he
  subst hcap
  exact ⟨holds_of_use hR hr rfl, live_of_use hR hr rfl⟩

/-- Every share of the reading of a run of A passes a handle its context holds, of a live cell. -/
theorem agree_sharesConfined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) : SharesConfined (readX dom dR run) := by
  intro i c d h he
  obtain ⟨cap, hr, hcap⟩ := run_share_of he
  subst hcap
  exact ⟨holds_of_use hR hr rfl, live_of_use hR hr rfl⟩

end Gabbro.Core.AB
