module

public import Core.Trusted.Runs.CodeOutside
public import Core.Trusted.Properties

/-
  Handles an outside party gives move no handle a program picks by its place. A program context passes a handle to
  the front of the receiver's list, an outside party (never started) to its back (`State.given`). So no outside step
  changes what a place below the length of a context's list holds, unless it ends the context's handles, and the
  handles a program holds without the outside stay a prefix of what it holds with it under every step of the
  program.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem mem_given {s : State} {c d : Ctx} {cap x : Cap} : x ∈ s.given c d cap ↔ x = cap ∨ x ∈ s.held d := by
  unfold State.given
  split
  · exact List.mem_cons
  · rw [List.mem_append, List.mem_singleton]
    exact Or.comm

theorem given_congr {s s' : State} (hst : s.started = s'.started) (hh : s.held = s'.held) : s.given = s'.given := by
  unfold State.given
  rw [hst, hh]

/-- What an outside party gives comes after everything the receiver held. -/
theorem prefix_given {s : State} {c d : Ctx} {cap : Cap} (hc : s.started c = false) :
    s.held d <+: s.given c d cap := by
  unfold State.given
  rw [hc, if_neg Bool.false_ne_true]
  exact List.prefix_append _ _

/-- No grant or share by an outside party changes what a `pick` of a place in the receiver's list returns. -/
theorem pick_outside_given {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State} {r : Step}
    (hout : ∀ c, decl.outside c = true → s.started c = false) (h : OutsideStep decl hw conf faults crashes s r)
    (hr : (∃ c d cap a shp, r = .grant c d cap a shp) ∨ ∃ c d cap shp, r = .share c d cap shp)
    {d : Ctx} (hd : decl.outside d = false) {k : Nat} (hk : k < (s.held d).length) :
    ((r.apply s).held d)[k]? = (s.held d)[k]? := by
  have key : s.held d <+: (r.apply s).held d := by
    rcases hr with ⟨c, e, cap, a, shp, rfl⟩ | ⟨c, e, cap, shp, rfl⟩
    · have hc : decl.outside c = true := h.1
      have hne : d ≠ c := fun e => by rw [e, hc] at hd; exact Bool.noConfusion hd
      change _ <+: (if d = e then s.given c e cap else
        if d = c then (s.held c).filter (fun x => decide (x ≠ cap)) else s.held d)
      rw [if_neg hne]
      split
      · next he => subst he; exact prefix_given (hout c hc)
      · exact List.prefix_refl _
    · have hc : decl.outside c = true := h.1
      change _ <+: (if d = e then s.given c e cap else s.held d)
      split
      · next he => subst he; exact prefix_given (hout c hc)
      · exact List.prefix_refl _
  obtain ⟨t, ht⟩ := key
  rw [← ht, List.getElem?_append_left hk]

/-- The steps by which a program changes the handles it holds, a forced exit apart. -/
def Step.movesHandles : Step → Bool
  | .alloc .. | .free .. | .grant .. | .share .. | .quarantine .. | .revoke .. | .protect .. | .endCtx .. => true
  | .switchDomain .. => true
  | _ => false

/-- The handles the program holds without what an outside party gave (`s`) stay a prefix of those it holds with it
    (`s'`) under each such step of the program, so every place the program counts itself holds the same handle in
    both. -/
theorem held_prefix_step {s s' : State} {r : Step} (hr : r.movesHandles = true) (hst : s.started = s'.started)
    (hby : ∀ c d cap, (∃ a shp, r = .grant c d cap a shp) ∨ (∃ shp, r = .share c d cap shp) → s.started c = true)
    (hcells : ∀ l, (s.cells l).map Cell.gen = (s'.cells l).map Cell.gen)
    (h : ∀ d, s.held d <+: s'.held d) (d : Ctx) : (r.apply s).held d <+: (r.apply s').held d := by
  have filt : ∀ (c : Ctx) (via : Cap), (if d = c then (s.held c).filter (fun x => decide (x ≠ via)) else s.held d) <+:
      (if d = c then (s'.held c).filter (fun x => decide (x ≠ via)) else s'.held d) := by
    intro c via
    split
    · exact (h c).filter _
    · exact h d
  have giv : ∀ (c e : Ctx) (cap : Cap), s.started c = true → s.given c e cap <+: s'.given c e cap := by
    intro c e cap hc
    unfold State.given
    rw [← hst, hc, if_pos rfl, if_pos rfl]
    exact List.cons_prefix_cons.mpr ⟨rfl, h e⟩
  cases r with
  | alloc c base size label kind purpose dur layout exec shp =>
    have hg : (s.cells base).elim 0 (fun cell => cell.gen + 1) = (s'.cells base).elim 0 (fun cell => cell.gen + 1) := by
      have e : ∀ o : Option Cell, o.elim 0 (fun cell => cell.gen + 1) = (o.map Cell.gen).elim 0 (· + 1) :=
        fun o => by cases o <;> rfl
      rw [e, e, hcells base]
    change (if d = c then Cap.mk base ((s.cells base).elim 0 fun cell => cell.gen + 1) true :: s.held c else s.held d) <+:
      (if d = c then Cap.mk base ((s'.cells base).elim 0 fun cell => cell.gen + 1) true :: s'.held c else s'.held d)
    rw [hg]
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, h c⟩
    · exact h d
  | free c via dur shp => exact filt c via
  | quarantine c via shp => exact filt c via
  | revoke c via shp => exact filt c via
  | grant c e cap a shp =>
    change (if d = e then s.given c e cap else
        if d = c then (s.held c).filter (fun x => decide (x ≠ cap)) else s.held d) <+:
      (if d = e then s'.given c e cap else
        if d = c then (s'.held c).filter (fun x => decide (x ≠ cap)) else s'.held d)
    split
    · exact giv c e cap (hby c e cap (Or.inl ⟨a, shp, rfl⟩))
    · exact filt c cap
  | share c e cap shp =>
    change (if d = e then s.given c e cap else s.held d) <+: (if d = e then s'.given c e cap else s'.held d)
    split
    · exact giv c e cap (hby c e cap (Or.inr ⟨shp, rfl⟩))
    · exact h d
  | protect c via shp =>
    change (if d = c then (s.held c).map _ else s.held d) <+: (if d = c then (s'.held c).map _ else s'.held d)
    split
    · exact (h c).map _
    · exact h d
  | endCtx c shp =>
    change (if d = c then [] else s.held d) <+: (if d = c then [] else s'.held d)
    split
    · exact List.prefix_refl _
    · exact h d
  | switchDomain c e shp =>
    change (if d = c then [] else s.held d) <+: (if d = c then [] else s'.held d)
    split
    · exact List.prefix_refl _
    · exact h d
  | _ => cases hr

/-- After a forced exit the handles of the context forced out stand first, at their own places. -/
theorem held_preempt_prefix {s : State} {c c' : Ctx} (hne : c ≠ c') (shp : Nat) :
    s.held c' <+: (Step.apply s (.preempt c c' shp)).held c := by
  change _ <+: (if c = c' then [] else if c = c then s.held c' ++ s.held c else s.held c)
  rw [if_neg hne, if_pos rfl]
  exact List.prefix_append _ _

/-- A grant is ordered before every later step of its receiver, as in B: whoever holds the handle by it uses it after
    all the giver did before. -/
theorem stepHb_of_grant {run : Run} {i j : Nat} {c d : Ctx} {h : Cap} {a : Option Msg} {shp : Nat} {e : Step}
    (hi : run[i]? = some (.grant c d h a shp)) (hj : run[j]? = some e) (hd : e.ctx = d) (hw : e.ofHw = false)
    (hij : i < j) :
    StepHb run i j :=
  .sync ⟨hij, by iterate 18 (apply Or.inr)
                 exact Or.inl ⟨c, d, h, a, shp, e, hi, hj, hd, hw⟩⟩

/-- A share is ordered before every later step of its receiver, as in B. -/
theorem stepHb_of_share {run : Run} {i j : Nat} {c d : Ctx} {h : Cap} {shp : Nat} {e : Step}
    (hi : run[i]? = some (.share c d h shp)) (hj : run[j]? = some e) (hd : e.ctx = d) (hw : e.ofHw = false)
    (hij : i < j) :
    StepHb run i j :=
  .sync ⟨hij, by iterate 19 (apply Or.inr)
                 exact Or.inl ⟨c, d, h, shp, e, hi, hj, hd, hw⟩⟩

end Gabbro.Core.Ref
