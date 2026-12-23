module

public import Core.Lang.M0a.Proofs.A.Said
public import Core.Lang.M0a.Proofs.Decls.Limit
public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.Crew.Alive
public import Core.Lang.M0a.Proofs.Crew.Order
public import Core.Lang.M0a.Proofs.Flow.Check
public import Core.Lang.M0a.Proofs.Live.Body

/-
  An accepted program as a program of several contexts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- A program of the contexts `crew`, of which 0 starts each other one. -/
def Rig.flat (tree : Ctx → KCode) (room marks : Ctx → Nat) (dom : Ctx → Domain) (needs : Ctx → List Nat)
    (crew : List Ctx)
    (links questions : List Nat) (limit : Nat) : Rig where
  tree := tree
  room := room
  marks := marks
  owner _ := 0
  depth c := if c = 0 then 1 else 0
  dom := dom
  needs := needs
  crew := crew
  links := links
  questions := questions
  limit := limit

section flat

variable {tree : Ctx → KCode} {room marks : Ctx → Nat} {dom : Ctx → Domain} {needs : Ctx → List Nat} {crew : List Ctx}
  {links questions : List Nat} {limit : Nat}

theorem Rig.flat_dom : (Rig.flat tree room marks dom needs crew links questions limit).dom = dom := rfl

end flat

/-- An accepted program as one of its contexts, all of them in domain 0. -/
def Prog.rig (p : Prog) : Rig :=
  .flat p.codeOf p.roomAt (fun c => p.headLines.length + (p.front c).len) (domainsOfText p.text) p.needsOf p.contexts
    p.linkNumbers p.questionNumbers p.limit

theorem Prog.rig_dom (p : Prog) : p.rig.dom = domainsOfText p.text := Rig.flat_dom

variable {p : Prog} {hw : Hw}

theorem Prog.Ok.inside (hp : p.Ok) {c : Ctx} (hc : c ∈ p.contexts) : (Decl.ofText p.text).outside c = false := by
  cases h : (Decl.ofText p.text).outside c with
  | false => rfl
  | true =>
    obtain ⟨h1, h2⟩ := hp.away h
    exact absurd (h1.symm.trans (hp.home hc)) h2

theorem Prog.regs_context {c : Ctx} (hc : c ∈ p.contexts) : ∀ r ∈ (p.codeOf c).regs, r ∈ p.whole.regs := by
  obtain ⟨m, hw, _⟩ := p.entry_at hc
  intro r hr
  rw [KCode.regs, hw, lines_append, lines_append, List.flatMap_append, List.flatMap_append]
  exact List.mem_append_right _ (List.mem_append_left _ hr)

/-- The number a start gives is that of another context of the program. -/
theorem Prog.Ok.spawned (hp : p.Ok) {c d : Ctx} (hc : c ∈ p.contexts) {R : Regs} {tr : List Exchange} {e : End}
    (hR : R.New) (h : Lines R (p.codeOf c) tr e) (hd : d ∈ startsOf tr) : c = 0 ∧ d ≠ 0 ∧ d ∈ p.contexts := by
  have h1 := (hp.startsLines hc hR h).subset hd
  split at h1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
    exact ⟨by assumption, p.started_ne i, List.mem_cons_of_mem _ h1⟩
  · cases h1

theorem Prog.Ok.rig (hp : p.Ok) (hw' : Selected p.text hw) :
    p.rig.Ok (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text) (tempBase p.text) p.whole.regs where
  ok := {
    names := Prog.Ok.namesAll
    main := p.zero_context
    form := hp.crewForm
    inside := fun _ => hp.inside
    holding := fun _ => Prog.Ok.holdingAt
    regs := fun _ => Prog.regs_context
    ends := fun c _ R tr S h => by
      have h : Lines R (p.codeOf c) tr (.fin S) := h
      obtain ⟨a, _, he⟩ := p.codeOf_eq c
      rw [he, Prog.linesOf, ← KCode.app_app] at h
      rcases whole_lines h with ⟨_, _, h | h⟩ | ⟨_, h⟩
      · cases h
      · cases h
      · exact h.elim
    lawful := fun c hc _ hR tr a S h => ⟨hp.spot hc hR h, by
      cases a with
      | more x on =>
        cases x with
        | spawn s x d =>
          have := h.cut (.more (.started (s := s) (c := x) (d := d)))
          exact ⟨rfl, hp.inside (hp.spawned hc hR this (by
            rw [startsOf_append]
            exact List.mem_append_right _ (.head _))).2.2⟩
        | _ => trivial
      | _ => trivial⟩
    member := fun c hc _ _ s x d _ _ hR h => by
      have h1 := h.cut (.more (.started (s := s) (c := x) (d := d)))
      have h2 := (hp.spawned hc hR h1 (by
        rw [startsOf_append]
        exact List.mem_append_right _ (.head _))).2.2
      rw [p.rig_dom, hp.home h2]
      exact ⟨h2, (hp.spot hc hR h).2⟩
    once := fun c hc _ _ _ hR h => by
      refine ⟨.sublist (hp.startsLines hc hR h) ?_, fun e he => ?_⟩
      · split
        · exact (List.nodup_cons.mp p.nodup_contexts).2
        · exact .nil
      · obtain ⟨rfl, h1, _⟩ := hp.spawned hc hR h he
        refine ⟨rfl, h1, ?_⟩
        show (if e = 0 then 1 else 0) < 1
        rw [if_neg h1]
        exact Nat.one_pos
    waits := fun c hc _ _ _ _ _ hR h => by
      have := hp.dueAt hc hR (h.cut (.more .join))
      rwa [List.append_nil] at this
    bare := rfl
    ready := fun c hc _ _ _ _ _ hR h =>
      (List.mem_append.mp (hp.dueAt hc hR (h.cut (.more .require)))).imp_left mem_marksOf
    given := fun c hc _ _ _ x _ _ _ hR h q hq =>
      (List.mem_append.mp (hp.dueAt hc hR (h.cut (.more .started)) hq)).imp_left mem_marksOf }
  calm := hp.calm hw'
  reads := hp.writesFirst
  clear := hp.headed.clearance
  plain := hp.headed.label
  away c hc := by
    obtain ⟨h1, h2⟩ := hp.away hc
    rw [p.rig_dom, h1]
    exact h2
  uses _ hc _ _ _ := hp.usesLines hc
  total := by
    rw [show p.rig.limit = _ from hp.limitRight.2.1, sum_add]
    exact Nat.le_add_right _ _
  stops _ := hp.stops

/-- What a rig needs holds together for every program. -/
theorem Rig.Ok_erfuellbar (hp : p.Ok) : ∃ hw, p.rig.Ok (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text)
    (tempBase p.text) p.whole.regs :=
  let ⟨hw, h⟩ := Selected_erfuellbar hp
  ⟨hw, hp.rig h⟩

/-- A start of the program is one of the rig. -/
theorem Prog.Ok.starts_rig (hp : p.Ok) (hw' : Selected p.text hw) {u : CSys}
    (hb : Begins (elaborateText p.text) (Decl.ofText p.text) hw u) (ht : Tidy (Decl.ofText p.text).outside u.ref)
    (hd : u.ref.dom = domainsOfText p.text) :
    p.rig.Alive (elaborateText p.text) (Decl.ofText p.text) hw (fun _ => []) u :=
  .start (hp.rig hw') hb.world (fun c _ => ⟨hb.ended c, hb.bare c, hb.ctl c⟩) hb.asked ht (hd.trans p.rig_dom.symm)

end Gabbro.Core.Lang.M0a
