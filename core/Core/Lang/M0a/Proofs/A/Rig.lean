module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Lang.M0a.Proofs.B.Lock.Keyless
public import Core.Lang.M0a.Proofs.A.Said
public import Core.Lang.M0a.Proofs.Decls.Limit
public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.Crew.Alive
public import Core.Lang.M0a.Proofs.Crew.Given
public import Core.Lang.M0a.Proofs.Flow.Check
public import Core.Lang.M0a.Proofs.Live.Body

/-
  An accepted program as a program of several contexts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- A program of the contexts `crew`, of which 0 starts each other one. -/
def Rig.flat (tree : Ctx → KCode) (room marks : Ctx → Nat) (gifts : Ctx → List Nat) (dom : Ctx → Domain)
    (needs : Ctx → List Nat)
    (crew : List Ctx)
    (links questions locks : List Nat) (limit : Nat) : Rig where
  tree := tree
  room := room
  marks := marks
  owner _ := 0
  depth c := if c = 0 then 1 else 0
  gifts := gifts
  dom := dom
  needs := needs
  crew := crew
  links := links
  questions := questions
  limit := limit
  ranks := id
  locks := locks

section flat

variable {tree : Ctx → KCode} {room marks : Ctx → Nat} {gifts : Ctx → List Nat} {dom : Ctx → Domain} {needs : Ctx →
    List Nat} {crew : List Ctx}
  {links questions locks : List Nat} {limit : Nat}

theorem Rig.flat_dom : (Rig.flat tree room marks gifts dom needs crew links questions locks limit).dom = dom := rfl

end flat

/-- An accepted program as one of its contexts, all of them in domain 0. -/
def Prog.rig (p : Prog) : Rig :=
  .flat p.codeOf (fun c => roomWith (p.roomAt c) (p.numberAt c)) (fun c => p.headLines.length + (p.front c).len)
    p.giftsTo
    (domainsOfText p.text) p.needsOf p.contexts p.linkNumbers p.questionNumbers (p.latches.map Prod.snd) p.limit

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

/-- In a program without a lock no line of a context stops another or is of a lock: the lowering writes none. -/
theorem Prog.Ok.code_tame (hp : p.Ok) (hn : p.locks = []) {c : Ctx} (hc : c ∈ p.contexts) : (p.codeOf c).Tame := by
  obtain ⟨m, hw, _⟩ := p.entry_at hc
  have h1 : p.whole.All Atom.Tame := Prog.whole_tame (hp.lockless hn)
  rw [hw] at h1
  exact h1.of_app.2.of_app.1

theorem Prog.Ok.spot_tame (hp : p.Ok) (hn : p.locks = []) {c : Ctx} (hc : c ∈ p.contexts) {R S : Regs}
    {t : List Exchange} {a : Atom} (h : Spot R (p.codeOf c) t a S) : a.Tame := h.all (hp.code_tame hn hc)

theorem Prog.Ok.rig (hp : p.Ok) (hw' : Selected p.text hw) :
    p.rig.Ok (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text) (tempBase p.text) p.whole.regs where
  ok := {
    names := Prog.Ok.namesAll
    main := p.zero_context
    form := fun h => (Prog.heldForm h).team
    inside := fun _ => hp.inside
    holding := fun _ => Prog.Ok.holdingAt
    regs := fun _ => Prog.regs_context
    ends := fun c _ R tr S h => by
      have h : Lines R (p.codeOf c) tr (.fin S) := h
      rw [p.codeOf_eq, Prog.linesOf, ← KCode.app_app] at h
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
        | lock | allocL => exact ⟨rfl, (hp.spot hc hR h).2.2⟩
        | unlock | grant => exact ⟨rfl, (hp.spot hc hR h).2⟩
        | share => exact ⟨rfl, hp.inside (hp.hands hc hR h).1, (hp.spot hc hR h).2⟩
        | pick => exact rfl
        | _ => trivial
      | allocS a s n => exact fun _ => (hp.spot hc hR h).2.2
      | free a => exact fun _ hk => ((hp.spot hc hR h).2 hk).1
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
    closes := fun c hc _ _ _ _ hR h hk => by
      obtain ⟨rfl, h1⟩ := hp.closes hc hR h hk
      refine ⟨h1, fun e he hne _ _ _ hR h => List.sublist_nil.mp ?_⟩
      have := hp.startsLines he hR h
      rwa [if_neg hne] at this
    hands := fun c hc _ _ _ _ _ _ hR h =>
      let ⟨h1, h2, h3, h4⟩ := hp.hands hc hR h
      ⟨h1, h4.symm, h2, h3, h4⟩
    gate := fun c hc h => by
      have h0 : c ≠ 0 := fun h0 => h (h0 ▸ p.giftsTo_zero)
      refine ⟨0, rfl, ?_⟩
      show ∃ k, p.codeOf c = _
      have h : p.giftsTo c ≠ [] := h
      rw [Prog.giftsTo_locks hc h0, Prog.numberAt, if_neg h0] at h
      have h : p.giftsOf (p.bodyOf c) ≠ [] := h
      rw [Prog.codeOf, if_neg h0, Prog.crewCode, pickLines, if_neg fun he => h (List.isEmpty_iff.mp he)]
      exact ⟨_, rfl⟩
    leaves := fun c hc _ _ _ hR h =>
      have h1 := (hp.spot hc hR h).2
      ⟨h1.2.1, h1.2.2, hp.backs hc hR h⟩
    handed := fun c hc _ _ _ hR h hg => hp.handed hc hR h hg
    empty := p.giftsTo_zero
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
  ranked h := (Prog.heldForm h).rank _ _ rfl
  placed h hl := (Prog.heldForm h).place _ _ _ _ _ _ _ _ rfl hl
  total := by
    show (p.contexts.map fun c => p.roomAt c + wholePages 1 * (p.numberAt c).locks.length).sum +
      (p.latches.map Prod.snd).length ≤ p.limit
    rw [hp.limitRight.2.1, sum_add (fun c => p.roomAt c + wholePages 1 * (p.numberAt c).locks.length) p.frameAt,
      ← p.places_fst, List.length_map, p.places_length]
    omega
  stops _ := hp.stops

/-- What a rig needs holds together for every program. -/
theorem Rig.Ok_erfuellbar (hp : p.Ok) : ∃ hw, p.rig.Ok (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text)
    (tempBase p.text) p.whole.regs :=
  let ⟨hw, h⟩ := Selected_erfuellbar hp
  ⟨hw, hp.rig h⟩

/-- A start of the program is one of the rig. -/
theorem Prog.Ok.starts_rig (hp : p.Ok) (hw' : Selected p.text hw) {u : CSys}
    (hb : Begins (elaborateText p.text) (Decl.ofText p.text) hw u) (ht : Tidy (Decl.ofText p.text).outside u.ref)
    (hd : u.ref.dom = domainsOfText p.text) (hu : Unlocked u.ref) (hr : ∀ l, u.ref.lockRank l = none)
    (hh : ∀ c, u.ref.held c = []) (hq : u.ref.serving = u.ref.nextTicket) :
    p.rig.Alive (elaborateText p.text) (Decl.ofText p.text) hw (fun _ => []) u :=
  .start (hp.rig hw') hb.world (fun c _ => ⟨.of_ctl (hb.ended c) (hb.bare c) (hb.ctl c)
    (fun l r => by rw [hb.locks]; exact nofun)
    (fun _ => hb.places), hb.ctl c⟩) hb.asked ht (hd.trans p.rig_dom.symm) hu hr (fun c _ _ => hh c) hq

end Gabbro.Core.Lang.M0a
