module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Inv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Step and event forms of machine A at `p_big` (assignment K3-W3): every reference step a
  run of `p_big` can emit, with the state facts its guarantees read, and every event form
  with its program counter range. A tick, a touch, a transient run, noise, a receive, a
  crash and a write-back carry no condition beyond their context and declared label.
-/

/-- The form of a reference step emitted at `p_big` from state `s`, with the facts about
    `s` and the step that the A guarantees read. -/
def PBigForm (s : State) (r : Step) : Prop :=
  (∃ c d rd, r = .tick c d rd ∧ c = 0) ∨
  (∃ c cell w, r = .touch c cell w ∧ c = 0) ∨
  (∃ c pc n cell w sc ds, r = .spec c pc n cell w sc ds ∧ c = 0) ∨
  (∃ cell w, r = .noise cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  r = .crash ∨
  (∃ l, r = .writeBack l) ∨
  (∃ cap ev a d cell, r = .access 0 cap ev a d ∧ a = none ∧ Usable s 0 cap ∧
    s.cells cap.loc = some cell ∧ cell.kind = .data ∧ (0 < cell.size ∧ cell.size ≤ 512) ∧ cell.label = 0 ∧
    cell.exec = false ∧ cell.layout (ev.loc - cap.loc) = some (0, 1) ∧ ev.loc = cap.loc ∧
    ev.ty = 0 ∧ ev.width = 1 ∧ ev.order = .sc ∧ ev.label = 0 ∧
    (ev.kind = .write → ev.value = 7) ∧ s.durRegion = none) ∨
  (∃ base size label kind purpose d layout exec, r = .alloc 0 base size label kind purpose d
      layout exec ∧ (0 < size ∧ size ≤ 512) ∧ label = 0 ∧ exec = false ∧
      (∀ off, off < size → layout off = some (0, 1)) ∧ base + size ≤ 2 ^ 64 ∧
      ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
        (kind = .nonce ∧ purpose = 0)) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ s.durRegion = none) ∨
  (∃ label kind purpose d layout exec, r = .allocFail 0 0 label kind purpose d layout exec) ∨
  (∃ cap d, r = .free 0 cap d ∧ Usable s 0 cap ∧ cap.write = true) ∨
  (∃ cap, r = .erase 0 cap ∧ Usable s 0 cap ∧ cap.write = true) ∨
  (∃ cap, r = .quarantine 0 cap ∧ Usable s 0 cap) ∨
  (∃ cap, r = .persist 0 cap ∧ Usable s 0 cap) ∨
  (∃ cap, r = .revoke 0 cap ∧ Usable s 0 cap) ∨
  (∃ cap, r = .protect 0 cap ∧ Usable s 0 cap ∧ cap.write = true) ∨
  (∃ dst cap a, r = .grant 0 dst cap a ∧ dst = 1 ∧ a = none ∧ Usable s 0 cap) ∨
  (∃ dst cap, r = .share 0 dst cap ∧ dst = 1 ∧ Usable s 0 cap) ∨
  (∃ key nloc purpose alg d cell ncell ncap, r = .crypto 0 key (some nloc) purpose alg d ∧
    alg = none ∧ purpose = 3 ∧ Usable s 0 key ∧ s.cells key.loc = some cell ∧
    cell.kind = .key ∧ cell.purpose = 3 ∧ (0 < cell.size ∧ cell.size ≤ 512) ∧ s.cells nloc = some ncell ∧
    ncell.kind = .nonce ∧ (0 < ncell.size ∧ ncell.size ≤ 512) ∧ Usable s 0 ncap ∧ ncap.loc = nloc ∧
    ((key.loc, key.gen), s.word nloc) ∉ s.noncesSeen ∧
    (key.loc, key.gen) ∉ s.keysOnce) ∨
  (∃ key purpose d cell, r = .crypto 0 key none purpose none d ∧ purpose = 3 ∧
    s.cells key.loc = some cell ∧ cell.kind = .key ∧ cell.purpose = 3 ∧ (0 < cell.size ∧ cell.size ≤ 512) ∧
    (key.loc, key.gen) ∉ s.keysOnce ∧ (key.loc, key.gen) ∉ s.keysUsed) ∨
  (∃ key dest dcell dcap, r = .wrap 0 key dest ∧
    (∃ cell, s.cells key.loc = some cell ∧ cell.kind = .key ∧ (0 < cell.size ∧ cell.size ≤ 512)) ∧
    s.cells dest = some dcell ∧ dcell.kind = .data ∧ (0 < dcell.size ∧ dcell.size ≤ 512) ∧
    s.inDurable dest = false ∧ Usable s 0 dcap ∧ dcap.loc = dest ∧ dcap.write = true) ∨
  (∃ a b d, r = .ctEq 0 a b d ∧
    (∃ cell, s.cells a.loc = some cell ∧ cell.kind = .data ∧ (0 < cell.size ∧ cell.size ≤ 512)) ∧
    (∃ cell, s.cells b.loc = some cell ∧ cell.kind = .data ∧ (0 < cell.size ∧ cell.size ≤ 512)) ∧
    s.word a.loc = 7 ∧ s.word b.loc = 7) ∨
  (∃ o, r = .fence 0 o ∧ o = .sc) ∨
  (r = .lockAcquire 0 0 0) ∨ (r = .lockWait 0 0) ∨ (r = .lockRelease 0 0) ∨
  (r = .mark 0 0) ∨ (r = .require 0 0) ∨ (r = .clause 0 true) ∨
  (r = .switchDomain 0 1 ∧ s.dom 0 = 0) ∨ (r = .switchDomain 0 0 ∧ s.dom 0 = 1) ∨
  (r = .ask 0 0) ∨
  (∃ m ch, r = .send 0 m ch false none ∧ ch = 0 ∧ m.qid = 0 ∧ m.label = 0) ∨
  (∃ m, r = .send 0 m 0 true none ∧ m.qid = 512 ∧ m.label = 0) ∨
  (r = .endCtx 0) ∨
  (∃ d cap a, r = .grant 1 d cap a ∧ d ≠ 1 ∧ a = none ∧ Usable s 1 cap) ∨
  (∃ d cap, r = .share 1 d cap ∧ d ≠ 1 ∧ Usable s 1 cap)

/-- The form of an event of a run at `p_big` from state `u`. -/
def PBigEvForm (u : CSys) (e : Option CEv) : Prop :=
  (∃ r vis d cell w rd, e = some (.act 0 r vis d cell w rd) ∧ ∀ st, r = some st →
    PBigForm u.ref st) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨
  (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds)) ∨
  (∃ cell w, e = some (.noise cell w)) ∨
  (∃ d cap a, e = some (.env (.grant 1 d cap a)) ∧ d ≠ 1 ∧ a = none ∧ Usable u.ref 1 cap) ∨
  (∃ d cap, e = some (.env (.share 1 d cap)) ∧ d ≠ 1 ∧ Usable u.ref 1 cap)

/-- The steps an act event emits are in form when its own step is. -/
theorem pBigForm_emit_act {s : State} {c : Ctx} {r : Option Step} {vis : Bool}
    {d cell w : Nat} {rd : Bool}
    (hr : ∀ st, r = some st → PBigForm s st) (hc : c = 0) :
    ∀ st ∈ CEv.emit (some (.act c r vis d cell w rd)), PBigForm s st := by
  intro st hst
  subst hc
  cases r with
  | none =>
    simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl | rfl
    · exact Or.inl ⟨0, d, rd, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨0, cell, w, rfl, rfl⟩)
  | some st0 =>
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append, List.append_assoc,
      List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · exact hr _ rfl
    · exact Or.inl ⟨0, d, rd, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨0, cell, w, rfl, rfl⟩)

/-- A grant by the outside party `1` keeps the invariant: it changes only the held
    lists and the shared cells, and a handle of context `0` held before stays held. -/
theorem pBigInv_grant {u : CSys} (hu : PBigInv u) {dd : Ctx} {cap : Cap} {a : Option Msg} :
    PBigInv ⟨Step.apply u.ref (.grant 1 dd cap a), u.ctl, u.uarch, u.timeline⟩ := by
  have husable0 : ∀ cap0 : Cap, Usable u.ref 0 cap0 →
      Usable (Step.apply u.ref (.grant 1 dd cap a)) 0 cap0 := by
    intro cap0 hc
    obtain ⟨hmem, cell0, hcell0, hlive0, hgen0⟩ := hc
    refine ⟨?_, cell0, hcell0, hlive0, hgen0⟩
    show cap0 ∈ upd (upd u.ref.held 1 ((u.ref.held 1).filter fun x => decide (x ≠ cap))) dd
      (cap :: u.ref.held dd) 0
    by_cases hdd : dd = 0
    · subst hdd
      rw [updAtSelf]
      exact List.mem_cons_of_mem _ hmem
    · rw [updAtOther _ _ (fun h => hdd h.symm), updAtOther _ _ (show (0 : Nat) ≠ 1 by omega)]
      exact hmem
  refine ⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
    hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, ?_, hu.capDistinct,
    hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
    hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
    hu.msgFacts⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.2.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.2.2.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.2.2.2 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩

/-- A share by the outside party `1` keeps the invariant, as a grant does. -/
theorem pBigInv_share {u : CSys} (hu : PBigInv u) {dd : Ctx} {cap : Cap} :
    PBigInv ⟨Step.apply u.ref (.share 1 dd cap), u.ctl, u.uarch, u.timeline⟩ := by
  have husable0 : ∀ cap0 : Cap, Usable u.ref 0 cap0 →
      Usable (Step.apply u.ref (.share 1 dd cap)) 0 cap0 := by
    intro cap0 hc
    obtain ⟨hmem, cell0, hcell0, hlive0, hgen0⟩ := hc
    refine ⟨?_, cell0, hcell0, hlive0, hgen0⟩
    show cap0 ∈ upd u.ref.held dd (cap :: u.ref.held dd) 0
    by_cases hdd : dd = 0
    · subst hdd
      rw [updAtSelf]
      exact List.mem_cons_of_mem _ hmem
    · rw [updAtOther _ _ (fun h => hdd h.symm)]
      exact hmem
  refine ⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
    hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, ?_, hu.capDistinct,
    hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
    hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
    hu.msgFacts⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.2.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.2.2.1 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩
  · obtain ⟨hu1, hw, cell, hc, hk, hp, hs⟩ := hu.capLive1.2.2.2.2 h
    exact ⟨husable0 _ hu1, hw, cell, hc, hk, hp, hs⟩

end Gabbro.Core.Goal.M1
