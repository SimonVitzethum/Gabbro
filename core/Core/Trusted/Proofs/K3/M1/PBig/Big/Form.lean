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
    ev.ty = 0 ∧ ev.width = 1 ∧ ev.order = .sc ∧ (ev.label = 0 ∨ ev.label = 1 <<< 64) ∧
    (ev.kind = .write → ev.value = 7) ∧ s.durRegion = none) ∨
  (∃ base size label kind purpose d layout exec shp, r = .alloc 0 base size label kind purpose d
      layout exec shp ∧ (0 < size ∧ size ≤ 512) ∧ label = 0 ∧ exec = false ∧
      (∀ off, off < size → layout off = some (0, 1)) ∧ base + size ≤ 2 ^ 64 ∧
      ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
        (kind = .nonce ∧ purpose = 0)) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ s.durRegion = none) ∨
  (∃ size label kind purpose d layout exec, r = .allocFail 0 size label kind purpose d layout exec ∧
      size ≤ 512 ∧ label = 0 ∧ exec = false ∧
      (∀ off, off < size → layout off = some (0, 1)) ∧
      ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
        (kind = .nonce ∧ purpose = 0))) ∨
  (∃ cap d shp, r = .free 0 cap d shp ∧ Usable s 0 cap ∧ cap.write = true) ∨
  (∃ cap, r = .erase 0 cap ∧ Usable s 0 cap ∧ cap.write = true) ∨
  (∃ cap, r = .quarantine 0 cap ∧ Usable s 0 cap) ∨
  (∃ cap, r = .persist 0 cap ∧ Usable s 0 cap) ∨
  (∃ cap, r = .revoke 0 cap ∧ Usable s 0 cap) ∨
  (∃ cap, r = .protect 0 cap ∧ Usable s 0 cap ∧ cap.write = true) ∨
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
  (∃ m ch, r = .send 0 m ch false none ∧ ch = 0 ∧ m.qid = 0 ∧ (m.label = 0 ∨ m.label = 1 <<< 64)) ∨
  (∃ m, r = .send 0 m 0 true none ∧ m.qid = 512 ∧ (m.label = 0 ∨ m.label = 1 <<< 64)) ∨
  (∃ m, r = .send 0 m 0 false none ∧ m.qid = 512 ∧ (m.label = 0 ∨ m.label = 1 <<< 64)) ∨
  (r = .endCtx 0)

/-- The form of an event of a run at `p_big` from state `u`. -/
def PBigEvForm (u : CSys) (e : Option CEv) : Prop :=
  (∃ r vis d cell w rd, e = some (.act 0 r vis d cell w rd) ∧ ∀ st, r = some st →
    PBigForm u.ref st) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨
  (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds)) ∨
  (∃ cell w, e = some (.noise cell w))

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

end Gabbro.Core.Goal.M1
