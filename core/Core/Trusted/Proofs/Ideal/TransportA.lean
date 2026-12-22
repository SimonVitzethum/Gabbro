module

public import Core.Trusted.Goal.Legs2

/- Transport of machine A steps between core-equivalent states: execution congruence, step
   application congruence, transient-run renumbering and the code-step transport the new
   end-state equivalence carries. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Function update respects equality of the function, the index and the value everywhere it is used. -/
theorem upd_congr {α β : Type} [DecidableEq α] {f f' : α → β} {a a' : α} {v v' : β}
    (hf : f = f') (ha : a = a') (hv : v = v') : upd f a v = upd f' a' v' := by
  subst hf; subst ha; subst hv; rfl

/-- A reference state is core-equivalent to itself. -/
theorem state_coreEquiv_refl (s : State) : coreEquivState s s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | exact List.Perm.refl _ | exact ⟨List.Perm.refl _, rfl, List.Perm.refl _⟩

/-- Core equivalence of reference states is symmetric. -/
theorem state_coreEquiv_symm {a b : State} (h : coreEquivState a b) : coreEquivState b a := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  exact ⟨hcells.symm, hword.symm, hdurable.symm, hheld.symm, hdom.symm, hstartDom.symm, hended.symm,
    hstarted.symm, helapsed.symm, harchElapsed.symm, hlocks.symm, hlockRank.symm, hacquiredAt.symm, hacquiredDom.symm,
    hnextTicket.symm, hserving.symm, hticket.symm, hdurRegion.symm, hcreator.symm, hspawner.symm,
    hreceived.symm, hprompted.symm, hasked.symm, haskedBy.symm, hmarked.symm,
    hevents.symm, hnonces.symm, hkeysUsed.symm, hkeysOnce.symm, hwritten.symm, hdirty.symm,
    hsecret.symm, hbypass.symm, hsince.symm, hrevoked.symm, hshared.symm, hforced.symm, hshapeLab.symm, hdevPending.symm, ⟨hdevCache.1.symm, hdevCache.2.1.symm, hdevCache.2.2.1.symm, hdevCache.2.2.2.symm⟩⟩

/-- Core equivalence of reference states is transitive. -/
theorem state_coreEquiv_trans {a b c : State} (h₁ : coreEquivState a b) (h₂ : coreEquivState b c) :
    coreEquivState a c := by
  obtain ⟨h1cells, h1word, h1durable, h1held, h1dom, h1startDom, h1ended, h1started, h1elapsed, h1archElapsed,
    h1locks, h1lockRank, h1acquiredAt, h1acquiredDom, h1nextTicket, h1serving, h1ticket, h1durRegion,
    h1creator, h1spawner, h1received, h1prompted, h1asked, h1askedBy, h1marked, h1events,
    h1nonces, h1keysUsed, h1keysOnce, h1written, h1dirty, h1secret, h1bypass, h1since, h1revoked,
    h1shared, h1forced, h1shapeLab, h1devPending, h1devCache⟩ := h₁
  obtain ⟨h2cells, h2word, h2durable, h2held, h2dom, h2startDom, h2ended, h2started, h2elapsed, h2archElapsed,
    h2locks, h2lockRank, h2acquiredAt, h2acquiredDom, h2nextTicket, h2serving, h2ticket, h2durRegion,
    h2creator, h2spawner, h2received, h2prompted, h2asked, h2askedBy, h2marked, h2events,
    h2nonces, h2keysUsed, h2keysOnce, h2written, h2dirty, h2secret, h2bypass, h2since, h2revoked,
    h2shared, h2forced, h2shapeLab, h2devPending, h2devCache⟩ := h₂
  exact ⟨h1cells.trans h2cells, h1word.trans h2word, h1durable.trans h2durable, h1held.trans h2held,
    h1dom.trans h2dom, h1startDom.trans h2startDom, h1ended.trans h2ended, h1started.trans h2started,
    h1elapsed.trans h2elapsed, h1archElapsed.trans h2archElapsed, h1locks.trans h2locks, h1lockRank.trans h2lockRank,
    h1acquiredAt.trans h2acquiredAt, h1acquiredDom.trans h2acquiredDom, h1nextTicket.trans h2nextTicket,
    h1serving.trans h2serving, h1ticket.trans h2ticket, h1durRegion.trans h2durRegion,
    h1creator.trans h2creator, h1spawner.trans h2spawner, h1received.trans h2received,
    h1prompted.trans h2prompted, h1asked.trans h2asked,
    h1askedBy.trans h2askedBy, h1marked.trans h2marked, h1events.trans h2events,
    h1nonces.trans h2nonces, h1keysUsed.trans h2keysUsed, h1keysOnce.trans h2keysOnce,
    h1written.trans h2written, h1dirty.trans h2dirty, h1secret.trans h2secret,
    h1bypass.trans h2bypass, h1since.trans h2since, h1revoked.trans h2revoked,
    h1shared.trans h2shared, h1forced.trans h2forced, h1shapeLab.trans h2shapeLab,
    h1devPending.trans h2devPending, ⟨h1devCache.1.trans h2devCache.1, h1devCache.2.1.trans h2devCache.2.1, h1devCache.2.2.1.trans h2devCache.2.2.1, h1devCache.2.2.2.trans h2devCache.2.2.2⟩⟩

/-- A code state is core-equivalent to itself. -/
theorem csys_coreEquiv_refl (s : CSys) : coreEquivCSys s s :=
  ⟨state_coreEquiv_refl s.ref, rfl, rfl, List.Perm.refl _⟩

/-- Core equivalence of code states is symmetric. -/
theorem csys_coreEquiv_symm {a b : CSys} (h : coreEquivCSys a b) : coreEquivCSys b a :=
  ⟨state_coreEquiv_symm h.1, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Core equivalence of code states is transitive. -/
theorem csys_coreEquiv_trans {a b c : CSys} (h₁ : coreEquivCSys a b) (h₂ : coreEquivCSys b c) :
    coreEquivCSys a c :=
  ⟨state_coreEquiv_trans h₁.1 h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.trans h₂.2.2.2⟩

/-- The word component of a core equivalence. -/
theorem coreEquiv_word {a b : State} (h : coreEquivState a b) : a.word = b.word := h.2.1

/-- The durable-region component of a core equivalence. -/
theorem coreEquiv_durRegion {a b : State} (h : coreEquivState a b) : a.durRegion = b.durRegion := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h18

/-- The bypass component of a core equivalence. -/
theorem coreEquiv_bypass {a b : State} (h : coreEquivState a b) : a.bypass.Perm b.bypass := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h33

/-- The ended component of a core equivalence. -/
theorem coreEquiv_ended {a b : State} (h : coreEquivState a b) : a.ended = b.ended := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h7

/-- The started component of a core equivalence. -/
theorem coreEquiv_started {a b : State} (h : coreEquivState a b) : a.started = b.started := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h8

/-- The domain component of a core equivalence. -/
theorem coreEquiv_dom {a b : State} (h : coreEquivState a b) : a.dom = b.dom := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h5

/-- The renumbered index in `lb` holds the entry `la[i]` holds, when the lists are permutations. -/
theorem staleIdx_spec {la lb : List (Ctx × Loc × Nat × Bool)} (hperm : la.Perm lb) {i : Nat}
    {en : Ctx × Loc × Nat × Bool} (hi : la[i]? = some en) :
    lb[staleIdx la lb i]? = some en := by
  have hlb : en ∈ lb := hperm.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨i, hi⟩)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hlb
  have hex : ∃ j, lb[j]? = la[i]? := ⟨j, by rw [hi]; exact hj⟩
  simp only [staleIdx, dif_pos hex]
  have hchoose := Classical.choose_spec hex
  exact hchoose.trans hi

/-- `readsOthers` reads only the untimed label, the durable region and the control. -/
theorem readsOthers_untimed (code : Code) (u : CSys) (e : CEv) :
    readsOthers code u e = readsOthers code u (CEv.untimed e) := by
  cases e with
  | act c r v d cell w => cases r with
    | none => dsimp only [readsOthers, CEv.untimed, Step.untimed, Option.map_none]
    | some s => cases s <;> dsimp only [readsOthers, CEv.untimed, Step.untimed, Option.map_some]
  | env r => rfl
  | spec c pc n cell w sc ds => rfl
  | noise cell w => rfl
  | glitch c pc r v cap => rfl
  | glitchPc c pc r v cap npc => rfl
  | undSet c pc r v cap npc => rfl
  | restore snap => rfl
  | clockJump c d => rfl
  | undRegRead c r v => rfl
  | physObsCF c pc nxt => rfl

/-- `readsOthers` at the same label depends only on the durable region and the control. -/
theorem readsOthers_congr_state {code : Code} {u u' : CSys}
    (h1 : u.ref.durRegion = u'.ref.durRegion) (h2 : u.ctl = u'.ctl) (e : CEv) :
    readsOthers code u e = readsOthers code u' e := by
  cases e with
  | act c r v d cell w => cases r <;> simp only [readsOthers, State.inDurable, h1, h2]
  | env r => rfl
  | spec c pc n cell w sc ds => rfl
  | noise cell w => rfl
  | glitch c pc r v cap => rfl
  | glitchPc c pc r v cap npc => rfl
  | undSet c pc r v cap npc => rfl
  | restore snap => rfl
  | clockJump c d => rfl
  | undRegRead c r v => rfl
  | physObsCF c pc nxt => rfl

/-- Transported labels are read the same by `readsOthers`, from core-equivalent states. -/
theorem readsOthers_congr {code : Code} {a b : CSys} (h : coreEquivCSys a b) {e e' : CEv}
    (ht : transportCEv a.ref.bypass b.ref.bypass e e') :
    readsOthers code a e = readsOthers code b e' := by
  rcases ht with htu | ht2
  · rw [readsOthers_untimed code a e, readsOthers_untimed code b e', htu]
    exact readsOthers_congr_state (coreEquiv_durRegion h.1) h.2.1 _
  · obtain ⟨c, pc, n, cell, w, sc, sc', ds, rfl, rfl, -⟩ := ht2; rfl

/-- The actor of a transported label is the same from both states. -/
theorem implOf_actor_congr {code : Code} {decl : Decl} {hw : Hw} {a b : CSys} {e e' : CEv}
    {vb vb' : Bool} (ht : transportCEv a.ref.bypass b.ref.bypass e e') :
    (implOf code decl hw).actor b (some (CEv.untimed e', vb')) =
      (implOf code decl hw).actor a (some (CEv.untimed e, vb)) := by
  rcases ht with htu | ht2
  · cases e' <;> cases e <;> simp only [CEv.untimed, ↓reduceCtorEq] at htu <;>
      first
        | (injection htu with hc; simp only [Gabbro.Core.Goal.implOf, CEv.untimed] at ⊢; rw [← hc])
        | (simp only [Gabbro.Core.Goal.implOf, CEv.untimed] at ⊢)
  · obtain ⟨c, pc, n, cell, w, sc, sc', ds, rfl, rfl, -⟩ := ht2
    simp only [Gabbro.Core.Goal.implOf, CEv.untimed]

/-- The visibility of a transported label is the same from both states. -/
theorem implOf_visible_congr {code : Code} {decl : Decl} {hw : Hw} {a b : CSys} {e e' : CEv}
    {vb vb' : Bool} (ht : transportCEv a.ref.bypass b.ref.bypass e e') (hb : vb = vb') :
    (implOf code decl hw).visible (some (CEv.untimed e, vb)) =
      (implOf code decl hw).visible (some (CEv.untimed e', vb')) := by
  rcases ht with htu | ht2
  · rw [htu, hb]
  · obtain ⟨c, pc, n, cell, w, sc, sc', ds, rfl, rfl, -⟩ := ht2; rfl

/-- Transport of `untimed` labels: the timed-erased form of a transported pair is transported. -/
theorem transport_untimed {la lb : List (Ctx × Loc × Nat × Bool)} {e e' : CEv}
    (ht : transportCEv la lb e e') : transportCEv la lb (CEv.untimed e) (CEv.untimed e') := by
  rcases ht with htu | ht2
  · exact Or.inl (congrArg CEv.untimed htu)
  · obtain ⟨c, pc, n, cell, w, sc, sc', ds, rfl, rfl, rfl⟩ := ht2
    exact Or.inr ⟨c, pc, n, 0, 0, sc, sc.map (renumberChoice la lb), ds, rfl, rfl, rfl⟩

/-- The authority answer an effect cites depends only on the received answers. -/
theorem authMsg_received {a b : State} (h : a.received = b.received) (c : Ctx) (l : Ctl)
    (q : Option Reg) : authMsg a c l q = authMsg b c l q := by
  cases q <;> simp only [authMsg, newestReceived, ← h]

/-- Execution congruence between core-equivalent reference states: the same instruction executes
    (with the newest answers and the reads-from index those states give), untimed-equal, with the
    same visibility and never a tick step. -/
theorem exec_congr {hw hw' : Hw} (hiso : hw'.isolated = hw.isolated)
    (hpage : hw'.pageWords = hw.pageWords) (hhash : hw.hash = hw'.hash)
    (hmac : hw.mac = hw'.mac) (hkey : hw.keyOf = hw'.keyOf) (hzero : hw'.zeroesFresh = hw.zeroesFresh) {tl tl' : List (Ctx × Nat)}
    (hwall : hw.wall tl = hw'.wall tl') {a b : State}
    (h : coreEquivState a b) {c : Ctx} {l : Ctl} {d : Nat}
    {i : Instr} {r : Option Step} {l' : Ctl} (hexec : Exec hw a c l d tl i r l') :
    ∃ r', Exec hw' b c l d tl' i r' l' ∧ r'.map Step.untimed = r.map Step.untimed ∧
      visibleTo b r' = visibleTo a r ∧ (∀ v, r' = some (.clockRead c v) → r = some (.clockRead c v)) ∧
      (∀ cc dd _rd, r ≠ some (.tick cc dd _rd)) ∧ (∀ cc dd _rd, r' ≠ some (.tick cc dd _rd)) := by
  obtain ⟨hcells, hword, -, hheld, hdom, -, hended, hstarted, helapsed, harchElapsed, hlocks, -, -, -, -, hserving, hticket, hdurRegion, -, -, hreceived, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshared, -, hshapeLab, hdevPending, hdevCache⟩ := h
  have hcellLabel : ∀ cap : Cap, cellLabel a cap = cellLabel b cap := fun cap => by
    simp only [cellLabel, hcells]
  have hfresh : a.freshFree = b.freshFree := hdevCache.2.1
  cases hexec with
  | const r1 n1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.const (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 n1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | arith o1 r1 a1 b1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.arith (hw := hw') (s := b) (c := c) (l := l) (d := d) o1 r1 a1 b1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | jump t1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.jump (hw := hw') (s := b) (c := c) (l := l) (d := d) t1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | branchTaken r1 t1 h1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.branchTaken (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 t1 (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | branchNext r1 t1 h1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.branchNext (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 t1 (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | alloc k1 size1 label1 kind1 purpose1 layout1 exec1 base1 h0 h1 h2 h3 h4 h5 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.alloc (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 size1 label1 kind1 purpose1 layout1 exec1 base1 (by first | exact h0 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h0)) (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)) (by first | exact h2 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h2)) (by first | exact h3 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h3)) (by first | exact h4 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h4)) (by first | exact h5 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h5)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocFresh k1 size1 label1 kind1 purpose1 layout1 exec1 base1 content1 hz hkeeps h0 h1 h2 h3 h4 h5 hcontent =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocFresh (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 size1 label1 kind1 purpose1 layout1 exec1 base1 content1 (by rw [hzero]; exact hz) (by first | exact hkeeps | (simp only [State.keeps, ← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact hkeeps)) (by first | exact h0 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h0)) (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)) (by first | exact h2 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h2)) (by first | exact h3 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h3)) (by first | exact h4 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h4)) (by first | exact h5 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h5)) hcontent, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | free k1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.free (hw := hw') (s := b) (c := c) (l := l) (d := d) k1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | load r1 k1 off1 order1 ty1 width1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, State.wordLabel, hfresh, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.load (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 k1 off1 order1 ty1 width1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | store k1 off1 v1 order1 ty1 width1 auth1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.store (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 off1 v1 order1 ty1 width1 auth1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | swap r1 k1 off1 v1 order1 ty1 width1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, State.wordLabel, hfresh, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.swap (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 k1 off1 v1 order1 ty1 width1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | fence order1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.fence (hw := hw') (s := b) (c := c) (l := l) (d := d) order1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | send qid1 payload1 label1 channel1 released1 auth1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.send (hw := hw') (s := b) (c := c) (l := l) (d := d) qid1 payload1 label1 channel1 released1 auth1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | ask qid1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.ask (hw := hw') (s := b) (c := c) (l := l) (d := d) qid1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | take m1 qid1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.take (hw := hw') (s := b) (c := c) (l := l) (d := d) m1 qid1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | grant k1 dst1 auth1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.grant (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 dst1 auth1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | pick k1 i1 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.pick (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 i1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | quarantine k1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.quarantine (hw := hw') (s := b) (c := c) (l := l) (d := d) k1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | revoke k1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.revoke (hw := hw') (s := b) (c := c) (l := l) (d := d) k1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | erase k1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.erase (hw := hw') (s := b) (c := c) (l := l) (d := d) k1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | persist k1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.persist (hw := hw') (s := b) (c := c) (l := l) (d := d) k1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | protect k1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.protect (hw := hw') (s := b) (c := c) (l := l) (d := d) k1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | spawn st1 r1 dom1 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.spawn (hw := hw') (s := b) (c := c) (l := l) (d := d) st1 r1 dom1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | join r1 h1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.join (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | stop =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.stop (hw := hw') (s := b) (c := c) (l := l) (d := d), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | switchDomain dom1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.switchDomain (hw := hw') (s := b) (c := c) (l := l) (d := d) dom1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | clock r1 v1 h1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.clock (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 v1 (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage, ← hwall]; exact h1)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | hash r1 a1 b1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.hash (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 a1 b1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | crypto key1 nonce1 purpose1 algo1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.crypto (hw := hw') (s := b) (c := c) (l := l) (d := d) key1 nonce1 purpose1 algo1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | wrap key1 dest1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.wrap (hw := hw') (s := b) (c := c) (l := l) (d := d) key1 dest1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | lock lk1 rank1 h1 h2 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.lock (hw := hw') (s := b) (c := c) (l := l) (d := d) lk1 rank1 (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)) (by first | exact h2 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h2)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | lockWait lk1 rank1 h1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.lockWait (hw := hw') (s := b) (c := c) (l := l) (d := d) lk1 rank1 (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | unlock lk1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.unlock (hw := hw') (s := b) (c := c) (l := l) (d := d) lk1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | ctEq r1 a1 b1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, State.wordLabel, hfresh, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.ctEq (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 a1 b1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | mark p1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.mark (hw := hw') (s := b) (c := c) (l := l) (d := d) p1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | require p1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.require (hw := hw') (s := b) (c := c) (l := l) (d := d) p1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | assert r1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.assert (hw := hw') (s := b) (c := c) (l := l) (d := d) r1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | msgPayload r1 m1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.msgPayload (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 m1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | share k1 dst1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.share (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 dst1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | msgPresent r1 m1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.msgPresent (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 m1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | mac r1 key1 data1 purpose1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.mac (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 key1 data1 purpose1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | flushTiming =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.flushTiming (hw := hw') (s := b) (c := c) (l := l) (d := d), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | preempt r1 h1 =>
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.preempt (hw := hw') (s := b) (c := c) (l := l) (d := d) r1 (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | spawnFail st1 r1 dom1 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.spawnFail (hw := hw') (s := b) (c := c) (l := l) (d := d) st1 r1 dom1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocFail k1 size1 label1 kind1 purpose1 layout1 exec1 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocFail (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 size1 label1 kind1 purpose1 layout1 exec1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived, hdom], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocS k1 st1 size1 label1 kind1 purpose1 layout1 exec1 base1 h0 h1 h2 h3 h4 h5 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocS (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 st1 size1 label1 kind1 purpose1 layout1 exec1 base1 (by first | exact h0 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h0)) (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)) (by first | exact h2 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h2)) (by first | exact h3 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h3)) (by first | exact h4 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h4)) (by first | exact h5 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h5)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocSFresh k1 st1 size1 label1 kind1 purpose1 layout1 exec1 base1 content1 hz hkeeps h0 h1 h2 h3 h4 h5 hcontent =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocSFresh (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 st1 size1 label1 kind1 purpose1 layout1 exec1 base1 content1 (by rw [hzero]; exact hz) (by first | exact hkeeps | (simp only [State.keeps, ← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact hkeeps)) (by first | exact h0 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h0)) (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)) (by first | exact h2 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h2)) (by first | exact h3 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h3)) (by first | exact h4 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h4)) (by first | exact h5 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h5)) hcontent, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocSFail k1 st1 size1 label1 kind1 purpose1 layout1 exec1 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocSFail (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 st1 size1 label1 kind1 purpose1 layout1 exec1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived, hdom], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocP k1 st1 pages1 label1 purpose1 base1 h0 h1 h2 h3 h4 h5 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocP (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 st1 pages1 label1 purpose1 base1 (by first | exact h0 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h0)) (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)) (by first | exact h2 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h2)) (by first | exact h3 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h3)) (by first | exact h4 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h4)) (by first | exact h5 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h5)), by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, hpage, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion, hpage], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocPFresh k1 st1 pages1 label1 purpose1 base1 content1 hz hkeeps h0 h1 h2 h3 h4 h5 hcontent =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocPFresh (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 st1 pages1 label1 purpose1 base1 content1 (by rw [hzero]; exact hz) (by first | exact hkeeps | (simp only [State.keeps, ← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact hkeeps)) (by first | exact h0 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h0)) (by first | exact h1 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h1)) (by first | exact h2 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h2)) (by first | exact h3 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h3)) (by first | exact h4 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h4)) (by first | exact h5 | (simp only [← hcells, ← hword, ← hdevPending, ← hheld, ← hdom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hserving, ← hticket, ← hdurRegion, ← hreceived, newestReceived, hiso, hpage]; exact h5)) hcontent, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, hpage, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion, hpage], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩
  | allocPFail k1 st1 pages1 label1 purpose1 =>
      rw [hshapeLab]
      try simp only [hcells, hword, hreceived, hheld, hcellLabel, newestReceived, hhash, hmac, hkey]
      exact ⟨_, Exec.allocPFail (hw := hw') (s := b) (c := c) (l := l) (d := d) k1 st1 pages1 label1 purpose1, by first | rfl | simp only [Step.untimed, Option.map_some, Option.map_none, hpage, ← hword, ← hdevPending, ← hreceived, newestReceived, authMsg_received hreceived, hdom], by first | rfl | simp only [visibleTo, hshared.contains_eq, State.inDurable, hdurRegion, hpage], fun v hv => by first | exact hv | simp only [Option.some.injEq, ↓reduceCtorEq] at hv, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h, fun cc dd _rd h => by simp only [Option.some.injEq, ↓reduceCtorEq] at h⟩

end Gabbro.Core.IdealRun
