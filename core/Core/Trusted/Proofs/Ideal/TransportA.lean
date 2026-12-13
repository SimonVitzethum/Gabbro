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
theorem state_coreEquiv_refl (s : State) : s.coreEquiv s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | rfl | exact List.Perm.refl _

/-- Core equivalence of reference states is symmetric. -/
theorem state_coreEquiv_symm {a b : State} (h : a.coreEquiv b) : b.coreEquiv a := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hanswered, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced⟩ := h
  exact ⟨hcells.symm, hword.symm, hdurable.symm, hheld.symm, hdom.symm, hstartDom.symm, hended.symm,
    hstarted.symm, helapsed.symm, hlocks.symm, hlockRank.symm, hacquiredAt.symm, hacquiredDom.symm,
    hnextTicket.symm, hserving.symm, hticket.symm, hdurRegion.symm, hcreator.symm, hspawner.symm,
    hreceived.symm, hanswered.symm, hprompted.symm, hasked.symm, haskedBy.symm, hmarked.symm,
    hevents.symm, hnonces.symm, hkeysUsed.symm, hkeysOnce.symm, hwritten.symm, hdirty.symm,
    hsecret.symm, hbypass.symm, hsince.symm, hrevoked.symm, hshared.symm, hforced.symm⟩

/-- Core equivalence of reference states is transitive. -/
theorem state_coreEquiv_trans {a b c : State} (h₁ : a.coreEquiv b) (h₂ : b.coreEquiv c) :
    a.coreEquiv c := by
  obtain ⟨h1cells, h1word, h1durable, h1held, h1dom, h1startDom, h1ended, h1started, h1elapsed,
    h1locks, h1lockRank, h1acquiredAt, h1acquiredDom, h1nextTicket, h1serving, h1ticket, h1durRegion,
    h1creator, h1spawner, h1received, h1answered, h1prompted, h1asked, h1askedBy, h1marked, h1events,
    h1nonces, h1keysUsed, h1keysOnce, h1written, h1dirty, h1secret, h1bypass, h1since, h1revoked,
    h1shared, h1forced⟩ := h₁
  obtain ⟨h2cells, h2word, h2durable, h2held, h2dom, h2startDom, h2ended, h2started, h2elapsed,
    h2locks, h2lockRank, h2acquiredAt, h2acquiredDom, h2nextTicket, h2serving, h2ticket, h2durRegion,
    h2creator, h2spawner, h2received, h2answered, h2prompted, h2asked, h2askedBy, h2marked, h2events,
    h2nonces, h2keysUsed, h2keysOnce, h2written, h2dirty, h2secret, h2bypass, h2since, h2revoked,
    h2shared, h2forced⟩ := h₂
  exact ⟨h1cells.trans h2cells, h1word.trans h2word, h1durable.trans h2durable, h1held.trans h2held,
    h1dom.trans h2dom, h1startDom.trans h2startDom, h1ended.trans h2ended, h1started.trans h2started,
    h1elapsed.trans h2elapsed, h1locks.trans h2locks, h1lockRank.trans h2lockRank,
    h1acquiredAt.trans h2acquiredAt, h1acquiredDom.trans h2acquiredDom, h1nextTicket.trans h2nextTicket,
    h1serving.trans h2serving, h1ticket.trans h2ticket, h1durRegion.trans h2durRegion,
    h1creator.trans h2creator, h1spawner.trans h2spawner, h1received.trans h2received,
    h1answered.trans h2answered, h1prompted.trans h2prompted, h1asked.trans h2asked,
    h1askedBy.trans h2askedBy, h1marked.trans h2marked, h1events.trans h2events,
    h1nonces.trans h2nonces, h1keysUsed.trans h2keysUsed, h1keysOnce.trans h2keysOnce,
    h1written.trans h2written, h1dirty.trans h2dirty, h1secret.trans h2secret,
    h1bypass.trans h2bypass, h1since.trans h2since, h1revoked.trans h2revoked,
    h1shared.trans h2shared, h1forced.trans h2forced⟩

/-- A code state is core-equivalent to itself. -/
theorem csys_coreEquiv_refl (s : CSys) : s.coreEquiv s :=
  ⟨state_coreEquiv_refl s.ref, rfl, rfl, List.Perm.refl _⟩

/-- Core equivalence of code states is symmetric. -/
theorem csys_coreEquiv_symm {a b : CSys} (h : a.coreEquiv b) : b.coreEquiv a :=
  ⟨state_coreEquiv_symm h.1, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Core equivalence of code states is transitive. -/
theorem csys_coreEquiv_trans {a b c : CSys} (h₁ : a.coreEquiv b) (h₂ : b.coreEquiv c) :
    a.coreEquiv c :=
  ⟨state_coreEquiv_trans h₁.1 h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.trans h₂.2.2⟩

/-- The word component of a core equivalence. -/
theorem coreEquiv_word {a b : State} (h : a.coreEquiv b) : a.word = b.word := h.2.1

/-- The durable-region component of a core equivalence. -/
theorem coreEquiv_durRegion {a b : State} (h : a.coreEquiv b) : a.durRegion = b.durRegion := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h17

/-- The bypass component of a core equivalence. -/
theorem coreEquiv_bypass {a b : State} (h : a.coreEquiv b) : a.bypass.Perm b.bypass := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h33

/-- The ended component of a core equivalence. -/
theorem coreEquiv_ended {a b : State} (h : a.coreEquiv b) : a.ended = b.ended := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h7

/-- The started component of a core equivalence. -/
theorem coreEquiv_started {a b : State} (h : a.coreEquiv b) : a.started = b.started := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h8

/-- The domain component of a core equivalence. -/
theorem coreEquiv_dom {a b : State} (h : a.coreEquiv b) : a.dom = b.dom := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩ := h
  exact h5

/-- The renumbered index in `lb` holds the entry `la[i]` holds, when the lists are permutations. -/
theorem staleIdx_spec {la lb : List (Ctx × Loc × Nat × Bool)} (hperm : la.Perm lb) {i : Nat}
    {en : Ctx × Loc × Nat × Bool} (hi : la[i]? = some en) :
    lb[staleIdx la lb i]? = some en := by
  have hlb : en ∈ lb := hperm.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨i, hi⟩)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hlb
  have hex : ∃ j, lb[j]? = some en := ⟨j, hj⟩
  simp only [staleIdx, hi, dif_pos hex]
  exact Classical.choose_spec hex

/-- `readsOthers` reads only the untimed label, the durable region and the control. -/
theorem readsOthers_untimed (code : Code) (u : CSys) (e : CEv) :
    readsOthers code u e = readsOthers code u e.untimed := by
  cases e with
  | act c r v d cell w => cases r <;> rfl
  | env r => rfl
  | spec c pc n cell w sc => rfl
  | noise cell w => rfl
  | glitch c pc r v cap => rfl

/-- `readsOthers` at the same label depends only on the durable region and the control. -/
theorem readsOthers_congr_state {code : Code} {u u' : CSys}
    (h1 : u.ref.durRegion = u'.ref.durRegion) (h2 : u.ctl = u'.ctl) (e : CEv) :
    readsOthers code u e = readsOthers code u' e := by
  cases e with
  | act c r v d cell w => cases r <;> simp only [readsOthers, State.inDurable, h1, h2]
  | env r => rfl
  | spec c pc n cell w sc => rfl
  | noise cell w => rfl
  | glitch c pc r v cap => rfl

/-- Transported labels are read the same by `readsOthers`, from core-equivalent states. -/
theorem readsOthers_congr {code : Code} {a b : CSys} (h : a.coreEquiv b) {e e' : CEv}
    (ht : e.transport a.ref.bypass b.ref.bypass e') :
    readsOthers code a e = readsOthers code b e' := by
  rcases ht with htu | ht2
  · rw [readsOthers_untimed code a e, readsOthers_untimed code b e', htu]
    exact readsOthers_congr_state (coreEquiv_durRegion h.1) h.2.1 _
  · obtain ⟨c, pc, n, cell, w, sc, sc', rfl, rfl, -⟩ := ht2; rfl

/-- The actor of a transported label is the same from both states. -/
theorem implOf_actor_congr {code : Code} {decl : Decl} {hw : Hw} {a b : CSys} {e e' : CEv}
    {vb vb' : Bool} (ht : e.transport a.ref.bypass b.ref.bypass e') :
    (implOf code decl hw).actor b (some (e'.untimed, vb')) =
      (implOf code decl hw).actor a (some (e.untimed, vb)) := by
  show (match e'.untimed with
      | .act c r v d cell w => some c | .env r => none | .spec c pc n cell w sc => none
      | .noise cell w => none | .glitch c pc r v cap => none) =
    (match e.untimed with
      | .act c r v d cell w => some c | .env r => none | .spec c pc n cell w sc => none
      | .noise cell w => none | .glitch c pc r v cap => none)
  rcases ht with htu | ht2
  · rw [htu]
  · obtain ⟨c, pc, n, cell, w, sc, sc', rfl, rfl, -⟩ := ht2; rfl

/-- The visibility of a transported label is the same from both states. -/
theorem implOf_visible_congr {code : Code} {decl : Decl} {hw : Hw} {a b : CSys} {e e' : CEv}
    {vb vb' : Bool} (ht : e.transport a.ref.bypass b.ref.bypass e') (hb : vb = vb') :
    (implOf code decl hw).visible (some (e.untimed, vb)) =
      (implOf code decl hw).visible (some (e'.untimed, vb')) := by
  show (match e.untimed, vb with
      | .act c (some (.preempt x y)) v d cell w, b0 => true
      | .act c r v d cell w, b0 => v || b0
      | .env (.fault l v), b0 => false
      | .env r, b0 => true
      | .spec c pc n cell w sc, b0 => false
      | .noise cell w, b0 => true
      | .glitch c pc r v cap, b0 => false) =
    (match e'.untimed, vb' with
      | .act c (some (.preempt x y)) v d cell w, b0 => true
      | .act c r v d cell w, b0 => v || b0
      | .env (.fault l v), b0 => false
      | .env r, b0 => true
      | .spec c pc n cell w sc, b0 => false
      | .noise cell w, b0 => true
      | .glitch c pc r v cap, b0 => false)
  rcases ht with htu | ht2
  · rw [htu, hb]
  · obtain ⟨c, pc, n, cell, w, sc, sc', rfl, rfl, -⟩ := ht2; rfl

/-- Transport of `untimed` labels: the timed-erased form of a transported pair is transported. -/
theorem transport_untimed {la lb : List (Ctx × Loc × Nat × Bool)} {e e' : CEv}
    (ht : e.transport la lb e') : e.untimed.transport la lb e'.untimed := by
  rcases ht with htu | ht2
  · exact Or.inl (congrArg CEv.untimed htu)
  · obtain ⟨c, pc, n, cell, w, sc, sc', rfl, rfl, rfl⟩ := ht2
    exact Or.inr ⟨c, pc, n, 0, 0, sc, sc', rfl, rfl, rfl⟩

/-- Execution congruence between core-equivalent reference states: the same instruction executes
    (with the newest answers and the reads-from index those states give), untimed-equal, with the
    same visibility and never a tick step. -/
theorem exec_congr {hw : Hw} {a b : State} (h : a.coreEquiv b) {c : Ctx} {l : Ctl} {d : Nat}
    {i : Instr} {r : Option Step} {l' : Ctl} (hexec : Exec hw a c l d i r l') :
    ∃ r', Exec hw b c l d i r' l' ∧ r'.map Step.untimed = r.map Step.untimed ∧
      visibleTo b r' = visibleTo a r ∧ (∀ v, r' = some (.clockRead c v) → r = some (.clockRead c v)) ∧
      (∀ cc dd, r ≠ some (.tick cc dd)) ∧ (∀ cc dd, r' ≠ some (.tick cc dd)) := by
  obtain ⟨hcells, hword, -, hheld, hdom, -, hended, -, helapsed, -, -, -, -, -, hserving, hticket,
    hdurRegion, -, -, hreceived, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshared, -⟩ := h
  cases hexec <;> refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (simp only [hcells, hreceived, hheld]; constructor <;>
          simp only [← hcells, ← hword, ← hheld, ← hdom, ← hended, ← helapsed, ← hserving,
            ← hticket, ← hdurRegion, ← hreceived, newestReceived] <;> assumption)
      | simp only [Step.untimed, Option.map_some, Option.map_none, ← hword, ← hreceived, newestReceived]
      | simp only [visibleTo, hshared.contains_eq]
      | (intro v hv; exact hv)
      | (intro v hv; nomatch hv)
      | (intro cc dd hcon; simp only [Option.some.injEq, ↓reduceCtorEq] at hcon)

end Gabbro.Core.IdealRun
