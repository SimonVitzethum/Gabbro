module

public import Core.Lang.M0a.Proofs.Image.Forward.Events

/-
  Two runs of machine A with the same events: they differ only in what a crash left in registers the text did not write
  since (`Twin`), and no instruction reads those. So where one run looks for an answer the other does, for the same.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Two controls agree but for the number registers `D` and the handle registers `K`. -/
structure Agrees (D K : Reg → Prop) (m n : Ctl) : Prop where
  pc : n.pc = m.pc
  msg : n.msg = m.msg
  reg : ∀ r, ¬ D r → n.reg r = m.reg r
  cap : ∀ k, ¬ K k → n.cap k = m.cap k

variable {D K : Reg → Prop} {m n m' n' : Ctl} {code : Code} {decl : Decl} {hw : Hw} {i : Instr}

theorem kept_of {D : Reg → Prop} {r : Reg} (h : ¬ (D r ∧ r ∉ ([] : List Reg))) : ¬ D r :=
  fun hd => h ⟨hd, List.not_mem_nil⟩

theorem Agrees.next (h : Agrees D K m n) :
    Agrees (fun r => D r ∧ r ∉ ([] : List Reg)) (fun k => K k ∧ k ∉ ([] : List Reg)) m.next n.next :=
  ⟨congrArg (· + 1) h.pc, h.msg, fun r hr => h.reg r (kept_of hr), fun k hk => h.cap k (kept_of hk)⟩

theorem Agrees.set (h : Agrees D K m n) {r x y lb lb' : Nat} (hx : y = x) :
    Agrees (fun s => D s ∧ s ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg)) (m.set r x lb).next (n.set r y lb').next := by
  subst hx
  refine ⟨congrArg (· + 1) h.pc, h.msg, fun s hs => ?_, fun k hk => h.cap k (kept_of hk)⟩
  show upd n.reg r _ s = upd m.reg r _ s
  rw [upd, upd]
  split
  · rfl
  · next hn => exact h.reg s fun hd => hs ⟨hd, fun hm => hn (List.mem_singleton.mp hm)⟩

/-- An instruction that reads only registers on which the controls agree leaves them so, if its reference step is the
    same. Only who starts to wait for a lock stays where it is. -/
theorem exec_twin {s : State} {d d' : Nat} {tl tl' : List (Ctx × Nat)} {x x' : Option Step} {me : Ctx}
    (hz : hw.zeroesFresh = true)
    (hf : TeamForm i) (hr : ∀ r ∈ i.flow.2.1, ¬ D r) (h : Exec hw s me (m.atJoin code) d tl i x n)
    (h' : Exec hw s me (m'.atJoin code) d' tl' i x' n') (hx : x' = x) (ha : Agrees D K m m') :
    Agrees (fun r => D r ∧ r ∉ i.flow.1) (fun k => K k ∧ k ∉ i.flow.2.2.1) n n' ∧
      (n.pc ∈ i.succs m.pc ∨ n.pc = m.pc + 1) ∨ Agrees D K n n' ∧ n.pc = m.pc := by
  have hj : Agrees D K (m.atJoin code) (m'.atJoin code) := ⟨ha.pc, ha.msg, ha.reg, ha.cap⟩
  have pcs : ∀ {P Q : Prop} {q : Nat}, P → q = m.pc + 1 → P ∧ (q ∈ i.succs m.pc ∨ q = m.pc + 1) ∨ Q :=
    fun h h' => .inl ⟨h, .inr h'⟩
  have num : ∀ {st v lb lb' : Nat}, Agrees (fun r => D r ∧ r ∉ [st]) (fun k => K k ∧ k ∉ ([] : List Reg))
      ((m.atJoin code).set st v lb).next ((m'.atJoin code).set st v lb').next := fun {_ _ _ _} => hj.set rfl
  cases h with
  | const => cases h'; exact pcs (hj.set rfl) rfl
  | arith o r a b =>
    cases h'
    exact pcs (hj.set (by rw [hj.reg a (hr a (.head _)), hj.reg b (hr b (.tail _ (.head _)))])) rfl
  | jump q =>
    cases h'
    exact .inl ⟨⟨rfl, hj.msg, fun r hr => hj.reg r (kept_of hr), fun k hk => hj.cap k (kept_of hk)⟩, .inl (.head _)⟩
  | branchTaken r q h1 =>
    have he := hj.reg r (hr r (.head _))
    cases h' with
    | branchTaken =>
      exact .inl ⟨⟨rfl, hj.msg, fun r hr => hj.reg r (kept_of hr), fun k hk => hj.cap k (kept_of hk)⟩, .inl (.head _)⟩
    | branchNext _ _ h2 => exact absurd (he.symm.trans h2) h1
  | branchNext r q h1 =>
    have he := hj.reg r (hr r (.head _))
    cases h' with
    | branchTaken _ _ h2 => exact absurd (he.trans h1) h2
    | branchNext =>
      exact .inl ⟨⟨congrArg (· + 1) hj.pc, hj.msg, fun r hr => hj.reg r (kept_of hr),
        fun k hk => hj.cap k (kept_of hk)⟩,
        .inr rfl⟩
  | load r k off =>
    obtain ⟨-, -, rfl⟩ := hf
    cases h'
    injection hx with hx
    injection hx with _ _ hx
    injection hx with _ _ _ _ hx
    exact pcs (hj.set (Bytes.keep_eq_get (p := {}) hx)) rfl
  | store => cases h'; exact pcs hj.next rfl
  | free => cases h'; exact pcs hj.next rfl
  | send => cases h'; exact pcs hj.next rfl
  | ask => cases h'; exact pcs hj.next rfl
  | assert => cases h'; exact pcs hj.next rfl
  | take g q =>
    cases h'
    refine pcs ⟨congrArg (· + 1) hj.pc, ?_, fun r hr => hj.reg r (kept_of hr), fun k hk => hj.cap k (kept_of hk)⟩ rfl
    show upd (m'.atJoin code).msg g (shownAnswer s me ((m'.atJoin code).reg q)) = _
    rw [hj.msg, hj.reg q (hr q (.head _))]
  | msgPayload r g => cases h'; exact pcs (hj.set (by rw [hj.msg])) rfl
  | msgPresent r g => cases h'; exact pcs (hj.set (by rw [hj.msg])) rfl
  | stop => cases h'; exact pcs ⟨congrArg (· + 1) hj.pc, rfl, fun _ _ => rfl, fun _ _ => rfl⟩ rfl
  | allocS g st w lb kd pu ly ex base =>
    cases h' with
    | allocS _ _ _ _ _ _ _ _ base' =>
      injection hx with hx
      injection hx with _ hx
      subst hx
      refine pcs ⟨congrArg (· + 1) hj.pc, hj.msg, fun r hr => ?_, fun k hk => ?_⟩ rfl
      · show upd _ st _ r = upd _ st _ r
        rw [upd, upd]
        split
        · rfl
        · next hn => exact hj.reg r fun hd => hr ⟨hd, fun hm => hn (List.mem_singleton.mp hm)⟩
      · show upd _ g _ k = upd _ g _ k
        rw [upd, upd]
        split
        · rfl
        · next hn => exact hj.cap k fun hd => hk ⟨hd, fun hm => hn (List.mem_singleton.mp hm)⟩
    | allocSFail => cases hx
    | allocSFresh => cases hx
  | allocSFail g st w =>
    cases h' with
    | allocS => cases hx
    | allocSFresh => cases hx
    | allocSFail =>
      refine pcs ⟨congrArg (· + 1) hj.pc, hj.msg, fun r hr => ?_, fun k hk => ?_⟩ rfl
      · show upd _ st _ r = upd _ st _ r
        rw [upd, upd]
        split
        · rfl
        · next hn => exact hj.reg r fun hd => hr ⟨hd, fun hm => hn (List.mem_singleton.mp hm)⟩
      · show upd _ g _ k = upd _ g _ k
        rw [upd, upd]
        split
        · rfl
        · next hn => exact hj.cap k fun hd => hk ⟨hd, fun hm => hn (List.mem_singleton.mp hm)⟩
  | allocSFresh _ _ _ _ _ _ _ _ _ _ h1 =>
    rw [hz] at h1
    cases h1
  | lock =>
    cases h' with
    | lock => exact pcs hj.next rfl
    | lockWait => cases hx
  | lockWait =>
    cases h' with
    | lock => cases hx
    | lockWait => exact .inr ⟨hj, rfl⟩
  | spawn =>
    cases h' with
    | spawn => exact pcs num rfl
    | spawnFail => cases hx
  | spawnFail =>
    cases h' with
    | spawn => cases hx
    | spawnFail => exact pcs num rfl
  | unlock | join | mark | require | share | grant => cases h'; exact pcs hj.next rfl
  | pick g q =>
    cases h'
    refine pcs ⟨congrArg (· + 1) hj.pc, hj.msg, fun r hr => hj.reg r (kept_of hr), fun k hk => ?_⟩ rfl
    show upd _ g _ k = upd _ g _ k
    rw [upd, upd, hj.reg q (hr q (.head _))]
    split
    · rfl
    · next hn => exact hj.cap k fun hd => hk ⟨hd, fun hm => hn (List.mem_singleton.mp hm)⟩
  | _ => exact hf.elim

/-- Two states that differ only in registers nobody wrote since the last start. -/
structure Twin (code : Code) (u v : CSys) : Prop where
  ref : v.ref = u.ref
  regs : ∃ D K, code.Unwritten D K (u.ctl 0).pc ∧ Agrees D K (u.ctl 0) (v.ctl 0)

variable {u v u' v' : CSys} {e : Option CEv}

theorem crash_step (h : CStep code decl hw u (some (.env .crash)) v) :
    v.ref = Step.apply u.ref .crash ∧ RestartCtlOk code v.ctl := by
  cases h with
  | env _ h2 => exact ⟨rfl, h2.1 (.inl rfl)⟩

theorem warm_step (hc : Calm decl hw) (h : CStep code decl hw u (some (.env .crashWarm)) v) : False := by
  cases h with
  | env h1 _ => exact absurd (h1.2.symm.trans hc.reset) nofun

/-- The registers of a start. -/
theorem begins_ctl {c : Ctl} (h : AdmissibleCtlOne code 0 c ∨ c = Ctl.init code 0) :
    c.pc = code.entry 0 ∧ c.msg = fun _ => none := by
  rcases h with h | rfl
  · exact ⟨h.1, funext fun r => (h.2.1 r).2.2.2.2.1⟩
  · exact ⟨rfl, rfl⟩

theorem twin_start (h : AdmissibleCtlOne code 0 (u.ctl 0) ∨ u.ctl 0 = Ctl.init code 0)
    (h' : AdmissibleCtlOne code 0 (v.ctl 0) ∨ v.ctl 0 = Ctl.init code 0) (hr : v.ref = u.ref) : Twin code u v := by
  obtain ⟨h1, h2⟩ := begins_ctl h
  obtain ⟨h3, h4⟩ := begins_ctl h'
  exact ⟨hr, _, _, by rw [h1]; exact .entry 0, h3.trans h1.symm, h4.trans h2.symm, fun _ h => absurd trivial h,
    fun _ h => absurd trivial h⟩

/-- The same event keeps them so. -/
theorem Twin.step (hc : Calm decl hw) (hf : ∀ pc i, code.instr pc = some i → InstrForm i) (hw' : code.WritesFirst)
    (h : Twin code u u') (hu : World decl hw.pageWords u.ref) (hs : CStep code decl hw u e v)
    (hs' : CStep code decl hw u' e v') : Twin code v v' := by
  obtain ⟨hr, D, K, hun, ha⟩ := h
  by_cases hn : Crash e
  · rcases hn with rfl | rfl
    · obtain ⟨h1, h2⟩ := crash_step hs
      obtain ⟨h3, h4⟩ := crash_step hs'
      exact twin_start (h2 0) (h4 0) (by rw [h1, h3, hr])
    · exact (warm_step hc hs).elim
  have hu' : World decl hw.pageWords u'.ref := by rw [hr]; exact hu
  have still : ∀ {f : State → State}, v.ref = f u.ref → v'.ref = f u'.ref → v.ctl 0 = u.ctl 0 → v'.ctl 0 = u'.ctl 0 →
      Twin code v v' := fun h1 h2 h3 h4 => ⟨by rw [h1, h2, hr], D, K, by rw [h3]; exact hun, by rw [h3, h4]; exact ha⟩
  rcases event_cases hc hu hs hn with h1 | ⟨m, h1⟩ | ⟨i, x, h1⟩
  · rcases event_cases hc hu' hs' hn with h2 | ⟨m, h2⟩ | ⟨i, x, h2⟩
    · exact still h1.ref h2.ref h1.ctl h2.ctl
    · exact still h1.ref h2.ref h1.ctl h2.ctl
    · obtain ⟨b, d, cell, w, rd, h3⟩ := h2.event
      exact absurd h3 (h1.idle _ _ _ _ _ _)
  · rcases event_cases hc hu' hs' hn with h2 | ⟨m, h2⟩ | ⟨i, x, h2⟩
    · exact still h1.ref h2.ref h1.ctl h2.ctl
    · exact still h1.ref h2.ref h1.ctl h2.ctl
    · obtain ⟨b, d, cell, w, rd, h3⟩ := h2.event
      cases h1.event.symm.trans h3
  · obtain ⟨d, tl, rd, g1, g2, b, cell, w, g3⟩ := h1.acts
    rcases event_cases hc hu' hs' hn with h2 | ⟨m, h2⟩ | ⟨i', x', h2⟩
    · exact absurd g3 (h2.idle _ _ _ _ _ _)
    · cases h2.event.symm.trans g3
    · obtain ⟨d', tl', rd', k1, k2, b', cell', w', k3⟩ := h2.acts
      cases k3.symm.trans g3
      have hi : i' = i := by
        have := h2.instr
        rw [ha.pc, h1.instr] at this
        exact (Option.some.inj this).symm
      subst hi
      rw [hr] at k1
      rcases exec_twin hc.zeroes (hf _ _ h1.instr).crew.team (hw' _ _ _ _ hun h1.instr).1 g1 k1 rfl ha
          with ⟨j1, j2⟩ | ⟨j1, j2⟩
      · exact ⟨by rw [k2, g2, hr], _, _, .next hun h1.instr j2, j1⟩
      · exact ⟨by rw [k2, g2, hr], D, K, by rw [j2]; exact hun, j1⟩

/-- The last event of a run. -/
theorem reaches_snoc {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v : Sys} {e : Option Ev} :
    ∀ {es : List (Option Ev)}, ReachesBy step u (es ++ [e]) v → ∃ w, ReachesBy step u es w ∧ step w e v := by
  intro es
  induction es generalizing u with
  | nil =>
    intro h
    cases h with
    | cons _ h1 h2 =>
      cases h2
      exact ⟨u, .refl u, h1⟩
  | cons e' es ih =>
    intro h
    cases h with
    | cons _ h1 h2 =>
      obtain ⟨w, h3, h4⟩ := ih h2
      exact ⟨w, .cons _ h1 h3, h4⟩

/-- Every event keeps the world. -/
theorem world_step (hc : Calm decl hw) (hf : ∀ pc i, code.instr pc = some i → InstrForm i)
    (hu : World decl hw.pageWords u.ref) (hs : CStep code decl hw u e v)
    (hw' : ∀ i x, Did code hw u i x e v → World decl hw.pageWords v.ref) : World decl hw.pageWords v.ref := by
  by_cases hn : Crash e
  · rcases hn with rfl | rfl
    · obtain ⟨h1, h2⟩ := crash_step hs
      rw [h1]
      exact (Begins.crash (code := code) (ctl := v.ctl) hu h2).world
    · exact (warm_step hc hs).elim
  rcases event_cases hc hu hs hn with h1 | ⟨m, h1⟩ | ⟨i, x, h1⟩
  · exact h1.near.world
  · exact h1.near.world
  · exact hw' i x h1

end Gabbro.Core.Lang.M0a.OnS.Forward
