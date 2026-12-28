module

public import Core.Lang.M0a.Proofs.Crew.Alive
public import Core.Lang.M0a.Proofs.Live.Crew.Sinks
public import Core.Trusted.Runs.Fair

/-
  In every state of a run of a program of several contexts in which one has not ended, some context can go on: who waits
  for the end of a context holds no lock, a context waits only for one that started below it, and who holds a lock waits
  only for a lock of a higher rank. A free lock is taken by the one whose turn it is.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v w : CSys} {c d : Ctx}

/-- A context that runs and whose next instruction does not wait: no wait for one that has not ended, nor for a lock
    whose ticket it has already drawn, unless the lock is free and it is its turn. -/
structure Able (code : Code) (u : CSys) (c : Ctx) : Prop where
  started : u.ref.started c = true
  ended : u.ref.ended c = false
  can : ∃ i, code.instr (u.ctl c).pc = some i ∧ TeamForm i ∧
    (∀ r, i = .join r → u.ref.ended ((u.ctl c).reg r) = true) ∧
    ∀ l n, i = .lock l n → u.ref.ticket c l = none ∨
      u.ref.locks l = none ∧ u.ref.ticket c l = some (u.ref.serving l)

/-- An instruction can be executed, but a wait. -/
theorem exec_can (hpool : hw.pool = none) {s : State} {l : Ctl} {n : Nat} {tl : List (Ctx × Nat)} {i : Instr} (hi :
    TeamForm i)
    (hj : ∀ r, i = .join r → s.ended (l.reg r) = true)
    (hl : ∀ k m, i = .lock k m → s.ticket c k = none ∨ s.locks k = none ∧ s.ticket c k = some (s.serving k)) :
    ∃ r m, Exec hw s c l n tl i r m := by
  cases i with
  | const => exact ⟨_, _, .const _ _⟩
  | arith => exact ⟨_, _, .arith _ _ _ _⟩
  | jump => exact ⟨_, _, .jump _⟩
  | branch r t =>
    by_cases h : l.reg r = 0
    · exact ⟨_, _, .branchNext _ _ h⟩
    · exact ⟨_, _, .branchTaken _ _ h⟩
  | free => exact ⟨_, _, .free _⟩
  | ask => exact ⟨_, _, .ask _⟩
  | take => exact ⟨_, _, .take _ _⟩
  | msgPresent => exact ⟨_, _, .msgPresent _ _⟩
  | msgPayload => exact ⟨_, _, .msgPayload _ _⟩
  | assert => exact ⟨_, _, .assert _⟩
  | stop => exact ⟨_, _, .stop⟩
  | load => exact ⟨_, _, .load _ _ _ _ _ _⟩
  | store => exact ⟨_, _, .store _ _ _ _ _ _ _⟩
  | allocS => exact ⟨_, _, .allocSFail _ _ _ _ _ _ _ _ (Hw.refuses_none hpool)⟩
  | send => exact ⟨_, _, .send _ _ _ _ _ _⟩
  | spawn => exact ⟨_, _, .spawnFail _ _ _⟩
  | join r => exact ⟨_, _, .join _ (hj r rfl)⟩
  | mark => exact ⟨_, _, .mark _⟩
  | require => exact ⟨_, _, .require _⟩
  | lock k m =>
    rcases hl k m rfl with h | ⟨h1, h2⟩
    · exact ⟨_, _, .lockWait _ _ h⟩
    · exact ⟨_, _, .lock _ _ h1 h2⟩
  | unlock => exact ⟨_, _, .unlock _⟩
  | share => exact ⟨_, _, .share _ _⟩
  | pick => exact ⟨_, _, .pick _ _⟩
  | grant => exact ⟨_, _, .grant _ _ _⟩
  | _ => exact hi.elim

/-- Only its last instruction ends a context, and only itself. -/
theorem exec_ended {s : State} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}
    (h : Exec hw s c l n tl i r l') (hi : TeamForm i) (d : Ctx) :
    (applyOpt s r).ended d = s.ended d ∨ d = c ∧ ∃ sh, r = some (.endCtx c sh) := by
  cases h with
  | stop =>
    by_cases hd : d = c
    · exact .inr ⟨hd, _, rfl⟩
    · exact .inl (if_neg hd)
  | _ => first | exact .inl rfl | exact hi.elim

theorem Able.step (hpool : hw.pool = none) (h : Able code u c) (ho : decl.outside c = false) :
    ∃ r v d cell x rd t, CStep code decl hw u (some (.act c r v d cell x rd)) t := by
  obtain ⟨i, hi, hf, hj, hl⟩ := h.can
  have hnf : ¬ CodeFinal decl u := fun hf => by
    have := hf c h.started ho
    rw [h.ended] at this
    cases this
  obtain ⟨r, m, hx⟩ := exec_can hpool (s := u.ref) (l := (u.ctl c).atJoin code)
    (n := hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i))
    (tl := u.ref.clockTicks hw.isolated c) hf hj hl
  exact ⟨_, _, _, _, _, _, _, .act hnf ho h.started h.ended hi hx⟩

section

variable (hG : G.Ok code decl hw ρ t W)

include hG

/-- A context that has not ended is at an instruction. If it is a wait, then for a started context below it, and the
    context holds no lock; if it takes a lock, then one of a higher rank than all it holds. -/
theorem Rig.Alive.at_ (h : G.Alive code decl hw see u) (hc : u.ref.started c = true) (he : u.ref.ended c = false) :
    ∃ i, code.instr (u.ctl c).pc = some i ∧ TeamForm i ∧
      (∀ r, i = .join r → (u.ref.started ((u.ctl c).reg r) = true ∧ G.depth ((u.ctl c).reg r) < G.depth c) ∧
        ∀ l n, u.ref.locks l ≠ some (c, n)) ∧
      ∀ l n, i = .lock l n → ∀ k m, u.ref.locks k = some (c, m) → m < n := by
  obtain ⟨w, tr, hs, _⟩ := h.seg
  by_cases hg : G.AtGate tr c
  · obtain ⟨n, hi⟩ := hs.at_gate hG.ok hc hg
    have hf := ((hs.idle c (.inr hg)).2 (hs.member c hc)).1
    exact ⟨_, hi, trivial, nofun, fun _ _ _ k m hk => absurd hk (hf.locks k m)⟩
  obtain ⟨hm, hnew, h1⟩ := hs.stand hG.ok hG.calm hc hg
  obtain ⟨_, hl⟩ := h1.lines
  rcases h1 with ⟨h1, _⟩ | ⟨S, hu, ⟨⟨i, h2, h3⟩, _⟩ | ⟨a, h2, h3⟩⟩
  · rw [he] at h1
    cases h1
  · exact ⟨i, h2, hG.ok.form h2, fun r hr => by rw [hr] at h3; exact h3.elim, fun l n hr => by
      rw [hr] at h3; exact h3.elim⟩
  · have hL := hu.1.locks rfl
    obtain ⟨⟨h5, h6⟩, _⟩ := hG.ok.lawful c hm hnew h2
    refine ⟨_, h3, hG.ok.form h3, fun r hr => ?_, fun l n hr k m hk => ?_⟩
    · cases a with
      | more x on =>
        cases x with
        | join x =>
          cases hr
          have h4 := hG.ok.waits c hm hnew h2
          rw [← hu.1.num x (hG.ok.regs c hm x (h2.regs x (.head _)))] at h4
          refine ⟨⟨hs.on h4, ((hG.ok.once c hm hnew hl).2 _ h4).2.2⟩, fun l n hn => ?_⟩
          have := (hL.mine l n).mp hn
          rw [show S.mine l = none from h6 l] at this
          cases this
        | _ => cases hr
      | _ => cases hr
    · cases a with
      | more x on =>
        cases x with
        | lock k' n' =>
          cases hr
          exact Classical.byContradiction fun hn => h5 (.inr fun h => hn (h k m ((hL.mine k m).mp hk)))
        | _ => cases hr
      | _ => cases hr

/-- Some context at a lock, or one that holds one others wait for, can go on. -/
theorem Rig.Alive.able_lock (h : G.Alive code decl hw see u) {l n : Nat} (hc : u.ref.started c = true)
    (he : u.ref.ended c = false) (hi : code.instr (u.ctl c).pc = some (.lock l n)) : ∃ d, Able code u d := by
  have mem : ∀ {d}, u.ref.started d = true → d ∈ G.crew := fun hd => by
    obtain ⟨_, _, hs, _⟩ := h.seg
    exact hs.member _ hd
  obtain ⟨B, hB⟩ := bound_all (P := fun d m => ∀ l n, code.instr (u.ctl d).pc = some (.lock l n) → n ≤ m) G.crew
    fun d _ => by
      by_cases hx : ∃ l n, code.instr (u.ctl d).pc = some (.lock l n)
      · obtain ⟨l, n, hx⟩ := hx
        refine ⟨n, fun m hm l' n' h' => ?_⟩
        rw [hx] at h'
        cases h'
        exact hm
      · exact ⟨0, fun _ _ l n h' => absurd ⟨l, n, h'⟩ hx⟩
  have hB := fun d hd => hB d hd B (Nat.le_refl _)
  obtain ⟨k, hk⟩ : ∃ k, B - n = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing c l n with
  | _ k ih =>
    cases ht : u.ref.ticket c l with
    | none => exact ⟨c, hc, he, _, hi, trivial, nofun, fun _ _ h => by cases h; exact .inl ht⟩
    | some m =>
      cases hl : u.ref.locks l with
      | none =>
        obtain ⟨_, h2, _⟩ := h.queue.order l
        obtain ⟨h3, h4⟩ := h2 c m ht
        obtain ⟨e, h5⟩ := h.queue.waits l (u.ref.serving l) (Nat.le_refl _) (Nat.lt_of_le_of_lt h3 h4)
        obtain ⟨h6, h7⟩ := h.queue.waiter e l _ h5
        obtain ⟨n', h8⟩ := h.ticks e l _ h5
        exact ⟨e, h6, h7, _, h8, trivial, nofun, fun _ _ h => by cases h; exact .inr ⟨hl, h5⟩⟩
      | some x =>
        obtain ⟨e, r⟩ := x
        obtain ⟨h1, h2, h3⟩ := h.queue.holder l e r hl
        obtain ⟨i, h4, h5, h6, h7⟩ := h.at_ hG h1 h2
        by_cases hx : ∃ l n, i = .lock l n
        · obtain ⟨l', n', rfl⟩ := hx
          have h8 := h7 l' n' rfl l r hl
          have h9 := hB e (mem h1) l' n' h4
          have h0 := hG.ranked hi
          exact ih (B - n') (by omega) h1 h2 h4 rfl
        · exact ⟨e, h1, h2, i, h4, h5, fun q hq => absurd hl ((h6 q hq).2 l r), fun l n hn => absurd ⟨l, n, hn⟩ hx⟩

/-- As long as a context has not ended, some context can go on. -/
theorem Rig.Alive.able (h : G.Alive code decl hw see u) (hc : u.ref.started c = true) (he : u.ref.ended c = false) :
    ∃ d, Able code u d := by
  obtain ⟨k, hk⟩ : ∃ k, G.depth c = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    obtain ⟨i, h1, h2, h3, _⟩ := h.at_ hG hc he
    by_cases hx : ∃ l n, i = .lock l n
    · obtain ⟨l, n, rfl⟩ := hx
      exact h.able_lock hG hc he h1
    · by_cases hj : ∃ r, i = .join r ∧ u.ref.ended ((u.ctl c).reg r) = false
      · obtain ⟨r, rfl, hj⟩ := hj
        obtain ⟨⟨h4, h5⟩, _⟩ := h3 r rfl
        exact ih _ (hk ▸ h5) h4 hj rfl
      · exact ⟨c, hc, he, i, h1, h2, fun r hr => (Bool.eq_false_or_eq_true _).resolve_right fun hn =>
          hj ⟨r, hr, hn⟩, fun l n hn => absurd ⟨l, n, hn⟩ hx⟩

end

end Gabbro.Core.Lang.M0a
