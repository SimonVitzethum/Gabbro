module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Exec

/-
  Every instruction the bounds allow runs beside itself (`Exec.beside`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {hw : Hw} {s s' : State} {c : Ctx} {l l' m : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
  {r : Option Step} {decl : Decl} {L : Bound} {ℓ : Nat}

/-- Every answer carries the label of its question. -/
def Told (decl : Decl) (s : State) : Prop := ∀ p ∈ s.received, p.2.label = decl.qlabel p.2.qid

theorem Told.shown (h : Told decl s) {q : Nat} {y : Msg} (hy : shownAnswer s c q = some y) : y.label =
    decl.qlabel q := by
  unfold shownAnswer at hy
  split at hy
  · cases hy
  · unfold newestReceived at hy
    obtain ⟨p, h1, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨h2, h3⟩ := List.mem_filter.mp (List.mem_of_getLast? h1)
    rw [h p h2, (decide_eq_true_iff.mp h3).2]

theorem Ctl.Beside.addr (h : l.Beside ℓ L m) {k off : Reg} (ho : L.Pub off) : m.addr k off = l.addr k off := by
  unfold Ctl.addr
  rw [h.pub ho, show m.cap = l.cap by rw [h.same]]

theorem Ctl.Beside.put (h : l.Beside ℓ L m) (r : Reg) (v a : Nat) :
    (l.set r v a).next.Beside ℓ (L.wrote [r]) (m.set r v a).next := by
  have hq : ∀ (l : Ctl) (q : Reg), q ∉ [r] → (l.set r v a).next.reg q = l.reg q :=
    fun l q hq => if_neg fun h1 : q = r => hq (h1 ▸ List.mem_cons_self)
  refine h.wrote [r] (by rw [h.same]; rfl) (hq l) (hq m) (fun q hq => ?_) rfl rfl
  cases List.mem_singleton.mp hq
  exact (if_pos rfl).trans (if_pos rfl).symm

theorem Ctl.Beside.putRel (h : l.Beside ℓ L m) (r : Reg) (v a : Nat) (x : Bool) :
    (l.setRel r v a x).next.Beside ℓ (L.wrote [r]) (m.setRel r v a x).next := by
  obtain ⟨-, h2, h3, h4, h5⟩ := h.put r v a
  exact ⟨by rw [h.same]; rfl, h2, h3, ⟨h4.val, h4.msg⟩, ⟨h5.val, h5.msg⟩⟩

theorem Ctl.Beside.found (h : l.Beside ℓ L m) (op : RmwOp Reg) (r : Reg) (v a : Nat) (made : Bool) :
    (l.found op r v a made).next.Beside ℓ (L.wrote (r :: op.regs)) (m.found op r v a made).next := by
  cases op with
  | cas e w =>
    have hl : m.lab e = l.lab e := by rw [h.same]
    have hq : ∀ (l : Ctl) (b : Nat) (q : Reg), q ∉ [r, e] → ((l.set r v a).set e made.toNat b).reg q = l.reg q :=
      fun l b q hq => (if_neg fun h1 : q = e => hq (h1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)).trans
        (if_neg fun h1 : q = r => hq (h1 ▸ List.mem_cons_self))
    refine h.wrote [r, e] ?_ (hq l (joinLabel a (l.lab e))) (hq m (joinLabel a (m.lab e))) (fun q hq => ?_) rfl rfl
    · rw [h.same]
      rfl
    · by_cases h1 : q = e
      · exact (if_pos h1).trans (if_pos h1).symm
      · refine (if_neg h1).trans (Eq.trans ?_ (if_neg h1).symm)
        rcases List.mem_cons.mp hq with h2 | h2
        · exact (if_pos h2).trans (if_pos h2).symm
        · exact (h1 (List.mem_singleton.mp h2)).elim
  | _ => exact h.put r v a

/-- The payload a register takes from a message is the same where the bound of the message flows to the observer. -/
theorem Ctl.Beside.payload (h : l.Beside ℓ L m) (k : Reg) (hk : ¬ Above ℓ (L.msg k)) :
    (m.msg k).elim 0 Msg.payload = (l.msg k).elim 0 Msg.payload := by
  have h1 := h.msg k
  cases hb : L.msg k with
  | none => rw [hb] at hk; exact (hk trivial).elim
  | some b =>
    rw [hb] at hk
    cases h2 : l.msg k with
    | none =>
      rw [h2] at h1
      rw [Option.map_eq_none_iff.mp h1]
    | some y =>
      rw [h2] at h1
      obtain ⟨z, h3, h4⟩ := Option.map_eq_some_iff.mp h1
      rw [h3]
      exact (Msg.of_hide h4).2.2 (Flows.through (h.known.msg k b y hb h2) (Classical.not_not.mp hk))

theorem Ctl.Beside.msgLabel (h : l.Beside ℓ L m) (k : Reg) :
    (m.msg k).elim 0 Msg.label = (l.msg k).elim 0 Msg.label ∧ (m.msg k).isSome = (l.msg k).isSome := by
  have h1 := h.msg k
  cases h2 : l.msg k with
  | none =>
    rw [h2] at h1
    rw [Option.map_eq_none_iff.mp h1]
    exact ⟨rfl, rfl⟩
  | some y =>
    rw [h2] at h1
    obtain ⟨z, h3, h4⟩ := Option.map_eq_some_iff.mp h1
    rw [h3]
    exact ⟨(Msg.of_hide h4).2.1, rfl⟩

/-- **An instruction the bounds allow runs beside itself.** -/
theorem Exec.beside (h : l.Beside ℓ L m) (hs : s.Beside ℓ s') (ht : Told decl s) (ho : L.Opens decl i)
    (he : Exec hw s c l d tl i r l') : RunsBeside hw decl ℓ s' c L l m d tl i r l' := by
  by_cases hi : (∃ k size lb kd p ly ex, i = .alloc k size lb kd p ly ex) ∨
      (∃ k st size lb kd p ly ex, i = .allocS k st size lb kd p ly ex) ∨ ∃ k st pages lb u, i = .allocP k st pages lb u
  · exact he.beside_alloc h hs ho hi
  have hsh := hs.shown c
  have hlen := hs.length
  obtain ⟨hs, -, -⟩ := hs
  generalize s'.received = R at hs hlen
  generalize s'.prompted = P at hs
  generalize s'.regOf = O at hs
  subst hs
  have hm := h.same
  have hpc : m.pc = l.pc := by rw [hm]
  have hcap : m.cap = l.cap := by rw [hm]
  have hlab : m.lab = l.lab := by rw [hm]
  have hcl : m.capLab = l.capLab := by rw [hm]
  have hml : m.msgLab = l.msgLab := by rw [hm]
  have hrel : m.rel = l.rel := by rw [hm]
  have hctl : m.ctlLab = l.ctlLab := by rw [hm]; rfl
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  cases he with
  | const r n =>
    refine ⟨_, _, .const r n, rfl, (h.set r _ _ ?_ rfl rfl (fun _ => rfl) (fun n h => ?_) rfl rfl)⟩
    · rw [hm]; rfl
    · cases h; exact ⟨rfl, rfl⟩
  | arith o r a b =>
    refine ⟨_, _, .arith o r a b, rfl, (h.set r _ _ ?_ rfl rfl (fun h1 => ?_) (fun n h => nomatch h) rfl rfl)⟩
    · rw [hm]; rfl
    · obtain ⟨h2, h3⟩ := not_above_join h1
      rw [h.reg a h2, h.reg b h3]
  | hash r a b =>
    have X := @Exec.hash hw { s with received := R, prompted := P, regOf := O } c m d tl r a b
    simp only [h.pub (ho a List.mem_cons_self), h.pub (ho b h0), hlab, hctl] at X
    exact ⟨_, _, X, rfl, (h.put _ _ _)⟩
  | jump t =>
    exact ⟨_, _, .jump t, rfl, (h.goto (by rw [hm]) rfl rfl rfl rfl)⟩
  | branchTaken r t h1 =>
    refine ⟨_, _, .branchTaken r t (by rw [h.pub (ho r List.mem_cons_self)]; exact h1), rfl, (h.goto ?_ rfl rfl rfl
        rfl)⟩
    rw [hm]; rfl
  | branchNext r t h1 =>
    refine ⟨_, _, .branchNext r t (by rw [h.pub (ho r List.mem_cons_self)]; exact h1), rfl, (h.goto ?_ rfl rfl rfl rfl)⟩
    rw [hm]; rfl
  | load r k off o ty w =>
    have X := @Exec.load hw { s with received := R, prompted := P, regOf := O } c m d tl r k off o ty w
    simp only [h.addr (ho off List.mem_cons_self), Width.bytes_congr fun q hq => h.pub (ho q hq), hcap, hlab, hcl,
      hctl] at X
    exact ⟨_, _, X, rfl, (h.put _ _ _)⟩
  | store k off v o ty w auth =>
    obtain ⟨ho, rfl⟩ := ho
    have X := @Exec.store hw { s with received := R, prompted := P, regOf := O } c m d tl k off v o ty w none
    simp only [h.addr (ho off (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))),
      Width.bytes_congr fun q hq => h.pub (ho q (List.mem_append_left _ (List.mem_append_left _ hq))),
      h.pub (ho v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | rmw op r k off v o ty w n h1 =>
    have X := @Exec.rmw hw { s with received := R, prompted := P, regOf := O } c m d tl op r k off v o ty w n
    rw [← RmwOp.eval_congr (op := op) (ρ := l.reg) (ρ' := m.reg) fun e he =>
      (h.pub (ho e (List.mem_append_right _ he))).symm] at X
    simp only [h.addr (ho off (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))),
      Width.bytes_congr fun q hq => h.pub (ho q (List.mem_append_left _ (List.mem_append_left _ hq))),
      h.pub (ho v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X h1, rfl, (h.found _ _ _ _ _)⟩
  | rmwFail op r k off v o ty w g h1 =>
    have X := @Exec.rmwFail hw { s with received := R, prompted := P, regOf := O } c m d tl op r k off v o ty w g
    rw [← RmwOp.eval_congr (op := op) (ρ := l.reg) (ρ' := m.reg) fun e he =>
      (h.pub (ho e (List.mem_append_right _ he))).symm] at X
    simp only [h.addr (ho off (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))),
      Width.bytes_congr fun q hq => h.pub (ho q (List.mem_append_left _ (List.mem_append_left _ hq))),
      h.pub (ho v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X h1, rfl, (h.found _ _ _ _ _)⟩
  | send q p lb ch rel auth =>
    obtain ⟨h1, h2, rfl⟩ := ho
    have X := @Exec.send hw { s with received := R, prompted := P, regOf := O } c m d tl q p lb ch rel none
    simp only [h.pub h1, hlab, hrel, hctl] at X
    refine ⟨_, _, X, ?_, h.next⟩
    refine congrArg some ?_
    show Step.send c (ite _ _ _) ch _ none = Step.send c (ite _ _ _) ch _ none
    by_cases h3 : Flows (decl.channelLevel ch) ℓ
    · rw [if_pos h3, if_pos h3, h.reg p fun h4 => Above.mono h2 h4 h3]
    · rw [if_neg h3, if_neg h3]
  | take k q =>
    have hq := h.pub (ho q List.mem_cons_self)
    have X := @Exec.take hw { s with received := R, prompted := P, regOf := O } c m d tl k q
    simp only [hq, hlab, hctl, hlen] at X
    refine ⟨_, _, X, rfl, (h.took k _ ?_ rfl rfl (hsh _) (fun b y h1 h2 => ?_) rfl rfl)⟩
    · rw [hm]
    · obtain ⟨v, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [ht.shown h2, h.known.val q v h3]
      exact Nat.and_self _
  | fence o =>
    have X := @Exec.fence hw { s with received := R, prompted := P, regOf := O } c m d tl o
    exact ⟨_, _, X, rfl, h.next⟩
  | ask q =>
    have X := @Exec.ask hw { s with received := R, prompted := P, regOf := O } c m d tl q
    simp only [h.pub (ho q List.mem_cons_self)] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | grant k dst auth =>
    obtain ⟨ho, rfl⟩ := ho
    have X := @Exec.grant hw { s with received := R, prompted := P, regOf := O } c m d tl k dst none
    simp only [h.pub ho, hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | share k dst =>
    have X := @Exec.share hw { s with received := R, prompted := P, regOf := O } c m d tl k dst
    simp only [h.pub (ho dst List.mem_cons_self), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | pick k j =>
    have X := @Exec.pick hw { s with received := R, prompted := P, regOf := O } c m d tl k j
    simp only [h.pub (ho j List.mem_cons_self), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, (h.gaveCap _ _ _)⟩
  | quarantine k =>
    have X := @Exec.quarantine hw { s with received := R, prompted := P, regOf := O } c m d tl k
    simp only [hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | revoke k =>
    have X := @Exec.revoke hw { s with received := R, prompted := P, regOf := O } c m d tl k
    simp only [hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | free k =>
    have X := @Exec.free hw { s with received := R, prompted := P, regOf := O } c m d tl k
    simp only [hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | erase k =>
    have X := @Exec.erase hw { s with received := R, prompted := P, regOf := O } c m d tl k
    simp only [hcap] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | persist k =>
    have X := @Exec.persist hw { s with received := R, prompted := P, regOf := O } c m d tl k
    simp only [hcap] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | protect k =>
    have X := @Exec.protect hw { s with received := R, prompted := P, regOf := O } c m d tl k
    simp only [hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, (h.goto (by rw [hm]; rfl) rfl rfl rfl rfl)⟩
  | spawn st r dom =>
    have X := @Exec.spawn hw { s with received := R, prompted := P, regOf := O } c m d tl st r dom
    simp only [h.pub (ho r List.mem_cons_self), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, (h.put _ _ _)⟩
  | spawnFail st r dom =>
    have X := @Exec.spawnFail hw { s with received := R, prompted := P, regOf := O } c m d tl st r dom
    simp only [h.pub (ho r List.mem_cons_self), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, (h.put _ _ _)⟩
  | join r h1 =>
    have X := @Exec.join hw { s with received := R, prompted := P, regOf := O } c m d tl r
    simp only [h.pub (ho r List.mem_cons_self)] at X
    exact ⟨_, _, X h1, rfl, h.next⟩
  | stop =>
    have X := @Exec.stop hw { s with received := R, prompted := P, regOf := O } c m d tl
    simp only [hctl] at X
    exact ⟨_, _, X, rfl, h.cleared⟩
  | switchDomain dom =>
    have X := @Exec.switchDomain hw { s with received := R, prompted := P, regOf := O } c m d tl dom
    simp only [hctl] at X
    exact ⟨_, _, X, rfl, h.cleared⟩
  | clock r v h1 =>
    have X := @Exec.clock hw { s with received := R, prompted := P, regOf := O } c m d tl r v
    simp only [hctl] at X
    exact ⟨_, _, X h1, rfl, (h.put _ _ _)⟩
  | crypto key nonce p algo =>
    cases ho
    have X := @Exec.crypto hw { s with received := R, prompted := P, regOf := O } c m d tl key nonce p none
    simp only [hcap] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | wrap key dest =>
    have X := @Exec.wrap hw { s with received := R, prompted := P, regOf := O } c m d tl key dest
    simp only [hcap] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | lock lk rk h1 h2 =>
    have X := @Exec.lock hw { s with received := R, prompted := P, regOf := O } c m d tl lk rk
    exact ⟨_, _, X h1 h2, rfl, h.next⟩
  | lockWait lk rk h1 => exact ⟨_, _, .lockWait lk rk h1, rfl, by
      rw [show L.after decl (.lock lk rk) = L.wrote [] from rfl, L.wrote_nil]; exact h⟩
  | unlock lk =>
    have X := @Exec.unlock hw { s with received := R, prompted := P, regOf := O } c m d tl lk
    exact ⟨_, _, X, rfl, h.next⟩
  | ctEq r a b v h1 h2 =>
    have X := @Exec.ctEq hw { s with received := R, prompted := P, regOf := O } c m d tl r a b v
    simp only [hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X h1 h2, rfl, (h.putRel _ _ _ _)⟩
  | mark n =>
    have X := @Exec.mark hw { s with received := R, prompted := P, regOf := O } c m d tl n
    exact ⟨_, _, X, rfl, h.next⟩
  | require n =>
    have X := @Exec.require hw { s with received := R, prompted := P, regOf := O } c m d tl n
    exact ⟨_, _, X, rfl, h.next⟩
  | assert r =>
    have X := @Exec.assert hw { s with received := R, prompted := P, regOf := O } c m d tl r
    simp only [h.pub (ho r List.mem_cons_self)] at X
    exact ⟨_, _, X, rfl, h.next⟩
  | msgPayload r k =>
    have X := @Exec.msgPayload hw { s with received := R, prompted := P, regOf := O } c m d tl r k
    simp only [(h.msgLabel k).1, hml, hctl] at X
    refine ⟨_, _, X, rfl, (h.set r _ _ ?_ rfl rfl (fun h1 => ?_) (fun n h => nomatch h) rfl rfl)⟩
    · rw [hm]; rfl
    · rw [h.payload k h1]
  | msgPresent r k =>
    have X := @Exec.msgPresent hw { s with received := R, prompted := P, regOf := O } c m d tl r k
    simp only [(h.msgLabel k).2, hml, hctl] at X
    exact ⟨_, _, X, rfl, (h.put _ _ _)⟩
  | mac r key data p =>
    have X := @Exec.mac hw { s with received := R, prompted := P, regOf := O } c m d tl r key data p
    simp only [h.pub (ho data List.mem_cons_self), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X, rfl, (h.putRel _ _ _ _)⟩
  | flushTiming =>
    have X := @Exec.flushTiming hw { s with received := R, prompted := P, regOf := O } c m d tl
    exact ⟨_, _, X, rfl, h.next⟩
  | preempt r h1 =>
    have X := @Exec.preempt hw { s with received := R, prompted := P, regOf := O } c m d tl r
    simp only [h.pub (ho r List.mem_cons_self), hcap, hlab, hcl, hctl] at X
    exact ⟨_, _, X h1, rfl, (h.put _ _ _)⟩
  | _ => exact (hi (by first
    | exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
    | exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
    | exact .inr (.inr ⟨_, _, _, _, _, rfl⟩))).elim

end Gabbro.Core.Ref
