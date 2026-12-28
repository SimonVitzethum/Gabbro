module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Plain

/-
  The steps beside, one by one: all but the system call and the transient run.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {Z : Prop}

theorem Mirror.trap_beside (V : Veil img hid Γ) {s s' : SState} (h : Mirror img ℓ hid Γ s s') {k : Nat} {t : Thread}
    {os' : Os} (h1 : s.threads k = some t) (h2 : t.done = false) (h3 : t.blocked = false)
    (h4 : k ∉ s.stopping.map Prod.fst)
    (hx : (∃ r, img.code t.rip = some (.div r) ∧
        ¬ (t.reg r ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg r < wordMod)) ∨
      (img.code t.rip = none ∨ ∃ i, img.code t.rip = some i ∧ i.encodable = false) ∨
      ∃ o, o.encodable = true ∧ ((∃ d, img.code t.rip = some (.load d o)) ∨ (∃ r, img.code t.rip = some (.store o r)) ∨
        (∃ l r, img.code t.rip = some (.locked l o r)) ∨ img.code t.rip = some (.clflush o)) ∧ badAddr s (t.addr o)) :
    ∃ t', Twin hid Γ t t' ∧ SStep img.code os' hw s' (.trap k)
      (let dm := drainAll k t'.buf s'.mem s'.stale
       ⟨fun j => (s'.threads j).map fun u => { u with
          done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1,
         s'.durable, dm.2, s'.starts, (0, 0), s'.flushing, s'.mapped, [], s'.hist, [], []⟩) := by
  obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
  refine ⟨t', g2, ?_⟩
  rcases hx with ⟨r, h5, h6⟩ | h5 | ⟨o, h5, h6, h7⟩
  · obtain ⟨a1, a2, a3⟩ := V.levels.fit _ _ h5
    rw [g4.reg _ a1, g4.reg _ a2, g4.reg _ a3] at h6
    exact .trap g1 g3 (g2.blocked ▸ h3) (g2.rip ▸ h5) h6 (h.stopping ▸ h4)
  · exact .udTrap g1 g3 (g2.blocked ▸ h3) (g2.rip ▸ h5) (h.stopping ▸ h4)
  · have ha : t.addr o = t'.addr o := by
      rcases h6 with ⟨d, h6⟩ | ⟨r, h6⟩ | ⟨l, r, h6⟩ | h6
      · exact g4.addr (V.levels.fit _ _ h6).1
      · exact g4.addr (V.levels.fit _ _ h6).1
      · exact (V.levels.fit _ _ h6).elim
      · exact (V.levels.fit _ _ h6).elim
    refine .memTrap g1 g3 (g2.blocked ▸ h3) h5 (g2.rip ▸ h6) ?_ (h.stopping ▸ h4)
    rw [← ha]
    unfold badAddr at h7 ⊢
    rw [← h.mapped]
    exact h7

/-- An instruction of a thread is taken beside. -/
theorem Mirror.executes (V : Veil img hid Γ) (hq : Quiet hw) {s s' u : SState} (h : Mirror img ℓ hid Γ s s')
    {k rip : Nat} (w : Nat × Nat × Flags) (z : Nat) (hv : VeiledAt img ℓ hid Γ s (.exec k rip)) {os' : Os}
    (hx : SStep img.code os hw s (.exec k rip) u) :
    ∃ e' v, SStep img.code os' hw s' e' v ∧ Beside img ℓ Z hid (.exec k rip) e' ∧ Mirror img ℓ hid Γ u v ∧
      Wants img ℓ w z e' v := by
  cases hx with
  | @exec k t u i n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine h.exec V hq w z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun d o a b => hv.loads _ _ _ d o rfl h1 (a ▸ h4) b) ?_ ?_
    · rintro r rfl; rfl
    · intro a
      cases i <;> first | rfl | exact (a _ rfl).elim

/-- A store leaves the buffer beside. -/
theorem Mirror.drains {s s' u : SState} (h : Mirror img ℓ hid Γ s s') {os' : Os} {k : Nat} {p : Pending}
    {w : Nat × Nat × Flags} {z : Nat} (hx : SStep img.code os hw s (.drain k p) u) :
    ∃ e' v, SStep img.code os' hw s' e' v ∧ Beside img ℓ Z hid (.drain k p) e' ∧ Mirror img ℓ hid Γ u v ∧
      Wants img ℓ w z e' v := by
  cases hx with
  | @drain _ t _ rest h1 h2 =>
    obtain ⟨t', g1, g2⟩ := h.threads.at_ h1
    have hb := g2.buf
    rw [h2] at hb
    cases hb' : t'.buf with
    | nil => rw [hb'] at hb; cases hb
    | cons p' rest' =>
      rw [hb'] at hb
      cases hb with
      | cons b1 b2 =>
        have g5 : SStep img.code os' hw s' (.drain k p') _ := .drain g1 hb'
        refine ⟨_, _, g5, .drain k b1, ?_, fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
        refine ⟨h.threads.put ⟨g2.rip, g2.done, g2.blocked, g2.entry, b2, fun h3 => ?_⟩, b1.apply h.mem, h.durable,
          h.starts, h.quot, h.flushing, h.mapped, h.offer, h.hist, h.stopping, h.aliases⟩
        have h4 := g2.alive h3
        exact ⟨h4.rip, h4.reg, h4.flags, h4.val, b2⟩

/-- **Whatever a state does but a system call and a transient run, its mirror does**: the same event, but for the bytes
    of a store that stay hidden and what a party above the observer writes: a zero, or
    any other byte (`z`). What its instruction leaves undefined is chosen (`w`). -/
theorem Mirror.other (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hq : Quiet hw) {s s' u : SState} (h : Mirror img ℓ hid Γ s s') (hk : Known Γ s) {e : SEv}
    (hv : VeiledAt img ℓ hid Γ s e) (hx : SStep img.code os hw s e u)
    (he : ∀ k n a r ps, e ≠ .call k n a r ps) (he' : ∀ k sc obs, e ≠ .spec k sc obs)
    (ans : HostHist → Nat → List Nat → Bytes → List (Nat × Nat) → Nat → List Pending → Prop)
    (sp : HostHist → Nat → List Nat → Option (Nat × Nat)) (w : Nat × Nat × Flags) {z : Nat} (hz : z < 2 ^ 8)
    (hZ : Z → z = 0) :
    ∃ e' v, SStep img.code { os with answer := ans, spawn := sp } hw s' e' v ∧ Beside img ℓ Z hid e e' ∧
      Mirror img ℓ hid Γ u v ∧ Wants img ℓ w z e' v := by
  have twin : ∀ {k : Nat} {t t' : Thread}, Twin hid Γ t t' → ∀ {b : Bool}, Twin hid Γ { t with blocked := b }
      { t' with blocked := b } := fun h _ => ⟨h.rip, h.done, rfl, h.entry, h.buf, fun h1 =>
        ⟨(h.alive h1).rip, (h.alive h1).reg, (h.alive h1).flags, (h.alive h1).val, h.buf⟩⟩
  by_cases hexec : ∃ k rip, e = .exec k rip
  · obtain ⟨k, rip, rfl⟩ := hexec
    exact h.executes V hq w z hv hx
  by_cases hdrain : ∃ k p, e = .drain k p
  · obtain ⟨k, p, rfl⟩ := hdrain
    exact h.drains hx
  cases hx with
  | call => exact (he _ _ _ _ _ rfl).elim
  | spec => exact (he' _ _ _ rfl).elim
  | exec => exact (hexec ⟨_, _, rfl⟩).elim
  | drain => exact (hdrain ⟨_, _, rfl⟩).elim
  | flush h1 h2 h3 h4 => exact (V.levels.fit _ _ h4).elim
  | evict =>
    refine Beside.of_same .evict trivial ?_
    exact { h with durable := h.mem.pick h.durable _ }
  | evictTorn h1 =>
    refine Beside.of_same (.evictTorn h1) trivial ?_
    exact { h with durable := h.mem.pick h.durable _ }
  | flushDone h1 =>
    refine Beside.of_same (.flushDone (h.flushing ▸ h1)) trivial ?_
    exact { h with durable := h.mem.pick h.durable _, flushing := congrArg (List.erase · _) h.flushing }
  | flushTorn h1 h2 =>
    refine Beside.of_same (.flushTorn h1 (h.flushing ▸ h2)) trivial ?_
    exact { h with durable := h.mem.pick h.durable _, flushing := congrArg (List.erase · _) h.flushing }
  | crash h1 =>
    refine Beside.of_same (.crash h1) trivial ?_
    refine ⟨fun j => ?_, ?_, h.durable, congrArg (· + 1) h.starts, h.quot,
      rfl, rfl, rfl,
      List.rel_append h.hist (.cons (.inl rfl) .nil), rfl, rfl⟩
    · dsimp only
      rw [h.starts]
      split
      · exact .some ⟨rfl, rfl, rfl, rfl, .nil, fun _ => ⟨rfl, fun _ _ => rfl, fun _ => rfl,
          fun r v hv => (nomatch (V.start r).symm.trans hv), .nil⟩⟩
      · exact .none
    · exact SameMem.pick (n := fun _ => 0) (n' := fun _ => 0) h.durable (fun _ _ => rfl) _
  | crashWarm h1 => exact (Bool.false_ne_true (h1.2.symm.trans hq.whole)).elim
  | fault h1 h2 =>
    refine Beside.of_same (.fault h1 h2) trivial ?_
    refine { h with mem := h.mem.set _ _, durable := ?_ }
    change SameMem hid (if os.persistent _ then _ else _) (if os.persistent _ then _ else _)
    split
    · exact h.durable.set _ _
    · exact h.durable
  | @outside p a v h1 =>
    by_cases h2 : Into (img.decl.partyLabel p) ℓ
    · refine Beside.of_same (.outside h1) h2 ?_
      exact { h with mem := h.mem.set _ _ }
    · exact ⟨_, _, .outside hz, .outside v z hZ h2 (hv.writes _ _ _ rfl h2),
        { h with mem := h.mem.set_hidden (hv.writes _ _ _ rfl h2) _ _ },
        fun _ _ _ _ h => (nomatch h), fun _ _ _ h _ => by cases h; rfl⟩
  | outsideRead =>
    refine Beside.of_same .outsideRead trivial ?_
    exact h
  | sampled h1 =>
    rcases h1 with h1 | h1 | h1
    · exact (Bool.false_ne_true (hq.unsampled.symm.trans h1)).elim
    · exact (Bool.false_ne_true (h1.symm.trans hq.stable)).elim
    · exact (Bool.false_ne_true (h1.1.symm.trans hq.follows)).elim
  | trap h1 h2 h3 h4 h5 h6 =>
    obtain ⟨t', g1, g2⟩ := h.trap_beside V h1 h2 h3 h6 (.inl ⟨_, h4, h5⟩)
    refine Beside.of_same g2 trivial ?_
    exact (h.ends g1)
  | udTrap h1 h2 h3 h4 h5 =>
    obtain ⟨t', g1, g2⟩ := h.trap_beside V h1 h2 h3 h5 (.inr (.inl h4))
    refine Beside.of_same g2 trivial ?_
    exact (h.ends g1)
  | memTrap h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨t', g1, g2⟩ := h.trap_beside V h1 h2 h3 h7 (.inr (.inr ⟨_, h4, h5, h6⟩))
    refine Beside.of_same g2 trivial ?_
    exact (h.ends g1)
  | splitTrap h1 h2 h3 h4 h5 h6 => exact (V.levels.fit _ _ h6).elim
  | @wait k t h1 h2 h3 h4 h5 h6 =>
    obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
    refine Beside.of_same (.wait g1 g3 (g2.rip ▸ h3) ?_ (g2.blocked ▸ h5) (h.stopping ▸ h6)) trivial ?_
    · rw [← (Twin.args V g4 (hk _ _ h1 h2) h3).1]
      exact (Os.blocks_same ho hio hc _ _ _).trans h4
    · exact { h with threads := h.threads.put (twin (k := k) g2) }
  | @outsideOffer k t h1 h2 h3 h4 h5 =>
    obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
    have g5 := (Twin.args V g4 (hk _ _ h1 h2) h3).1
    have g6 : SStep img.code ({ os with answer := ans, spawn := sp } : Os) hw s' (.offer k (t'.reg .rax)) _ :=
      .outsideOffer g1 g3 (g2.rip ▸ h3) (by rw [← g5]; exact (Os.blocks_same ho hio hc _ _ _).trans h4)
        (h.stopping ▸ h5)
    rw [← g5] at g6
    refine Beside.of_same g6 trivial ?_
    exact { h with offer := congrArg (_ :: ·) h.offer }
  | @stopNow k j t h1 h2 h3 h4 h5 =>
    obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
    have g5 := g2.buf
    rw [h5] at g5
    refine Beside.of_same (.stopNow g1 g3 (h.stopping ▸ h3) h4 (List.forall₂_nil_left_iff.mp g5)) trivial ?_
    exact { h with
      threads := h.threads.put ⟨g2.rip, rfl, g2.blocked, g2.entry, g2.buf, nofun⟩
      stopping := congrArg (List.filter _) h.stopping }
  | clockJump h1 =>
    refine Beside.of_same (.clockJump h1) trivial ?_
    exact h
  | resetDev h1 => exact (Bool.false_ne_true (h1.symm.trans hq.whole)).elim
  | undWrite h1 | undRead h1 | undSet h1 | undRip h1 | undRegRead h1 | undFlagsRead h1 | undFlagsSet h1 =>
    exact (Bool.false_ne_true (h1.symm.trans hq.declared)).elim
  | copyOut h1 | aliasPage h1 => exact (Bool.false_ne_true (h1.symm.trans hq.resident)).elim
  | physObs h1 | physObsCF h1 => exact (Bool.false_ne_true (h1.symm.trans hq.unseen)).elim
  | restore h1 | fork h1 => exact (Bool.false_ne_true (h1.symm.trans hq.onward)).elim
  | giveWin =>
    refine Beside.of_same .giveWin trivial ?_
    exact h
  | hwFlip h1 =>
    refine Beside.of_same (.hwFlip h1) trivial ?_
    exact h
  | glitch h1 | glitchPc h1 =>
    rcases h1 with h1 | h1
    · exact (Bool.false_ne_true (hq.processor.symm.trans h1)).elim
    · exact (Bool.false_ne_true (h1.symm.trans hq.stable)).elim
  | @intr k t h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
    have g5 := (Twin.args V g4 (hk _ _ h1 h2) h4).1
    have g7 : ({ os with answer := ans, spawn := sp } : Os).blocks (t'.reg .rax) t'.args = true := by
      rw [← g5]; exact (Os.blocks_same ho hio hc _ _ _).trans h5
    refine Beside.of_same (.intr g1 g3 (g2.blocked ▸ h3) (g2.rip ▸ h4) g7 h6 (h.stopping ▸ h7)) trivial ?_
    refine ⟨h.threads.put ⟨congrArg (· + 1) g2.rip, g2.done, rfl, g2.entry, g2.buf, fun _ => ?_⟩, h.mem, h.durable,
      h.starts, h.quot, h.flushing, h.mapped, ?_, h.hist, h.stopping, h.aliases⟩
    · refine Twin.behind V g4 (hk _ _ h1 h2) h4 (fun r a1 a2 a3 a4 => .inr ?_) (fun _ => ?_) (fun a => ?_) ?_ ?_ rfl rfl
        rfl rfl g2.buf
      · simp only [Thread.next, Thread.set, if_neg a1, if_neg a3, if_neg a4, and_self]
      · rfl
      · exact g4.reg _ a
      · show word (hw.retAddr (t.rip + 1)) = word (hw.retAddr (t'.rip + 1))
        rw [g2.rip]
      · intro a
        show word (hw.rflags t.flags) = word (hw.rflags t'.flags)
        rw [g4.flags a]
    · dsimp only
      rw [h.offer, g5]
  | @miss k t h1 h2 h3 h4 h5 =>
    obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
    obtain ⟨g5, g6⟩ := Twin.args V g4 (hk _ _ h1 h2) h3
    have g7 : ({ os with answer := ans, spawn := sp } : Os).looks (t'.reg .rax) t'.args = true := by
      show os.looks _ _ = true
      rcases g6 with g6 | ⟨g6, -⟩
      · rw [← g5, g6]; exact h4
      · rw [(ho.looksAgree _ _).1, hc, hio, g6] at h4
        cases h4
    refine Beside.of_same (.miss g1 g3 (g2.rip ▸ h3) g7 (h.stopping ▸ h5)) trivial ?_
    refine ⟨h.threads.put ⟨congrArg (· + 1) g2.rip, g2.done, g2.blocked, g2.entry, g2.buf, fun _ => ?_⟩, h.mem,
      h.durable, h.starts, h.quot, h.flushing, h.mapped, h.offer, h.hist, h.stopping, h.aliases⟩
    · refine Twin.behind V g4 (hk _ _ h1 h2) h3 (fun r a1 a2 a3 a4 => .inr ?_) (fun _ => ?_) (fun a => ?_) ?_ ?_ rfl rfl
        rfl rfl g2.buf
      · simp only [Thread.next, Thread.set, if_neg a1, if_neg a2, if_neg a3, if_neg a4, and_self]
      · rfl
      · rfl
      · show word (hw.retAddr (t.rip + 1)) = word (hw.retAddr (t'.rip + 1))
        rw [g2.rip]
      · intro a
        show word (hw.rflags t.flags) = word (hw.rflags t'.flags)
        rw [g4.flags a]

end Gabbro.Core.S
