module

public import Core.Trusted.Proofs.Runs.Flow.Same.AlikeB

/- The event half of `Same.AlikeB`: an instruction with an event. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {D K : Reg → Prop} {t u : TCtl} {x : Execution} {hw : Hw} {c : Ctx} {i : Nat}

/-- An instruction with an event that reads agreeing registers makes the same event from both controls. -/
theorem Emits.alike (h : t.Alike D K u) {dur dur' : Instr → Nat} {ins : Instr} {e : Ev} {t' : TCtl}
    (hd : dur ins = dur' ins) (hr : ∀ r ∈ ins.flow.2.1, ¬ D r) (hk : ∀ k ∈ ins.flow.2.2.2, ¬ K k)
    (he : Emits x hw dur c i t ins e t') : ∃ u', Emits x hw dur' c i u ins e u' ∧
      t'.Alike (fun q => D q ∧ q ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) u' := by
  have hR : ∀ q ∈ ins.flow.2.1, t.reg q = u.reg q := fun q h1 => h.reg q (hr q h1)
  have hL : ∀ q ∈ ins.flow.2.1, t.lab q = u.lab q := fun q h1 => h.lab q (hr q h1)
  have hV : ∀ q ∈ ins.flow.2.1, t.rel q = u.rel q := fun q h1 => h.rel q (hr q h1)
  have hC : ∀ k ∈ ins.flow.2.2.2, t.cap k = u.cap k := fun k h1 => h.cap k (hk k h1)
  have hM : ∀ k ∈ ins.flow.2.2.2, t.capLab k = u.capLab k := fun k h1 => h.capLab k (hk k h1)
  have hl := h.ctlLab
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  have h00 : ∀ {a b : Reg} {as : List Reg} {q : Reg}, q ∈ as → q ∈ a :: b :: as :=
    fun hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)
  cases he with
  | alloc k size label kind purpose layout exec base gen owner h1 h2 h3 h4 h5 h6 h7 =>
    have e1 := hR size List.mem_cons_self
    have e2 := hL size List.mem_cons_self
    rw [e1] at h2 h3 h4 h5 h6
    rw [e1, e2, hl, hd]
    exact ⟨_, .alloc k size label kind purpose layout exec base gen owner h1 h2 h3 h4 h5 h6 h7, h.withCap k rfl rfl⟩
  | allocFail k size label kind purpose layout exec owner h1 h2 =>
    rw [hR size List.mem_cons_self] at h2
    rw [hR size List.mem_cons_self, hL size List.mem_cons_self, hl, hd]
    exact ⟨_, .allocFail k size label kind purpose layout exec owner h1 h2, h.withCap k rfl rfl⟩
  | allocFresh k size label kind purpose layout exec base gen owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have e1 := hR size List.mem_cons_self
    have e2 := hL size List.mem_cons_self
    rw [e1] at h2 h3 h4 h5 h6 h7
    rw [e1, e2, hl, hd]
    exact ⟨_, .allocFresh k size label kind purpose layout exec base gen owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9,
      h.withCap k rfl rfl⟩
  | allocS k st size label kind purpose layout exec base gen owner h1 h2 h3 h4 h5 h6 h7 =>
    have e1 := hR size List.mem_cons_self
    have e2 := hL size List.mem_cons_self
    rw [e1] at h2 h3 h4 h5 h6
    rw [e1, e2, hl, hd]
    exact ⟨_, .allocS k st size label kind purpose layout exec base gen owner h1 h2 h3 h4 h5 h6 h7,
      h.granted k st _ _ rfl rfl⟩
  | allocSFail k st size label kind purpose layout exec owner h1 h2 =>
    rw [hR size List.mem_cons_self] at h2
    rw [hR size List.mem_cons_self, hL size List.mem_cons_self, hl, hd]
    exact ⟨_, .allocSFail k st size label kind purpose layout exec owner h1 h2, h.granted k st _ _ rfl rfl⟩
  | allocSFresh k st size label kind purpose layout exec base gen owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have e1 := hR size List.mem_cons_self
    have e2 := hL size List.mem_cons_self
    rw [e1] at h2 h3 h4 h5 h6 h7
    rw [e1, e2, hl, hd]
    exact ⟨_, .allocSFresh k st size label kind purpose layout exec base gen owner content h0 h1 h2 h3 h4 h5 h6 h7 h8
        h9,
      h.granted k st _ _ rfl rfl⟩
  | allocP k st pages label purpose base gen owner h1 h2 h3 h4 h5 h6 h7 =>
    have e1 := hR pages List.mem_cons_self
    have e2 := hL pages List.mem_cons_self
    rw [e1] at h2 h4 h5 h6
    rw [e1, e2, hl, hd]
    exact ⟨_, .allocP k st pages label purpose base gen owner h1 h2 h3 h4 h5 h6 h7, h.granted k st _ _ rfl rfl⟩
  | allocPFail k st pages label purpose owner h1 =>
    rw [hR pages List.mem_cons_self, hL pages List.mem_cons_self, hl, hd]
    exact ⟨_, .allocPFail k st pages label purpose owner h1, h.granted k st _ _ rfl rfl⟩
  | allocPFresh k st pages label purpose base gen owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have e1 := hR pages List.mem_cons_self
    have e2 := hL pages List.mem_cons_self
    rw [e1] at h2 h4 h5 h6 h7
    rw [e1, e2, hl, hd]
    exact ⟨_, .allocPFresh k st pages label purpose base gen owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9,
      h.granted k st _ _ rfl rfl⟩
  | free k lb h1 =>
    rw [hC k List.mem_cons_self] at h1
    rw [hC k List.mem_cons_self, hM k List.mem_cons_self, hl, hd]
    exact ⟨_, .free k lb h1, h.next⟩
  | load r k off o ty w rf v lb h1 h2 h3 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr hR
    rw [ha] at h1
    rw [hC k List.mem_cons_self] at h3
    rw [ha, hw, Width.label_congr hL, hC k List.mem_cons_self, hM k List.mem_cons_self, hl, hd]
    exact ⟨_, .load r k off o ty w rf v lb h1 h2 h3, h.put r rfl rfl⟩
  | store k off v o ty w auth ai b old h1 h2 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hq : ∀ q ∈ w.regs off, q ∈ (w.regs off ++ [v]) ++ auth.toList :=
      fun q hq => List.mem_append_left _ (List.mem_append_left _ hq)
    have hv : v ∈ (w.regs off ++ [v]) ++ auth.toList :=
      List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr fun q h => hR q (hq q h)
    rw [ha, hw] at h2
    rw [ha, hw, Width.label_congr fun q h => hL q (hq q h), hC k List.mem_cons_self, hM k List.mem_cons_self, hL v hv,
      hR v hv, hl, hd]
    exact ⟨_, .store k off v o ty w auth ai b old (h1.same fun q hq => hR q (List.mem_append_right _ hq)) h2, h.next⟩
  | rmw op r k off v o ty w rf old lb b new n h1 h2 h3 h4 h5 h6 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hq : ∀ q ∈ w.regs off, q ∈ w.regs off ++ [v] ++ op.regs :=
      fun q hq => List.mem_append_left _ (List.mem_append_left _ hq)
    have hv : v ∈ w.regs off ++ [v] ++ op.regs :=
      List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hq' : ∀ e ∈ op.regs, e ∈ w.regs off ++ [v] ++ op.regs := fun e he => List.mem_append_right _ he
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr fun q h => hR q (hq q h)
    rw [ha] at h1
    rw [ha, hw] at h4
    rw [hw] at h5
    rw [hw, hR v hv, RmwOp.eval_congr fun e he => hR e (hq' e he)] at h6
    rw [hC k List.mem_cons_self] at h3
    rw [ha, hw, Width.label_congr fun q h => hL q (hq q h), RmwOp.label_congr fun e he => hL e (hq' e he),
      hC k List.mem_cons_self, hM k List.mem_cons_self, hL v hv, hl, hd]
    exact ⟨_, .rmw op r k off v o ty w rf old lb b new n h1 h2 h3 h4 h5 h6,
      h.found op r rfl rfl true fun e he => hL e (hq' e he)⟩
  | rmwFail op r k off v o ty w rf old lb g h1 h2 h3 h4 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hq : ∀ q ∈ w.regs off, q ∈ w.regs off ++ [v] ++ op.regs :=
      fun q hq => List.mem_append_left _ (List.mem_append_left _ hq)
    have hv : v ∈ w.regs off ++ [v] ++ op.regs :=
      List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hq' : ∀ e ∈ op.regs, e ∈ w.regs off ++ [v] ++ op.regs := fun e he => List.mem_append_right _ he
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr fun q h => hR q (hq q h)
    rw [ha] at h1
    rw [hw, hR v hv, RmwOp.eval_congr fun e he => hR e (hq' e he)] at h4
    rw [hC k List.mem_cons_self] at h3
    rw [ha, hw, Width.label_congr fun q h => hL q (hq q h), hC k List.mem_cons_self, hM k List.mem_cons_self, hl, hd]
    exact ⟨_, .rmwFail op r k off v o ty w rf old lb g h1 h2 h3 h4,
      h.found op r rfl rfl false fun e he => hL e (hq' e he)⟩
  | fence o => exact ⟨_, .fence o, h.next⟩
  | send q p lb ch rel auth ai h1 =>
    rw [hR q List.mem_cons_self, hL q List.mem_cons_self, hR p h0, hL p h0, hV p h0, hl]
    exact ⟨_, .send q p lb ch rel auth ai (h1.same fun r hq => hR r (h00 hq)), h.next⟩
  | ask q =>
    rw [hR q List.mem_cons_self]
    exact ⟨_, .ask q, h.next⟩
  | grant k dst auth ai h1 =>
    rw [hR dst List.mem_cons_self, hC k List.mem_cons_self, hM k List.mem_cons_self, hl]
    exact ⟨_, .grant k dst auth ai (h1.same fun r hq => hR r (List.mem_cons_of_mem _ hq)), h.next⟩
  | quarantine k =>
    rw [hC k List.mem_cons_self, hM k List.mem_cons_self, hl]
    exact ⟨_, .quarantine k, h.next⟩
  | revoke k =>
    rw [hC k List.mem_cons_self, hM k List.mem_cons_self, hl]
    exact ⟨_, .revoke k, h.next⟩
  | erase k =>
    rw [hC k List.mem_cons_self]
    exact ⟨_, .erase k, h.next⟩
  | persist k =>
    rw [hC k List.mem_cons_self]
    exact ⟨_, .persist k, h.next⟩
  | protect k =>
    rw [hC k List.mem_cons_self, hM k List.mem_cons_self, hl]
    exact ⟨_, .protect k, h.protectNext (hk k List.mem_cons_self)⟩
  | spawn st r d =>
    rw [hR r List.mem_cons_self, hL r List.mem_cons_self, hl]
    exact ⟨_, .spawn st r d, h.put st rfl rfl⟩
  | spawnFail st r d =>
    rw [hR r List.mem_cons_self, hL r List.mem_cons_self, hl]
    exact ⟨_, .spawnFail st r d, h.put st rfl rfl⟩
  | join r =>
    rw [hR r List.mem_cons_self]
    exact ⟨_, .join r, h.next⟩
  | switchDomain d =>
    rw [hl]
    exact ⟨_, .switchDomain d, h.cleared⟩
  | clock r v h1 => exact ⟨_, .clock r v h1, h.put r rfl (by rw [hl])⟩
  | crypto key nonce purpose algo nv ai nf h1 h2 =>
    rw [hC key List.mem_cons_self, hd]
    refine ⟨_, .crypto key nonce purpose algo nv ai nf (h1.same fun r hq => hR r hq) ?_, h.next⟩
    cases nonce with
    | none => cases nv <;> exact h2
    | some r =>
      have hn : t.cap r = u.cap r := hC r h0
      cases nv with
      | none => exact h2
      | some q => exact ⟨hn ▸ h2.1, h2.2⟩
  | wrap key dest =>
    rw [hC key List.mem_cons_self, hC dest h0]
    exact ⟨_, .wrap key dest, h.next⟩
  | lock l rank => exact ⟨_, .lock l rank, h.next⟩
  | lockWait l rank =>
    exact ⟨_, .lockWait l rank, ⟨⟨h.pc, h.msg, off_nil h.reg, off_nil h.cap⟩, off_nil h.lab, off_nil h.rel,
      off_nil h.capLab, h.msgLab, h.ctl⟩⟩
  | unlock l => exact ⟨_, .unlock l, h.next⟩
  | ctEq r a b va vb la lb v fa fb h1 h2 h3 h4 h5 h6 =>
    rw [hC a List.mem_cons_self] at h3 h5
    rw [hC b h0] at h4 h6
    rw [hC a List.mem_cons_self, hC b h0, hM a List.mem_cons_self, hM b h0, hl, hd]
    exact ⟨_, .ctEq r a b va vb la lb v fa fb h1 h2 h3 h4 h5 h6, h.putRel r rfl rfl rfl⟩
  | mark p => exact ⟨_, .mark p, h.next⟩
  | require p => exact ⟨_, .require p, h.next⟩
  | assert r =>
    rw [hR r List.mem_cons_self]
    exact ⟨_, .assert r, h.next⟩
  | share k dst =>
    rw [hR dst List.mem_cons_self, hC k List.mem_cons_self, hM k List.mem_cons_self, hl]
    exact ⟨_, .share k dst, h.next⟩
  | mac r key data p =>
    rw [hC key List.mem_cons_self, hM key List.mem_cons_self, hR data List.mem_cons_self,
      hL data List.mem_cons_self, hl, hd]
    exact ⟨_, .mac r key data p, h.putRel r rfl rfl rfl⟩
  | preempt r h1 h2 h3 h4 =>
    rw [hR r List.mem_cons_self] at h1 h2 h3 h4
    rw [hR r List.mem_cons_self, hL r List.mem_cons_self, hl]
    exact ⟨_, .preempt r h1 h2 h3 h4, h.put r rfl rfl⟩

end Gabbro.Core.Axiomatic
