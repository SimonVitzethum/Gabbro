module

public import Core.Trusted.Proofs.Runs.Flow.LeftoverB

/-
  An instruction of B that reads agreeing registers from two controls that agree in their labels too makes the same
  event from both, labels and duration included. With the rule that a text writes every register before it reads it,
  what a start or a crash left in a register changes no event of a context.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Two controls of B agree (`TCtl.SameBut`), in the labels of what they agree on too, in the open branches and in the
    labels of the messages. What the last instruction owes may differ. -/
structure TCtl.Alike (D K : Reg → Prop) (t u : TCtl) : Prop extends TCtl.SameBut D K t u where
  lab : ∀ r, ¬ D r → t.lab r = u.lab r
  rel : ∀ r, ¬ D r → t.rel r = u.rel r
  capLab : ∀ k, ¬ K k → t.capLab k = u.capLab k
  msgLab : t.msgLab = u.msgLab
  ctl : t.ctl = u.ctl

variable {D K : Reg → Prop} {t u : TCtl}

theorem TCtl.Alike.ctlLab (h : t.Alike D K u) : t.ctlLab = u.ctlLab := by
  unfold TCtl.ctlLab
  rw [h.ctl]

/-- What agrees outside the registers `P` agrees outside those of them that are not in the empty list. -/
theorem off_nil {P : Reg → Prop} {f g : Reg → α} (h : ∀ r, ¬ P r → f r = g r) :
    ∀ r, ¬ (P r ∧ r ∉ ([] : List Reg)) → f r = g r := fun r hr => h r fun hd => hr ⟨hd, List.not_mem_nil⟩

/-- Where both take the same value in `r`, they agree outside the other registers. -/
theorem off_one {P : Reg → Prop} {f g : Reg → α} (h : ∀ r, ¬ P r → f r = g r) (r : Reg) {a b : α} (hab : a = b) :
    ∀ q, ¬ (P q ∧ q ∉ [r]) → (if q = r then a else f q) = if q = r then b else g q := by
  intro q hq
  by_cases hr : q = r
  · rw [if_pos hr, if_pos hr, hab]
  · rw [if_neg hr, if_neg hr]
    exact h q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

theorem TCtl.Alike.goto (h : t.Alike D K u) {a b : Nat} (hab : a = b) {l l' : List (Nat × Nat)} (hl : l = l') :
    ({ t with pc := a, ctl := l } : TCtl).Alike (fun r => D r ∧ r ∉ ([] : List Reg))
      (fun k => K k ∧ k ∉ ([] : List Reg)) { u with pc := b, ctl := l' } :=
  ⟨h.toSameBut.goto hab l l', off_nil h.lab, off_nil h.rel, off_nil h.capLab, h.msgLab, hl⟩

theorem TCtl.Alike.next (h : t.Alike D K u) :
    t.next.Alike (fun r => D r ∧ r ∉ ([] : List Reg)) (fun k => K k ∧ k ∉ ([] : List Reg)) u.next :=
  h.goto (congrArg (· + 1) h.pc) h.ctl

theorem TCtl.Alike.put (h : t.Alike D K u) (r : Reg) {v v' a b : Nat} (hv : v = v') (hl : a = b) :
    (t.put r v a).next.Alike (fun q => D q ∧ q ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg)) (u.put r v' b).next :=
  ⟨h.toSameBut.put r hv a b, off_one h.lab r hl, off_one h.rel r rfl, off_nil h.capLab, h.msgLab, h.ctl⟩

theorem TCtl.Alike.found (h : t.Alike D K u) (op : RmwOp Reg) (r : Reg) {v v' a b : Nat} (hv : v = v') (hl : a = b)
    (made : Bool) (he : ∀ e ∈ op.regs, t.lab e = u.lab e) :
    (t.found op r v a made).next.Alike (fun q => D q ∧ q ∉ r :: op.regs) (fun k => K k ∧ k ∉ ([] : List Reg))
      (u.found op r v' b made).next := by
  cases op with
  | cas e w =>
    have two : ∀ {f g : Reg → Nat} {a b c d : Nat}, (∀ r, ¬ D r → f r = g r) → a = b → c = d →
        ∀ q, ¬ (D q ∧ q ∉ [r, e]) → (if q = e then c else if q = r then a else f q) =
          if q = e then d else if q = r then b else g q := fun h1 h2 h3 q hq =>
      off_one (off_one h1 r h2) e h3 q fun hd => hq ⟨hd.1.1, fun hm =>
        (List.mem_cons.mp hm).elim (fun h => hd.1.2 (h ▸ List.mem_cons_self)) hd.2⟩
    refine ⟨h.toSameBut.found (.cas e w) r hv a b made, two h.lab hl (by rw [hl, he e List.mem_cons_self]), ?_,
      off_nil h.capLab, h.msgLab, h.ctl⟩
    exact fun q hq => off_one (off_one h.rel r (rfl : false = false)) e (rfl : false = false) q fun hd =>
      hq ⟨hd.1.1, fun hm => (List.mem_cons.mp hm).elim (fun h => hd.1.2 (h ▸ List.mem_cons_self)) hd.2⟩
  | _ => exact h.put r hv hl

theorem TCtl.Alike.putRel (h : t.Alike D K u) (r : Reg) {v v' a b : Nat} {x y : Bool} (hv : v = v') (hl : a = b)
    (hx : x = y) : (t.putRel r v a x).next.Alike (fun q => D q ∧ q ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg))
      (u.putRel r v' b y).next :=
  ⟨h.toSameBut.putRel r hv a b x y, off_one h.lab r hl, off_one h.rel r hx, off_nil h.capLab, h.msgLab, h.ctl⟩

theorem TCtl.Alike.withCap (h : t.Alike D K u) (k : Reg) {x y : Handle} (hx : x = y) {a b : Nat} (hl : a = b) :
    ({ t with cap := fun r => if r = k then x else t.cap r, capLab := fun r => if r = k then a else t.capLab r,
              pc := t.pc + 1 } : TCtl).Alike
      (fun q => D q ∧ q ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ [k])
      { u with cap := fun r => if r = k then y else u.cap r, capLab := fun r => if r = k then b else u.capLab r,
               pc := u.pc + 1 } :=
  ⟨h.toSameBut.withCap k hx _ _, off_nil h.lab, off_nil h.rel, off_one h.capLab k hl, h.msgLab, h.ctl⟩

theorem TCtl.Alike.granted (h : t.Alike D K u) (k st : Reg) (x : Handle) (v : Nat) {a b a' b' : Nat} (hl : a = b)
    (hl' : a' = b') :
    TCtl.Alike (fun q => D q ∧ q ∉ [st]) (fun q => K q ∧ q ∉ [k])
      ({ t with cap := fun r => if r = k then x else t.cap r, capLab := fun r => if r = k then a else t.capLab r,
                pc := t.pc + 1 }.put st v a')
      ({ u with cap := fun r => if r = k then x else u.cap r, capLab := fun r => if r = k then b else u.capLab r,
                pc := u.pc + 1 }.put st v b') :=
  ⟨⟨congrArg (· + 1) h.pc, h.msg, off_one h.reg st rfl, off_one h.cap k rfl⟩, off_one h.lab st hl',
    off_one h.rel st rfl, off_one h.capLab k hl, h.msgLab, h.ctl⟩

theorem TCtl.Alike.protectNext (h : t.Alike D K u) {k : Reg} (hk : ¬ K k) :
    (t.protectNext k).Alike (fun r => D r ∧ r ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ ([] : List Reg))
      (u.protectNext k) :=
  ⟨h.toSameBut.protectNext hk, off_nil h.lab, off_nil h.rel, off_nil h.capLab, h.msgLab, h.ctl⟩

theorem TCtl.Alike.cleared (h : t.Alike D K u) :
    t.cleared.Alike (fun r => D r ∧ r ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ ([] : List Reg)) u.cleared :=
  ⟨⟨congrArg (· + 1) h.pc, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    rfl, rfl⟩

theorem TCtl.Alike.took (h : t.Alike D K u) (m : Reg) (p : Option (Nat × Message)) {a b : Nat} (hl : a = b) :
    ({ t with msg := fun r => if r = m then p else t.msg r, msgLab := fun r => if r = m then a else t.msgLab r,
              pc := t.pc + 1 } : TCtl).Alike
      (fun q => D q ∧ q ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ ([] : List Reg))
      { u with msg := fun r => if r = m then p else u.msg r, msgLab := fun r => if r = m then b else u.msgLab r,
               pc := u.pc + 1 } := by
  refine ⟨⟨congrArg (· + 1) h.pc, ?_, off_nil h.reg, off_nil h.cap⟩, off_nil h.lab, off_nil h.rel, off_nil h.capLab,
    ?_, h.ctl⟩
  · change (fun r => if r = m then p else t.msg r) = fun r => if r = m then p else u.msg r
    rw [h.msg]
  · change (fun r => if r = m then a else t.msgLab r) = fun r => if r = m then b else u.msgLab r
    rw [h.msgLab, hl]

theorem TCtl.Alike.branched (h : t.Alike D K u) {r : Reg} (hr : ¬ D r) {a b : Nat} (hab : a = b) :
    (t.branched r a).Alike (fun q => D q ∧ q ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ ([] : List Reg))
      (u.branched r b) := by
  refine h.goto hab ?_
  rw [h.lab r hr, h.ctl, h.pc]

theorem TCtl.Alike.atJoin (h : t.Alike D K u) (j : Nat → Option Nat) : (t.atJoin j).Alike D K (u.atJoin j) := by
  refine ⟨⟨h.pc, h.msg, h.reg, h.cap⟩, h.lab, h.rel, h.capLab, h.msgLab, ?_⟩
  change (t.ctl.filter fun e => j e.2 != some t.pc) = u.ctl.filter fun e => j e.2 != some u.pc
  rw [h.ctl, h.pc]

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {i : Nat}

/-- A silent instruction that reads agreeing registers does the same from both controls, labels included. -/
theorem Silent.alike (h : t.Alike D K u) {f : Nat → Nat → Nat} {n : Nat} {ins : Instr} {t' : TCtl}
    (hr : ∀ r ∈ ins.flow.2.1, ¬ D r) (he : Silent x f c n t ins t') : ∃ u', Silent x f c n u ins u' ∧
      t'.Alike (fun q => D q ∧ q ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) u' := by
  have hR : ∀ q ∈ ins.flow.2.1, t.reg q = u.reg q := fun q h1 => h.reg q (hr q h1)
  have hL : ∀ q ∈ ins.flow.2.1, t.lab q = u.lab q := fun q h1 => h.lab q (hr q h1)
  have hl := h.ctlLab
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  cases he with
  | const r v => exact ⟨_, .const r v, h.put r rfl hl⟩
  | arith o r a b =>
    exact ⟨_, .arith o r a b, h.put r (by rw [hR a List.mem_cons_self, hR b h0])
      (by rw [hL a List.mem_cons_self, hL b h0, hl])⟩
  | hash r a b =>
    exact ⟨_, .hash r a b, h.put r (by rw [hR a List.mem_cons_self, hR b h0])
      (by rw [hL a List.mem_cons_self, hL b h0, hl])⟩
  | jump k => exact ⟨_, .jump k, h.goto rfl h.ctl⟩
  | branchTaken r k h1 =>
    exact ⟨_, .branchTaken r k (by rw [← hR r List.mem_cons_self]; exact h1),
      h.branched (hr r List.mem_cons_self) rfl⟩
  | branchNext r k h1 =>
    exact ⟨_, .branchNext r k (by rw [← hR r List.mem_cons_self]; exact h1),
      h.branched (hr r List.mem_cons_self) (congrArg (· + 1) h.pc)⟩
  | take m q j msg h1 h2 h3 h4 h5 h7 h6 =>
    exact ⟨_, .take m q j msg h1 (by rw [← hR q List.mem_cons_self]; exact h2) h3 h4
      (by rw [← hR q List.mem_cons_self]; exact h5) (by rw [← hR q List.mem_cons_self]; exact h7) h6, h.took m _
        (by rw [hL q List.mem_cons_self, hl])⟩
  | takeNone m q h1 h6 =>
    exact ⟨_, .takeNone m q (by rw [← hR q List.mem_cons_self]; exact h1) h6,
      h.took m _ (by rw [hL q List.mem_cons_self, hl])⟩
  | msgPresent r m => exact ⟨_, .msgPresent r m, h.put r (by rw [h.msg]) (by rw [h.msgLab, hl])⟩
  | msgPayload r m => exact ⟨_, .msgPayload r m, h.put r (by rw [h.msg]) (by rw [h.msg, h.msgLab, hl])⟩
  | pick k j h6 =>
    exact ⟨_, .pick k j h6, h.withCap k (by rw [hR j List.mem_cons_self]) (by rw [hL j List.mem_cons_self, hl])⟩
  | flushTiming => exact ⟨_, .flushTiming, h.next⟩

end Gabbro.Core.Axiomatic
