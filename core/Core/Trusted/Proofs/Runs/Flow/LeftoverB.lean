module

public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Runs.Flow.Leftover
public import Core.Trusted.Proofs.Runs.Flow.TransientB
public import Core.Trusted.Proofs.Runs.Flow.WritesFirstRun

/-
  A transient run of B shows nothing of what a start left in a register, as over A (`Leftover`): the same script runs as
  long, takes the same time and leaves the same hardware state whatever the registers not yet written hold.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Two controls of B agree on their address, on the messages, on the numbers but those in `D` and on the handles but
    those in `K`. Labels may differ. -/
structure TCtl.SameBut (D K : Reg → Prop) (t u : TCtl) : Prop where
  pc : t.pc = u.pc
  msg : t.msg = u.msg
  reg : ∀ r, ¬ D r → t.reg r = u.reg r
  cap : ∀ k, ¬ K k → t.cap k = u.cap k

variable {D K : Reg → Prop} {t u : TCtl}

theorem TCtl.SameBut.symm (h : t.SameBut D K u) : u.SameBut D K t :=
  ⟨h.pc.symm, h.msg.symm, fun r hr => (h.reg r hr).symm, fun k hk => (h.cap k hk).symm⟩

theorem TCtl.SameBut.goto (h : t.SameBut D K u) {a b : Nat} (hab : a = b) (c c' : List (Nat × Nat)) :
    ({ t with pc := a, ctl := c } : TCtl).SameBut (fun r => D r ∧ r ∉ ([] : List Reg))
      (fun k => K k ∧ k ∉ ([] : List Reg)) { u with pc := b, ctl := c' } :=
  ⟨hab, h.msg, fun r hr => h.reg r fun hd => hr ⟨hd, List.not_mem_nil⟩,
    fun k hk => h.cap k fun hd => hk ⟨hd, List.not_mem_nil⟩⟩

theorem TCtl.SameBut.next (h : t.SameBut D K u) :
    t.next.SameBut (fun r => D r ∧ r ∉ ([] : List Reg)) (fun k => K k ∧ k ∉ ([] : List Reg)) u.next :=
  h.goto (congrArg (· + 1) h.pc) t.ctl u.ctl

theorem TCtl.SameBut.put (h : t.SameBut D K u) (r : Reg) {v v' : Nat} (hv : v = v') (a b : Nat) :
    (t.put r v a).next.SameBut (fun q => D q ∧ q ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg)) (u.put r v' b).next := by
  subst hv
  refine ⟨congrArg (· + 1) h.pc, h.msg, fun q hq => ?_, fun k hk => h.cap k fun hd => hk ⟨hd, List.not_mem_nil⟩⟩
  change (if q = r then v % 2 ^ 64 else t.reg q) = if q = r then v % 2 ^ 64 else u.reg q
  by_cases hr : q = r
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr]
    exact h.reg q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

theorem TCtl.SameBut.found (h : t.SameBut D K u) (op : RmwOp Reg) (r : Reg) {v v' : Nat} (hv : v = v') (a b : Nat)
    (made : Bool) : (t.found op r v a made).next.SameBut (fun q => D q ∧ q ∉ r :: op.regs)
      (fun k => K k ∧ k ∉ ([] : List Reg)) (u.found op r v' b made).next := by
  cases op with
  | cas e w =>
    subst hv
    refine ⟨congrArg (· + 1) h.pc, h.msg, fun q hq => ?_, fun k hk => h.cap k fun hd => hk ⟨hd, List.not_mem_nil⟩⟩
    change (if q = e then made.toNat % 2 ^ 64 else if q = r then v % 2 ^ 64 else t.reg q) =
      if q = e then made.toNat % 2 ^ 64 else if q = r then v % 2 ^ 64 else u.reg q
    by_cases h1 : q = e
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : q = r
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
      · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
        exact h.reg q fun hd => hq ⟨hd, fun hm => (List.mem_cons.mp hm).elim h2 fun h => h1 (List.mem_singleton.mp h)⟩
  | _ => exact h.put r hv a b

theorem TCtl.SameBut.putRel (h : t.SameBut D K u) (r : Reg) {v v' : Nat} (hv : v = v') (a b : Nat) (x y : Bool) :
    (t.putRel r v a x).next.SameBut (fun q => D q ∧ q ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg))
      (u.putRel r v' b y).next :=
  ⟨(h.put r hv a b).pc, h.msg, (h.put r hv a b).reg, (h.put r hv a b).cap⟩

theorem TCtl.SameBut.withCap (h : t.SameBut D K u) (k : Reg) {x y : Handle} (hx : x = y) (cl cl' : Reg → Nat) :
    ({ t with cap := fun r => if r = k then x else t.cap r, capLab := cl, pc := t.pc + 1 } : TCtl).SameBut
      (fun q => D q ∧ q ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ [k])
      { u with cap := fun r => if r = k then y else u.cap r, capLab := cl', pc := u.pc + 1 } := by
  subst hx
  refine ⟨congrArg (· + 1) h.pc, h.msg, fun q hq => h.reg q fun hd => hq ⟨hd, List.not_mem_nil⟩, fun q hq => ?_⟩
  change (if q = k then x else t.cap q) = if q = k then x else u.cap q
  by_cases hr : q = k
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr]
    exact h.cap q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

theorem TCtl.SameBut.granted (h : t.SameBut D K u) (k st : Reg) (x : Handle) :
    TCtl.SameBut (fun q => D q ∧ q ∉ [st]) (fun q => K q ∧ q ∉ [k])
      ({ t with cap := fun r => if r = k then x else t.cap r, pc := t.pc + 1 }.put st 1 0)
      ({ u with cap := fun r => if r = k then x else u.cap r, pc := u.pc + 1 }.put st 1 0) := by
  have h1 := h.withCap k (x := x) rfl t.capLab u.capLab
  refine ⟨h1.pc, h1.msg, fun q hq => ?_, h1.cap⟩
  change (if q = st then 1 % 2 ^ 64 else t.reg q) = if q = st then 1 % 2 ^ 64 else u.reg q
  by_cases hr : q = st
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr]
    exact h.reg q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

theorem TCtl.SameBut.protectNext (h : t.SameBut D K u) {k : Reg} (hk : ¬ K k) :
    (t.protectNext k).SameBut (fun r => D r ∧ r ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ ([] : List Reg))
      (u.protectNext k) := by
  refine ⟨congrArg (· + 1) h.pc, h.msg, h.next.reg, fun q hq => ?_⟩
  have h1 := h.next.cap q hq
  change (if (t.cap q).base = (t.cap k).base ∧ (t.cap q).gen = (t.cap k).gen then { t.cap q with write := false }
    else t.cap q) = if (u.cap q).base = (u.cap k).base ∧ (u.cap q).gen = (u.cap k).gen then
      { u.cap q with write := false } else u.cap q
  rw [show t.cap q = u.cap q from h1, h.cap k hk]

theorem TCtl.SameBut.lab {t u : TCtl} (h : t.SameBut D K u) (a b : Reg → Nat) :
    ({ t with lab := a } : TCtl).SameBut D K { u with lab := b } := ⟨h.pc, h.msg, h.reg, h.cap⟩

theorem TCtl.SameBut.addr (h : t.SameBut D K u) {k off : Reg} (hk : ¬ K k) (ho : ¬ D off) :
    t.addr k off = u.addr k off := by
  unfold TCtl.addr
  rw [h.cap k hk, h.reg off ho]

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {i : Nat}

theorem TCtl.SameBut.reaches (h : t.SameBut D K u) (x : Execution) (i : Nat) {ins : Instr}
    (hr : ∀ r ∈ ins.flow.2.1, ¬ D r) (hk : ∀ k ∈ ins.flow.2.2.2, ¬ K k) :
    t.touchAddr ins = u.touchAddr ins ∧ t.cellBases x i ins = u.cellBases x i ins := by
  have hR : ∀ r ∈ ins.flow.2.1, t.reg r = u.reg r := fun r h1 => h.reg r (hr r h1)
  have hC : ∀ k ∈ ins.flow.2.2.2, t.cap k = u.cap k := fun k h1 => h.cap k (hk k h1)
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  cases ins with
  | load r k off | store k off v | rmw op r k off v =>
    refine ⟨h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self), ?_⟩
    change [(t.cap k).base] = [(u.cap k).base]
    rw [hC k List.mem_cons_self]
  | free k | quarantine k | revoke k | erase k | persist k | protect k =>
    refine ⟨rfl, ?_⟩
    change [(t.cap k).base, (x.cellsAt i (t.cap k).base).elim 0 Prod.fst] = [(u.cap k).base, _]
    rw [hC k List.mem_cons_self]
  | grant k dst auth =>
    refine ⟨rfl, ?_⟩
    change [(t.cap k).base, (x.cellsAt i (t.cap k).base).elim 0 Prod.fst, t.reg dst] = [(u.cap k).base, _, _]
    rw [hC k List.mem_cons_self, hR dst List.mem_cons_self]
  | share k dst =>
    refine ⟨rfl, ?_⟩
    change [(t.cap k).base, (x.cellsAt i (t.cap k).base).elim 0 Prod.fst, t.reg dst] = [(u.cap k).base, _, _]
    rw [hC k List.mem_cons_self, hR dst List.mem_cons_self]
  | preempt r =>
    refine ⟨rfl, ?_⟩
    change [t.reg r, (x.heldList (t.reg r) i).length] = [u.reg r, _]
    rw [hR r List.mem_cons_self]
  | pick k r | ask r | take k r | spawn k r d | join r =>
    refine ⟨rfl, ?_⟩
    change [t.reg r] = [u.reg r]
    rw [hR r List.mem_cons_self]
  | ctEq r a b | wrap a b =>
    refine ⟨rfl, ?_⟩
    change [(t.cap a).base, (t.cap b).base] = [(u.cap a).base, (u.cap b).base]
    rw [hC a List.mem_cons_self, hC b h0]
  | mac r key data p =>
    refine ⟨rfl, ?_⟩
    change [(t.cap key).base] = [(u.cap key).base]
    rw [hC key List.mem_cons_self]
  | crypto key nonce p algo =>
    refine ⟨rfl, ?_⟩
    change (t.cap key).base :: _ = (u.cap key).base :: _
    rw [hC key List.mem_cons_self]
    cases nonce with
    | none => rfl
    | some n =>
      change _ :: [(t.cap n).base] = _ :: [(u.cap n).base]
      rw [hC n h0]
  | _ => exact ⟨rfl, rfl⟩

theorem TCtl.SameBut.dur (hh : hw.ReadsOnly) (h : t.SameBut D K u) {ins : Instr} (hr : ∀ r ∈ ins.flow.2.1, ¬ D r)
    (hk : ∀ k ∈ ins.flow.2.2.2, ¬ K k) (w : Nat) : hw.dur ins w (t.view x i ins) = hw.dur ins w (u.view x i ins) :=
  hh.dur ins w _ _ h.pc (h.reaches x i hr hk).1 (h.reaches x i hr hk).2 fun r h1 => h.reg r (hr r h1)

theorem TCtl.SameBut.touch (hh : hw.ReadsOnly) (h : t.SameBut D K u) {ins : Instr} (hr : ∀ r ∈ ins.flow.2.1, ¬ D r)
    (hk : ∀ k ∈ ins.flow.2.2.2, ¬ K k) {t' u' : TCtl} {N : Reg → Prop}
    (h' : t'.SameBut (fun r => D r ∧ r ∉ ins.flow.1) N u') (w : Nat) :
    hw.touch w ins (t.touchOf x i t' ins) = hw.touch w ins (u.touchOf x i u' ins) := by
  refine hh.touch ins w _ _ h.pc h'.pc (h.reaches x i hr hk).1 (h.reaches x i hr hk).2 ?_
    (fun r h1 => h.reg r (hr r h1)) fun r h1 => h'.reg r fun hd => hd.2 h1
  change t'.takenPayload ins = u'.takenPayload ins
  cases ins with
  | take a q => exact congrArg (fun f : Reg → Option (Nat × Message) => ((f a).map (·.2.payload)).getD 0) h'.msg
  | _ => rfl

theorem AuthIdx.same {a : Option Reg} {j : Option Nat} (h : AuthIdx x c i t a j)
    (hR : ∀ q ∈ a.toList, t.reg q = u.reg q) : AuthIdx x c i u a j := by
  cases a with
  | none => exact h
  | some q =>
    have hq : t.reg q = u.reg q := hR q List.mem_cons_self
    simp only [AuthIdx, hq] at h ⊢
    exact h

/-- A silent instruction that reads agreeing registers does the same from both controls. -/
theorem Silent.sameBut (h : t.SameBut D K u) {f : Nat → Nat → Nat} {n : Nat} {ins : Instr} {t' : TCtl}
    (hr : ∀ r ∈ ins.flow.2.1, ¬ D r) (he : Silent x f c n t ins t') : ∃ u', Silent x f c n u ins u' ∧
      t'.SameBut (fun q => D q ∧ q ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) u' := by
  have hR : ∀ q ∈ ins.flow.2.1, t.reg q = u.reg q := fun q h1 => h.reg q (hr q h1)
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  cases he with
  | const r v => exact ⟨_, .const r v, h.put r rfl _ _⟩
  | arith o r a b => exact ⟨_, .arith o r a b, h.put r (by rw [hR a List.mem_cons_self, hR b h0]) _ _⟩
  | hash r a b => exact ⟨_, .hash r a b, h.put r (by rw [hR a List.mem_cons_self, hR b h0]) _ _⟩
  | jump k => exact ⟨_, .jump k, h.goto rfl t.ctl u.ctl⟩
  | branchTaken r k h1 =>
    exact ⟨_, .branchTaken r k (by rw [← hR r List.mem_cons_self]; exact h1), h.goto rfl _ _⟩
  | branchNext r k h1 =>
    exact ⟨_, .branchNext r k (by rw [← hR r List.mem_cons_self]; exact h1), h.goto (congrArg (· + 1) h.pc) _ _⟩
  | take m q j msg h1 h2 h3 h4 h5 h7 h6 =>
    refine ⟨_, .take m q j msg h1 (by rw [← hR q List.mem_cons_self]; exact h2) h3 h4
      (by rw [← hR q List.mem_cons_self]; exact h5) (by rw [← hR q List.mem_cons_self]; exact h7) h6, ⟨congrArg
        (· + 1) h.pc, ?_, h.next.reg, h.next.cap⟩⟩
    change (fun r => if r = m then _ else t.msg r) = fun r => if r = m then _ else u.msg r
    rw [h.msg]
  | takeNone m q h1 h6 =>
    refine ⟨_, .takeNone m q (by rw [← hR q List.mem_cons_self]; exact h1) h6,
      ⟨congrArg (· + 1) h.pc, ?_, h.next.reg, h.next.cap⟩⟩
    change (fun r => if r = m then _ else t.msg r) = fun r => if r = m then _ else u.msg r
    rw [h.msg]
  | msgPresent r m => exact ⟨_, .msgPresent r m, h.put r (by rw [h.msg]) _ _⟩
  | msgPayload r m => exact ⟨_, .msgPayload r m, h.put r (by rw [h.msg]) _ _⟩
  | pick k j h6 => exact ⟨_, .pick k j h6, h.withCap k (by rw [hR j List.mem_cons_self]) _ _⟩
  | flushTiming => exact ⟨_, .flushTiming, h.next⟩

/-- An instruction with an event that reads agreeing registers does the same from both controls, forwards the same
    stores and reads the same updates. -/
theorem Emits.sameBut (h : t.SameBut D K u) {dur dur' : Instr → Nat} {ins : Instr} {e : Ev} {t' : TCtl} {b f : Bool}
    (hr : ∀ r ∈ ins.flow.2.1, ¬ D r) (hk : ∀ k ∈ ins.flow.2.2.2, ¬ K k) (hi : ins.transient b f = true)
    (hp : ins.passable = false) (hcl : ∀ cr, ins ≠ .clock cr) (hf : e.refused = false)
    (he : Emits x hw dur c i t ins e t') : ∃ e' u', Emits x hw dur' c i u ins e' u' ∧
      t'.SameBut (fun q => D q ∧ q ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) u' ∧ e.stores = e'.stores ∧
      e'.refused = false ∧ (∀ w, e'.ReadsFrom w → e.ReadsFrom w) ∧
      ∀ dr pre, e.RfVisible dr pre → e'.RfVisible dr pre := by
  have hR : ∀ q ∈ ins.flow.2.1, t.reg q = u.reg q := fun q h1 => h.reg q (hr q h1)
  have hC : ∀ k ∈ ins.flow.2.2.2, t.cap k = u.cap k := fun k h1 => h.cap k (hk k h1)
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  cases he with
  | load r k off o ty w rf v lb h1 h2 h3 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr fun q hq => hR q hq
    refine ⟨_, _, .load r k off o ty w rf v lb (ha ▸ h1) h2 (hC k List.mem_cons_self ▸ h3),
      h.put r (by rw [hw]) _ _, rfl, rfl, fun _ h => h, fun dr pre hv => ⟨fun hn => ?_, nofun⟩⟩
    change rf = visibleUpdate dr pre (u.addr k off) (w.bytes u.reg)
    rw [← ha, ← hw]
    exact hv.1 hn
  | store k off v o ty w auth ai b old h1 h4 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr fun q hq =>
      hR q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hv0 : t.reg v = u.reg v := hR v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    refine ⟨_, _, .store k off v o ty w auth ai b old
      (h1.same fun q hq => hR q (List.mem_append_right _ hq)) (by rw [← ha, ← hw]; exact h4), h.next, ?_,
      rfl, fun _ h => h, fun dr pre hv => ⟨fun hn => absurd rfl hn, fun hn hp => ?_⟩⟩
    · change [(t.addr k off, (w.bytes t.reg).set old (t.reg v))] = [(u.addr k off, (w.bytes u.reg).set old (u.reg v))]
      rw [ha, hw, hv0]
    · change b = visibleUpdate dr pre (u.addr k off)
      rw [← ha]
      exact hv.2 hn (by rw [← hw] at hp; exact hp)
  | rmw op r k off v o ty w rf old lb b new n h1 h2 h3 h4 h5 h6 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr fun q hq =>
      hR q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hv0 : t.reg v = u.reg v := hR v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have he0 := RmwOp.eval_congr (op := op) (ρ := t.reg) (ρ' := u.reg) fun e he => hR e (List.mem_append_right _ he)
    refine ⟨_, _, .rmw op r k off v o ty w rf old lb b new n (ha ▸ h1) h2 (hC k List.mem_cons_self ▸ h3)
      (by rw [← ha, ← hw]; exact h4) (by rw [← hw]; exact h5) (by rw [← hw, ← hv0, ← he0]; exact h6),
      h.found op r (by rw [hw]) _ _ true, ?_, hf, fun _ h => h, fun dr pre hv => ⟨fun hn => ?_, fun hn hp => ?_⟩⟩
    · change [(t.addr k off, (w.bytes t.reg).set new n)] = [(u.addr k off, (w.bytes u.reg).set new n)]
      rw [ha, hw]
    · change rf = visibleUpdate dr pre (u.addr k off) (w.bytes u.reg)
      rw [← ha, ← hw]
      exact hv.1 hn
    · change b = visibleUpdate dr pre (u.addr k off)
      rw [← ha]
      exact hv.2 hn (by rw [← hw] at hp; exact hp)
  | rmwFail op r k off v o ty w rf old lb g h1 h2 h3 h4 =>
    have ha : t.addr k off = u.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hw : w.bytes t.reg = w.bytes u.reg := Width.bytes_congr fun q hq =>
      hR q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hv0 : t.reg v = u.reg v := hR v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have he0 := RmwOp.eval_congr (op := op) (ρ := t.reg) (ρ' := u.reg) fun e he => hR e (List.mem_append_right _ he)
    refine ⟨_, _, .rmwFail op r k off v o ty w rf old lb g (ha ▸ h1) h2 (hC k List.mem_cons_self ▸ h3)
      (by rw [← hw, ← hv0, ← he0]; exact h4), h.found op r (by rw [hw]) _ _ false, rfl, hf, fun _ h => h,
      fun dr pre hv => ⟨fun hn => ?_, nofun⟩⟩
    change rf = visibleUpdate dr pre (u.addr k off) (w.bytes u.reg)
    rw [← ha, ← hw]
    exact hv.1 hn
  | ctEq r a b va vb la lb v fa fb h1 h2 h3 h4 h5 h6 =>
    have ha := hC a List.mem_cons_self
    have hb := hC b h0
    refine ⟨_, _, .ctEq r a b va vb la lb v fa fb h1 h2 (ha ▸ h3) (hb ▸ h4) (ha ▸ h5) (hb ▸ h6),
      h.putRel r rfl _ _ _ _, rfl,
      rfl, fun _ h => h, fun dr pre hv => ?_⟩
    change fa = visibleUpdate dr pre (u.cap a).base ∧ fb = visibleUpdate dr pre (u.cap b).base
    rw [← ha, ← hb]
    exact hv
  | crypto key nonce p algo nv ai nf h1 h2 =>
    refine ⟨_, _, .crypto key nonce p algo nv ai nf (h1.same hR) ?_, h.next, rfl, rfl, fun _ h => h,
      fun _ _ h => h⟩
    cases nonce with
    | none => cases nv <;> exact h2
    | some n =>
      cases nv with
      | none => exact h2
      | some p =>
        change p.1 = (u.cap n).base ∧ _
        rw [← hC n h0]
        exact h2
  | free k lb h1 =>
    exact ⟨_, _, .free k lb (hC k List.mem_cons_self ▸ h1), h.next, rfl, rfl, fun _ h => h,
      fun _ _ h => h⟩
  | send q p lb ch rel auth ai h1 =>
    exact ⟨_, _, .send q p lb ch rel auth ai
      (h1.same fun q hq => hR q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))), h.next, rfl, rfl,
      fun _ h => h, fun _ _ h => h⟩
  | grant k dst auth ai h1 =>
    exact ⟨_, _, .grant k dst auth ai (h1.same fun q hq => hR q (List.mem_cons_of_mem _ hq)), h.next, rfl,
      rfl, fun _ h => h, fun _ _ h => h⟩
  | protect k =>
    exact ⟨_, _, .protect k, h.protectNext (hk k List.mem_cons_self), rfl, rfl, fun _ h => h,
      fun _ _ h => h⟩
  | spawn st r d =>
    exact ⟨_, _, .spawn st r d, h.put st rfl _ _, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | spawnFail => exact nomatch hf
  | switchDomain d =>
    exact ⟨_, _, .switchDomain d, ⟨congrArg (· + 1) h.pc, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl,
      rfl, fun _ h => h, fun _ _ h => h⟩
  | clock => exact (hcl _ rfl).elim
  | mac r key data p =>
    exact ⟨_, _, .mac r key data p, h.putRel r (by rw [hC key List.mem_cons_self, hR data List.mem_cons_self]) _ _ _ _,
      rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | fence o => exact ⟨_, _, .fence o, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | ask q => exact ⟨_, _, .ask q, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | quarantine k => exact ⟨_, _, .quarantine k, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | revoke k => exact ⟨_, _, .revoke k, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | erase k => exact ⟨_, _, .erase k, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | persist k => exact ⟨_, _, .persist k, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | wrap key dest => exact ⟨_, _, .wrap key dest, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | unlock l => exact ⟨_, _, .unlock l, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | mark p => exact ⟨_, _, .mark p, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | require p => exact ⟨_, _, .require p, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | assert r => exact ⟨_, _, .assert r, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | share k dst => exact ⟨_, _, .share k dst, h.next, rfl, rfl, fun _ h => h, fun _ _ h => h⟩
  | join | lock | lockWait => cases hp
  | _ => cases hi

theorem TCtl.SameBut.fits (h : t.SameBut D K u) (hr : ∀ ins, code.instr u.pc = some ins →
    (∀ r ∈ ins.flow.2.1, ¬ D r) ∧ ∀ k ∈ ins.flow.2.2.2, ¬ K k) {fw : List (Nat × Nat)} {ch : TChoice}
    (hf : ch.FitsB x code hw c i fw u) : ch.FitsB x code hw c i fw t := by
  have ha : ∀ {r k off : Reg} {o : Order} {ty : Nat} {w : Width}, code.instr u.pc = some (.load r k off o ty w) →
      u.addr k off = t.addr k off := fun hi =>
    (h.addr ((hr _ hi).2 _ List.mem_cons_self) ((hr _ hi).1 _ List.mem_cons_self)).symm
  have hpc := h.pc
  cases ch with
  | stale idx =>
    obtain ⟨r, k, off, o, ty, w, c', a', v, f, hi, hb, hg⟩ := hf
    refine ⟨r, k, off, o, ty, w, c', a', v, f, hpc ▸ hi, hb, hg.imp_left fun h1 => ⟨h1.1, h1.2.1.trans (ha hi), h1.2.2⟩⟩
  | forward idx =>
    obtain ⟨r, k, off, o, ty, w, a', v, hi, hb, hg⟩ := hf
    exact ⟨r, k, off, o, ty, w, a', v, hpc ▸ hi, hb, hg.imp_left fun h1 => h1.trans (ha hi)⟩
  | _ =>
    revert hf
    unfold TChoice.FitsB
    rw [hpc]
    exact id

/-- A transient run of B from an address reached with the number registers `D` and the handle registers `K` not written
    shows nothing of them, as over A. -/
theorem _root_.Gabbro.Core.Ref.Code.WritesFirst.transientOfB (hc : code.WritesFirst) (hh : hw.ReadsOnly)
    (hf : FollowsText hw) {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n w w' ds : Nat} {t : TCtl}
    {sc : List TChoice} (h : TransientB x code hw c i done fw n t w w' ds sc) : ∀ {D K : Reg → Prop} {u : TCtl},
      code.Unwritten D K t.pc → t.SameBut D K u → TransientB x code hw c i done fw n u w w' ds sc := by
  have hs1 : ¬ (hw.bufferSampling = true ∨ hw.specFollowsCode = false) := by
    rw [hf.buffers, hf.code.1]
    rintro (h | h) <;> cases h
  induction h with
  | done => exact fun _ _ => .done
  | squash hn =>
    exact fun hu hs => .squash fun hx => hn (hs.fits (fun i hi => hc _ _ _ i hu (hs.pc ▸ hi)) hx)
  | @silent done fw n t t' ins w w' ds sc lab hi ht hp he _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    obtain ⟨u', he', hs'⟩ := he.sameBut hs hr
    have ih' := ih (.next hu hi he.goes_on) (hs'.lab lab lab)
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .silent lab (hs.pc ▸ hi) ht hp he' ih'
  | @emit done fw n t t' ins e w w' ds sc lab hi ht hp hcl hsf he hrf hv _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    obtain ⟨e', u', he', hs', hst, hsf', hrf', hv'⟩ :=
      he.sameBut (dur' := fun ins' => hw.dur ins' w (u.view x i ins')) hs hr hk ht hp hcl hsf
    have hg : t'.pc ∈ ins.succs t.pc ∨ t'.pc = t.pc + 1 := by
      cases he <;> first
        | exact Or.inr rfl
        | exact Or.inr (congrArg (· + 1) TCtl.found_pc)
        | cases hp
    have ih' := ih (.next hu hi hg) (hs'.lab lab lab)
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs', hst] at ih'
    rw [hs.dur hh hr hk]
    exact .emit lab (hs.pc ▸ hi) ht hp hcl hsf' he' (fun w h => hrf w (hrf' w h)) (hv' _ _ hv) ih'
  | @clock done fw n t w w' ds cr v sc lab hi ht hp hv _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.put cr (rfl : v = v) 0 0
    have ih' := ih (.next hu hi (Or.inr rfl)) (hs'.lab lab lab)
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .clock lab (hs.pc ▸ hi) ht hp hv ih'
  | @stale done fw n t w w' ds r k off o ty v lb j wd f c' l' sc idx hi hg hb hv _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.put r (congrArg (Bytes.get · v) (Width.bytes_congr fun q h => hs.reg q (hr q h))) lb lb
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .stale idx (hs.pc ▸ hi) (hg.imp_left fun h1 => ⟨h1.1,
      h1.2.1.trans (hs.addr (hk _ List.mem_cons_self) (hr _ List.mem_cons_self)), h1.2.2⟩) hb hv ih'
  | @redirect done fw n t w w' ds sc pc' hr _ ih =>
    intro D K u hu hs
    refine .redirect pc' (by rw [← hs.pc]; exact hr) ?_
    rcases hr hf.code with ⟨r, k, hi, hpc⟩ | ⟨k, hi, hpc⟩
    · exact ih (.next hu hi (hpc.imp_left fun h => by rw [h]; exact List.mem_cons_self)) (hs.goto rfl t.ctl u.ctl)
    · exact ih (.next hu hi (Or.inr hpc)) (hs.goto rfl t.ctl u.ctl)
  | @forward done fw n t w w' ds r k off o ty v lb wd a' sc idx hi hb hg _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.put r (congrArg (Bytes.get · v) (Width.bytes_congr fun q h => hs.reg q (hr q h))) lb lb
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .forward idx (hs.pc ▸ hi) hb (hg.imp_left fun h1 =>
      h1.trans (hs.addr (hk _ List.mem_cons_self) (hr _ List.mem_cons_self))) ih'
  | @pass done fw n t w w' ds ins sc hi hp _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' : t.next.SameBut (fun q => D q ∧ q ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) u.next := by
      rw [(Instr.passed_writes hp).1, (Instr.passed_writes hp).2]
      exact hs.next
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .pass (hs.pc ▸ hi) hp ih'
  | @alloc done fw n t w w' ds k size lb kd p ly ex sc base hi _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.withCap k (rfl : (⟨base, 0, true⟩ : Handle) = _) t.capLab u.capLab
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .alloc base (hs.pc ▸ hi) ih'
  | @allocS done fw n t w w' ds k st size lb kd p ly ex sc base hi _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.granted k st ⟨base, 0, true⟩
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .allocS base (hs.pc ▸ hi) ih'
  | @allocP done fw n t w w' ds k st pages lb p sc base hi _ ih =>
    intro D K u hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.granted k st ⟨base, 0, true⟩
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .allocP base (hs.pc ▸ hi) ih'
  | current a hi hg => exact (hs1 hg).elim
  | regSample c' rr hi hg => exact (hs1 hg).elim
  | divStale c' rr hi ho hg =>
    refine (hg.elim (fun h => hs1 (Or.inl h)) fun h => h.elim (fun h => hs1 (Or.inr h)) fun h => ?_).elim
    rw [hf.div] at h
    cases h

/-- So on the hardware of the rows a text with a secret selects (12 and 15). -/
theorem _root_.Gabbro.Core.Ref.Code.WritesFirst.transientB (hc : code.WritesFirst) (h12 : (catalogue 12).holds hw) (h15
    : (catalogue 15).holds hw) {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n w w' ds : Nat} {t u : TCtl} {sc :
    List TChoice} (h : TransientB x code hw c i done fw n t w w' ds sc) {D K : Reg → Prop} (hu : code.Unwritten D K
    t.pc) (hs : t.SameBut D K u) : TransientB x code hw c i done fw n u w w' ds sc :=
  hc.transientOfB (.of_rows h15) (.of_rows h12 h15) h hu hs

end Gabbro.Core.Axiomatic
