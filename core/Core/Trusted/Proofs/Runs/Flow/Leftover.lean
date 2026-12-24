module

public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Runs.Flow.WritesFirst
public import Core.Trusted.Proofs.Runs.Flow.Determined

/-
  A transient run of A shows nothing of what a start left in a register: where the text writes every register before it
  reads it (`Code.WritesFirst`), on the hardware of rows 5, 12 and 15, the run takes the same time and leaves the same
  hardware state whatever the registers not yet written hold.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The time of an instruction and the hardware state it leaves depend on what it does: its address, the registers it
    reads and writes, the memory and the cells it reaches. -/
structure Hw.ReadsOnly (hw : Hw) : Prop where
  dur : ∀ i w (v v' : View), v.pc = v'.pc → v.addr = v'.addr → v.bases = v'.bases →
    (∀ r ∈ i.flow.2.1, v.reg r = v'.reg r) → hw.dur i w v = hw.dur i w v'
  touch : ∀ i w (v v' : Touch), v.pc = v'.pc → v.next = v'.next → v.addr = v'.addr → v.bases = v'.bases →
    v.taken = v'.taken → (∀ r ∈ i.flow.2.1, v.before r = v'.before r) → (∀ r ∈ i.flow.1, v.after r = v'.after r) →
    hw.touch w i v = hw.touch w i v'

/-- Row 15 says so. -/
theorem Hw.ReadsOnly.of_rows {hw : Hw} (h15 : (catalogue 15).holds hw) : hw.ReadsOnly :=
  ⟨h15.2.1, h15.2.2⟩

/-- Two controls agree on their address, on the messages, on the numbers but those in `D` and on the handles but those
    in `K`. Labels may differ. -/
structure Ctl.SameBut (D K : Reg → Prop) (l m : Ctl) : Prop where
  pc : l.pc = m.pc
  msg : l.msg = m.msg
  reg : ∀ r, ¬ D r → l.reg r = m.reg r
  cap : ∀ k, ¬ K k → l.cap k = m.cap k

variable {D K : Reg → Prop} {l m : Ctl}

theorem Ctl.SameBut.symm (h : l.SameBut D K m) : m.SameBut D K l :=
  ⟨h.pc.symm, h.msg.symm, fun r hr => (h.reg r hr).symm, fun k hk => (h.cap k hk).symm⟩

/-- Straight on, no register written. -/
theorem Ctl.SameBut.goto (h : l.SameBut D K m) {a b : Nat} (hab : a = b) (c c' : List (Nat × Nat)) :
    ({ l with pc := a, ctl := c } : Ctl).SameBut (fun r => D r ∧ r ∉ ([] : List Reg))
      (fun k => K k ∧ k ∉ ([] : List Reg)) { m with pc := b, ctl := c' } :=
  ⟨hab, h.msg, fun r hr => h.reg r fun hd => hr ⟨hd, List.not_mem_nil⟩,
    fun k hk => h.cap k fun hd => hk ⟨hd, List.not_mem_nil⟩⟩

theorem Ctl.SameBut.next (h : l.SameBut D K m) :
    l.next.SameBut (fun r => D r ∧ r ∉ ([] : List Reg)) (fun k => K k ∧ k ∉ ([] : List Reg)) m.next :=
  h.goto (congrArg (· + 1) h.pc) l.ctl m.ctl

/-- A number register written with the same value. -/
theorem Ctl.SameBut.set (h : l.SameBut D K m) (r : Reg) {v v' : Nat} (hv : v = v') (a b : Nat) :
    (l.set r v a).next.SameBut (fun q => D q ∧ q ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg)) (m.set r v' b).next := by
  subst hv
  refine ⟨congrArg (· + 1) h.pc, h.msg, fun q hq => ?_, fun k hk => h.cap k fun hd => hk ⟨hd, List.not_mem_nil⟩⟩
  change (if q = r then v % 2 ^ 64 else l.reg q) = if q = r then v % 2 ^ 64 else m.reg q
  by_cases hr : q = r
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr]
    exact h.reg q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

/-- A handle register written with the same handle. -/
theorem Ctl.SameBut.withCap (h : l.SameBut D K m) (k : Reg) {x y : Cap} (hx : x = y) :
    (l.withCap k x).SameBut (fun q => D q ∧ q ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ [k]) (m.withCap k y) := by
  subst hx
  refine ⟨congrArg (· + 1) h.pc, h.msg, fun q hq => h.reg q fun hd => hq ⟨hd, List.not_mem_nil⟩, fun q hq => ?_⟩
  change (if q = k then x else l.cap q) = if q = k then x else m.cap q
  by_cases hr : q = k
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr]
    exact h.cap q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

theorem Ctl.SameBut.found (h : l.SameBut D K m) (op : RmwOp Reg) (r : Reg) {v v' : Nat} (hv : v = v') (a b : Nat)
    (made : Bool) : (l.found op r v a made).next.SameBut (fun q => D q ∧ q ∉ r :: op.regs)
      (fun k => K k ∧ k ∉ ([] : List Reg)) (m.found op r v' b made).next := by
  cases op with
  | cas e w =>
    subst hv
    refine ⟨congrArg (· + 1) h.pc, h.msg, fun q hq => ?_, fun k hk => h.cap k fun hd => hk ⟨hd, List.not_mem_nil⟩⟩
    change (if q = e then made.toNat % 2 ^ 64 else if q = r then v % 2 ^ 64 else l.reg q) =
      if q = e then made.toNat % 2 ^ 64 else if q = r then v % 2 ^ 64 else m.reg q
    by_cases h1 : q = e
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : q = r
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
      · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
        exact h.reg q fun hd => hq ⟨hd, fun hm => (List.mem_cons.mp hm).elim h2 fun h => h1 (List.mem_singleton.mp h)⟩
  | _ => exact h.set r hv a b

theorem Ctl.SameBut.setRel (h : l.SameBut D K m) (r : Reg) {v v' : Nat} (hv : v = v') (a b : Nat) (x y : Bool) :
    (l.setRel r v a x).next.SameBut (fun q => D q ∧ q ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg))
      (m.setRel r v' b y).next :=
  ⟨(h.set r hv a b).pc, h.msg, (h.set r hv a b).reg, (h.set r hv a b).cap⟩

theorem Ctl.SameBut.withCapLab (h : l.SameBut D K m) (k : Reg) {x y : Cap} (hx : x = y) (a b : Nat) :
    ((l.withCap k x).withCapLab k a).SameBut (fun q => D q ∧ q ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ [k])
      ((m.withCap k y).withCapLab k b) :=
  ⟨(h.withCap k hx).pc, h.msg, (h.withCap k hx).reg, (h.withCap k hx).cap⟩

/-- Both, as an allocation that reports success does transiently. -/
theorem Ctl.SameBut.granted (h : l.SameBut D K m) (k st : Reg) (x : Cap) :
    ((l.withCap k x).set st 1 0).SameBut (fun q => D q ∧ q ∉ [st]) (fun q => K q ∧ q ∉ [k])
      ((m.withCap k x).set st 1 0) := by
  have h1 := h.withCap k (x := x) rfl
  refine ⟨h1.pc, h1.msg, fun q hq => ?_, h1.cap⟩
  change (if q = st then 1 % 2 ^ 64 else l.reg q) = if q = st then 1 % 2 ^ 64 else m.reg q
  by_cases hr : q = st
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr]
    exact h.reg q fun hd => hq ⟨hd, fun hm => hr (List.mem_singleton.mp hm)⟩

theorem Ctl.SameBut.protectNext (h : l.SameBut D K m) {k : Reg} (hk : ¬ K k) :
    (l.protectNext k).SameBut (fun r => D r ∧ r ∉ ([] : List Reg)) (fun q => K q ∧ q ∉ ([] : List Reg))
      (m.protectNext k) := by
  refine ⟨congrArg (· + 1) h.pc, h.msg, h.next.reg, fun q hq => ?_⟩
  have h1 := h.next.cap q hq
  change (if (l.cap q).loc = (l.cap k).loc ∧ (l.cap q).gen = (l.cap k).gen then { l.cap q with write := false }
    else l.cap q) = if (m.cap q).loc = (m.cap k).loc ∧ (m.cap q).gen = (m.cap k).gen
    then { m.cap q with write := false } else m.cap q
  rw [show l.cap q = m.cap q from h1, h.cap k hk]

variable {hw : Hw} {s : State} {c : Ctx} {tl : List (Ctx × Nat)}

theorem Ctl.SameBut.addr (h : l.SameBut D K m) {k off : Reg} (hk : ¬ K k) (ho : ¬ D off) :
    l.addr k off = m.addr k off := by
  unfold Ctl.addr
  rw [h.cap k hk, h.reg off ho]

/-- An instruction that reads agreeing registers reaches the same memory and the same cells. -/
theorem Ctl.SameBut.reaches (h : l.SameBut D K m) (s : State) {i : Instr} (hr : ∀ r ∈ i.flow.2.1, ¬ D r)
    (hk : ∀ k ∈ i.flow.2.2.2, ¬ K k) : touchAddr l i = touchAddr m i ∧ cellBases s l i = cellBases s m i := by
  have hR : ∀ r ∈ i.flow.2.1, l.reg r = m.reg r := fun r h1 => h.reg r (hr r h1)
  have hC : ∀ k ∈ i.flow.2.2.2, l.cap k = m.cap k := fun k h1 => h.cap k (hk k h1)
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  cases i with
  | load r k off | store k off v | rmw op r k off v =>
    refine ⟨h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self), ?_⟩
    change [(l.cap k).loc] = [(m.cap k).loc]
    rw [hC k List.mem_cons_self]
  | free k | quarantine k | revoke k | erase k | persist k | protect k =>
    refine ⟨rfl, ?_⟩
    change [(l.cap k).loc, (s.cells (l.cap k).loc).elim 0 Cell.size] = [(m.cap k).loc, _]
    rw [hC k List.mem_cons_self]
  | grant k dst auth =>
    refine ⟨rfl, ?_⟩
    change [(l.cap k).loc, (s.cells (l.cap k).loc).elim 0 Cell.size, l.reg dst] = [(m.cap k).loc, _, _]
    rw [hC k List.mem_cons_self, hR dst List.mem_cons_self]
  | share k dst =>
    refine ⟨rfl, ?_⟩
    change [(l.cap k).loc, (s.cells (l.cap k).loc).elim 0 Cell.size, l.reg dst] = [(m.cap k).loc, _, _]
    rw [hC k List.mem_cons_self, hR dst List.mem_cons_self]
  | preempt r =>
    refine ⟨rfl, ?_⟩
    change [l.reg r, (s.held (l.reg r)).length] = [m.reg r, _]
    rw [hR r List.mem_cons_self]
  | pick k r | ask r | take k r | spawn k r d | join r =>
    refine ⟨rfl, ?_⟩
    change [l.reg r] = [m.reg r]
    rw [hR r List.mem_cons_self]
  | ctEq r a b | wrap a b =>
    refine ⟨rfl, ?_⟩
    change [(l.cap a).loc, (l.cap b).loc] = [(m.cap a).loc, (m.cap b).loc]
    rw [hC a List.mem_cons_self, hC b h0]
  | mac r key data p =>
    refine ⟨rfl, ?_⟩
    change [(l.cap key).loc] = [(m.cap key).loc]
    rw [hC key List.mem_cons_self]
  | crypto key nonce p algo =>
    refine ⟨rfl, ?_⟩
    change (l.cap key).loc :: _ = (m.cap key).loc :: _
    rw [hC key List.mem_cons_self]
    cases nonce with
    | none => rfl
    | some n =>
      change _ :: [(l.cap n).loc] = _ :: [(m.cap n).loc]
      rw [hC n h0]
  | _ => exact ⟨rfl, rfl⟩

theorem Ctl.SameBut.dur (hh : hw.ReadsOnly) (h : l.SameBut D K m) {i : Instr} (hr : ∀ r ∈ i.flow.2.1, ¬ D r)
    (hk : ∀ k ∈ i.flow.2.2.2, ¬ K k) (w : Nat) : hw.dur i w (ctlView s l i) = hw.dur i w (ctlView s m i) :=
  hh.dur i w _ _ h.pc (h.reaches s hr hk).1 (h.reaches s hr hk).2 fun r h1 => h.reg r (hr r h1)

theorem Ctl.SameBut.touch (hh : hw.ReadsOnly) (h : l.SameBut D K m) {i : Instr} (hr : ∀ r ∈ i.flow.2.1, ¬ D r)
    (hk : ∀ k ∈ i.flow.2.2.2, ¬ K k) {l' m' : Ctl} {N : Reg → Prop}
    (h' : l'.SameBut (fun r => D r ∧ r ∉ i.flow.1) N m') (w : Nat) :
    hw.touch w i (touchOf s l l' i) = hw.touch w i (touchOf s m m' i) := by
  refine hh.touch i w _ _ h.pc h'.pc (h.reaches s hr hk).1 (h.reaches s hr hk).2 ?_ (fun r h1 => h.reg r (hr r h1))
    fun r h1 => h'.reg r fun hd => hd.2 h1
  change takenPayload l' i = takenPayload m' i
  cases i with
  | take a q => exact congrArg (fun f : Reg → Option Msg => ((f a).map (·.payload)).getD 0) h'.msg
  | _ => rfl

/-- An instruction of a transient run that reads agreeing registers does the same from both controls, forwards the same
    stores, and leaves the registers it writes agreeing. -/
theorem Exec.sameBut (h : l.SameBut D K m) {d d' : Nat} {i : Instr} {r : Option Step} {l' : Ctl} {b f : Bool}
    (hr : ∀ r ∈ i.flow.2.1, ¬ D r) (hk : ∀ k ∈ i.flow.2.2.2, ¬ K k) (hi : i.transient b f = true)
    (hp : i.passable = false) (hcl : ∀ cr, i ≠ .clock cr) (hf : r.any Step.refused = false)
    (he : Exec hw s c l d tl i r l') : ∃ r' m', Exec hw s c m d' tl i r' m' ∧
      l'.SameBut (fun q => D q ∧ q ∉ i.flow.1) (fun k => K k ∧ k ∉ i.flow.2.2.1) m' ∧
      Step.stores r = Step.stores r' ∧ r'.any Step.refused = false := by
  have hR : ∀ q ∈ i.flow.2.1, l.reg q = m.reg q := fun q h1 => h.reg q (hr q h1)
  have hC : ∀ k ∈ i.flow.2.2.2, l.cap k = m.cap k := fun k h1 => h.cap k (hk k h1)
  have h0 : ∀ {a b : Reg} {as : List Reg}, b ∈ a :: b :: as := List.mem_cons_of_mem _ List.mem_cons_self
  cases he with
  | const r n => exact ⟨_, _, .const r n, h.set r rfl _ _, rfl, rfl⟩
  | arith o r x y =>
    exact ⟨_, _, .arith o r x y, h.set r (by rw [hR x List.mem_cons_self, hR y h0]) _ _, rfl, rfl⟩
  | hash r x y =>
    exact ⟨_, _, .hash r x y, h.set r (by rw [hR x List.mem_cons_self, hR y h0]) _ _, rfl, rfl⟩
  | jump t => exact ⟨_, _, .jump t, h.goto rfl l.ctl m.ctl, rfl, rfl⟩
  | branchTaken r t h1 =>
    exact ⟨_, _, .branchTaken r t (by rw [← hR r List.mem_cons_self]; exact h1), h.goto rfl _ _, rfl,
      rfl⟩
  | branchNext r t h1 =>
    exact ⟨_, _, .branchNext r t (by rw [← hR r List.mem_cons_self]; exact h1), h.goto (congrArg (· + 1) h.pc) _ _, rfl,
      rfl⟩
  | load r k off o ty w =>
    exact ⟨_, _, .load r k off o ty w,
      h.set r (by rw [h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self), Width.bytes_congr hR]) _ _,
      rfl, rfl⟩
  | store k off v o ty w auth =>
    refine ⟨_, _, .store k off v o ty w auth, h.next, ?_, rfl⟩
    change [(l.addr k off, (w.bytes l.reg).set (s.word (l.addr k off)) (l.reg v))] = [(m.addr k off, _)]
    rw [h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self),
      hR v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)),
      Width.bytes_congr fun r h => hR r (List.mem_append_left _ (List.mem_append_left _ h))]
  | rmw op r k off v o ty w n h1 =>
    have ha : l.addr k off = m.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hw : w.bytes l.reg = w.bytes m.reg := Width.bytes_congr fun q hq =>
      hR q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hv0 : l.reg v = m.reg v := hR v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have he0 := RmwOp.eval_congr (op := op) (ρ := l.reg) (ρ' := m.reg) fun e he => hR e (List.mem_append_right _ he)
    refine ⟨_, _, .rmw op r k off v o ty w n (by rw [← ha, ← hw, ← hv0, ← he0]; exact h1),
      h.found op r (by rw [ha, hw]) _ _ true, ?_, hf⟩
    change [(l.addr k off, (w.bytes l.reg).set (s.word (l.addr k off)) n)] = [(m.addr k off, _)]
    rw [ha, hw]
  | rmwFail op r k off v o ty w g h1 =>
    have ha : l.addr k off = m.addr k off := h.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hw : w.bytes l.reg = w.bytes m.reg := Width.bytes_congr fun q hq =>
      hR q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hv0 : l.reg v = m.reg v := hR v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have he0 := RmwOp.eval_congr (op := op) (ρ := l.reg) (ρ' := m.reg) fun e he => hR e (List.mem_append_right _ he)
    exact ⟨_, _, .rmwFail op r k off v o ty w g (by rw [← ha, ← hw, ← hv0, ← he0]; exact h1),
      h.found op r (by rw [ha, hw]) _ _ false, rfl, hf⟩
  | take a q =>
    refine ⟨_, _, .take a q, ⟨congrArg (· + 1) h.pc, ?_, h.next.reg, h.next.cap⟩, rfl, rfl⟩
    change upd l.msg a (shownAnswer s c (l.reg q)) = upd m.msg a (shownAnswer s c (m.reg q))
    rw [h.msg, hR q List.mem_cons_self]
  | pick k j =>
    exact ⟨_, _, .pick k j, h.withCapLab k (by rw [hR j List.mem_cons_self]) _ _, rfl, rfl⟩
  | protect k => exact ⟨_, _, .protect k, h.protectNext (hk k List.mem_cons_self), rfl, rfl⟩
  | spawn st r dom => exact ⟨_, _, .spawn st r dom, h.set st rfl _ _, rfl, rfl⟩
  | spawnFail => exact nomatch hf
  | switchDomain dom =>
    exact ⟨_, _, .switchDomain dom, ⟨congrArg (· + 1) h.pc, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl,
      rfl⟩
  | clock => exact (hcl _ rfl).elim
  | ctEq r x y v h1 h2 =>
    exact ⟨_, _, .ctEq r x y v h1 fun h3 => by rw [← hC x List.mem_cons_self, ← hC y h0]; exact h2 h3,
      h.setRel r rfl _ _ _ _, rfl, rfl⟩
  | msgPayload r a =>
    exact ⟨_, _, .msgPayload r a, h.set r (by rw [h.msg]) _ _, rfl, rfl⟩
  | msgPresent r a =>
    exact ⟨_, _, .msgPresent r a, h.set r (by rw [h.msg]) _ _, rfl, rfl⟩
  | mac r key data p =>
    exact ⟨_, _, .mac r key data p, h.setRel r (by rw [hC key List.mem_cons_self, hR data List.mem_cons_self]) _ _ _ _,
      rfl, rfl⟩
  | free k => exact ⟨_, _, .free k, h.next, rfl, rfl⟩
  | fence o => exact ⟨_, _, .fence o, h.next, rfl, rfl⟩
  | send q p lb ch rel auth => exact ⟨_, _, .send q p lb ch rel auth, h.next, rfl, rfl⟩
  | ask q => exact ⟨_, _, .ask q, h.next, rfl, rfl⟩
  | grant k dst auth => exact ⟨_, _, .grant k dst auth, h.next, rfl, rfl⟩
  | quarantine k => exact ⟨_, _, .quarantine k, h.next, rfl, rfl⟩
  | revoke k => exact ⟨_, _, .revoke k, h.next, rfl, rfl⟩
  | erase k => exact ⟨_, _, .erase k, h.next, rfl, rfl⟩
  | persist k => exact ⟨_, _, .persist k, h.next, rfl, rfl⟩
  | crypto key nonce p algo => exact ⟨_, _, .crypto key nonce p algo, h.next, rfl, rfl⟩
  | wrap key dest => exact ⟨_, _, .wrap key dest, h.next, rfl, rfl⟩
  | unlock lk => exact ⟨_, _, .unlock lk, h.next, rfl, rfl⟩
  | mark p => exact ⟨_, _, .mark p, h.next, rfl, rfl⟩
  | require p => exact ⟨_, _, .require p, h.next, rfl, rfl⟩
  | assert r => exact ⟨_, _, .assert r, h.next, rfl, rfl⟩
  | share k dst => exact ⟨_, _, .share k dst, h.next, rfl, rfl⟩
  | flushTiming => exact ⟨_, _, .flushTiming, h.next, rfl, rfl⟩
  | join | stop | lock | lockWait => cases hp
  | _ => cases hi

/-- What a transient run passes writes no register. -/
theorem Instr.passed_writes {i : Instr} (h : i.passable = true ∨ ∃ d, i = .switchDomain d) :
    i.flow.1 = [] ∧ i.flow.2.2.1 = [] := by
  rcases h with h | ⟨d, rfl⟩
  · cases i <;> first
      | exact ⟨rfl, rfl⟩
      | cases h
  · exact ⟨rfl, rfl⟩

/-- An instruction no transient run passes moves on. -/
theorem Exec.moves {d : Nat} {i : Instr} {r : Option Step} {l' : Ctl} (h : Exec hw s c l d tl i r l')
    (hp : i.passable = false) : l'.pc ∈ i.succs l.pc ∨ l'.pc = l.pc + 1 := by
  cases h <;> first
    | exact Or.inr rfl
    | exact Or.inr (congrArg (· + 1) Ctl.found_pc)
    | exact Or.inl List.mem_cons_self
    | cases hp

/-- What a choice of a transient run asks of the control is the same for both. -/
theorem Ctl.SameBut.fits {code : Code} (h : l.SameBut D K m)
    (hr : ∀ i, code.instr m.pc = some i → (∀ r ∈ i.flow.2.1, ¬ D r) ∧
    ∀ k ∈ i.flow.2.2.2, ¬ K k) {fw : List (Loc × Nat)} {ch : TChoice} (hf : ch.Fits code hw s c fw m) :
    ch.Fits code hw s c fw l := by
  have ha : ∀ {r k off : Reg} {o : Order} {ty : Nat} {w : Width}, code.instr m.pc = some (.load r k off o ty w) →
      m.addr k off = l.addr k off := fun hi =>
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
    unfold TChoice.Fits
    rw [hpc]
    exact id

/-- The rows without which a transient run leaves the text or samples registers of another context. -/
structure FollowsText (hw : Hw) : Prop where
  code : hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true
  buffers : hw.bufferSampling = false
  div : hw.divStaleSafe = true

/-- Rows 12 and 15 say so. -/
theorem FollowsText.of_rows (h12 : (catalogue 12).holds hw) (h15 : (catalogue 15).holds hw) : FollowsText hw :=
  ⟨h12.1, h15.1.1, h15.1.2⟩

/-- Rows 12 and 15 hold together on some hardware: every instruction takes one step and leaves no trace. -/
theorem rows_leftover_erfuellbar (hw : Hw) : ∃ h : Hw, h.hash = hw.hash ∧ h.timingCell = hw.timingCell ∧
    (catalogue 12).holds h ∧ (catalogue 15).holds h :=
  ⟨{ hw with
      dur := fun _ _ _ => 1, touch := fun w _ _ => w, storeBypass := false, bufferSampling := false,
      divStaleSafe := true, specFollowsCode := true, rsbSafe := true, bhiSafe := true },
    rfl, rfl, ⟨⟨rfl, rfl, rfl⟩, rfl⟩,
    ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- A transient run from an address reached with the number registers `D` and the handle registers `K` not written shows
    nothing of them: from any other contents of them the same script runs as long, takes the same time and leaves the
    same hardware state. -/
theorem Code.WritesFirst.transientOf {code : Code} (hc : code.WritesFirst) (hh : hw.ReadsOnly) (hf : FollowsText hw)
    {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n w w' ds : Nat} {l : Ctl} {sc : List TChoice}
    (h : Transient code hw s c tl done fw n l w w' ds sc) : ∀ {D K : Reg → Prop} {m : Ctl}, code.Unwritten D K l.pc →
      l.SameBut D K m → Transient code hw s c tl done fw n m w w' ds sc := by
  have hs1 : ¬ (hw.bufferSampling = true ∨ hw.specFollowsCode = false) := by
    rw [hf.buffers, hf.code.1]
    rintro (h | h) <;> cases h
  induction h with
  | stop => exact fun _ _ => .stop
  | squash hn =>
    exact fun hu hs => .squash fun hx => hn (hs.fits (fun i hi => hc _ _ _ i hu (hs.pc ▸ hi)) hx)
  | @step done fw n l l' w w' ds i r sc hi ht hp hcl hsf he _ ih =>
    intro D K m hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    obtain ⟨r', m', he', hs', hst, hsf'⟩ := he.sameBut (d' := hw.dur i w (ctlView s m i)) hs hr hk ht hp hcl hsf
    have ih' := ih (.next hu hi (he.moves hp)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs', hst] at ih'
    rw [hs.dur hh hr hk]
    exact .step (hs.pc ▸ hi) ht hp hcl hsf' he' ih'
  | @clock done fw n l w w' ds cr v sc hi ht hp hv _ ih =>
    intro D K m hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.set cr (rfl : v = v) 0 0
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .clock (hs.pc ▸ hi) ht hp hv ih'
  | @stale done fw n l w w' ds r k off o ty v lb wd f c' a' sc j hi hg hb _ ih =>
    intro D K m hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.set r (congrArg (Bytes.get · v) (Width.bytes_congr fun r h => hs.reg r (hr r h))) lb lb
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .stale j (hs.pc ▸ hi) (hg.imp_left fun h1 => ⟨h1.1,
      h1.2.1.trans (hs.addr (hk _ List.mem_cons_self) (hr _ List.mem_cons_self)), h1.2.2⟩) hb ih'
  | @redirect done fw n l w w' ds sc pc' hr _ ih =>
    intro D K m hu hs
    refine .redirect pc' (by rw [← hs.pc]; exact hr) ?_
    rcases hr hf.code with ⟨r, t, hi, hpc⟩ | ⟨t, hi, hpc⟩
    · exact ih (.next hu hi (hpc.imp_left fun h => by rw [h]; exact List.mem_cons_self)) (hs.goto rfl l.ctl m.ctl)
    · exact ih (.next hu hi (Or.inr hpc)) (hs.goto rfl l.ctl m.ctl)
  | @forward done fw n l w w' ds r k off o ty v lb wd a' sc j hi hb hg _ ih =>
    intro D K m hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.set r (congrArg (Bytes.get · v) (Width.bytes_congr fun r h => hs.reg r (hr r h))) lb lb
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .forward j (hs.pc ▸ hi) hb (hg.imp_left fun h1 =>
      h1.trans (hs.addr (hk _ List.mem_cons_self) (hr _ List.mem_cons_self))) ih'
  | @pass done fw n l w w' ds i sc hi hp _ ih =>
    intro D K m hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' : l.next.SameBut (fun q => D q ∧ q ∉ i.flow.1) (fun k => K k ∧ k ∉ i.flow.2.2.1) m.next := by
      rw [(Instr.passed_writes hp).1, (Instr.passed_writes hp).2]
      exact hs.next
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .pass (hs.pc ▸ hi) hp ih'
  | @alloc done fw n l w w' ds k size lb kd p ly ex sc base hi _ ih =>
    intro D K m hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.withCap k (rfl : (⟨base, 0, true⟩ : Cap) = _)
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .alloc base (hs.pc ▸ hi) ih'
  | @allocS done fw n l w w' ds k st size lb kd p ly ex sc base hi _ ih =>
    intro D K m hu hs
    obtain ⟨hr, hk⟩ := hc _ _ _ _ hu hi
    have hs' := hs.granted k st ⟨base, 0, true⟩
    have ih' := ih (.next hu hi (Or.inr rfl)) hs'
    rw [hs.dur hh hr hk, hs.touch hh hr hk hs'] at ih'
    rw [hs.dur hh hr hk]
    exact .allocS base (hs.pc ▸ hi) ih'
  | @allocP done fw n l w w' ds k st pages lb p sc base hi _ ih =>
    intro D K m hu hs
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
theorem Code.WritesFirst.transient {code : Code} (hc : code.WritesFirst) (h12 : (catalogue 12).holds hw) (h15 :
    (catalogue 15).holds hw) {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n w w' ds : Nat} {l m : Ctl} {sc : List
    TChoice} (h : Transient code hw s c tl done fw n l w w' ds sc) {D K : Reg → Prop} (hu : code.Unwritten D K l.pc) (hs
    : l.SameBut D K m) : Transient code hw s c tl done fw n m w w' ds sc :=
  hc.transientOf (.of_rows h15) (.of_rows h12 h15) h hu hs

/-- A transient run that begins at the entry of a context, first or after a crash, shows nothing of what the registers
    hold: every start control gives the same. -/
theorem Code.WritesFirst.transient_at_entry {code : Code} (hc : code.WritesFirst) (h12 : (catalogue 12).holds hw) (h15 :
    (catalogue 15).holds hw) {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n w w' ds : Nat} {l m : Ctl} {sc : List
    TChoice} (hl : l.pc = code.entry c) (hm : m.pc = code.entry c) (hg : l.msg = m.msg) (h : Transient code hw s c tl
    done fw n l w w' ds sc) : Transient code hw s c tl done fw n m w w' ds sc :=
  hc.transient h12 h15 h (hl.symm ▸ .entry c)
    ⟨hl.trans hm.symm, hg, fun _ h => (h trivial).elim, fun _ h => (h trivial).elim⟩

end Gabbro.Core.Ref
