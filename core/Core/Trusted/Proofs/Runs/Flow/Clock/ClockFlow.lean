module

public import Core.Trusted.Proofs.Runs.Flow.WritesFirst
public import Core.Trusted.Runs.Flow
public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Shown
public import Core.Trusted.Platform.DevicesSoc
public import Core.Trusted.Platform.Devices

/-
  A program that reads the clock and holds no secret keeps its flows. The label of a clock reading is the declared
  level of the reader's domain, so where every domain, cell, answer and memory shape a context meets is public, every
  label its shadow gathers is public too: it may branch on the time and store, ask and send after it. The theorem is
  stated for every code made of the instructions of a poll loop that writes each register before it reads it
  (`Clean`), and applied to the timer device and to a question asked again after a timeout.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- An instruction of a poll loop: computation, control, loads and stores, handles picked, questions, answers, public
    sends, the clock and the end. -/
def Instr.polls : Instr → Bool
  | .const .. | .arith .. | .jump _ | .branch .. | .pick .. | .load .. | .store .. | .rmw .. | .clock _
  | .fence _ | .ask _ | .take .. | .msgPresent .. | .msgPayload .. | .stop => true
  | .send _ _ label .. => label == 0
  | _ => false

/-- Where a context goes on after an instruction, its end included (it goes on there after no step, but its control
    stands there). -/
def Instr.goes (pc : Nat) : Instr → List Nat
  | .stop => [pc + 1]
  | i => i.succs pc

/-- The code polls and reads only written registers: `W` and `K` name the number and handle registers written on every
    path to an address, none at an entry. -/
structure Clean (code : Code) (W K : Nat → List Reg) : Prop where
  entry : ∀ c, W (code.entry c) = [] ∧ K (code.entry c) = []
  polls : ∀ pc i, code.instr pc = some i → i.polls = true
  reads : ∀ pc i, code.instr pc = some i → (∀ r ∈ i.flow.2.1, r ∈ W pc) ∧ ∀ k ∈ i.flow.2.2.2, k ∈ K pc
  writes : ∀ pc i, code.instr pc = some i → ∀ t ∈ i.goes pc,
    (∀ r ∈ W t, r ∈ i.flow.1 ∨ r ∈ W pc) ∧ ∀ k ∈ K t, k ∈ i.flow.2.2.1 ∨ k ∈ K pc

/-- The code never reads what an answer says: it may ask whether one came (`msgPresent`), which is public whatever the
    label of the answer. -/
def Code.Unread (code : Code) : Prop := ∀ pc r m, code.instr pc ≠ some (.msgPayload r m)

/-- What context `c` meets at instruction `i` in `u` is public: the level of its domain, the memory shape, the answers
    received, unless nothing reads them (`U`), and the cells it accesses, which are live. -/
def PublicAt (U : Prop) (hw : Hw) (u : CSys) (c : Ctx) (i : Instr) : Prop :=
  hw.domLevel (u.ref.dom c) = 0 ∧ u.ref.shapeLab = 0 ∧ u.ref.freshFree = [] ∧
    ((∀ p ∈ u.ref.received, p.2.label = 0) ∨ U) ∧ ∀ k ∈ i.flow.2.2.2, cellLabel u.ref ((u.ctl c).cap k) = 0

/-- A control every label of which, where the code may read it, is public. -/
structure PublicCtl (U : Prop) (W K : Nat → List Reg) (l : Ctl) : Prop where
  ctl : ∀ e ∈ l.ctl, e.1 = 0
  lab : ∀ r ∈ W l.pc, l.lab r = 0
  capLab : ∀ k ∈ K l.pc, l.capLab k = 0
  msg : ∀ m, l.msgLab m = 0 ∧ ((l.msg m).elim 0 Msg.label = 0 ∨ U)

/-- A shadow without a label on the registers written so far: `W` and `K` name them. The others may hold what a loader
    or a crash left, with its label. -/
structure PublicShadow {α : Type} (W K : List Reg) (sh : Shadow α) : Prop where
  ctl : ∀ e ∈ sh.ctl, e.1 = 0
  lab : ∀ r ∈ W, sh.lab r = 0
  capLab : ∀ k ∈ K, sh.capLab k = 0
  msgLab : ∀ m, sh.msgLab m = 0
  course : sh.course = 0

theorem joinLabel_zero {a b : Nat} (ha : a = 0) (hb : b = 0) : joinLabel a b = 0 := by
  subst ha hb
  rfl

theorem or_zero {a b : Nat} (ha : a = 0) (hb : b = 0) : a ||| b = 0 := joinLabel_zero ha hb

theorem foldl_or_zero {β : Type} (f : β → Nat) :
    ∀ (es : List β), (∀ e ∈ es, f e = 0) → es.foldl (fun a e => a ||| f e) 0 = 0
  | [], _ => rfl
  | e :: es, h => by
    rw [List.foldl_cons, h e List.mem_cons_self]
    exact foldl_or_zero f es fun x hx => h x (List.mem_cons_of_mem e hx)

theorem find_label_zero {β : Type} {es : List (Nat × β)} (h : ∀ e ∈ es, e.1 = 0) (p : Nat × β → Bool) :
    ((es.find? p).map Prod.fst).getD 0 = 0 := by
  cases hf : es.find? p with
  | none => rfl
  | some e => exact h e (List.mem_of_find?_eq_some hf)

/-- The newest answer received is one of the answers received. -/
theorem newestReceived_public {s : State} (h : ∀ p ∈ s.received, p.2.label = 0) (c : Ctx) (q : Nat) :
    (newestReceived s c q).elim 0 Msg.label = 0 := by
  unfold newestReceived
  cases hl : (s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = q)).getLast? with
  | none => rfl
  | some e => exact h e ((List.mem_filter.mp (List.mem_of_getLast? hl)).1)

theorem shownAnswer_public {s : State} (h : ∀ p ∈ s.received, p.2.label = 0) (c : Ctx) (q : Nat) :
    (shownAnswer s c q).elim 0 Msg.label = 0 := by
  by_cases ho : openAsk s c q
  · rw [shown_open ho]; rfl
  · rw [shown_closed ho]; exact newestReceived_public h c q

/-- What one polling instruction leaves of public labels. -/
structure Leaves (U : Prop) (i : Instr) (l l' : Ctl) : Prop where
  ctl : ∀ e ∈ l'.ctl, e.1 = 0
  lab : ∀ q, (q ∈ i.flow.1 → l'.lab q = 0) ∧ (q ∉ i.flow.1 → l.lab q = 0 → l'.lab q = 0)
  capLab : ∀ q, (q ∈ i.flow.2.2.1 → l'.capLab q = 0) ∧ (q ∉ i.flow.2.2.1 → l.capLab q = 0 → l'.capLab q = 0)
  msg : ∀ m, l'.msgLab m = 0 ∧ ((l'.msg m).elim 0 Msg.label = 0 ∨ U)
  pc : l'.pc ∈ i.goes l.pc

theorem Leaves.next {U : Prop} {i : Instr} {l : Ctl} (hc : ∀ e ∈ l.ctl, e.1 = 0)
    (hm : ∀ m, l.msgLab m = 0 ∧ ((l.msg m).elim 0 Msg.label = 0 ∨ U)) (h1 : i.flow.1 = []) (h2 : i.flow.2.2.1 = [])
    (hs : i.goes l.pc = [l.pc + 1]) : Leaves U i l l.next where
  ctl := hc
  lab q := ⟨fun h => (by rw [h1] at h; cases h), fun _ h => h⟩
  capLab q := ⟨fun h => (by rw [h2] at h; cases h), fun _ h => h⟩
  msg := hm
  pc := by rw [hs]; exact List.mem_singleton.mpr rfl

theorem Leaves.setNext {U : Prop} {i : Instr} {l : Ctl} (hc : ∀ e ∈ l.ctl, e.1 = 0)
    (hm : ∀ m, l.msgLab m = 0 ∧ ((l.msg m).elim 0 Msg.label = 0 ∨ U)) {r : Reg} {v lb : Nat} (h1 : i.flow.1 = [r])
    (h2 : i.flow.2.2.1 = []) (hs : i.goes l.pc = [l.pc + 1]) (hlb : lb = 0) :
    Leaves U i l (l.set r v lb).next where
  ctl := hc
  lab q := by
    rw [h1]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (if_pos (List.mem_singleton.mp h)).trans hlb
    · exact fun h0 => (if_neg fun he => h (List.mem_singleton.mpr he)).trans h0
  capLab q := ⟨fun h => (by rw [h2] at h; cases h), fun _ h => h⟩
  msg := hm
  pc := by rw [hs]; exact List.mem_singleton.mpr rfl

/-- A read-modify-write leaves the labels of what it found, and of the register of an exchange. -/
theorem Leaves.found {U : Prop} {op : RmwOp Reg} {r k off x : Reg} {o : Order} {ty : Nat} {w : Width} {l : Ctl}
    (hc : ∀ e ∈ l.ctl, e.1 = 0) (hm : ∀ m, l.msgLab m = 0 ∧ ((l.msg m).elim 0 Msg.label = 0 ∨ U)) {v lb : Nat}
        {made : Bool}
    (hlb : lb = 0) (he : ∀ e ∈ op.regs, l.lab e = 0) :
    Leaves U (.rmw op r k off x o ty w) l (l.found op r v lb made).next := by
  cases op with
  | cas e weak =>
    refine ⟨hc, fun q => ⟨fun h => ?_, fun h h0 => ?_⟩, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, hm,
      List.mem_singleton.mpr rfl⟩
    · change (if q = e then joinLabel lb (l.lab e) else if q = r then lb else l.lab q) = 0
      split
      · exact joinLabel_zero hlb (he e List.mem_cons_self)
      · next h1 =>
        split
        · exact hlb
        · next h2 => exact ((List.mem_cons.mp h).elim h2 fun h => h1 (List.mem_singleton.mp h)).elim
    · change (if q = e then joinLabel lb (l.lab e) else if q = r then lb else l.lab q) = 0
      rw [if_neg fun h1 => h (List.mem_cons_of_mem _ (List.mem_singleton.mpr h1)),
        if_neg fun h1 => h (List.mem_cons.mpr (.inl h1))]
      exact h0
  | _ => exact .setNext hc hm rfl rfl rfl hlb

theorem Leaves.branched {U : Prop} {l : Ctl} (hc : ∀ e ∈ l.ctl, e.1 = 0)
    (hm : ∀ m, l.msgLab m = 0 ∧ ((l.msg m).elim 0 Msg.label = 0 ∨ U)) {r : Reg} {t p : Nat} (hr : l.lab r = 0)
    (hp : p ∈ (Instr.branch r t).goes l.pc) : Leaves U (.branch r t) l (l.branched r p) where
  ctl e he := by
    rcases List.mem_cons.mp he with rfl | he
    · exact or_zero hr (find_label_zero hc _)
    · exact hc e ((List.mem_filter.mp he).1)
  lab q := ⟨fun h => (by cases h), fun _ h => h⟩
  capLab q := ⟨fun h => (by cases h), fun _ h => h⟩
  msg := hm
  pc := hp

/-- A polling instruction that reads public registers and meets public cells and answers leaves public labels. -/
theorem Exec.leaves {U : Prop} {hw : Hw} {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} (he : Exec hw s c l d tl i r l') (hU : U → ∀ r m, i ≠ .msgPayload r m) (hp : i.polls = true) (hc : ∀ e ∈ l.ctl, e.1 = 0)
    (hlab : ∀ q ∈ i.flow.2.1, l.lab q = 0) (hcap : ∀ k ∈ i.flow.2.2.2, l.capLab k = 0)
    (hm : ∀ m, l.msgLab m = 0 ∧ ((l.msg m).elim 0 Msg.label = 0 ∨ U)) (hdom : hw.domLevel (s.dom c) = 0)
    (hshape : s.shapeLab = 0) (hfresh : s.freshFree = []) (hrecv : (∀ p ∈ s.received, p.2.label = 0) ∨ U)
    (hcell : ∀ k ∈ i.flow.2.2.2, cellLabel s (l.cap k) = 0) : Leaves U i l l' := by
  have hctl : l.ctlLab = 0 := foldl_or_zero Prod.fst l.ctl hc
  have hword : ∀ k ∈ i.flow.2.2.2, ∀ a, s.wordLabel (l.cap k) a = 0 := fun k hk a => by
    unfold State.wordLabel
    rw [hfresh, if_neg List.not_mem_nil]
    exact hcell k hk
  cases he with
  | const r n => exact .setNext hc hm rfl rfl rfl hctl
  | arith o r a b =>
    exact .setNext hc hm rfl rfl rfl (joinLabel_zero (joinLabel_zero (hlab a List.mem_cons_self)
      (hlab b (List.mem_cons_of_mem a List.mem_cons_self))) hctl)
  | jump t =>
    exact ⟨hc, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, hm,
      List.mem_singleton.mpr rfl⟩
  | branchTaken r t => exact .branched hc hm (hlab r List.mem_cons_self) List.mem_cons_self
  | branchNext r t =>
    exact .branched hc hm (hlab r List.mem_cons_self) (List.mem_cons_of_mem t List.mem_cons_self)
  | pick k j =>
    have hz : joinLabel (joinLabel (l.lab j) l.ctlLab) s.shapeLab = 0 :=
      joinLabel_zero (joinLabel_zero (hlab j List.mem_cons_self) hctl) hshape
    exact ⟨hc, fun q => ⟨fun h => (by cases h), fun _ h => h⟩,
      fun q => ⟨fun h => (if_pos (List.mem_singleton.mp h)).trans hz,
        fun h h0 => (if_neg fun hq => h (List.mem_singleton.mpr hq)).trans h0⟩, hm, List.mem_singleton.mpr rfl⟩
  | load r k off =>
    exact .setNext hc hm rfl rfl rfl (joinLabel_zero (joinLabel_zero (hword k List.mem_cons_self _)
      (Width.label_zero hlab)) (joinLabel_zero (hcap k List.mem_cons_self) hctl))
  | store => exact .next hc hm rfl rfl rfl
  | rmw op r k off | rmwFail op r k off =>
    exact .found hc hm (joinLabel_zero (joinLabel_zero (hword k List.mem_cons_self _)
      (Width.label_zero fun r hr => hlab r (List.mem_append_left _ (List.mem_append_left _ hr))))
        (joinLabel_zero (hcap k List.mem_cons_self) hctl)) fun e he => hlab e (List.mem_append_right _ he)
  | fence => exact .next hc hm rfl rfl rfl
  | send => exact .next hc hm rfl rfl rfl
  | ask => exact .next hc hm rfl rfl rfl
  | take m q =>
    have hn := hrecv.imp_left fun h => shownAnswer_public h c (l.reg q)
    refine ⟨hc, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, fun q => ⟨fun h => (by cases h), fun _ h => h⟩,
      fun x => ?_, List.mem_singleton.mpr rfl⟩
    by_cases hx : x = m
    · subst hx
      refine ⟨(if_pos rfl).trans (joinLabel_zero (hlab q List.mem_cons_self) hctl), ?_⟩
      change ((if x = x then shownAnswer s c (l.reg q) else l.msg x)).elim 0 Msg.label = 0 ∨ U
      rw [if_pos rfl]
      exact hn
    · refine ⟨(if_neg hx).trans (hm x).1, ?_⟩
      change ((if x = m then shownAnswer s c (l.reg q) else l.msg x)).elim 0 Msg.label = 0 ∨ U
      rw [if_neg hx]
      exact (hm x).2
  | clock r v => exact .setNext hc hm rfl rfl rfl (joinLabel_zero hdom hctl)
  | msgPayload r m =>
    exact .setNext hc hm rfl rfl rfl (joinLabel_zero (joinLabel_zero
      ((hm m).2.resolve_right fun h => hU h r m rfl) (hm m).1) hctl)
  | msgPresent r m => exact .setNext hc hm rfl rfl rfl (joinLabel_zero (hm m).1 hctl)
  | stop =>
    exact ⟨fun e he => (by cases he), fun q => ⟨fun h => (by cases h), fun _ _ => rfl⟩, fun q => ⟨fun h => (by cases h),
      fun _ _ => rfl⟩, fun m => ⟨rfl, Or.inl rfl⟩, List.mem_singleton.mpr rfl⟩
  | _ => cases hp

/-- An instruction that reads written registers only reads no label. -/
theorem PublicShadow.inLab {α : Type} {W K : List Reg} {sh : Shadow α} (h : PublicShadow W K sh) (i : Instr)
    (hr : (∀ r ∈ i.flow.2.1, r ∈ W) ∧ ∀ k ∈ i.flow.2.2.2, k ∈ K) : sh.inLab i = 0 := by
  have hctl : sh.ctlLab = 0 := foldl_or_zero Prod.fst sh.ctl h.ctl
  have hf : ∀ (es : List Nat), (∀ e ∈ es, e = 0) → es.foldl (· ||| ·) sh.ctlLab = 0 := fun es hes => by
    rw [hctl]
    exact foldl_or_zero id es hes
  unfold Shadow.inLab
  refine or_zero (hf _ fun e he => ?_) ?_
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp he
      exact h.lab r (hr.1 r hm)
    · obtain ⟨k, hm, rfl⟩ := List.mem_map.mp he
      exact h.capLab k (hr.2 k hm)
  · split
    · exact h.msgLab _
    · exact h.msgLab _
    · rfl

theorem PublicShadow.at {α : Type} {W K : List Reg} {sh : Shadow α} (h : PublicShadow W K sh) (pc : Nat) :
    PublicShadow W K (sh.at pc) :=
  ⟨fun e he => h.ctl e ((List.mem_filter.mp he).1), h.lab, h.capLab, h.msgLab, h.course⟩

/-- A start is public before a register is written, whatever a loader or a crash left. -/
theorem PublicShadow.start {α : Type} (lab capLab : Reg → Nat) :
    PublicShadow [] [] (Shadow.start lab capLab : Shadow α) :=
  ⟨fun e he => (by cases he), fun _ h => (by cases h), fun _ h => (by cases h), fun _ => rfl, rfl⟩

/-- Before a register is written nothing is asked of the registers. -/
theorem PublicShadow.unread {α : Type} {W K : List Reg} {sh : Shadow α} (h : PublicShadow W K sh) :
    PublicShadow [] [] sh :=
  ⟨h.ctl, fun _ h => (by cases h), fun _ h => (by cases h), h.msgLab, h.course⟩

/-- A change of the answers and of the shape alone keeps a shadow without a label. -/
theorem PublicShadow.congr {α : Type} {W K : List Reg} {sh sh' : Shadow α} (h : PublicShadow W K sh) (h1 : sh'.ctl = sh.ctl)
    (h2 : sh'.lab = sh.lab) (h3 : sh'.capLab = sh.capLab) (h4 : sh'.msgLab = sh.msgLab) (h5 : sh'.course = sh.course) :
    PublicShadow W K sh' :=
  ⟨h1 ▸ h.ctl, h2 ▸ h.lab, h3 ▸ h.capLab, h4 ▸ h.msgLab, h5 ▸ h.course⟩

/-- A polling instruction keeps a shadow without a label. -/
theorem PublicShadow.step {α : Type} {W K W' K' : List Reg} {sh : Shadow α} (h : PublicShadow W K sh) {i : Instr}
    (hp : i.polls = true) (hr : (∀ r ∈ i.flow.2.1, r ∈ W) ∧ ∀ k ∈ i.flow.2.2.2, k ∈ K)
    (hw : (∀ r ∈ W', r ∈ i.flow.1 ∨ r ∈ W) ∧ ∀ k ∈ K', k ∈ i.flow.2.2.1 ∨ k ∈ K)
    {pc : Nat} {join : Option Nat} {post postCap : Reg → Nat} {msgAns : Reg → List α} {took : Option (Nat × Option α)}
    {words : List Nat} {freeLab : Nat} {ph : α} {phQ : Nat} (hpost : ∀ q ∈ i.flow.1, post q = 0)
    (hcap : ∀ q ∈ i.flow.2.2.1, postCap q = 0) :
    PublicShadow W' K' (sh.step pc i join post postCap msgAns took words freeLab ph phQ) := by
  have hat := h.at pc
  have hin := hat.inLab i hr
  have gen : ∀ {res : Shadow α} {z : Nat}, res.ctl = (sh.at pc).ctl →
      (∀ q, res.lab q = if q ∈ i.flow.1 then post q ||| z else (sh.at pc).lab q) →
      (∀ q, res.capLab q = if q ∈ i.flow.2.2.1 then postCap q ||| z else (sh.at pc).capLab q) →
      res.msgLab = (sh.at pc).msgLab → res.course = (sh.at pc).course → z = 0 →
      PublicShadow W' K' res := by
    intro res z h1 h2 h3 h4 h5 hz
    refine ⟨h1 ▸ hat.ctl, fun q hq => ?_, fun q hq => ?_, h4 ▸ hat.msgLab, h5 ▸ hat.course⟩
    · rw [h2 q]
      split
      · exact or_zero (hpost q (by assumption)) hz
      · exact hat.lab q ((hw.1 q hq).resolve_left (by assumption))
    · rw [h3 q]
      split
      · exact or_zero (hcap q (by assumption)) hz
      · exact hat.capLab q ((hw.2 q hq).resolve_left (by assumption))
  have keepL : i.flow.1 = [] → ∀ q ∈ W', (sh.at pc).lab q = 0 := fun h0 q hq =>
    hat.lab q ((hw.1 q hq).resolve_left (by rw [h0]; exact List.not_mem_nil))
  have keepC : i.flow.2.2.1 = [] → ∀ q ∈ K', (sh.at pc).capLab q = 0 := fun h0 q hq =>
    hat.capLab q ((hw.2 q hq).resolve_left (by rw [h0]; exact List.not_mem_nil))
  cases i with
  | branch r t =>
    refine ⟨fun e he => ?_, keepL rfl, keepC rfl, hat.msgLab, or_zero hat.course hin⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact or_zero (hat.lab r (hr.1 r List.mem_cons_self)) (find_label_zero hat.ctl _)
    · exact hat.ctl e ((List.mem_filter.mp he).1)
  | take m q =>
    have hm : ∀ x, (if x = m then (sh.at pc).inLab (.take m q) ||| (sh.at pc).course
        else (sh.at pc).msgLab x) = 0 := fun x => by
      split
      · exact or_zero hin hat.course
      · exact hat.msgLab x
    cases took with
    | none => exact ⟨hat.ctl, keepL rfl, keepC rfl, hm, hat.course⟩
    | some a => exact ⟨hat.ctl, keepL rfl, keepC rfl, hm, hat.course⟩
  | clock r =>
    refine ⟨hat.ctl, fun q hq => ?_, keepC rfl, hat.msgLab, hat.course⟩
    change (if q = r then post q ||| (sh.at pc).inLab (.clock r) ||| (sh.at pc).course else (sh.at pc).lab q) = 0
    split
    · exact or_zero (or_zero (hpost q (List.mem_singleton.mpr (by assumption))) hin) hat.course
    · exact hat.lab q ((hw.1 q hq).resolve_left fun h => absurd (List.mem_singleton.mp h) (by assumption))
  | store k off v order ty width auth =>
    cases words with
    | nil => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
    | cons a ws => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
  | rmw op r k off v order ty width =>
    cases op <;> cases words <;> exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
  | const | arith | jump | pick | load | fence | send | ask | msgPayload | msgPresent | stop =>
    exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
  | _ => cases hp

/-- A control at an entry reads nothing yet, whatever a loader left in its registers. -/
theorem Clean.entry_public {code : Code} {U : Prop} {W K : Nat → List Reg} (h : Clean code W K) {c : Ctx} {l : Ctl}
    (hl : AdmissibleCtlOne code c l ∨ l = Ctl.init code c) : PublicCtl U W K l := by
  have hp : l.pc = code.entry c := by
    rcases hl with hl | rfl
    · exact hl.1
    · rfl
  have hc : l.ctl = [] := by
    rcases hl with hl | rfl
    · exact hl.2.2
    · rfl
  refine ⟨fun e he => ?_, fun r hr => ?_, fun k hk => ?_, fun m => ?_⟩
  · rw [hc] at he
    cases he
  · rw [hp, (h.entry c).1] at hr
    cases hr
  · rw [hp, (h.entry c).2] at hk
    cases hk
  · rcases hl with hl | rfl
    · obtain ⟨-, -, h1, -, h2, -⟩ := hl.2.1 m
      rw [h1, h2]
      exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩

/-- A step of a context leaves public labels in its control and changes no other control. -/
theorem CStep.leaves {code : Code} {decl : Decl} {hw : Hw} {U : Prop} {W K : Nat → List Reg}
    (hcl : Clean code W K) (hU : U → code.Unread) {u u' : CSys}
    {c : Ctx} {r : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool}
    (hs : CStep code decl hw u (some (.act c r v d cell w rd)) u') (hl : PublicCtl U W K (u.ctl c))
    (hpub : ∀ i, code.instr (u.ctl c).pc = some i → PublicAt U hw u c i) :
    ∃ i, code.instr (u.ctl c).pc = some i ∧ Leaves U i (u.ctl c) (u'.ctl c) ∧ ∀ c', c' ≠ c → u'.ctl c' = u.ctl c' := by
  cases hs with
  | act _ _ _ _ hi he =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpub _ hi
    have hr := hcl.reads _ _ hi
    have hle := he.leaves (fun h r m he => hU h _ r m (hi.trans (congrArg some he))) (hcl.polls _ _ hi) (fun e h => hl.ctl e ((List.mem_filter.mp h).1))
      (fun q hq => hl.lab q (hr.1 q hq)) (fun k hk => hl.capLab k (hr.2 k hk)) hl.msg h1 h2 h3 h4 h5
    refine ⟨_, hi, ?_, fun c' hc' => if_neg hc'⟩
    change Leaves _ _ _ (upd u.ctl c _ c)
    rw [show ∀ l, upd u.ctl c l c = l from fun l => if_pos rfl]
    exact ⟨hle.ctl, hle.lab, hle.capLab, hle.msg, hle.pc⟩

/-- What a polling instruction leaves is public where the code goes on. -/
theorem Leaves.public {code : Code} {U : Prop} {W K : Nat → List Reg} (hcl : Clean code W K) {i : Instr} {l l' : Ctl}
    (h : Leaves U i l l') (hi : code.instr l.pc = some i) (hl : PublicCtl U W K l) : PublicCtl U W K l' := by
  have hw := hcl.writes _ _ hi _ h.pc
  refine ⟨h.ctl, fun r hr => ?_, fun k hk => ?_, h.msg⟩
  · by_cases hq : r ∈ i.flow.1
    · exact (h.lab r).1 hq
    · exact (h.lab r).2 hq (hl.lab r ((hw.1 r hr).resolve_left hq))
  · by_cases hq : k ∈ i.flow.2.2.1
    · exact (h.capLab k).1 hq
    · exact (h.capLab k).2 hq (hl.capLab k ((hw.2 k hk).resolve_left hq))

/-- A shadow that reads no label at `i` has none on a register `i` reads. -/
theorem lab_of_inLab {α : Type} {sh : Shadow α} {i : Instr} (h : sh.inLab i = 0) {r : Reg} (hr : r ∈ i.flow.2.1) :
    sh.lab r = 0 := by
  have key : ∀ (es : List Nat) (z : Nat), es.foldl (· ||| ·) z = 0 → z = 0 ∧ ∀ e ∈ es, e = 0 := by
    intro es
    induction es with
    | nil => exact fun z h => ⟨h, fun _ he => by cases he⟩
    | cons a es ih =>
      intro z h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨h3, h4⟩ := Nat.or_eq_zero_iff.mp h1
      exact ⟨h3, fun e he => (List.mem_cons.mp he).elim (fun h => h.trans h4) (h2 e)⟩
  unfold Shadow.inLab at h
  exact (key _ _ (Nat.or_eq_zero_iff.mp h).1).2 _ (List.mem_append_left _ (List.mem_map_of_mem hr))

end Gabbro.Core.Ref
