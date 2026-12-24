module

public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowRun
public import Core.Trusted.Axiomatic.FlowB

/-
  The flow leg over B for clean polling code (`ClockFlow`): where a context meets public data only, every label of its
  control and of its shadow is public, so it may branch on the clock and store, ask and send after it, as over A.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What context `c` meets in the execution is public: the level of its domain, the memory shape, its answers, unless
    nothing reads them (`U`), and the words it accesses, whose cells are live and public and hold no unwritten fresh
    content. -/
structure PublicX (U : Prop) (hw : Hw) (x : Execution) (c : Ctx) : Prop where
  dom : ∀ i, hw.domLevel (x.domainAtDet c i) = 0
  shape : ∀ i, x.shapeAt i = 0
  recv : ∀ j m, x.event j = some (.recv c m) → m.label = 0 ∨ U
  cell : ∀ i h a u d, x.event i = some (.access h a u d) → a.ctx = c →
    (∀ lb, x.CellLabel i h lb → lb = 0) ∧ ¬x.FreshIn i a.loc

/-- `PublicX` is satisfiable by a context that accesses memory: one that creates a public cell, stores into it and
    loads from it. -/
theorem publicX_erfuellbar (U : Prop) (hw : Hw) (h0 : hw.domLevel 0 = 0) (c : Ctx) :
    ∃ x : Execution, PublicX U hw x c ∧ ∃ i h a, x.event i = some (.access h a none 0) ∧ a.ctx = c := by
  refine ⟨Execution.ofList [.alloc c 0 8 0 0 0 .data 0 0 (fun _ => none) 0,
    .access ⟨0, 0, true⟩ ⟨c, .write, 0, .rlx, 1, none, 8, 0, 0, {}, none, none⟩ none 0,
    .access ⟨0, 0, true⟩ ⟨c, .read, 0, .rlx, 1, some 1, 8, 0, 0, {}, none, none⟩ none 0] (fun _ => 0),
    ⟨fun i => ?_, fun i => ?_, fun j m h => ?_, fun i h a u d he _ => ⟨fun lb hl => ?_, ?_⟩⟩, 1, _, _, rfl, rfl⟩
  · unfold Execution.domainAtDet
    rw [List.filterMap_eq_nil_iff.mpr, List.filterMap_eq_nil_iff.mpr]
    · exact h0
    · intro s _
      match s with
      | 0 | 1 | 2 | _ + 3 => rfl
    · intro s _
      match s with
      | 0 | 1 | 2 | _ + 3 => rfl
  · induction i with
    | zero => rfl
    | succ n ih =>
      match n with
      | 0 => exact joinLabel_zero rfl rfl
      | 1 | 2 | _ + 3 => exact ih
  · match j with
    | 0 | 1 | 2 | _ + 3 => cases h
  · match i with
    | 0 | _ + 3 => cases he
    | 1 | 2 =>
      cases he
      rcases hl with ⟨a, _, _, _, _, _, _, hc, -⟩ | ⟨hn, -⟩
      · match a with
        | 0 =>
          rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩
          · cases hc
            rfl
          · cases hc
        | 1 | 2 | _ + 3 => rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;> cases hc
      · exact (hn 0 8 0 0 .data 0 _ ⟨Nat.succ_pos _, .inl ⟨_, _, _, _, rfl⟩, rfl, by intro h; cases h⟩).elim
  · rintro ⟨u', ⟨_, _, _, _, _, _, _, _, _, _, _, _, hf, -⟩, -⟩
    match u' with
    | 0 | 1 | 2 | _ + 3 => cases hf

/-- A control every label of which, where the code may read it, is public. -/
structure PublicTCtl (U : Prop) (W K : Nat → List Reg) (t : TCtl) : Prop where
  ctl : ∀ e ∈ t.ctl, e.1 = 0
  lab : ∀ r ∈ W t.pc, t.lab r = 0
  capLab : ∀ k ∈ K t.pc, t.capLab k = 0
  msg : ∀ m, t.msgLab m = 0 ∧ ((t.msg m).elim 0 (·.2.label) = 0 ∨ U)

/-- What one polling instruction leaves of public labels. -/
structure LeavesB (U : Prop) (i : Instr) (t t' : TCtl) : Prop where
  ctl : ∀ e ∈ t'.ctl, e.1 = 0
  lab : ∀ q, (q ∈ i.flow.1 → t'.lab q = 0) ∧ (q ∉ i.flow.1 → t.lab q = 0 → t'.lab q = 0)
  capLab : ∀ q, (q ∈ i.flow.2.2.1 → t'.capLab q = 0) ∧ (q ∉ i.flow.2.2.1 → t.capLab q = 0 → t'.capLab q = 0)
  msg : ∀ m, t'.msgLab m = 0 ∧ ((t'.msg m).elim 0 (·.2.label) = 0 ∨ U)
  pc : t'.pc ∈ i.goes t.pc

theorem LeavesB.next {U : Prop} {i : Instr} {t : TCtl} (hc : ∀ e ∈ t.ctl, e.1 = 0)
    (hm : ∀ m, t.msgLab m = 0 ∧ ((t.msg m).elim 0 (·.2.label) = 0 ∨ U)) (h1 : i.flow.1 = []) (h2 : i.flow.2.2.1 = [])
    (hs : i.goes t.pc = [t.pc + 1]) : LeavesB U i t t.next where
  ctl := hc
  lab q := ⟨fun h => (by rw [h1] at h; cases h), fun _ h => h⟩
  capLab q := ⟨fun h => (by rw [h2] at h; cases h), fun _ h => h⟩
  msg := hm
  pc := by rw [hs]; exact List.mem_singleton.mpr rfl

theorem LeavesB.putNext {U : Prop} {i : Instr} {t : TCtl} (hc : ∀ e ∈ t.ctl, e.1 = 0)
    (hm : ∀ m, t.msgLab m = 0 ∧ ((t.msg m).elim 0 (·.2.label) = 0 ∨ U)) {r : Reg} {v lb : Nat} (h1 : i.flow.1 = [r])
    (h2 : i.flow.2.2.1 = []) (hs : i.goes t.pc = [t.pc + 1]) (hlb : lb = 0) :
    LeavesB U i t (t.put r v lb).next where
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
theorem LeavesB.found {U : Prop} {op : RmwOp Reg} {r k off x : Reg} {o : Order} {ty : Nat} {w : Width} {t : TCtl}
    (hc : ∀ e ∈ t.ctl, e.1 = 0) (hm : ∀ m, t.msgLab m = 0 ∧ ((t.msg m).elim 0 (·.2.label) = 0 ∨ U)) {v lb : Nat}
        {made : Bool}
    (hlb : lb = 0) (he : ∀ e ∈ op.regs, t.lab e = 0) :
    LeavesB U (.rmw op r k off x o ty w) t (t.found op r v lb made).next := by
  cases op with
  | cas e weak =>
    refine ⟨hc, fun q => ⟨fun h => ?_, fun h h0 => ?_⟩, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, hm,
      List.mem_singleton.mpr rfl⟩
    · change (if q = e then joinLabel lb (t.lab e) else if q = r then lb else t.lab q) = 0
      split
      · exact joinLabel_zero hlb (he e List.mem_cons_self)
      · next h1 =>
        split
        · exact hlb
        · next h2 => exact ((List.mem_cons.mp h).elim h2 fun h => h1 (List.mem_singleton.mp h)).elim
    · change (if q = e then joinLabel lb (t.lab e) else if q = r then lb else t.lab q) = 0
      rw [if_neg fun h1 => h (List.mem_cons_of_mem _ (List.mem_singleton.mpr h1)),
        if_neg fun h1 => h (List.mem_cons.mpr (.inl h1))]
      exact h0
  | _ => exact .putNext hc hm rfl rfl rfl hlb

theorem LeavesB.branched {U : Prop} {t : TCtl} (hc : ∀ e ∈ t.ctl, e.1 = 0)
    (hm : ∀ m, t.msgLab m = 0 ∧ ((t.msg m).elim 0 (·.2.label) = 0 ∨ U)) {r : Reg} {k p : Nat} (hr : t.lab r = 0)
    (hp : p ∈ (Instr.branch r k).goes t.pc) : LeavesB U (.branch r k) t (t.branched r p) where
  ctl e he := by
    rcases List.mem_cons.mp he with rfl | he
    · exact or_zero hr (find_label_zero hc _)
    · exact hc e ((List.mem_filter.mp he).1)
  lab q := ⟨fun h => (by cases h), fun _ h => h⟩
  capLab q := ⟨fun h => (by cases h), fun _ h => h⟩
  msg := hm
  pc := hp

/-- A silent polling instruction leaves public labels. -/
theorem Silent.leaves {U : Prop} {x : Execution} {hw : Hw} {f : Nat → Nat → Nat} {c : Ctx} {n : Nat} {t t' : TCtl} {i : Instr}
    (hx : PublicX U hw x c) (h : Silent x f c n t i t')
    (hU : U → ∀ r m, i ≠ .msgPayload r m) (hp : i.polls = true) (hc : ∀ e ∈ t.ctl, e.1 = 0)
    (hlab : ∀ q ∈ i.flow.2.1, t.lab q = 0) (hm : ∀ m, t.msgLab m = 0 ∧ ((t.msg m).elim 0 (·.2.label) = 0 ∨ U)) :
    LeavesB U i t t' := by
  have hctl : t.ctlLab = 0 := foldl_or_zero Prod.fst t.ctl hc
  have htake : ∀ {m q : Reg} {o : Option (Nat × Message)} {lb : Nat}, lb = 0 → (o.elim 0 (·.2.label) = 0 ∨ U) →
      LeavesB U (.take m q) t { t with
        msg := fun r => if r = m then o else t.msg r, msgLab := fun r => if r = m then lb else t.msgLab r,
        pc := t.pc + 1 } := by
    intro m q o lb hlb ho
    refine ⟨hc, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, fun q => ⟨fun h => (by cases h), fun _ h => h⟩,
      fun y => ?_, List.mem_singleton.mpr rfl⟩
    by_cases hy : y = m
    · refine ⟨(if_pos hy).trans hlb, ?_⟩
      change (if y = m then o else t.msg y).elim 0 (·.2.label) = 0 ∨ U
      rw [if_pos hy]
      exact ho
    · refine ⟨(if_neg hy).trans (hm y).1, ?_⟩
      change (if y = m then o else t.msg y).elim 0 (·.2.label) = 0 ∨ U
      rw [if_neg hy]
      exact (hm y).2
  cases h with
  | const r v => exact .putNext hc hm rfl rfl rfl hctl
  | arith o r a b =>
    exact .putNext hc hm rfl rfl rfl (joinLabel_zero (joinLabel_zero (hlab a List.mem_cons_self)
      (hlab b (List.mem_cons_of_mem a List.mem_cons_self))) hctl)
  | jump k =>
    exact ⟨hc, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, fun q => ⟨fun h => (by cases h), fun _ h => h⟩, hm,
      List.mem_singleton.mpr rfl⟩
  | branchTaken r k => exact .branched hc hm (hlab r List.mem_cons_self) List.mem_cons_self
  | branchNext r k => exact .branched hc hm (hlab r List.mem_cons_self) (List.mem_cons_of_mem k List.mem_cons_self)
  | take m q j msg hj =>
    have hz := hx.recv j msg hj
    exact htake (joinLabel_zero (hlab q List.mem_cons_self) hctl) hz
  | takeNone m q => exact htake (joinLabel_zero (hlab q List.mem_cons_self) hctl) (Or.inl rfl)
  | msgPresent r m => exact .putNext hc hm rfl rfl rfl (joinLabel_zero (hm m).1 hctl)
  | msgPayload r m => exact .putNext hc hm rfl rfl rfl (joinLabel_zero (joinLabel_zero
      ((hm m).2.resolve_right fun h => hU h r m rfl) (hm m).1) hctl)
  | pick k j =>
    have hz : joinLabel (joinLabel (t.lab j) t.ctlLab) (x.shapeAt n) = 0 :=
      joinLabel_zero (joinLabel_zero (hlab j List.mem_cons_self) hctl) (hx.shape n)
    exact ⟨hc, fun q => ⟨fun h => (by cases h), fun _ h => h⟩,
      fun q => ⟨fun h => (if_pos (List.mem_singleton.mp h)).trans hz,
        fun h h0 => (if_neg fun hq => h (List.mem_singleton.mpr hq)).trans h0⟩, hm, List.mem_singleton.mpr rfl⟩
  | _ => cases hp

/-- A polling instruction with an event leaves public labels. -/
theorem Emits.leaves {U : Prop} {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {n : Nat} {t t' : TCtl} {i : Instr}
    {e : Ev} (hx : PublicX U hw x c) (hev : x.event n = some e) (h : Emits x hw dur c n t i e t') (hp : i.polls = true)
    (hc : ∀ e ∈ t.ctl, e.1 = 0) (hlab : ∀ q ∈ i.flow.2.1, t.lab q = 0) (hcap : ∀ k ∈ i.flow.2.2.2, t.capLab k = 0)
    (hm : ∀ m, t.msgLab m = 0 ∧ ((t.msg m).elim 0 (·.2.label) = 0 ∨ U)) : LeavesB U i t t' := by
  have hctl : t.ctlLab = 0 := foldl_or_zero Prod.fst t.ctl hc
  have hword : ∀ {h : Handle} {a : Event} {u : Option Nat} {d lb : Nat}, e = .access h a u d → a.ctx = c →
      x.CellLabel n h lb → x.wordLabel n a.loc lb = 0 := fun he hc hl =>
    have hz := hx.cell n _ _ _ _ (hev.trans (congrArg some he)) hc
    (if_neg hz.2).trans (hz.1 _ hl)
  cases h with
  | load r k off _ _ _ _ _ _ _ _ hl =>
    exact .putNext hc hm rfl rfl rfl (joinLabel_zero (joinLabel_zero (hword rfl rfl hl)
      (Width.label_zero fun q h => hlab q h)) (joinLabel_zero (hcap k List.mem_cons_self) hctl))
  | store => exact .next hc hm rfl rfl rfl
  | rmw op r k off v _ _ _ _ _ _ _ _ _ _ _ hl | rmwFail op r k off v _ _ _ _ _ _ _ _ _ hl =>
    exact .found hc hm (joinLabel_zero (joinLabel_zero (hword rfl rfl hl)
      (Width.label_zero fun q h => hlab q (List.mem_append_left _ (List.mem_append_left _ h))))
        (joinLabel_zero (hcap k List.mem_cons_self) hctl)) fun e he => hlab e (List.mem_append_right _ he)
  | fence => exact .next hc hm rfl rfl rfl
  | send => exact .next hc hm rfl rfl rfl
  | ask => exact .next hc hm rfl rfl rfl
  | clock r v => exact .putNext hc hm rfl rfl rfl (joinLabel_zero (hx.dom _) hctl)
  | _ => cases hp

/-- What a polling instruction leaves is public where the code goes on. -/
theorem LeavesB.public {U : Prop} {code : Code} {W K : Nat → List Reg} (hcl : Clean code W K) {i : Instr} {t t' : TCtl}
    (h : LeavesB U i t t') (hi : code.instr t.pc = some i) (hl : PublicTCtl U W K t) : PublicTCtl U W K t' := by
  have hw := hcl.writes _ _ hi _ h.pc
  refine ⟨h.ctl, fun r hr => ?_, fun k hk => ?_, h.msg⟩
  · by_cases hq : r ∈ i.flow.1
    · exact (h.lab r).1 hq
    · exact (h.lab r).2 hq (hl.lab r ((hw.1 r hr).resolve_left hq))
  · by_cases hq : k ∈ i.flow.2.2.1
    · exact (h.capLab k).1 hq
    · exact (h.capLab k).2 hq (hl.capLab k ((hw.2 k hk).resolve_left hq))

/-- A control at an entry reads nothing yet, whatever a loader left in its registers. -/
theorem entry_publicB {U : Prop} {code : Code} {W K : Nat → List Reg} (h : Clean code W K) {c : Ctx} {t : TCtl}
    (hl : RestartTCtlOk code c t) : PublicTCtl U W K t := by
  have hp : t.pc = code.entry c := by
    rcases hl with hl | rfl
    · exact hl.1
    · rfl
  have hc : t.ctl = [] := by
    rcases hl with hl | rfl
    · exact hl.2.2.1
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

theorem entry_startB {code : Code} {W K : Nat → List Reg} (h : Clean code W K) {c : Ctx} {t : TCtl}
    (hl : RestartTCtlOk code c t) {sh : Shadow Nat} (hs : PublicShadow [] [] sh) :
    PublicShadow (W t.pc) (K t.pc) sh := by
  have hp : t.pc = code.entry c := by
    rcases hl with hl | rfl
    · exact hl.1
    · rfl
  rw [hp, (h.entry c).1, (h.entry c).2]
  exact hs

/-- Planting faults and foreign shapes changes no label. -/
theorem plantTo_public {x : Execution} {code : Code} {hw : Hw} {outside : Ctx → Bool} {c : Ctx} (n : Nat) :
    ∀ {W K : List Reg} {sh : Shadow Nat}, PublicShadow W K sh → PublicShadow W K (Shadow.plantTo x code hw outside c n sh) := by
  unfold Shadow.plantTo
  generalize List.range n = js
  induction js with
  | nil => exact fun h => h
  | cons j js ih =>
    intro W K sh h
    rw [List.foldl_cons]
    refine ih ?_
    split
    · split
      · exact h.congr rfl rfl rfl rfl rfl
      · split <;> exact h.congr rfl rfl rfl rfl rfl
      · exact h.congr rfl rfl rfl rfl rfl
    · exact h

/-- Clearing words changes no label. -/
theorem clearFor_public {W K : List Reg} {x : Execution} {n dm : Nat} {sh : Shadow Nat} {i : Instr} {t t' : TCtl}
    (h : PublicShadow W K sh) (hp : i.polls = true) : PublicShadow W K (ShadowVisits.clearFor x n dm sh i t t') := by
  cases i <;> first | exact h | cases hp

theorem clearForEv_public {W K : List Reg} {x : Execution} {n dm : Nat} {sh : Shadow Nat} {e : Ev} {i : Instr}
    {t t' : TCtl}
    (h : PublicShadow W K sh) (hp : i.polls = true) :
    PublicShadow W K (ShadowVisits.clearForEv x n dm sh e i t t') := by
  unfold ShadowVisits.clearForEv
  split
  · exact clearFor_public h hp
  · exact clearFor_public h hp
  · exact h

/-- The shadow of a polling instruction that leaves public labels is public. -/
theorem step_publicB {U : Prop} {W K W' K' : List Reg} {sh : Shadow Nat} (h : PublicShadow W K sh) {i : Instr}
    (hp : i.polls = true) (hr : (∀ r ∈ i.flow.2.1, r ∈ W) ∧ ∀ k ∈ i.flow.2.2.2, k ∈ K)
    (hw : (∀ r ∈ W', r ∈ i.flow.1 ∨ r ∈ W) ∧ ∀ k ∈ K', k ∈ i.flow.2.2.1 ∨ k ∈ K) {t t' : TCtl}
    (hl : LeavesB U i t t') {pc : Nat} {join : Option Nat} {msgAns : Reg → List Nat} {took : Option (Nat × Option Nat)}
    {words : List Nat} {fr ph phQ : Nat} :
    PublicShadow W' K' (sh.step pc i join t'.lab t'.capLab msgAns took words fr ph phQ) := by
  refine h.step hp hr hw (fun q hq => (hl.lab q).1 hq) (fun q hq => (hl.capLab q).1 hq)

/-- Along the visits of a context of clean polling code its control and its shadow stay public. -/
theorem Clean.public_visits {x : Execution} {code : Code} {hw : Hw} {outside : Ctx → Bool} {c : Ctx}
    {U : Prop} {W K : Nat → List Reg} (hcl : Clean code W K) (hU : U → code.Unread) (hr : hw.cpuFaults = false) (hx : PublicX U hw x c) {t u : TCtl}
    {sh sh' : Shadow Nat} {evs rest : List (Nat × Ev)} (h : ShadowVisits x code hw outside c t sh evs u sh' rest) :
    (∀ p ∈ evs, x.event p.1 = some p.2) → PublicTCtl U W K t → PublicShadow (W t.pc) (K t.pc) sh →
      PublicTCtl U W K u ∧ PublicShadow (W u.pc) (K u.pc) sh' := by
  have habs : hw.cpuFaults = true → False := fun h => by rw [hr] at h; cases h
  induction h with
  | here => exact fun _ h1 h2 => ⟨h1, h2⟩
  | @silent t t' _ _ _ ins _ _ dm w _ hi hs _ _ _ ih =>
    intro hev h1 h2
    have hp := hcl.polls _ _ hi
    have hle := hs.leaves hx (fun h r m he => hU h _ r m (hi.trans (congrArg some he))) hp (fun e h => h1.ctl e ((List.mem_filter.mp h).1))
      (fun q hq => h1.lab q ((hcl.reads _ _ hi).1 q hq)) h1.msg
    have hle' : LeavesB U ins t t' := ⟨hle.ctl, hle.lab, hle.capLab, hle.msg, hle.pc⟩
    have hpu := LeavesB.public hcl hle' hi h1
    exact ih hev ⟨hpu.ctl, hpu.lab, hpu.capLab, hpu.msg⟩ (clearFor_public
      (step_publicB (plantTo_public _ h2) hp (hcl.reads _ _ hi) (hcl.writes _ _ hi _ hle'.pc) hle') hp)
  | @emit t t' _ _ _ ins _ _ _ _ dm w _ hi hs _ _ _ ih =>
    intro hev h1 h2
    have hp := hcl.polls _ _ hi
    have hle := hs.leaves hx (hev _ List.mem_cons_self) hp (fun e h => h1.ctl e ((List.mem_filter.mp h).1))
      (fun q hq => h1.lab q ((hcl.reads _ _ hi).1 q hq)) (fun k hk => h1.capLab k ((hcl.reads _ _ hi).2 k hk)) h1.msg
    have hle' : LeavesB U ins t t' := ⟨hle.ctl, hle.lab, hle.capLab, hle.msg, hle.pc⟩
    have hpu := LeavesB.public hcl hle' hi h1
    exact ih (fun p hp => hev p (List.mem_cons_of_mem _ hp)) ⟨hpu.ctl, hpu.lab, hpu.capLab, hpu.msg⟩
      (clearForEv_public
        (step_publicB (plantTo_public _ h2) hp (hcl.reads _ _ hi) (hcl.writes _ _ hi _ hle'.pc) hle') hp)
  | tick _ _ _ ih =>
    exact fun hev h1 h2 => ih (fun p hp => hev p (List.mem_cons_of_mem _ hp))
      ⟨h1.ctl, h1.lab, h1.capLab, h1.msg⟩ h2
  | touch _ _ _ ih =>
    exact fun hev h1 h2 => ih (fun p hp => hev p (List.mem_cons_of_mem _ hp))
      ⟨h1.ctl, h1.lab, h1.capLab, h1.msg⟩ h2
  | spec _ _ _ _ _ _ ih => exact fun hev => ih (fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | answer _ ih => exact fun hev => ih (fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | crash _ h0 _ ih =>
    exact fun hev _ _ => ih (fun p hp => hev p (List.mem_cons_of_mem _ hp)) (entry_publicB hcl h0)
      (entry_startB hcl h0 ((PublicShadow.start _ _).congr rfl rfl rfl rfl rfl))
  | glitch h => exact (habs h).elim
  | glitchPc h => exact (habs h).elim
  | stopCrash _ _ _ _ _ _ h0 _ ih =>
    exact fun hev _ _ => ih (fun p hp => hev p (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ hp)))) (entry_publicB hcl h0)
      (entry_startB hcl h0 ((PublicShadow.start _ _).congr rfl rfl rfl rfl rfl))

/-- What the visits of a context leave are its last events. -/
theorem ShadowVisits.suffix {x : Execution} {code : Code} {hw : Hw} {outside : Ctx → Bool} {c : Ctx} {t t' : TCtl}
    {sh sh' : Shadow Nat} {evs rest : List (Nat × Ev)}
    (h : ShadowVisits x code hw outside c t sh evs t' sh' rest) : rest <:+ evs := by
  induction h with
  | here => exact List.suffix_refl _
  | silent _ _ _ _ _ _ _ _ ih => exact ih
  | emit _ _ _ _ _ _ _ _ ih | spec _ _ _ _ _ _ ih | tick _ _ _ ih | touch _ _ _ ih | answer _ ih | crash _ _ _ ih
  | glitch _ _ _ ih | glitchPc _ _ _ _ ih => exact ih.trans (List.suffix_cons _ _)
  | stopCrash _ _ _ _ _ _ _ _ ih =>
    exact ((ih.trans (List.suffix_cons _ _)).trans (List.suffix_append _ _)).trans (List.suffix_cons _ _)

/-- The flow leg of B holds of clean polling code that writes every register before it reads it and meets only public
    data, whatever it branches on, as `Clean.flowsKept` over A: the clock is public to a reader without secrets, and
    whether an answer came to anybody. -/
theorem Clean.flowsKeptB {E : Execution → Prop} {code : Code} {hw : Hw} {outside : Ctx → Bool}
    {U : Prop} {W K : Nat → List Reg} (hcl : Clean code W K) (hU : U → code.Unread) (hf : code.WritesFirst) (hr : hw.cpuFaults = false)
    (level chan : Nat → Nat)
    (hpub : ∀ x, E x → ∀ c, outside c = false → PublicX U hw x c) : FlowsKeptB E code hw outside level chan := by
  have hfl : ∀ {a b : Nat}, a = 0 → Flows a b := fun {a b} ha => by
    change a &&& b = a
    rw [ha]
    exact Nat.zero_and b
  refine ⟨hf, fun x hE c evs t0 u sh i e rest ins w t' ho hev h0 hv _ hi hem => ?_,
    fun x hE c evs t0 u sh i rest shp ho hev h0 hv _ hi => ?_⟩
  · have hsh := (Clean.public_visits hcl hU hr (hpub x hE c ho) hv (fun p hp => (hev.2.1 p hp).1)
      (entry_publicB hcl h0) (entry_startB hcl h0 (.start _ _))).2.at u.pc
    have hin := hsh.inLab ins (hcl.reads _ _ hi)
    have hctl : (sh.at u.pc).ctlLab = 0 := foldl_or_zero Prod.fst _ hsh.ctl
    have hpi := hcl.polls _ _ hi
    cases ins with
    | send qid payload label ch released auth =>
      refine hfl (or_zero (or_zero (or_zero (beq_iff_eq.mp hpi) (hsh.lab qid ((hcl.reads _ _ hi).1 qid List.mem_cons_self)))
        ?_) hctl)
      split
      · rfl
      · exact hsh.lab payload ((hcl.reads _ _ hi).1 payload (List.mem_cons_of_mem qid List.mem_cons_self))
    | store => exact ⟨fun _ _ => ⟨hfl hin, True.intro⟩, Or.inl hctl⟩
    | rmw op r k off v order ty width =>
      refine ⟨fun lb hl => ⟨hfl hin, ?_⟩, Or.inl hctl⟩
      cases op with
      | cas a weak =>
        refine ⟨?_, fun _ => hsh.course⟩
        have he := (hev.2.1 _ (hv.suffix.subset List.mem_cons_self)).1
        cases hem with
        | rmw => exact ((hpub x hE c ho).cell _ _ _ _ _ he rfl).1 lb hl
        | rmwFail => exact ((hpub x hE c ho).cell _ _ _ _ _ he rfl).1 lb hl
      | _ => exact True.intro
    | ask | stop => exact or_zero hsh.course hin
    | const | arith | jump | branch | pick | load | clock | fence | take | msgPresent | msgPayload => trivial
    | _ => cases hpi
  · have hsh := (Clean.public_visits hcl hU hr (hpub x hE c ho) hv (fun p hp => (hev.2.1 p hp).1)
      (entry_publicB hcl h0) (entry_startB hcl h0 (.start _ _))).2.at u.pc
    exact or_zero hsh.course (hsh.inLab .stop (hcl.reads _ _ hi))

end Gabbro.Core.Axiomatic
