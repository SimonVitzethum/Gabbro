module

public import Core.Trusted.Proofs.Axiomatic.Thread
public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Trusted.Proofs.Solo.Duty
public import Core.Lang.M0a.Proofs.B.Step
public import Core.Lang.M0a.Proofs.Flow.Check

/-
  Every value the program context reads in B is public (`Open`), also after a start that leaves anything in its
  registers: the text writes a register before it reads it, its cells are public, and so is every answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- What the control has written since the start is public. -/
structure Open (code : Code) (t : TCtl) (D K : Reg → Prop) : Prop where
  way : code.Unwritten D K t.pc
  lab : ∀ r, ¬ D r → t.lab r = 0
  cap : ∀ k, ¬ K k → t.capLab k = 0
  take : ∀ m, t.msgLab m = 0
  msg : ∀ m a, t.msg m = some a → a.2.label = 0
  ctl : ∀ e ∈ t.ctl, e.1 = 0

/-- What the control has written after instruction `ins`. -/
abbrev Open.After (code : Code) (ins : Instr) (t : TCtl) (D K : Reg → Prop) : Prop :=
  Open code t (fun r => D r ∧ r ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1)

variable {x : Execution} {hw : Hw} {p : Prog} {code : Code} {n z : Nat} {t t' : TCtl} {D K : Reg → Prop}

theorem ctl_zero {l : List (Nat × Nat)} (h : ∀ e ∈ l, e.1 = 0) : l.foldl (fun a e => a ||| e.1) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, h e List.mem_cons_self]
    exact ih fun e he => h e (List.mem_cons_of_mem _ he)

theorem Open.join (O : Open code t D K) : Open code (t.atJoin code.joinAt) D K where
  way := O.way
  lab := O.lab
  cap := O.cap
  take := O.take
  msg := O.msg
  ctl e he := O.ctl e (List.mem_filter.mp he).1

theorem Open.zero (O : Open code t D K) : t.ctlLab = 0 := ctl_zero O.ctl

/-- The control only changes in what no label sees. -/
theorem Open.same (O : Open code t D K) (h1 : t'.pc = t.pc) (h2 : t'.lab = t.lab) (h3 : t'.capLab = t.capLab)
    (h4 : t'.msgLab = t.msgLab) (h5 : t'.msg = t.msg) (h6 : t'.ctl = t.ctl) : Open code t' D K where
  way := by rw [h1]; exact O.way
  lab := by rw [h2]; exact O.lab
  cap := by rw [h3]; exact O.cap
  take := by rw [h4]; exact O.take
  msg := by rw [h5]; exact O.msg
  ctl := by rw [h6]; exact O.ctl

/-- An instruction that leaves the messages and the open branches as they are. -/
theorem Open.step (O : Open code t D K) {ins : Instr} (h : code.instr t.pc = some ins)
    (h1 : t'.pc ∈ ins.succs t.pc ∨ t'.pc = t.pc + 1) (h2 : ∀ r, t'.lab r = 0 ∨ (t'.lab r = t.lab r ∧ r ∉ ins.flow.1))
    (h3 : ∀ k, t'.capLab k = 0 ∨ (t'.capLab k = t.capLab k ∧ k ∉ ins.flow.2.2.1)) (h4 : t'.msgLab = t.msgLab)
    (h5 : t'.msg = t.msg) (h6 : t'.ctl = t.ctl) :
    Open code t' (fun r => D r ∧ r ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) where
  way := .next O.way h h1
  lab r hr := by
    rcases h2 r with h | ⟨h, h'⟩
    · exact h
    · rw [h]; exact O.lab r fun hd => hr ⟨hd, h'⟩
  cap k hk := by
    rcases h3 k with h | ⟨h, h'⟩
    · exact h
    · rw [h]; exact O.cap k fun hd => hk ⟨hd, h'⟩
  take := by rw [h4]; exact O.take
  msg := by rw [h5]; exact O.msg
  ctl := by rw [h6]; exact O.ctl

/-- An instruction that writes one number register, with a public value. -/
theorem Open.put (O : Open code t D K) {ins : Instr} (h : code.instr t.pc = some ins) {r v lb : Nat} (hl : lb = 0)
    (hf : ins.flow.1 = [r]) (hf' : ins.flow.2.2.1 = []) :
    Open code (t.put r v lb).next (fun r => D r ∧ r ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) := by
  refine O.step h (.inr rfl) (fun q => ?_) (fun k => .inr ⟨rfl, by rw [hf']; exact List.not_mem_nil⟩) rfl rfl rfl
  show (if q = r then lb else t.lab q) = 0 ∨ (if q = r then lb else t.lab q) = t.lab q ∧ _
  split
  · exact .inl hl
  · rename_i hq
    exact .inr ⟨rfl, by rw [hf]; exact fun h => hq (List.mem_singleton.mp h)⟩

/-- An instruction that writes no register. -/
theorem Open.pass (O : Open code t D K) {ins : Instr} (h : code.instr t.pc = some ins) (hf : ins.flow.1 = [])
    (hf' : ins.flow.2.2.1 = []) :
    Open code t.next (fun r => D r ∧ r ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) :=
  O.step h (.inr rfl) (fun _ => .inr ⟨rfl, by rw [hf]; exact List.not_mem_nil⟩)
    (fun _ => .inr ⟨rfl, by rw [hf']; exact List.not_mem_nil⟩) rfl rfl rfl

/-- A start has written nothing yet. -/
theorem Open.fresh {c : Ctx} (h : RestartTCtlOk code c t) : Open code t (fun _ => True) (fun _ => True) := by
  refine ⟨?way, fun r h => absurd trivial h, fun r h => absurd trivial h, ?_, ?_, ?_⟩
  case way =>
    rw [show t.pc = code.entry c by rcases h with h | rfl; exact h.1; rfl]
    exact .entry c
  · rcases h with h | rfl
    · exact fun m => (h.2.1 m).2.2.1
    · exact fun _ => rfl
  · rcases h with h | rfl
    · exact fun m a h' => by rw [(h.2.1 m).2.2.2.2.1] at h'; cases h'
    · exact fun _ _ h' => by cases h'
  · rcases h with h | rfl
    · rw [h.2.2.1]; exact fun _ h' => by cases h'
    · exact fun _ h' => by cases h'

theorem Open.new (h : RestartTCtlOk code 0 t) : ∃ D K, Open code t D K := ⟨_, _, .fresh h⟩

theorem Open.branch (O : Open code t D K) {r k q : Nat} (h : code.instr t.pc = some (.branch r k)) (hr : t.lab r = 0)
    (hq : q = k ∨ q = t.pc + 1) : Open.After code (.branch r k) (t.branched r q) D K := by
  refine ⟨.next O.way h (hq.imp (fun h : q = k => by rw [h]; exact List.mem_cons_self) id),
    fun r' h => O.lab r' fun hd =>
    h ⟨hd, List.not_mem_nil⟩, fun k h => O.cap k fun hd => h ⟨hd, List.not_mem_nil⟩, O.take, O.msg, fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | he
  · show t.lab r ||| _ = 0
    rw [hr, Nat.zero_or]
    cases hf : t.ctl.find? fun e => e.2 == t.pc with
    | none => rfl
    | some e => exact O.ctl e (List.mem_of_find?_eq_some hf)
  · exact O.ctl e (List.mem_filter.mp he).1

/-- An instruction of a team without an event leaves only public data in the control, where the shape of the memory is
    public. -/
theorem Open.quiet (hc : code.WritesFirst) (R : ∀ i c m, x.event i = some (.recv c m) → m.label = 0)
    (O : Open code t D K) {f : Nat → Nat → Nat} {c : Ctx} {ins : Instr} {u : TCtl}
    (h1 : code.instr t.pc = some ins) (hi : TeamForm ins) (hs : ∀ k i, ins = .pick k i → x.shapeAt n = 0)
    (h2 : Axiomatic.Silent x f c n (t.atJoin code.joinAt) ins u) : Open.After code ins u D K := by
  have O := O.join
  obtain ⟨hr, -⟩ := hc _ _ _ _ O.way h1
  cases h2 with
  | const r v => exact O.put h1 O.zero rfl rfl
  | arith o r a b =>
    refine O.put h1 ?_ rfl rfl
    rw [O.zero, O.lab a (hr a List.mem_cons_self), O.lab b (hr b (List.mem_cons_of_mem _ List.mem_cons_self))]
    rfl
  | jump k =>
    exact O.step h1 (.inl List.mem_cons_self) (fun _ => .inr ⟨rfl, List.not_mem_nil⟩)
      (fun _ => .inr ⟨rfl, List.not_mem_nil⟩) rfl rfl rfl
  | branchTaken r k => exact O.branch h1 (O.lab r (hr r List.mem_cons_self)) (.inl rfl)
  | branchNext r k => exact O.branch h1 (O.lab r (hr r List.mem_cons_self)) (.inr rfl)
  | take m q j msg h3 =>
    refine ⟨.next O.way h1 (.inr rfl), fun r' h => O.lab r' fun hd =>
      h ⟨hd, List.not_mem_nil⟩, fun k h => O.cap k fun hd => h ⟨hd, List.not_mem_nil⟩, fun m' => ?_, fun m' a h4 => ?_,
      O.ctl⟩
    · show (if m' = m then _ else _) = 0
      split
      · rw [O.zero, O.lab q (hr q List.mem_cons_self)]; rfl
      · exact O.take m'
    · dsimp only at h4
      split at h4
      · cases h4; exact R _ _ _ h3
      · exact O.msg m' a h4
  | takeNone m q =>
    refine ⟨.next O.way h1 (.inr rfl), fun r' h => O.lab r' fun hd =>
      h ⟨hd, List.not_mem_nil⟩, fun k h => O.cap k fun hd => h ⟨hd, List.not_mem_nil⟩, fun m' => ?_, fun m' a h4 => ?_,
      O.ctl⟩
    · show (if m' = m then _ else _) = 0
      split
      · rw [O.zero, O.lab q (hr q List.mem_cons_self)]; rfl
      · exact O.take m'
    · dsimp only at h4
      split at h4
      · cases h4
      · exact O.msg m' a h4
  | msgPresent r m => exact O.put h1 (by rw [O.zero, O.take m]; rfl) rfl rfl
  | msgPayload r m =>
    refine O.put h1 ?_ rfl rfl
    rw [O.zero, O.take m]
    cases h : (t.atJoin code.joinAt).msg m with
    | none => rfl
    | some a => show joinLabel (joinLabel a.2.label 0) 0 = 0; rw [O.msg m a h]; rfl
  | pick k i =>
    refine O.step h1 (.inr rfl) (fun _ => .inr ⟨rfl, List.not_mem_nil⟩) (fun q => ?_) rfl rfl rfl
    show (if q = k then _ else _) = 0 ∨ (if q = k then _ else _) = _ ∧ q ∉ [k]
    split
    · refine .inl ?_
      rw [O.zero, O.lab i (hr i List.mem_cons_self), hs k i rfl]
      rfl
    · rename_i hq
      exact .inr ⟨rfl, fun h => hq (List.mem_singleton.mp h)⟩
  | hash | flushTiming => exact hi.elim

/-- An instruction of a team with an event leaves only public data in the control, where the shape of the memory, its
    words and the cells it uses are public. -/
theorem Open.acts (hc : code.WritesFirst) (O : Open code t D K) {dur : Instr → Nat} {c : Ctx} {ins : Instr} {e : Ev}
    {u : TCtl} (hz : hw.zeroesFresh = true) (hpool : hw.pool = none)
    (h1 : code.instr t.pc = some ins) (hi : TeamForm ins)
    (h : Emits x hw dur c n (t.atJoin code.joinAt) ins e u) (hs : x.shapeAt n = 0) (hl : ∀ l, x.wordLabel n l 0 = 0)
    (hd : ∀ h ev a d lb, e = .access h ev a d → x.CellLabel n h lb → lb = 0) : Open.After code ins u D K := by
  have O := O.join
  obtain ⟨hr, hk⟩ := hc _ _ _ _ O.way h1
  cases h with
  | load r k off o ty w rf v lb h2 h3 h4 =>
    refine O.put h1 ?_ rfl rfl
    rw [O.zero, Width.label_zero fun q hq => O.lab q (hr q hq), O.cap k (hk k List.mem_cons_self),
      hd _ _ _ _ _ rfl h4, hl]
    rfl
  | allocS k st sz l kd pu ly ex b g o | allocSFail k st sz l kd pu ly ex o =>
    have h0 := O.lab sz (hr sz List.mem_cons_self)
    refine O.step h1 (.inr rfl) (fun q => ?_) (fun q => ?_) rfl rfl rfl
    · show (if q = st then _ else _) = 0 ∨ (if q = st then _ else _) = _ ∧ q ∉ [st]
      split
      · refine .inl ?_
        rw [O.zero, h0, Execution.roomAt_none hpool, hs]
        rfl
      · rename_i hq
        exact .inr ⟨rfl, fun h => hq (List.mem_singleton.mp h)⟩
    · show (if q = k then _ else _) = 0 ∨ (if q = k then _ else _) = _ ∧ q ∉ [k]
      split
      · refine .inl ?_
        rw [O.zero, h0, Execution.roomAt_none hpool, hs]
        rfl
      · rename_i hq
        exact .inr ⟨rfl, fun h => hq (List.mem_singleton.mp h)⟩
  | spawn st r d | spawnFail st r d =>
    refine O.put h1 ?_ rfl rfl
    rw [O.zero, O.lab r (hr r List.mem_cons_self), hs]
    rfl
  | lockWait l rk =>
    refine ⟨?_, fun r h => O.lab r fun hd => h ⟨hd, List.not_mem_nil⟩, fun k h => O.cap k fun hd =>
      h ⟨hd, List.not_mem_nil⟩, O.take, O.msg, O.ctl⟩
    rw [show (fun r => D r ∧ r ∉ (Instr.lock l rk).flow.1) = D from funext fun r => propext
      ⟨And.left, fun h => ⟨h, List.not_mem_nil⟩⟩, show (fun k => K k ∧ k ∉ (Instr.lock l rk).flow.2.2.1) = K from
      funext fun r => propext ⟨And.left, fun h => ⟨h, List.not_mem_nil⟩⟩]
    exact O.way
  | store | free | send | ask | assert | grant | share | join | mark | require | lock | unlock =>
      exact O.pass h1 rfl rfl
  | allocSFresh _ _ _ _ _ _ _ _ _ _ _ _ h => rw [hz] at h; cases h
  | _ => exact hi.elim

/-- An instruction without an event leaves only public data in the control. -/
theorem Open.silent (hp : p.Lone) (R : ∀ i c m, x.event i = some (.recv c m) → m.label = 0)
    (O : Open (elaborateText p.text) t D K) {f : Nat → Nat → Nat} {ins : Instr} {u : TCtl}
    (h1 : (elaborateText p.text).instr t.pc = some ins)
    (h2 : Axiomatic.Silent x f 0 n (t.atJoin (elaborateText p.text).joinAt) ins u) :
    Open.After (elaborateText p.text) ins u D K :=
  O.quiet hp.writesFirst R h1 (hp.instrForm h1).crew.team (fun _ _ h => by
    have h3 := hp.instrForm h1
    rw [h] at h3
    exact h3.elim) h2

theorem Open.ran (hp : p.Lone) (R : ∀ i c m, x.event i = some (.recv c m) → m.label = 0)
    (O : Open (elaborateText p.text) t D K) (h : ThreadRan x (elaborateText p.text) hw 0 n t t') :
    ∃ D K, Open (elaborateText p.text) t' D K := by
  obtain ⟨-, ins, u, dm, h1, h2, -, rfl⟩ := h
  exact ⟨_, _, (O.silent hp R h1 h2).same rfl rfl rfl rfl rfl rfl⟩

/-- An instruction with an event. -/
theorem Open.emit (hp : p.Lone) (hpool : hw.pool = none) (S : Solo x hw)
    (O : Open (elaborateText p.text) t D K) {dur : Instr → Nat}
    {ins : Instr}
    {e : Ev} {u : TCtl} (he : x.event n = some e) (h1 : (elaborateText p.text).instr t.pc = some ins)
    (h : Emits x hw dur 0 n (t.atJoin (elaborateText p.text).joinAt) ins e u) (hd : Deed p x z n e) (ht : x.Tidy n)
    (hs : x.shapeAt n = 0) : Open.After (elaborateText p.text) ins u D K ∧ Shown e := by
  have hi := hp.instrForm h1
  have O := O.join
  obtain ⟨hr, hk⟩ := hp.writesFirst _ _ _ _ O.way h1
  cases h with
  | load r k off o ty w rf v lb h2 h3 h4 =>
    obtain ⟨a, m, -, h5, h6, -⟩ := hd
    refine ⟨O.put h1 ?_ rfl rfl, rfl⟩
    rw [O.zero, Width.label_zero fun q hq => O.lab q (hr q hq), O.cap k (hk k List.mem_cons_self), S.label h5 ht h6 h4]
    have : x.wordLabel n ((t.atJoin (elaborateText p.text).joinAt).addr k off) 0 = 0 := by
      refine if_neg ?_
      rintro ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩, -⟩
      rcases S.ev _ _ h with h | h | h <;> cases h
    rw [this]
    rfl
  | store k off v o ty w au ai b old h2 =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    refine ⟨O.pass h1 rfl rfl, ?_⟩
    show joinLabel (joinLabel _ _) (joinLabel _ _) = 0
    rw [O.zero, Width.label_zero fun q hq => O.lab q (hr q (List.mem_append_left _ (List.mem_append_left _ hq))),
      O.lab v (hr v (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))), O.cap k (hk k
          List.mem_cons_self)]
    rfl
  | free k lb h2 =>
    obtain ⟨a, m, -, h5, h6, -⟩ := hd
    refine ⟨O.pass h1 rfl rfl, ?_⟩
    show joinLabel (joinLabel _ _) _ = 0
    rw [O.zero, O.cap k (hk k List.mem_cons_self), S.label h5 ht h6 h2]
    rfl
  | allocS k st sz l kd pu ly ex b g o | allocSFail k st sz l kd pu ly ex o =>
    have h0 := O.lab sz (hr sz List.mem_cons_self)
    refine ⟨O.step h1 (.inr rfl) (fun q => ?_) (fun q => ?_) rfl rfl rfl, ?_⟩
    · show (if q = st then _ else _) = 0 ∨ (if q = st then _ else _) = _ ∧ q ∉ [st]
      split
      · refine .inl ?_
        rw [O.zero, h0, Execution.roomAt_none hpool, hs]
        rfl
      · rename_i hq
        exact .inr ⟨rfl, fun h => hq (List.mem_singleton.mp h)⟩
    · show (if q = k then _ else _) = 0 ∨ (if q = k then _ else _) = _ ∧ q ∉ [k]
      split
      · refine .inl ?_
        rw [O.zero, h0, Execution.roomAt_none hpool, hs]
        rfl
      · rename_i hq
        exact .inr ⟨rfl, fun h => hq (List.mem_singleton.mp h)⟩
    · first
        | exact trivial
        | show joinLabel _ _ = 0; rw [O.zero, h0]; rfl
  | send q pp l ch rel au ai h2 =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    refine ⟨O.pass h1 rfl rfl, ?_⟩
    show joinLabel (joinLabel (joinLabel 0 _) _) _ = 0
    rw [O.zero, O.lab q (hr q List.mem_cons_self), Bool.false_and, if_neg Bool.false_ne_true,
      O.lab pp (hr pp (List.mem_cons_of_mem _ List.mem_cons_self))]
    rfl
  | ask q => exact ⟨O.pass h1 rfl rfl, trivial⟩
  | assert r => exact ⟨O.pass h1 rfl rfl, trivial⟩
  | allocSFresh => rcases S.ev _ _ he with h | h | h <;> cases h
  | _ => exact hi.elim

end Gabbro.Core.Lang.M0a
