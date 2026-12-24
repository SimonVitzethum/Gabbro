module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Trusted.Proofs.Solo.Passed
public import Core.Lang.M0a.Proofs.B.Kept

/-
  A control of A stands where a control of B stands (`Abreast`), as far as the text has written its registers, and an
  instruction without an event runs on A as on B (`exec_silent`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

/-- The control `l` of A and the control `t` of B agree but for the registers `D` and the handles `K`, which the text
    has not written yet; every label of A is zero. -/
structure Abreast (l : Ctl) (t : TCtl) (D K : Reg → Prop) : Prop where
  pc : l.pc = t.pc
  reg : ∀ r, ¬ D r → l.reg r = t.reg r ∧ l.lab r = 0
  cap : ∀ k, ¬ K k → toHandle (l.cap k) = t.cap k ∧ l.capLab k = 0
  msg : ∀ m, (l.msg m).map toMessage = (t.msg m).map Prod.snd
  take : ∀ m, l.msgLab m = 0
  ctl : ∀ e ∈ l.ctl, e.1 = 0

variable {x : Execution} {hw : Hw} {p : Prog} {n : Nat} {s : State} {l l' : Ctl} {t u : TCtl} {D K : Reg → Prop}
  {code : Code}

theorem Abreast.init (code : Code) (c : Ctx) (D K : Reg → Prop) : Abreast (Ctl.init code c) (TCtl.init code c) D K :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ h => by cases h⟩

/-- A start of A agrees with any start of B: nothing is written yet. -/
theorem Abreast.fresh (h : RestartTCtlOk code 0 t) : Abreast (Ctl.init code 0) t (fun _ => True) (fun _ => True) := by
  refine ⟨?_, fun _ h => absurd trivial h, fun _ h => absurd trivial h, fun m => ?_, fun _ => rfl,
    fun _ h => by cases h⟩
  · rcases h with h | rfl
    · exact h.1.symm
    · rfl
  · rcases h with h | rfl
    · rw [(h.2.1 m).2.2.2.2.1]; rfl
    · rfl

theorem Abreast.same (A : Abreast l t D K) (h1 : u.pc = t.pc) (h2 : u.reg = t.reg) (h3 : u.cap = t.cap)
    (h4 : u.msg = t.msg) : Abreast l u D K where
  pc := A.pc.trans h1.symm
  reg r h := by rw [h2]; exact A.reg r h
  cap k h := by rw [h3]; exact A.cap k h
  msg m := by rw [h4]; exact A.msg m
  take := A.take
  ctl := A.ctl

theorem Abreast.join (A : Abreast l t D K) : Abreast (l.atJoin code) (t.atJoin code.joinAt) D K where
  pc := A.pc
  reg := A.reg
  cap := A.cap
  msg := A.msg
  take := A.take
  ctl e he := A.ctl e (List.mem_filter.mp he).1

theorem Abreast.zero (A : Abreast l t D K) : l.ctlLab = 0 := ctl_zero A.ctl

/-- The registers an instruction reads agree. -/
theorem Abreast.addr (A : Abreast l t D K) {k off : Reg} (h1 : ¬ K k) (h2 : ¬ D off) : l.addr k off = t.addr k off := by
  show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
  rw [(A.reg off h2).1, ← (A.cap k h1).1]
  rfl

theorem Abreast.put (A : Abreast l t D K) {r v w lb lb' : Nat} (hl : lb = 0) (hv : v = w) :
    Abreast (l.set r v lb).next (t.put r w lb').next (fun q => D q ∧ q ∉ [r]) (fun k => K k ∧ k ∉ ([] : List Reg)) where
  pc := congrArg (· + 1) A.pc
  reg q h := by
    show (if q = r then v % 2 ^ 64 else l.reg q) = (if q = r then w % 2 ^ 64 else t.reg q) ∧
      (if q = r then lb else l.lab q) = 0
    by_cases hq : q = r
    · rw [if_pos hq, if_pos hq, if_pos hq, hv]; exact ⟨rfl, hl⟩
    · rw [if_neg hq, if_neg hq, if_neg hq]; exact A.reg q fun hd => h ⟨hd, fun h => hq (List.mem_singleton.mp h)⟩
  cap k h := A.cap k fun hk => h ⟨hk, List.not_mem_nil⟩
  msg := A.msg
  take := A.take
  ctl := A.ctl

theorem Abreast.pass (A : Abreast l t D K) :
    Abreast l.next t.next (fun q => D q ∧ q ∉ ([] : List Reg)) (fun k => K k ∧ k ∉ ([] : List Reg)) where
  pc := congrArg (· + 1) A.pc
  reg q h := A.reg q fun hd => h ⟨hd, List.not_mem_nil⟩
  cap k h := A.cap k fun hk => h ⟨hk, List.not_mem_nil⟩
  msg := A.msg
  take := A.take
  ctl := A.ctl

theorem Abreast.branch (A : Abreast l t D K) {r a : Nat} (hr : l.lab r = 0) :
    Abreast (l.branched r a) (t.branched r a) (fun q => D q ∧ q ∉ ([] : List Reg)) (fun k => K k ∧ k ∉ ([] : List Reg))
    where
  pc := rfl
  reg q h := A.reg q fun hd => h ⟨hd, List.not_mem_nil⟩
  cap k h := A.cap k fun hk => h ⟨hk, List.not_mem_nil⟩
  msg := A.msg
  take := A.take
  ctl e he := by
    rcases List.mem_cons.mp he with rfl | he
    · show l.lab r ||| _ = 0
      rw [hr, Nat.zero_or]
      cases hf : l.ctl.find? fun e => e.2 == l.pc with
      | none => rfl
      | some e => exact A.ctl e (List.mem_of_find?_eq_some hf)
    · exact A.ctl e (List.mem_filter.mp he).1

/-- The answer B takes is the one A takes. -/
theorem _root_.Gabbro.Core.Axiomatic.Meet.took (hwf : x.WellFormed) (M : Meet x n s) {e : Ev}
    (he : x.event n = some e) (hc : e.ctx = 0) (hh : e.ofHw = false) {q j : Nat} {m : Message}
    (h1 : x.event j = some (.recv 0 m)) (h2 : m.qid = q) (h3 : Hb x j n) (h4 : ¬ x.CrashBetween j n)
    (h5 : ∀ j' m', x.event j' = some (.recv 0 m') → m'.qid = q → Hb x j' n → ¬ x.CrashBetween j' n →
      j' = j ∨ Hb x j' j) : (newestReceived s 0 q).map toMessage = some m := by
  have hj := hwf.hbForward _ _ h3
  cases hn : newestReceived s 0 q with
  | none =>
    obtain ⟨k, h6, h7, h8⟩ := M.silent q hn j m hj h1 h2
    exact absurd ((hwf.crash_iff he).mpr ⟨k, h8, h6, h7⟩) h4
  | some a =>
    obtain ⟨h6, j₀, h7, h8, h9, h10⟩ := M.told q a hn
    rcases Nat.lt_trichotomy j₀ j with h | rfl | h
    · exact absurd h2 (h10 j m h hj h1)
    · cases h1.symm.trans h8; rfl
    · rcases h5 j₀ _ h8 h6 (hwf.hbSame h8 he (Eq.symm hc) rfl hh h7) (fun hb => by
        obtain ⟨k, h11, h12, h13⟩ := (hwf.crash_iff he).mp hb
        exact h9 k h12 h13 h11) with h' | h'
      · exact absurd h' (Nat.ne_of_gt h)
      · exact absurd (hwf.hbForward _ _ h') (Nat.lt_asymm h)

theorem _root_.Gabbro.Core.Axiomatic.Meet.tookNone (hwf : x.WellFormed) (M : Meet x n s) {e : Ev}
    (he : x.event n = some e) (hc : e.ctx = 0) (hh : e.ofHw = false) {q : Nat}
    (h1 : ∀ j m, x.event j = some (.recv 0 m) → m.qid = q → Hb x j n → x.CrashBetween j n) :
    newestReceived s 0 q = none := by
  cases hn : newestReceived s 0 q with
  | none => rfl
  | some a =>
    obtain ⟨h6, j₀, h7, h8, h9, -⟩ := M.told q a hn
    obtain ⟨k, h11, h12, h13⟩ := (hwf.crash_iff he).mp (h1 j₀ _ h8 h6 (hwf.hbSame h8 he (Eq.symm hc) rfl hh h7))
    exact (h9 k h12 h13 h11).elim

/-- An instruction without an event runs on A as on B. -/
theorem exec_silent (hp : p.Accepted) (hwf : x.WellFormed) (M : Meet x n s) {e : Ev} (he : x.event n = some e)
    (hc : e.ctx = 0) (hh : e.ofHw = false) (O : Open (elaborateText p.text) t D K) (A : Abreast l t D K) {ins : Instr}
    (h1 : (elaborateText p.text).instr t.pc = some ins) {f : Nat → Nat → Nat}
    (h2 : Axiomatic.Silent x f 0 n (t.atJoin (elaborateText p.text).joinAt) ins u) :
    ∃ l', (∀ d tl, Exec hw s 0 (l.atJoin (elaborateText p.text)) d tl ins none l') ∧
      Abreast l' u (fun r => D r ∧ r ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) := by
  have hi := hp.instrForm h1
  obtain ⟨hr, -⟩ := hp.writesFirst _ _ _ _ O.way h1
  have A := A.join (code := elaborateText p.text)
  have hm : ∀ m a, (t.atJoin (elaborateText p.text).joinAt).msg m = some a → a.2.label = 0 := O.msg
  generalize hl : l.atJoin (elaborateText p.text) = l₀ at A ⊢
  generalize t.atJoin (elaborateText p.text).joinAt = t₀ at A h2 hm
  cases h2 with
  | const r v => exact ⟨_, fun _ _ => .const r v, A.put A.zero rfl⟩
  | arith o r a b =>
    have ha := A.reg a (hr a List.mem_cons_self)
    have hb := A.reg b (hr b (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨_, fun _ _ => .arith o r a b, A.put (by rw [A.zero, ha.2, hb.2]; rfl) (by rw [ha.1, hb.1])⟩
  | jump k =>
    exact ⟨_, fun _ _ => .jump k, rfl, fun q h => A.reg q fun hd => h ⟨hd, List.not_mem_nil⟩,
      fun k h => A.cap k fun hk => h ⟨hk, List.not_mem_nil⟩, A.msg, A.take, A.ctl⟩
  | branchTaken r k h3 =>
    have ha := A.reg r (hr r List.mem_cons_self)
    exact ⟨_, fun _ _ => .branchTaken r k (by rw [ha.1]; exact h3), A.branch ha.2⟩
  | branchNext r k h3 =>
    have ha := A.reg r (hr r List.mem_cons_self)
    refine ⟨_, fun _ _ => .branchNext r k (by rw [ha.1]; exact h3), ?_⟩
    rw [A.pc]
    exact A.branch ha.2
  | take m q j a h3 h4 h5 h6 h7 hq =>
    have ha := A.reg q (hr q List.mem_cons_self)
    refine ⟨_, fun _ _ => .take m q, congrArg (· + 1) A.pc, fun q h => A.reg q fun hd => h ⟨hd, List.not_mem_nil⟩,
      fun k h => A.cap k fun hk => h ⟨hk, List.not_mem_nil⟩, fun r => ?_, fun r => ?_, A.ctl⟩
    · show (if r = m then shownAnswer s 0 (l₀.reg q) else l₀.msg r).map toMessage =
        (if r = m then some (j, a) else t₀.msg r).map Prod.snd
      split
      · rw [ha.1, shown_closed fun h => hq ((M.tallied.openAsk hwf _).mp h)]
        exact M.took hwf he hc hh h3 h4 h5 h6 h7
      · exact A.msg r
    · show (if r = m then _ else _) = 0
      split
      · rw [ha.2, A.zero]; rfl
      · exact A.take r
  | takeNone m q h3 =>
    have ha := A.reg q (hr q List.mem_cons_self)
    refine ⟨_, fun _ _ => .take m q, congrArg (· + 1) A.pc, fun q h => A.reg q fun hd => h ⟨hd, List.not_mem_nil⟩,
      fun k h => A.cap k fun hk => h ⟨hk, List.not_mem_nil⟩, fun r => ?_, fun r => ?_, A.ctl⟩
    · show (if r = m then shownAnswer s 0 (l₀.reg q) else l₀.msg r).map toMessage =
        (if r = m then none else t₀.msg r).map Prod.snd
      split
      · rw [ha.1]
        refine congrArg (Option.map toMessage) (Classical.byCases shown_open fun hq => ?_)
        rw [shown_closed hq]
        exact M.tookNone hwf he hc hh (h3.resolve_left fun h => hq ((M.tallied.openAsk hwf _).mpr h))
      · exact A.msg r
    · show (if r = m then _ else _) = 0
      split
      · rw [ha.2, A.zero]; rfl
      · exact A.take r
  | msgPresent r m =>
    refine ⟨_, fun _ _ => .msgPresent r m, A.put (by rw [A.take, A.zero]; rfl) ?_⟩
    have h := congrArg Option.isSome (A.msg m)
    rw [Option.isSome_map, Option.isSome_map] at h
    rw [h]
  | msgPayload r m =>
    have h := A.msg m
    refine ⟨_, fun _ _ => .msgPayload r m, A.put ?_ ?_⟩
    · rw [A.take, A.zero]
      cases h1 : l₀.msg m with
      | none => rfl
      | some a =>
        rw [h1] at h
        cases h2 : t₀.msg m with
        | none => rw [h2] at h; cases h
        | some b =>
          rw [h2] at h
          show joinLabel (joinLabel a.label 0) 0 = 0
          rw [show a.label = b.2.label from congrArg Message.label (Option.some.inj h), hm m b h2]
          rfl
    · cases h1 : l₀.msg m with
      | none =>
        rw [h1] at h
        cases h2 : t₀.msg m with
        | none => rfl
        | some b => rw [h2] at h; cases h
      | some a =>
        rw [h1] at h
        cases h2 : t₀.msg m with
        | none => rw [h2] at h; cases h
        | some b => rw [h2] at h; exact congrArg Message.payload (Option.some.inj h)
  | hash | pick | flushTiming => exact hi.elim

end Gabbro.Core.Lang.M0a
