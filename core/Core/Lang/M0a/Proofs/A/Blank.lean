module

public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Shown
public import Core.Lang.M0a.Proofs.Decls.Rows
public import Core.Trusted.Code
public import Core.Trusted.Proofs.Code
public import Core.Trusted.Runs.Registers

/-
  Every label in the registers of the program is public, but that of a register it has not written since the start,
  which
  it never reads.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The control of the program carries no label but in registers not written since the start. -/
structure Blank (code : Code) (l : Ctl) : Prop where
  way : ∃ D K, code.Unwritten D K l.pc ∧ (∀ r, ¬ D r → l.lab r = 0) ∧ ∀ k, ¬ K k → l.capLab k = 0
  msgLab : ∀ m, l.msgLab m = 0
  msg : ∀ m x, l.msg m = some x → x.label = 0
  ctl : ∀ e ∈ l.ctl, e.1 = 0

variable {me : Ctx} {code : Code} {hw : Hw} {s : State} {l l' : Ctl} {i : Instr} {r : Option Step} {d : Nat} {tl :
  List (Ctx × Nat)}

theorem foldl_zero : ∀ {es : List (Nat × Nat)}, (∀ e ∈ es, e.1 = 0) → es.foldl (fun a e => a ||| e.1) 0 = 0
  | [], _ => rfl
  | e :: es, h => by
    rw [List.foldl_cons, h e List.mem_cons_self]
    exact foldl_zero fun e he => h e (List.mem_cons_of_mem _ he)

/-- At its instruction the program reads only public labels. -/
structure Seen (code : Code) (l : Ctl) (i : Instr) : Prop where
  num : ∀ r ∈ i.flow.2.1, l.lab r = 0
  cap : ∀ k ∈ i.flow.2.2.2, l.capLab k = 0
  ctl : (l.atJoin code).ctlLab = 0

theorem Blank.seen_ (hf : code.WritesFirst) (hi : code.instr l.pc = some i) (h : Blank code l) : Seen code l i := by
  obtain ⟨D, K, h1, h2, h3⟩ := h.way
  obtain ⟨h4, h5⟩ := hf D K _ i h1 hi
  exact ⟨fun r hr => h2 r (h4 r hr), fun k hk => h3 k (h5 k hk),
    foldl_zero fun e he => h.ctl e (List.mem_filter.mp he).1⟩

theorem join_zero {a b : Nat} (ha : a = 0) (hb : b = 0) : joinLabel a b = 0 := by rw [ha, hb]; rfl

/-- What the step of an instruction leaves: public labels in the registers it writes, and the next address. -/
structure Wrote (i : Instr) (l l' : Ctl) : Prop where
  num : ∀ r ∈ i.flow.1, l'.lab r = 0
  cap : ∀ k ∈ i.flow.2.2.1, l'.capLab k = 0
  pc : l'.pc ∈ i.succs l.pc ∨ l'.pc = l.pc + 1

/-- The step of a run that writes number registers `ns` and handle registers `ks`, each with a public label. -/
theorem Blank.to {ns ks : List Nat} (hi : code.instr l.pc = some i) (h : Blank code l) (hn : i.flow.1 = ns)
    (hk : i.flow.2.2.1 = ks)
    (hq : l'.pc ∈ i.succs l.pc ∨ l'.pc = l.pc + 1) (h1 : ∀ r, l'.lab r = l.lab r ∧ r ∉ ns ∨ l'.lab r = 0)
    (h2 : ∀ k, l'.capLab k = l.capLab k ∧ k ∉ ks ∨ l'.capLab k = 0) (h3 : ∀ m, l'.msgLab m = 0)
    (h4 : ∀ m x, l'.msg m = some x → x.label = 0) (h5 : ∀ e ∈ l'.ctl, e.1 = 0) :
    Blank code l' ∧ Wrote i l l' := by
  obtain ⟨D, K, h6, h7, h8⟩ := h.way
  refine ⟨?_, fun r hr => (h1 r).resolve_left fun h => h.2 (hn ▸ hr),
    fun k hk' => (h2 k).resolve_left fun h => h.2 (hk ▸ hk'), hq⟩
  refine ⟨⟨_, _, .next h6 hi hq, fun r hr => ?_, fun k hr => ?_⟩, h3, h4, h5⟩
  · rcases h1 r with ⟨h9, h10⟩ | h9
    · rw [h9]
      exact h7 r fun hD => hr ⟨hD, by rw [hn]; exact h10⟩
    · exact h9
  · rcases h2 k with ⟨h9, h10⟩ | h9
    · rw [h9]
      exact h8 k fun hK => hr ⟨hK, by rw [hk]; exact h10⟩
    · exact h9

theorem upd_lab {f : Reg → Nat} {x : Reg} {v : Nat} (hv : v = 0) (r : Reg) :
    upd f x v r = f r ∧ r ∉ [x] ∨ upd f x v r = 0 := by
  rw [upd]
  split
  · exact .inr hv
  · rename_i h
    exact .inl ⟨rfl, fun hm => h (List.mem_singleton.mp hm)⟩

/-- Every instruction of the stage leaves the registers as public as they were. -/
theorem Blank.exec_ (hf : code.WritesFirst) (hi : code.instr l.pc = some i) (hform : TeamForm i) (h : Blank code l)
    (hs : s.shapeLab = 0) (hpool : hw.pool = none) (hm : ∀ m ∈ s.received, m.2.label = 0)
    (hc : ∀ x k o w t wd, i = .load x k o w t wd → s.wordLabel (l.cap k) (l.addr k o) = 0)
    (hnw : ∀ c k, r ≠ some (.lockWait c k))
    (he : Exec hw s me (l.atJoin code) d tl i r l') : Blank code l' ∧ Wrote i l l' := by
  obtain ⟨o1, o2, o3⟩ := h.seen_ hf hi
  have hctl : ∀ e ∈ (l.atJoin code).ctl, e.1 = 0 := fun e he => h.ctl e (List.mem_filter.mp he).1
  have same : ∀ {f : Reg → Nat} r, f r = f r ∧ r ∉ ([] : List Nat) ∨ f r = 0 := fun _ => .inl ⟨rfl, List.not_mem_nil⟩
  have step := fun ns ks hn hk => h.to (l' := l') (ns := ns) (ks := ks) hi hn hk
  cases he with
  | const x n => exact step [x] [] rfl rfl (.inr rfl) (upd_lab o3) same h.msgLab h.msg hctl
  | arith o x a b =>
    exact step [x] [] rfl rfl (.inr rfl) (upd_lab (join_zero (join_zero (o1 a (.head _)) (o1 b (.tail _ (.head _))))
    o3))
      same h.msgLab h.msg hctl
  | jump t => exact step [] [] rfl rfl (.inl (.head _)) same same h.msgLab h.msg hctl
  | branchTaken x t | branchNext x t =>
    refine step [] [] rfl rfl ?_ same same h.msgLab h.msg fun e he => ?_
    · first | exact .inl (.head _) | exact .inr rfl
    · rcases List.mem_cons.mp he with rfl | he
      · show l.lab x ||| (((l.atJoin code).ctl.find? _).map Prod.fst).getD 0 = 0
        rw [o1 x (.head _), Nat.zero_or]
        cases hfd : (l.atJoin code).ctl.find? fun e => e.2 == (l.atJoin code).pc with
        | none => rfl
        | some e => exact hctl e (List.mem_of_find?_eq_some hfd)
      · exact hctl e (List.mem_filter.mp he).1
  | free k => exact step [] [] rfl rfl (.inr rfl) same same h.msgLab h.msg hctl
  | load x k o w t wd =>
    exact step [x] [] rfl rfl (.inr rfl) (upd_lab (join_zero (join_zero (hc _ _ _ _ _ _ rfl) (Width.label_zero o1))
      (join_zero (o2 k (.head _)) o3))) same h.msgLab h.msg hctl
  | store => exact step [] [] rfl rfl (.inr rfl) same same h.msgLab h.msg hctl
  | send => exact step [] [] rfl rfl (.inr rfl) same same h.msgLab h.msg hctl
  | ask => exact step [] [] rfl rfl (.inr rfl) same same h.msgLab h.msg hctl
  | assert => exact step [] [] rfl rfl (.inr rfl) same same h.msgLab h.msg hctl
  | take m q =>
    refine step [] [] rfl rfl (.inr rfl) same same (fun k => ?_) (fun k x hx => ?_) hctl
    · show upd l.msgLab m _ k = 0
      rw [upd]
      split
      · exact join_zero (o1 q (.head _)) o3
      · exact h.msgLab k
    · replace hx : upd l.msg m (shownAnswer s me (l.reg q)) k = some x := hx
      rw [upd] at hx
      split at hx
      · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp (newest_of_shown hx).2
        exact hm p (List.mem_filter.mp (List.mem_of_getLast? hp)).1
      · exact h.msg k x hx
  | msgPresent x m =>
    exact step [x] [] rfl rfl (.inr rfl) (upd_lab (join_zero (h.msgLab m) o3)) same h.msgLab h.msg hctl
  | msgPayload x m =>
    refine step [x] [] rfl rfl (.inr rfl) (upd_lab (join_zero (join_zero ?_ (h.msgLab m)) o3)) same h.msgLab h.msg hctl
    show ((l.msg m).elim 0 Msg.label) = 0
    cases hx : l.msg m with
    | none => rfl
    | some y => exact h.msg m y hx
  | allocS k st w | allocSFail k st w | allocSFresh k st w =>
    have hz : joinLabel (joinLabel (l.lab w) (l.atJoin code).ctlLab) (s.room hw) = 0 :=
      join_zero (join_zero (o1 w (.head _)) o3) ((State.room_none hpool s).trans hs)
    exact step [st] [k] rfl rfl (.inr rfl) (upd_lab hz) (upd_lab hz) h.msgLab h.msg hctl
  | stop =>
    exact step [] [] rfl rfl (.inr rfl) (fun _ => .inr rfl) (fun _ => .inr rfl) (fun _ => rfl) (fun _ _ h => by cases h)
      fun _ h => by cases h
  | spawn st c =>
    exact step [st] [] rfl rfl (.inr rfl) (upd_lab (join_zero (join_zero (o1 c (.head _)) o3) hs)) same h.msgLab h.msg
        hctl
  | spawnFail st c =>
    exact step [st] [] rfl rfl (.inr rfl) (upd_lab (join_zero (join_zero (o1 c (.head _)) o3) hs)) same h.msgLab h.msg
        hctl
  | join | mark | require | lock | unlock | share | grant =>
    exact step [] [] rfl rfl (.inr rfl) same same h.msgLab h.msg hctl
  | lockWait => exact (hnw _ _ rfl).elim
  | pick k i =>
    exact step [] [k] rfl rfl (.inr rfl) same (upd_lab (join_zero (join_zero (o1 i (.head _)) o3) hs))
      h.msgLab h.msg hctl
  | _ => exact hform.elim

/-- A text of one context never waits for a lock. -/
theorem crew_waits (hform : CrewForm i) (he : Exec hw s me (l.atJoin code) d tl i r l') (c k : Nat) :
    r ≠ some (.lockWait c k) := by
  rintro rfl
  cases he
  exact hform

/-- So does an instruction of a text with locks; who waits for a lock stays where it is. -/
theorem Blank.exec (hf : code.WritesFirst) (hi : code.instr l.pc = some i) (hform : TeamForm i) (h : Blank code l)
    (hs : s.shapeLab = 0) (hpool : hw.pool = none) (hm : ∀ m ∈ s.received, m.2.label = 0)
    (hc : ∀ x k o w t wd, i = .load x k o w t wd → s.wordLabel (l.cap k) (l.addr k o) = 0)
    (he : Exec hw s me (l.atJoin code) d tl i r l') : Blank code l' := by
  by_cases hw' : ∃ c k, r = some (.lockWait c k)
  · obtain ⟨c, k, rfl⟩ := hw'
    cases he
    exact ⟨h.way, h.msgLab, h.msg, fun e he => h.ctl e (List.mem_filter.mp he).1⟩
  · exact (h.exec_ hf hi hform hs hpool hm hc (fun c k h => hw' ⟨c, k, h⟩) he).1

/-- At an entry of the program every register may be unwritten. -/
theorem Blank.entry (h : AdmissibleCtlOne code me l ∨ l = Ctl.init code me) : Blank code l := by
  have hp : l.pc = code.entry me := h.elim And.left fun h => by rw [h]; rfl
  refine ⟨⟨_, _, by rw [hp]; exact .entry me, fun _ h => absurd trivial h, fun _ h => absurd trivial h⟩, fun m => ?_,
    fun m x hx => ?_, fun e he => ?_⟩
  · rcases h with h | h
    · exact (h.2.1 m).2.2.1
    · rw [h]; rfl
  · rcases h with h | h
    · rw [(h.2.1 m).2.2.2.2.1] at hx
      cases hx
    · rw [h] at hx
      cases hx
  · rcases h with h | h
    · rw [h.2.2] at he
      cases he
    · rw [h] at he
      cases he

end Gabbro.Core.Lang.M0a
