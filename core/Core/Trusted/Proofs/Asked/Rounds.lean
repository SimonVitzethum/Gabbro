module

public import Core.Trusted.Proofs.Asked.Look
public import Core.Trusted.Proofs.Asked.Loop
public import Core.Trusted.Proofs.AB.OnceCountsB

/-
  Runs of the text that asks one question again and again (`askLoop`), on every hardware: it asks twice, is answered
  twice and takes both answers; it asks twice, is answered once and waits; it takes a message that came before it
  asked. Read as executions of B they open and close the question at the same places.
-/

@[expose] public section

namespace Gabbro.Core

namespace Ref

variable {decl : Decl} {hw : Hw} {u : CSys} {l' : Ctl} {i : Instr} {o : Option Step} {m a b : Msg} {p : Nat}
  {g g' : Option Msg} {R : List (Ctx × Msg)} {K : List (Ctx × Nat)}

/-- Context `0` stands at `p` of the text with `g` in its message register, after the answers `R` and the asks `K`. -/
structure Stands (u : CSys) (p : Nat) (g : Option Msg) (R : List (Ctx × Msg)) (K : List (Ctx × Nat)) : Prop where
  started : u.ref.started 0 = true
  ended : u.ref.ended 0 = false
  pc : (u.ctl 0).pc = p
  number : (u.ctl 0).reg 0 = 0
  msg : (u.ctl 0).msg 0 = g
  flag : p = 4 → (u.ctl 0).reg 1 = if g.isSome = true then 1 else 0
  received : u.ref.received = R
  asked : u.ref.askedBy = K

/-- A run of the text from `u` ends where context `0` stands so. -/
def Goes (decl : Decl) (hw : Hw) (u : CSys) (p : Nat) (g : Option Msg) (R : List (Ctx × Msg)) (K : List (Ctx × Nat)) :
    Prop := ∃ es v, ReachesBy (CStep askLoop decl hw) u es v ∧ Stands v p g R K

theorem Goes.and_then {p' : Nat} {R' : List (Ctx × Msg)} {K' : List (Ctx × Nat)} (h : Goes decl hw u p g R K)
    (hn : ∀ v, Stands v p g R K → Goes decl hw v p' g' R' K') : Goes decl hw u p' g' R' K' := by
  obtain ⟨es, v, h1, h2⟩ := h
  obtain ⟨es', w, h3, h4⟩ := hn v h2
  refine ⟨es ++ es', w, ?_, h4⟩
  clear h2 h4 hn
  induction h1 with
  | refl => exact h3
  | cons e hs _ ih => exact .cons e hs (ih h3)

namespace Stands

/-- A step of context `0` in the text. -/
theorem act {p' : Nat} {R' : List (Ctx × Msg)} {K' : List (Ctx × Nat)} (h : Stands u p g R K)
    (ho : decl.outside 0 = false) (hi : askLoop.instr p = some i)
    (hx : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin askLoop) d tl i o l')
    (hs : (applyOpt u.ref o).started 0 = true ∧ (applyOpt u.ref o).ended 0 = false) (hp : l'.pc = p')
    (h0 : l'.reg 0 = 0) (hg : l'.msg 0 = g') (hf : p' = 4 → l'.reg 1 = if g'.isSome = true then 1 else 0)
    (hR : (applyOpt u.ref o).received = R') (hK : (applyOpt u.ref o).askedBy = K') : Goes decl hw u p' g' R' K' := by
  have h1 : upd u.ctl 0 l' 0 = l' := if_pos rfl
  refine ⟨_, _, .cons _ (.act (fun hf => ?_) ho h.started h.ended (by rw [h.pc]; exact hi) (hx _ _)) (.refl _),
    hs.1, hs.2, ?_, ?_, ?_, ?_, hR, hK⟩
  · cases h.ended.symm.trans (hf 0 h.started ho)
  · exact (congrArg Ctl.pc h1).trans hp
  · exact (congrFun (congrArg Ctl.reg h1) 0).trans h0
  · exact (congrFun (congrArg Ctl.msg h1) 0).trans hg
  · exact fun h2 => (congrFun (congrArg Ctl.reg h1) 1).trans (hf h2)

variable (ho : decl.outside 0 = false)
include ho

theorem setup (h : Stands u 0 g R K) : Goes decl hw u 1 g R K :=
  h.act ho rfl (fun _ _ => .const 0 0) ⟨h.started, h.ended⟩ (congrArg Nat.succ h.pc) rfl h.msg nofun h.received h.asked

theorem ask (h : Stands u 1 g R K) : Goes decl hw u 2 g R (K ++ [(0, 0)]) :=
  h.act ho rfl (fun _ _ => .ask 0) ⟨h.started, h.ended⟩ (congrArg Nat.succ h.pc) h.number h.msg nofun h.received
    ((congrArg (fun n => u.ref.askedBy ++ [(0, n)]) h.number).trans (congrArg (· ++ [(0, 0)]) h.asked))

theorem take (h : Stands u 2 g R K) (hs : shownAnswer u.ref 0 0 = g') : Goes decl hw u 3 g' R K :=
  h.act ho rfl (fun _ _ => .take 0 0) ⟨h.started, h.ended⟩ (congrArg Nat.succ h.pc) h.number
    ((congrArg (shownAnswer u.ref 0) h.number).trans hs) nofun h.received h.asked

theorem present (h : Stands u 3 g R K) : Goes decl hw u 4 g R K :=
  h.act ho rfl (fun _ _ => .msgPresent 1 0) ⟨h.started, h.ended⟩ (congrArg Nat.succ h.pc) h.number h.msg
    (fun _ => by
      show (if ((u.ctl 0).msg 0).isSome = true then 1 else 0) % 2 ^ 64 = if g.isSome = true then 1 else 0
      rw [h.msg]
      split <;> rfl) h.received h.asked

theorem again (h : Stands u 4 (some m) R K) : Goes decl hw u 1 (some m) R K :=
  h.act ho rfl (fun _ _ => .branchTaken 1 1 (by
    rw [show ((u.ctl 0).atJoin askLoop).reg 1 = 1 from h.flag rfl]; exact Nat.one_ne_zero)) ⟨h.started, h.ended⟩ rfl
    h.number h.msg nofun h.received h.asked

theorem absent (h : Stands u 4 none R K) : Goes decl hw u 5 none R K :=
  h.act ho rfl (fun _ _ => .branchNext 1 1 (h.flag rfl)) ⟨h.started, h.ended⟩ (congrArg Nat.succ h.pc)
    h.number h.msg nofun h.received h.asked

theorem back (h : Stands u 5 g R K) : Goes decl hw u 2 g R K :=
  h.act ho rfl (fun _ _ => .jump 2) ⟨h.started, h.ended⟩ rfl h.number h.msg nofun h.received h.asked

omit ho in
/-- The outside answers. -/
theorem hears (h : Stands u p g R K) (hr : decl.random m.qid = []) (hl : m.label = decl.qlabel m.qid)
    (hm : m.payload < 2 ^ 64) : Goes decl hw u p g (R ++ [(0, m)]) K :=
  ⟨_, _, .cons _ (.env (r := .recv 0 m) ⟨h.started, hl, hm, fun h1 => absurd hr h1⟩
    ⟨fun h1 => (by rcases h1 with h1 | h1 <;> cases h1), fun _ => rfl⟩) (.refl _),
    h.started, h.ended, h.pc, h.number, h.msg, h.flag, congrArg (· ++ [(0, m)]) h.received, h.asked⟩

/-- A look that finds the newest answer. -/
theorem finds (h : Stands u 2 g (R ++ [(0, m)]) K) (hq : m.qid = 0)
    (hc : ¬ openAsk u.ref 0 0) : Goes decl hw u 3 (some m) (R ++ [(0, m)]) K := by
  refine h.take ho ((shown_closed hc).trans ?_)
  rw [newestReceived, h.received, List.filter_append,
    List.filter_cons_of_pos (by exact decide_eq_true ⟨rfl, hq⟩), List.getLast?_append]
  rfl

end Stands

/-- An answer to the question counts once more. -/
theorem answers_snoc (hq : m.qid = 0) : (R ++ [(0, m)]).countP (fun p : Ctx × Msg => p.1 == 0 && p.2.qid == 0) =
    R.countP (fun p : Ctx × Msg => p.1 == 0 && p.2.qid == 0) + 1 := by
  simp only [List.countP_append, List.countP_cons, List.countP_nil, hq, beq_self_eq_true, Bool.and_self, if_true,
    Nat.zero_add]

/-- The state the runs begin in. -/
theorem stands_init (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    Stands (codeInit askLoop dom dur) 0 none [] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, nofun, rfl, rfl⟩

/-- An outside that may give the text the answers `a` and `b`. -/
structure Answering (decl : Decl) (a b : Msg) : Prop where
  inside : decl.outside 0 = false
  plain : decl.random 0 = []
  first : a.qid = 0 ∧ a.label = decl.qlabel 0 ∧ a.payload < 2 ^ 64
  second : b.qid = 0 ∧ b.label = decl.qlabel 0 ∧ b.payload < 2 ^ 64

theorem answering_erfuellbar : ∃ decl a b, Answering decl a b ∧ a ≠ b :=
  have small : ∀ {n : Nat}, Nat.ble (n + 1) (2 ^ 64) = true → n < 2 ^ 64 := Nat.le_of_ble_eq_true
  ⟨{ constDuration := none, budget := fun _ => none, memLimit := fun _ => none, holdLimit := fun _ => none,
     recover := fun _ => true, outside := fun _ => false, clearance := fun _ => 0, release := fun _ _ => false,
     level := fun _ => 0, deterministic := false, items := fun _ => false, random := fun _ => [], ends := [], terminates
         := fun _ => false,
     expected := fun _ => none, privacy := fun _ => none, guess := fun _ => none, protocol := fun _ => none,
     share := fun _ => none, session := fun _ => none, reach := fun _ => none, faults := none },
    ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨rfl, rfl, ⟨rfl, rfl, small rfl⟩, rfl, rfl, small rfl⟩,
    fun h => by cases h⟩

variable (H : Answering decl a b) (dom : Ctx → Domain) (dur : Option (Nat × Nat))
include H

theorem first_answered : Goes decl hw (codeInit askLoop dom dur) 3 (some a) [(0, a)] [(0, 0)] := by
  have hr : decl.random a.qid = [] := by rw [H.first.1]; exact H.plain
  have hl : a.label = decl.qlabel a.qid := by rw [H.first.1]; exact H.first.2.1
  refine ((((stands_init dom dur).setup H.inside).and_then fun _ h => h.ask H.inside).and_then fun _ h =>
    h.hears hr hl H.first.2.2).and_then fun v h => h.finds (R := []) H.inside H.first.1 fun ho => ?_
  rw [openAsk, h.received, h.asked, answers_snoc H.first.1] at ho
  exact Nat.lt_irrefl _ ho

/-- After the first answer the text asks again and finds the question open. -/
theorem asked_again : Goes decl hw (codeInit askLoop dom dur) 2 (some a) [(0, a)] [(0, 0), (0, 0)] :=
  (((first_answered H dom dur).and_then fun _ h => h.present H.inside).and_then fun _ h => h.again H.inside).and_then
    fun _ h => h.ask H.inside

/-- Asked twice, answered twice: the text takes the first answer in its first round and the second in its second. -/
theorem rounds_erfuellbar : Goes decl hw (codeInit askLoop dom dur) 3 (some a) [(0, a)] [(0, 0)] ∧
    Goes decl hw (codeInit askLoop dom dur) 3 (some b) [(0, a), (0, b)] [(0, 0), (0, 0)] := by
  have hr : decl.random b.qid = [] := by rw [H.second.1]; exact H.plain
  have hl : b.label = decl.qlabel b.qid := by rw [H.second.1]; exact H.second.2.1
  refine ⟨first_answered H dom dur, ((asked_again H dom dur).and_then fun _ h =>
    h.hears hr hl H.second.2.2).and_then fun v h => h.finds (R := [(0, a)]) H.inside H.second.1 fun ho => ?_⟩
  rw [openAsk, h.received, h.asked, answers_snoc H.second.1, ← List.nil_append [(0, a)], answers_snoc H.first.1] at ho
  exact Nat.lt_irrefl _ ho

/-- Asked twice, answered once: the text waits for the outside, and a look shows nothing though an old answer is
    there. -/
theorem waits_erfuellbar : ∃ es v, ReachesBy (CStep askLoop decl hw) (codeInit askLoop dom dur) es v ∧
    newestReceived v.ref 0 0 = some a ∧ shownAnswer v.ref 0 0 = none ∧ Waiting askLoop decl.device v 0 := by
  obtain ⟨es, v, h1, h⟩ := asked_again (hw := hw) H dom dur
  have ho : openAsk v.ref 0 0 := by
    rw [openAsk, h.received, h.asked, ← List.nil_append [(0, a)], answers_snoc H.first.1]
    exact Nat.lt_succ_self 1
  refine ⟨es, v, h1, ?_, shown_open ho, .answer (m := 0) (q := 0) h.ended (by rw [h.pc]; rfl)
    (by rw [h.number]; exact ho)⟩
  rw [newestReceived, h.received, List.filter_cons_of_pos (by exact decide_eq_true ⟨rfl, H.first.1⟩)]
  rfl

/-- A message that came before the text asked, as one over a link may, is taken after the ask. -/
theorem linked_erfuellbar : Goes decl hw (codeInit askLoop dom dur) 1 none [(0, a)] [] ∧
    Goes decl hw (codeInit askLoop dom dur) 3 (some a) [(0, a)] [(0, 0)] := by
  have hr : decl.random a.qid = [] := by rw [H.first.1]; exact H.plain
  have hl : a.label = decl.qlabel a.qid := by rw [H.first.1]; exact H.first.2.1
  have h1 : Goes decl hw (codeInit askLoop dom dur) 1 none [(0, a)] [] :=
    ((stands_init dom dur).setup H.inside).and_then fun _ h => h.hears hr hl H.first.2.2
  refine ⟨h1, (h1.and_then fun _ h => h.ask H.inside).and_then fun v h =>
    h.finds (R := []) H.inside H.first.1 fun ho => ?_⟩
  rw [openAsk, h.received, h.asked, ← List.nil_append [(0, a)], answers_snoc H.first.1] at ho
  exact Nat.lt_irrefl _ ho

end Ref

namespace AB

open Gabbro.Core.Ref

variable {dom : Ctx → Domain} {dR : Option (Nat × Nat)} {ua : Nat → Nat} {a b : Msg}

/-- Two rounds on B: open after each ask, closed after each answer. -/
theorem roundsB_erfuellbar (ha : a.qid = 0) (hb : b.qid = 0) :
    let x := readX dom dR ua [.ask 0 0, .recv 0 a, .ask 0 0, .recv 0 b]
    x.OpenAsk 1 0 0 ∧ ¬ x.OpenAsk 2 0 0 ∧ x.OpenAsk 3 0 0 ∧ ¬ x.OpenAsk 4 0 0 := by
  have hn : ∀ snap : Snap, Step.restore snap ∉ [.ask 0 0, .recv 0 a, .ask 0 0, .recv 0 b] := fun _ h => by
    rcases List.mem_cons.mp h with h | h
    · cases h
    rcases List.mem_cons.mp h with h | h
    · cases h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · cases List.mem_singleton.mp h
  obtain ⟨_, l, p⟩ := a
  obtain ⟨_, l', p'⟩ := b
  cases ha
  cases hb
  refine ⟨(openAsk_agree 0 0 hn (Nat.le_of_ble_eq_true rfl)).mpr ?_,
    fun h => ?_, (openAsk_agree 0 0 hn (Nat.le_of_ble_eq_true rfl)).mpr ?_,
    fun h => ?_⟩
  · exact Nat.lt_succ_self 0
  · exact Nat.lt_irrefl 1 ((openAsk_agree 0 0 hn (Nat.le_of_ble_eq_true rfl)).mp h)
  · exact Nat.lt_succ_self 1
  · exact Nat.lt_irrefl 2 ((openAsk_agree 0 0 hn (Nat.le_of_ble_eq_true rfl)).mp h)

/-- A message that arrives before the ask on B: the ask leaves the question closed. -/
theorem linkedB_erfuellbar (ha : a.qid = 0) :
    let x := readX dom dR ua [.recv 0 a, .ask 0 0]
    ¬ x.OpenAsk 1 0 0 ∧ ¬ x.OpenAsk 2 0 0 := by
  have hn : ∀ snap : Snap, Step.restore snap ∉ [.recv 0 a, .ask 0 0] := fun _ h => by
    rcases List.mem_cons.mp h with h | h
    · cases h
    · cases List.mem_singleton.mp h
  obtain ⟨_, l, p⟩ := a
  cases ha
  exact ⟨fun h => Nat.not_lt_zero 1 ((openAsk_agree 0 0 hn (Nat.le_of_ble_eq_true rfl)).mp h),
    fun h => Nat.lt_irrefl 1 ((openAsk_agree 0 0 hn (Nat.le_of_ble_eq_true rfl)).mp h)⟩

end AB

end Gabbro.Core
