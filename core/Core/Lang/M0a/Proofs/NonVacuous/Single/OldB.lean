module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.OnB
import Mathlib.Data.List.Sort

/-
  A message on machine B that rests on the first of two answers, sent after the second one was taken: the visits of the
  context come to the send with the first answer in the register that holds the word, and whatever visits lead there
  have taken the second.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic Gabbro.Core.AB

section shades
variable {x : Execution} {code : Code} {hw : Hw} {o : Ctx → Bool} {t t' : TCtl} {n : Nat} {sh : Shadow Nat}

/-- What the memory and the other contexts did leaves the answers of the registers as they are. -/
theorem plant_ans (c : Ctx) : (Shadow.plantTo x code hw o c n sh).ans = sh.ans := by
  have key : ∀ (f : Shadow Nat → Nat → Shadow Nat), (∀ s j, (f s j).ans = s.ans) → ∀ (l : List Nat) s,
      (l.foldl f s).ans = s.ans := by
    intro f hf l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun s => (ih _).trans (hf s a)
  unfold Shadow.plantTo
  refine key _ (fun s j => ?_) _ _
  split
  · split
    · rfl
    · split <;> rfl
    · rfl
  · rfl

theorem shade_take (m q : Reg) : (shadeOf x code hw o n t t' (.take m q) sh).ans = sh.ans := plant_ans 0

theorem shade_payload (r m : Reg) {j : Nat} {a : Message} (h : t.msg m = some (j, a)) :
    j ∈ (shadeOf x code hw o n t t' (.msgPayload r m) sh).ans r := by
  have h1 : (shadeOf x code hw o n t t' (.msgPayload r m) sh).ans r = if r ∈ [r] then
      ((Shadow.plantTo x code hw o 0 n sh).at t.pc).inAns (.msgPayload r m) (fun m => ((t.msg m).map Prod.fst).toList)
      else _ := rfl
  rw [h1, if_pos (.head _)]
  refine List.mem_append_right _ ?_
  show j ∈ ((t.msg m).map Prod.fst).toList
  rw [h]
  exact .head _

end shades

/-- The code of the text. -/
def oldCode : Code := ⟨refInstr 26 oldText, fun _ => 26⟩

/-- An instruction of the text lies behind the header. -/
theorem old_at {pc : Nat} {i : Instr} (h : oldCode.instr pc = some i) :
    ∃ n, pc = 26 + n ∧ oldText[n]?.map (elaborateStmt []) = some i := by
  have h : (if pc < 26 then none else oldText[pc - 26]?.map (elaborateStmt [])) = some i := h
  split at h
  · cases h
  · exact ⟨pc - 26, by omega, h⟩

/-- The answer that arrives, twice. -/
abbrev oldAns : Message := ⟨0, 0, 0⟩

/-- The control behind a take of question `0` into message register `m` that shows the answer of event `j`. -/
def tookAt (t : TCtl) (m j : Nat) : TCtl :=
  { t with
    msg := fun r => if r = m then some (j, oldAns) else t.msg r
    msgLab := fun r => if r = m then joinLabel (t.lab 0) t.ctlLab else t.msgLab r
    pc := t.pc + 1 }

/-- The control after the payload was read, and the one before the send. -/
def readCtl : TCtl := let t := tookAt (TCtl.init oldCode 0) 0 0
  (t.put 1 ((t.msg 0).elim 0 fun p => p.2.payload) (joinLabel (joinLabel ((t.msg 0).elim 0 fun p => p.2.label)
    (t.msgLab 0)) t.ctlLab)).next

def oldCtl : TCtl := tookAt readCtl 1 5

/-- What it sends. -/
def oldMsg : Message :=
  ⟨oldCtl.reg 0, joinLabel (joinLabel (joinLabel 0 (oldCtl.lab 0)) (if false && oldCtl.rel 1 then 0 else oldCtl.lab 1))
    oldCtl.ctlLab, oldCtl.reg 1⟩

/-- The send as an event. -/
abbrev oldSend : Axiomatic.Ev := .send 0 oldMsg 0 (false && oldCtl.rel 1) none

/-- The events of the run. -/
def oldEvs : List Axiomatic.Ev :=
  [.recv 0 oldAns, .tick 0 1 true, .touch 0 0 0, .tick 0 1 false, .touch 0 0 0, .recv 0 oldAns, .tick 0 1 true,
    .touch 0 0 0, oldSend, .tick 0 1 false, .touch 0 0 0]

/-- The same with their numbers. -/
def oldList : List (Nat × Axiomatic.Ev) :=
  [(0, .recv 0 oldAns), (1, .tick 0 1 true), (2, .touch 0 0 0), (3, .tick 0 1 false), (4, .touch 0 0 0),
    (5, .recv 0 oldAns), (6, .tick 0 1 true), (7, .touch 0 0 0), (8, oldSend), (9, .tick 0 1 false), (10, .touch 0 0 0)]

abbrev oldX : Execution := listX oneHead oldEvs

theorem old_runs (S : Solo oneHead oldText) :
    stage.execsB (refText oneHead oldText) (refHw (refText oneHead oldText) false) oldX := by
  have H := refHw_steady (refText oneHead oldText) false
  have recv : ∀ {u v : CSys} {es : List (Option CEv)}, u.ref.started 0 = true →
      TestRun oneHead oldText (refHw (refText oneHead oldText) false)
        ⟨(Step.recv 0 ⟨0, 0, 0⟩).apply u.ref, u.ctl, u.uarch, u.timeline⟩ es v →
      TestRun oneHead oldText (refHw (refText oneHead oldText) false) u
        (some (.env (.recv 0 ⟨0, 0, 0⟩)) :: es) v :=
    fun h1 h2 => ⟨.cons _ (old_recv S h1) h2.run, kept_mild rfl, h2.kept⟩
  exact S.execution (recv (u := beginAt oneHead) rfl <|
    S.goes H rfl rfl rfl rfl (take_newest 0 0 (some ⟨0, 0, 0⟩) rfl rfl) (fun _ h => nomatch h) <|
    S.goes H rfl rfl rfl rfl (.msgPayload 1 0) (fun _ h => nomatch h) <| recv rfl <|
    S.goes H rfl rfl rfl rfl (take_newest 1 0 (some ⟨0, 0, 0⟩) rfl rfl) (fun _ h => nomatch h) <|
    S.goes H rfl rfl rfl rfl (.send 0 1 0 0 false none) (stepMild rfl) (.done _)) rfl

/-- Events of the run follow each other. -/
theorem old_hb {i j : Nat} {a b : Axiomatic.Ev} (h : i < j) (ha : oldX.event i = some a) (hb : oldX.event j = some b)
    (h1 : a.ctx = 0) (h2 : b.ctx = 0) (h3 : a.ofHw = false) (h4 : b.ofHw = false) : Hb oldX i j :=
  .po ⟨h, _, _, ha, hb, h1.trans h2.symm, h3, h4⟩

/-- A kind of event of the run. -/
def oldKind : Axiomatic.Ev → Bool
  | .recv 0 _ | .tick .. | .touch .. | .send .. => true
  | _ => false

theorem old_kind {i : Nat} {e : Axiomatic.Ev} (h : oldX.event i = some e) : oldKind e = true := by
  have h1 : oldEvs[i]? = some e := h
  have h2 : oldEvs.all oldKind = true := rfl
  exact List.all_eq_true.mp h2 e (List.mem_of_getElem? h1)

theorem old_uncut (a b : Nat) : ¬ oldX.CrashBetween a b := by
  rintro ⟨k, h | h, _⟩ <;> cases old_kind h

theorem old_unasked (n c q : Nat) : ¬ oldX.OpenAsk n c q := by
  have h : oldX.askCount n c q = 0 := by
    unfold Execution.askCount
    refine List.countP_eq_zero.mpr fun k _ h => ?_
    split at h
    next h1 => cases old_kind h1
    · cases h
  unfold Execution.OpenAsk
  rw [h]
  exact Nat.not_lt_zero _

/-- The context comes to its send with the first answer in the register it sends. -/
theorem old_visits {hw : Hw} (H : PlainHw hw) (o : Ctx → Bool) (sh : Shadow Nat) :
    ∃ su, ShadowVisits oldX oldCode hw o 0 (TCtl.init oldCode 0) sh oldList oldCtl su (oldList.drop 8) ∧
      0 ∈ su.ans 1 := by
  have dom : ∀ i, oldX.DomainAt 0 i 0 := stay_domain rfl 0
  have take : ∀ (t : TCtl) (m j n : Nat), oldX.event j = some (.recv 0 oldAns) → 0 = t.reg 0 → Hb oldX j n →
      (∀ j' msg, oldX.event j' = some (.recv 0 msg) → Hb oldX j' n → j' = j ∨ Hb oldX j' j) → AtTick oldX 0 n →
      Silent oldX hw.hash 0 n t (.take m 0) (tookAt t m j) := fun t m j n h1 h2 h3 h4 h5 =>
    .take m 0 j oldAns h1 h2 h3 (old_uncut _ _) (fun j' msg h _ h6 _ => h4 j' msg h h6) (old_unasked _ _ _) h5
  have fwd : ∀ {a b : Nat}, Hb oldX a b → a < b := fun h => listX_wf.hbForward _ _ h
  have first : ∀ j' msg, oldX.event j' = some (.recv 0 msg) → Hb oldX j' 1 → j' = 0 ∨ Hb oldX j' 0 := fun j' _ _ h =>
    .inl (Nat.lt_one_iff.mp (fwd h))
  have second : ∀ j' msg, oldX.event j' = some (.recv 0 msg) → Hb oldX j' 6 → j' = 5 ∨ Hb oldX j' 5 := fun j' _ h h1 =>
    (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (fwd h1))).symm.imp_right fun h2 => old_hb h2 h rfl rfl rfl rfl rfl
  refine ⟨_, .answer (silent_visits (n := 1) H rfl rfl (take _ 0 0 1 rfl rfl
    (old_hb Nat.one_pos rfl rfl rfl rfl rfl rfl) first nofun) (dom _) <|
    silent_visits (n := 3) H rfl rfl (.msgPayload 1 0) (dom _) <| .answer <|
    silent_visits (n := 6) (t := readCtl) H rfl rfl (take _ 1 5 6 rfl rfl
      (old_hb (Nat.lt_succ_self 5) rfl rfl rfl rfl rfl rfl) second nofun) (dom _) <| .here <|
    emits_last (n := 8) (t := oldCtl) H rfl rfl (.send 0 1 0 0 false none none rfl) (dom _)), ?_⟩
  rw [shade_take]
  exact shade_payload 1 0 rfl

/-- The events of a context are one list. -/
theorem events_unique {x : Execution} {c : Ctx} {l l' : List (Nat × Axiomatic.Ev)} (hx : x.WellFormed)
    (h : x.EventsOf c l) (h' : x.EventsOf c l') : l = l' := by
  have sorted : ∀ {l}, x.EventsOf c l → l.Pairwise fun p q => p.1 < q.1 := fun h =>
    h.2.2.imp fun h => hx.hbForward _ _ h
  have : Std.Irrefl fun p q : Nat × Axiomatic.Ev => p.1 < q.1 := ⟨fun _ => Nat.lt_irrefl _⟩
  have : Std.Antisymm fun p q : Nat × Axiomatic.Ev => p.1 < q.1 := ⟨fun _ _ h h' => (Nat.lt_asymm h h').elim⟩
  refine (sorted h).eq_of_mem_iff (sorted h') fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · exact h'.1 _ _ (h.2.1 p hp).1 (h.2.1 p hp).2
  · exact h.1 _ _ (h'.2.1 p hp).1 (h'.2.1 p hp).2

/-- The number of ticks in a list. -/
def ticks (l : List (Nat × Axiomatic.Ev)) : Nat := l.countP fun p => match p.2 with
  | .tick .. => true
  | _ => false

/-- The number of touches in a list. -/
def touches (l : List (Nat × Axiomatic.Ev)) : Nat := l.countP fun p => match p.2 with
  | .touch .. => true
  | _ => false

theorem ticks_tick {i c d : Nat} {r : Bool} {l : List (Nat × Axiomatic.Ev)} :
    ticks ((i, .tick c d r) :: l) = ticks l + 1 := List.countP_cons_of_pos rfl

theorem touches_touch {i c d w : Nat} {l : List (Nat × Axiomatic.Ev)} :
    touches ((i, .touch c d w) :: l) = touches l + 1 := List.countP_cons_of_pos rfl

/-- The ticks that are owed. -/
def dueTick : Option Pending → Nat
  | some p => if p.ticked then 0 else 1
  | none => 0

/-- The touches that are owed. -/
def dueTouch : Option Pending → Nat
  | some _ => 1
  | none => 0

/-- What holds along every way of the context through the run: how far it is, that it asks one question, and that before
    its send the first answer is not the one it took last. -/
structure Nears (t : TCtl) (tk : Nat → Option Nat) (evs : List (Nat × Axiomatic.Ev)) : Prop where
  tail : evs <:+ oldList
  tick : ticks evs + t.pc = 30 + dueTick t.owed
  touch : touches evs + t.pc = 30 + dueTouch t.owed
  asks : t.reg 0 = 0 ∨ tk 0 = none
  late : t.pc = 29 → tk 0 ≠ some 0
  gone : 30 ≤ t.pc → (8, oldSend) ∉ evs

theorem old_head {i : Nat} {e : Axiomatic.Ev} {evs : List (Nat × Axiomatic.Ev)} (h : (i, e) :: evs <:+ oldList) :
    oldKind e = true ∧ evs <:+ oldList :=
  ⟨old_kind ((own_events (ds := oneHead) (es := oldEvs) 0).2.1 _ (h.mem (.head _))).1,
    (List.suffix_cons _ _).trans h⟩

/-- A part of the list from some event on. -/
theorem old_part {evs : List (Nat × Axiomatic.Ev)} (h : evs <:+ oldList) : ∃ k, evs = oldList.drop k :=
  ⟨_, List.suffix_iff_eq_drop.mp h⟩

theorem old_beyond (k : Nat) : oldList.drop (k + 11) = [] := List.drop_eq_nil_of_le (Nat.le_add_left 11 k)

/-- An instruction of the text that has no event. -/
theorem old_silent {n pc : Nat} {t t' : TCtl} {i : Instr} {f : Nat → Nat → Nat} (h1 : oldCode.instr pc = some i)
    (h2 : Silent oldX f 0 n t i t') :
    pc = 26 ∧ i = .take 0 0 ∨ pc = 27 ∧ i = .msgPayload 1 0 ∨ pc = 28 ∧ i = .take 1 0 := by
  obtain ⟨n, rfl, h6⟩ := old_at h1
  clear h1
  match n, h6 with
  | 0, h1 => cases h1; exact .inl ⟨rfl, rfl⟩
  | 1, h1 => cases h1; exact .inr (.inl ⟨rfl, rfl⟩)
  | 2, h1 => cases h1; exact .inr (.inr ⟨rfl, rfl⟩)
  | 3, h1 => cases h1; cases h2
  | 4, h1 => cases h1; cases h2
  | _ + 5, h1 => cases h1

/-- A take moves on by one, leaves the registers, and does not show the first answer behind the second. -/
theorem old_take {n : Nat} {t t' : TCtl} {m : Reg} {f : Nat → Nat → Nat} (h : Silent oldX f 0 n t (.take m 0) t') :
    t'.pc = t.pc + 1 ∧ t'.reg = t.reg ∧ (n = 6 → t.reg 0 = 0 → (t'.msg m).map Prod.fst ≠ some 0) := by
  cases h with
  | take _ _ j msg h1 h2 h3 _ h5 _ h7 =>
    refine ⟨rfl, rfl, fun hn hr h => ?_⟩
    have h : (if m = m then some (j, msg) else t.msg m).map Prod.fst = some 0 := h
    rw [if_pos rfl] at h
    cases h
    subst hn
    rcases h5 5 oldAns rfl hr.symm (old_hb (Nat.lt_succ_self 5) rfl rfl rfl rfl rfl rfl) (old_uncut _ _) with h | h
    · cases h
    · exact absurd (listX_wf.hbForward _ _ h) (Nat.not_lt_zero _)
  | takeNone =>
    refine ⟨rfl, rfl, fun _ _ h => ?_⟩
    have h : (if m = m then none else t.msg m).map Prod.fst = some 0 := h
    rw [if_pos rfl] at h
    cases h

theorem old_ticks {n : Nat} {t t' : TCtl} {m : Reg} {f : Nat → Nat → Nat} (h : Silent oldX f 0 n t (.take m 0) t') :
    AtTick oldX 0 n := by
  cases h with
  | take _ _ _ _ _ _ _ _ _ _ h => exact h
  | takeNone _ _ _ h => exact h

/-- Two ticks and two touches before the end, and no answer next: the take is the one behind the second answer. -/
theorem old_second {evs : List (Nat × Axiomatic.Ev)} (h : evs <:+ oldList) (h1 : ticks evs = 2) (h2 : touches evs = 2)
    (h3 : AtTick oldX 0 (nextIndex oldX evs)) : nextIndex oldX evs = 6 := by
  obtain ⟨k, rfl⟩ := old_part h
  match k with
  | 0 | 1 | 2 | 3 => cases h1
  | 4 => cases h2
  | 5 => exact (h3 _ rfl).elim
  | 6 => rfl
  | 7 | 8 | 9 | 10 => cases h1
  | k + 11 => rw [old_beyond] at h1; cases h1

/-- A step without an event. -/
theorem Nears.silent {hw : Hw} {t t' : TCtl} {tk : Nat → Option Nat} {i : Instr} {evs : List (Nat × Axiomatic.Ev)}
    {p : Pending} (g : Nears t tk evs) (h0 : t.owed = none) (h1 : oldCode.instr t.pc = some i)
    (h2 : Silent oldX hw.hash 0 (nextIndex oldX evs) (t.atJoin oldCode.joinAt) i t') (hp : p.ticked = false) :
    Nears { t' with owed := some p } (takenStepB oldX tk i t t') evs := by
  have a := g.tick
  have b := g.touch
  rw [h0] at a b
  have a : ticks evs + t.pc = 30 := a
  have b : touches evs + t.pc = 30 := b
  have due : dueTick (some p) = 1 := by show (if p.ticked then 0 else 1) = 1; rw [hp]; rfl
  have asks : ∀ {m : Reg} (r : Option Nat), t.reg 0 = 0 ∨ (if 0 = t.reg 0 then r else tk 0) = none := fun r => by
    by_cases h : 0 = t.reg 0
    · exact .inl h.symm
    · rw [if_neg h]; exact .inr (g.asks.resolve_left fun h' => h h'.symm)
  rcases old_silent h1 h2 with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · obtain ⟨h3, h4, -⟩ := old_take h2
    have h3 : t'.pc = 27 := h3.trans (congrArg (· + 1) hc)
    refine ⟨g.tail, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
    · show ticks evs + t'.pc = 30 + dueTick (some p); omega
    · show touches evs + t'.pc = 30 + 1; omega
    · show t'.reg 0 = 0 ∨ _
      rw [h4]; exact asks (m := 0) _
    · have h : t'.pc = 29 := h
      omega
    · have h : 30 ≤ t'.pc := h
      omega
  · cases h2
    refine ⟨g.tail, ?_, ?_, g.asks, fun h => ?_, fun h => ?_⟩
    · show ticks evs + (t.pc + 1) = 30 + dueTick (some p); omega
    · show touches evs + (t.pc + 1) = 30 + 1; omega
    · have h : t.pc + 1 = 29 := h
      omega
    · have h : 30 ≤ t.pc + 1 := h
      omega
  · obtain ⟨h3, h4, h5⟩ := old_take h2
    have h3 : t'.pc = 29 := h3.trans (congrArg (· + 1) hc)
    have hn := old_second g.tail (by omega) (by omega) (old_ticks h2)
    refine ⟨g.tail, ?_, ?_, ?_, fun _ => ?_, fun h => ?_⟩
    · show ticks evs + t'.pc = 30 + dueTick (some p); omega
    · show touches evs + t'.pc = 30 + 1; omega
    · show t'.reg 0 = 0 ∨ _
      rw [h4]; exact asks (m := 1) _
    · show (if 0 = t.reg 0 then (t'.msg 1).map Prod.fst else tk 0) ≠ some 0
      by_cases h : 0 = t.reg 0
      · rw [if_pos h]; exact h5 hn h.symm
      · rw [if_neg h, g.asks.resolve_left fun h' => h h'.symm]; nofun
    · have h : 30 ≤ t'.pc := h
      omega

/-- Behind the send there is no send. -/
theorem old_sent {i : Nat} {e : Axiomatic.Ev} {evs : List (Nat × Axiomatic.Ev)} (h : (i, e) :: evs <:+ oldList)
    (he : ∃ c m n r w, e = .send c m n r w) : (8, oldSend) ∉ evs := by
  obtain ⟨c, m, n, r, w, rfl⟩ := he
  obtain ⟨k, h⟩ := old_part h
  have no : ∀ {l : List (Nat × Axiomatic.Ev)}, l.all (fun p => p.1 != 8) = true → (8, oldSend) ∉ l := fun h1 h2 => by
    cases List.all_eq_true.mp h1 _ h2
  match k, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 9, h | 10, h => cases h
  | 8, h => exact (List.cons.inj h).2 ▸ no rfl
  | k + 11, h => rw [old_beyond] at h; cases h

/-- The step with an event is the send. -/
theorem Nears.emit {hw : Hw} {t t' : TCtl} {tk : Nat → Option Nat} {i : Instr} {n : Nat} {e : Axiomatic.Ev}
    {evs : List (Nat × Axiomatic.Ev)} {p : Pending} {dur : Instr → Nat} (g : Nears t tk ((n, e) :: evs))
    (h0 : t.owed = none) (h1 : oldCode.instr t.pc = some i)
    (h2 : Emits oldX hw dur 0 n (t.atJoin oldCode.joinAt) i e t') (hp : p.ticked = false) :
    Nears { t' with owed := some p } (takenStepB oldX tk i t t') evs := by
  have a := g.tick
  have b := g.touch
  rw [h0] at a b
  have due : dueTick (some p) = 1 := by show (if p.ticked then 0 else 1) = 1; rw [hp]; rfl
  have hc : t.pc = 29 ∧ i = .send 0 1 0 0 false none := by
    generalize t.pc = pc at h1
    obtain ⟨n, rfl, h6⟩ := old_at h1
    clear h1
    match n, h6 with
    | 0, h1 | 1, h1 | 2, h1 | 4, h1 => cases h1; cases h2
    | 3, h1 => cases h1; exact ⟨rfl, rfl⟩
    | _ + 5, h1 => cases h1
  obtain ⟨hc, rfl⟩ := hc
  cases h2
  have a : ticks evs + t.pc = 30 := a
  have b : touches evs + t.pc = 30 := b
  refine ⟨(old_head g.tail).2, ?_, ?_, g.asks, fun h => ?_, fun _ => old_sent g.tail ⟨_, _, _, _, _, rfl⟩⟩
  · show ticks evs + (t.pc + 1) = 30 + dueTick (some p); omega
  · show touches evs + (t.pc + 1) = 30 + 1; omega
  · have h : t.pc + 1 = 29 := h
    omega

/-- So it stays along every way through the run. -/
theorem Nears.along {hw : Hw} {t u : TCtl} {tk tk' : Nat → Option Nat} {evs rest : List (Nat × Axiomatic.Ev)}
    (h : TakenVisitsB oldX oldCode hw 0 t tk evs u tk' rest) (g : Nears t tk evs) :
    Nears u tk' rest ∧ rest <:+ evs := by
  have on : ∀ {i : Nat} {e : Axiomatic.Ev} {evs rest : List (Nat × Axiomatic.Ev)} {u : TCtl} {tk' : Nat → Option Nat},
      Nears u tk' rest ∧ rest <:+ evs → Nears u tk' rest ∧ rest <:+ (i, e) :: evs := fun h =>
    ⟨h.1, h.2.trans (List.suffix_cons _ _)⟩
  induction h with
  | here => exact ⟨g, List.suffix_refl _⟩
  | silent _ _ h0 h1 h2 _ _ h3 _ ih => subst h3; exact ih (g.silent h0 h1 h2 rfl)
  | emit _ _ h0 h1 h2 _ _ h3 _ ih => subst h3; exact on (ih (g.emit h0 h1 h2 rfl))
  | @tick t _ _ _ p _ evs _ h0 h1 _ ih =>
    refine on (ih ⟨(old_head g.tail).2, ?_, ?_, g.asks, g.late, fun h h' => g.gone h (.tail _ h')⟩)
    · have a := g.tick
      rw [h0, ticks_tick] at a
      have a : ticks evs + 1 + t.pc = 30 + if p.ticked then 0 else 1 := a
      rw [h1] at a
      have a : ticks evs + 1 + t.pc = 30 + 1 := a
      show ticks evs + t.pc = 30 + 0
      omega
    · have a := g.touch
      rw [h0] at a
      exact a
  | @touch t _ _ _ p _ evs _ h0 h1 _ ih =>
    refine on (ih ⟨(old_head g.tail).2, ?_, ?_, g.asks, g.late, fun h h' => g.gone h (.tail _ h')⟩)
    · have a := g.tick
      rw [h0] at a
      have a : ticks evs + t.pc = 30 + if p.ticked then 0 else 1 := a
      rw [h1] at a
      exact a
    · have a := g.touch
      rw [h0, touches_touch] at a
      have a : touches evs + 1 + t.pc = 30 + 1 := a
      show touches evs + t.pc = 30 + 0
      omega
  | answer _ ih =>
    exact on (ih ⟨(old_head g.tail).2, g.tick, g.touch, g.asks, g.late, fun h h' => g.gone h (.tail _ h')⟩)
  | crash h => rcases h with rfl | rfl <;> cases (old_head g.tail).1
  | spec | glitch | glitchPc | stopCrash | ended => cases (old_head g.tail).1

/-- No way through the run took the first answer last before the send. -/
theorem old_replaced {hw : Hw} {t u : TCtl} {tk : Nat → Option Nat} {rest : List (Nat × Axiomatic.Ev)}
    (h0 : RestartTCtlOk oldCode 0 t) (h : TakenVisitsB oldX oldCode hw 0 t (fun _ => none) oldList u tk rest)
    (h1 : ∀ p ∈ rest, 8 ≤ p.1) (h2 : ∀ p ∈ oldList, p ∉ rest → p.1 < 8) : tk 0 ≠ some 0 := by
  have start : t.pc = 26 ∧ t.owed = none := by
    rcases h0 with h0 | rfl
    · exact ⟨h0.1, h0.2.2.2⟩
    · exact ⟨rfl, rfl⟩
  have g := (Nears.along h ⟨List.suffix_refl _, by rw [start.1, start.2]; rfl, by rw [start.1, start.2]; rfl, .inr rfl,
    nofun, fun h => by rw [start.1] at h; omega⟩).1
  have hr : rest = oldList.drop 8 := by
    obtain ⟨k, rfl⟩ := old_part g.tail
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => 
      refine absurd (h1 (7, .touch 0 0 0) ?_) (by omega)
      repeat first | exact .head _ | refine .tail _ ?_
    | 8 => rfl
    | 9 | 10 => exact absurd (h2 (8, oldSend) (List.mem_of_getElem? (i := 8) rfl) (by nofun)) (Nat.lt_irrefl _)
    | k + 11 =>
      exact absurd (h2 (8, oldSend) (List.mem_of_getElem? (i := 8) rfl) (by rw [old_beyond]; nofun)) (Nat.lt_irrefl _)
  subst hr
  have a := g.touch
  have a : 1 + u.pc = 30 + dueTouch u.owed := a
  refine g.late ?_
  have : ¬ 30 ≤ u.pc := fun h => g.gone h (.head _)
  omega

/-- **The answer a message rests on is current**, a leg of B alone: the text takes two answers and sends the first. -/
theorem answers_brokenB : ∃ p h, RefusedOn stage p h ∧
    ¬ AnswersCurrentB (stage.execsB p h) (stage.code p) h (stage.decl p) := by
  have F := full_of (ds := oneHead) (ss := oldText) rfl
  have S := F.solo
  have H := refHw_steady (refText oneHead oldText) false
  refine ⟨_, _, F.refused false, fun h => ?_⟩
  have code : stage.code (refText oneHead oldText) = oldCode := S.code
  rw [code] at h
  obtain ⟨su, h1, h2⟩ := old_visits H (stage.decl (refText oneHead oldText)).outside
    (.start (TCtl.init oldCode 0).lab (TCtl.init oldCode 0).capLab)
  have h3 := h.1 _ (old_runs S) 0 _ _ _ _ _ _ _ _ 0 _ S.inside (own_events 0) (.inr rfl) h1 rfl rfl
    (.send 0 1 0 0 false none none rfl) 0 ?_
  · rcases h3 with h3 | ⟨c', msg, h3, h4⟩
    · cases h3
    · cases h3
      rcases h4 with (⟨h4, -⟩ | ⟨-, -, evs, t0, u, rest, tk, h5, h6, h7, h8, h9, h10⟩) | h4
      · rw [S.inside] at h4; cases h4
      · cases events_unique listX_wf h5 (own_events 0)
        exact old_replaced h6 h7 h8 h9 h10
      · exact newest_only S.lines rfl 0 h4
  · show 0 ∈ (su.at oldCtl.pc).inAns (.send 0 1 0 0 false none)
      fun m => ((oldCtl.msg m).map Prod.fst).toList
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨1, .tail _ (.head _), h2⟩)))

end Gabbro.Core.Lang.M0a
