module

public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Ideal.MoveB.Steps

/-
  A context of B but for time (`ThreadAny`): it follows its code as in `Thread`, every instruction takes a time the
  hardware gives it in some state of its timing cell, and a clock shows some number. What a transient run did leaves
  nothing but time, so it is not looked at.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What may follow the end of a context before a crash, as `StopTail`, but for time. -/
def TailAny (hw : Hw) (c : Ctx) (evs : List (Nat × Ev)) : Prop :=
  (∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ (∃ w v, p.2 = .tick c (hw.dur .stop w v) false) ∨
    ∃ cell w a, p.2 = .touch c cell (hw.touch w .stop a)) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ d r, p.2 = .tick c d r) → (∃ d r, q.2 = .tick c d r) → p.1 = q.1) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ a b, p.2 = .touch c a b) → (∃ a b, q.2 = .touch c a b) → p.1 = q.1)

/-- A context follows its code (`Thread`) but for time. -/
inductive ThreadAny (x : Execution) (code : Code) (hw : Hw) (c : Ctx) : TCtl → List (Nat × Ev) → Prop where
  | done (t : TCtl) : ThreadAny x code hw c t []
  | silent {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} (p : Pending) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t' →
      x.LateAt evs → p.ins = ins → p.ticked = false →
      ThreadAny x code hw c { t' with owed := some p } evs → ThreadAny x code hw c t evs
  | emit {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} (p : Pending) (dur : Instr → Nat)
      (w : Nat → List (Ctx × Nat) → Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x (Hw.under hw w) dur c i (t.atJoin code.joinAt) ins e t' → p.ins = ins → p.ticked = false →
      ThreadAny x code hw c { t' with owed := some p } evs → ThreadAny x code hw c t ((i, e) :: evs)
  | tick {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false → ThreadAny x code hw c { t with owed := some { p with ticked := true } } evs →
      ThreadAny x code hw c t ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs)
  | touch {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} (w : Nat) :
      t.owed = some p → p.ticked = true → ThreadAny x code hw c { t with owed := none } evs →
      ThreadAny x code hw c t ((i, .touch c p.cell (hw.touch w p.ins p.touch)) :: evs)
  | spec {t : TCtl} {i pc n cell w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} :
      t.owed = none → pc = t.pc → n ≤ hw.specWindow → ThreadAny x code hw c t evs →
      ThreadAny x code hw c t ((i, .spec c pc n cell w sc ds) :: evs)
  | stop {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = none → code.instr t.pc = some .stop → TailAny hw c evs →
      ThreadAny x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: evs)
  | stopAgain {t t' : TCtl} {i k : Nat} {e : Ev} {evs rest : List (Nat × Ev)} :
      t.owed = none → code.instr t.pc = some .stop → TailAny hw c evs →
      ((e = .crash ∨ e = .crashWarm) ∧ x.RestartsAt code c k t' ∨ e = .resetDev c ∧ t' = TCtl.init code c) →
      ThreadAny x code hw c t' rest →
      ThreadAny x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, e) :: rest))
  | answer {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)} :
      ThreadAny x code hw c t evs → ThreadAny x code hw c t ((i, .recv c m) :: evs)
  | again {t t' : TCtl} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} :
      ((e = .crash ∨ e = .crashWarm) ∧ x.RestartsAt code c i t' ∨ e = .resetDev c ∧ t' = TCtl.init code c) →
      ThreadAny x code hw c t' evs → ThreadAny x code hw c t ((i, e) :: evs)
  | glitch {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {evs : List (Nat × Ev)} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → t.owed = none →
      ThreadAny x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q } evs →
      ThreadAny x code hw c t ((i, .glitch c t.pc r v h) :: evs)
  | glitchPc {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat} {evs : List (Nat × Ev)} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → t.owed = none → npc < 2 ^ 64 →
      ThreadAny x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q, pc := npc } evs →
      ThreadAny x code hw c t ((i, .glitchPc c t.pc r v h npc) :: evs)
  | undSet {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat} {evs : List (Nat × Ev)} :
      hw.noUndeclaredAccess = false → t.owed = none →
      ThreadAny x code hw c { t.put r v (1 <<< 64) with cap := fun q => if q = r then h else t.cap q, pc := npc } evs →
      ThreadAny x code hw c t ((i, .undSet c t.pc r v h npc) :: evs)

section

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

/-- An instruction runs as it does under some clock. -/
theorem Emits.under {dur : Instr → Nat} {i : Nat} {t t' : TCtl} {ins : Instr} {e : Ev}
    (h : Emits x hw dur c i t ins e t') : ∃ w, Emits x (Hw.under hw w) dur c i t ins e t' := by
  cases h with
  | clock r v h1 => exact ⟨fun _ _ => v, .clock (hw := Hw.under hw fun _ _ => v) r v rfl⟩
  | crypto key nonce purpose algo nv ai nf h1 h2 => exact ⟨fun _ _ => 0, .crypto key nonce purpose algo nv ai nf h1 h2⟩
  | _ => refine ⟨fun _ _ => 0, ?_⟩; constructor <;> assumption

theorem StopTail.any {dm i : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm i t evs) :
    TailAny hw c evs :=
  ⟨fun p hp => (h.1 p hp).imp id (Or.imp (fun h => ⟨_, _, h⟩) fun h => ⟨_, _, _, h⟩), h.2⟩

theorem Thread.any {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) : ThreadAny x code hw c t evs := by
  induction h with
  | done t => exact .done t
  | silent dm w h1 h2 h3 h4 h5 h6 _ ih => exact .silent _ h1 h2 h3 h6 rfl rfl ih
  | emit dm w h1 h2 h3 h4 h5 _ ih => obtain ⟨w', h6⟩ := h3.under; exact .emit _ _ w' h1 h2 h6 rfl rfl ih
  | tick h1 h2 _ ih => exact .tick h1 h2 ih
  | touch h1 h2 _ ih => exact .touch _ h1 h2 ih
  | spec dm h1 h2 h3 h4 h5 _ ih => exact .spec h1 h3 h4 ih
  | stop dm h1 h2 h3 h4 => exact .stop h1 h2 (StopTail.any h4)
  | stopCrash dm h1 h2 h3 h4 h5 _ ih => exact .stopAgain h1 h2 (StopTail.any h4) (Or.inl ⟨Or.inl rfl, h5⟩) ih
  | answer _ ih => exact .answer ih
  | crash h1 _ ih => exact .again (Or.inl ⟨Or.inl rfl, h1⟩) ih
  | glitch h1 h2 _ ih => exact .glitch h1 h2 ih
  | undSet h1 h2 _ ih => exact .undSet h1 h2 ih
  | stopResetDev dm h1 h2 h3 h4 _ ih => exact .stopAgain h1 h2 (StopTail.any h4) (Or.inr ⟨rfl, rfl⟩) ih
  | resetDev _ ih => exact .again (Or.inr ⟨rfl, rfl⟩) ih
  | crashWarm h1 _ ih => exact .again (Or.inl ⟨Or.inr rfl, h1⟩) ih
  | stopCrashWarm dm h1 h2 h3 h4 h5 _ ih => exact .stopAgain h1 h2 (StopTail.any h4) (Or.inl ⟨Or.inr rfl, h5⟩) ih
  | glitchPc h1 h2 h3 _ ih => exact .glitchPc h1 h2 h3 ih

/-- Where a context owes its tick and its next event is a quiet one, that event is the tick of an instruction that reads
    no arrival. -/
theorem ThreadAny.owes {t : TCtl} {evs : List (Nat × Ev)} (h : ThreadAny x code hw c t evs) {p : Pending}
    (h1 : t.owed = some p) (h2 : p.ticked = false) {i : Nat} {e : Ev} {rest : List (Nat × Ev)}
    (h3 : evs = (i, e) :: rest) (h4 : e.still = true) : p.ins.readsArrival = false := by
  cases h with
  | done => cases h3
  | silent _ h5 => cases h5.symm.trans h1
  | emit _ _ _ h5 => cases h5.symm.trans h1
  | tick h5 =>
      cases h3
      cases h5.symm.trans h1
      have h6 : (!p.ins.readsArrival) = true := h4
      cases h7 : p.ins.readsArrival with
      | false => rfl
      | true => rw [h7] at h6; cases h6
  | touch _ h5 h6 => cases h5.symm.trans h1; cases h6.symm.trans h2
  | spec h5 => cases h5.symm.trans h1
  | stop h5 => cases h5.symm.trans h1
  | stopAgain h5 => cases h5.symm.trans h1
  | answer _ => cases h3; cases h4
  | again h5 _ =>
      cases h3
      rcases h5 with ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ <;> cases h4
  | glitch _ h5 => cases h5.symm.trans h1
  | glitchPc _ h5 => cases h5.symm.trans h1
  | undSet _ h5 => cases h5.symm.trans h1

end

/-- An event at its new place, with its position. -/
def moved (f : Nat → Nat) (p : Nat × Ev) : Nat × Ev := (f p.1, p.2.recite (cite f p.1))

theorem Ev.recite_eq {g : Nat → Nat} {e e' : Ev} (h : e.recite g = e') (h' : e'.refers = false) : e = e' := by
  have h1 : e.refers = false := by rw [← Ev.recite_refers g e, h]; exact h'
  rw [← h, Ev.recite_plain g h1]

namespace Level

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

theorem picked_le (L : Level x y f m o c) {n : Nat} (hn : n ≠ m) {P : Option Ev → Bool}
    (hP : ∀ e, P (some e) = true → e.refers = false ∧ e.still = false) (h0 : P none = false) :
    x.picked P n ≤ y.picked P (f n) := by
  refine Axiomatic.picked_le f (fun a b _ _ _ _ h => L.inj h) fun k h1 h2 h3 => ?_
  cases he : x.event k with
  | none => rw [he, h0] at h2; cases h2
  | some e =>
      rw [he] at h2
      obtain ⟨h4, h5⟩ := hP e h2
      refine ⟨(L.lt_iff (L.ne he h5) hn).mpr h1, (congrArg P (L.same h4 he)).trans h2, fun ⟨i, h6, h7, h8⟩ => ?_⟩
      obtain ⟨h9, h10⟩ := L.symm.fell h7
      have hi : f i ≠ m := fun h => h10 (by rw [← h, L.inv])
      exact h3 ⟨f i, (L.lt_iff hi hn).mp (by rw [L.inv]; exact h6), h9, (L.hb _ _ hi).mp (by rw [L.inv]; exact h8)⟩

theorem picked (L : Level x y f m o c) {n : Nat} (hn : n ≠ m) {P : Option Ev → Bool}
    (hP : ∀ e, P (some e) = true → e.refers = false ∧ e.still = false) (h0 : P none = false) :
    y.picked P (f n) = x.picked P n := by
  have h := L.symm.picked_le (L.fm hn) hP h0
  rw [L.inv] at h
  exact Nat.le_antisymm h (L.picked_le hn hP h0)

/-- The exchange of a quiet event opens and closes no question. -/
theorem openAsk (L : Level x y f m o c) {n d q : Nat} (hn : n ≠ m) : y.OpenAsk (f n) d q ↔ x.OpenAsk n d q := by
  rw [Execution.OpenAsk, Execution.OpenAsk, askCount_eq, askCount_eq, recvCount_eq, recvCount_eq,
    L.picked hn (P := evAsks d q) (fun e h => by cases evAsks_iff.mp h; exact ⟨rfl, rfl⟩) rfl,
    L.picked hn (P := evAnswers d q) (fun e h => by obtain ⟨_, h, _⟩ := evAnswers_iff.mp h; cases h; exact ⟨rfl,
      rfl⟩) rfl]

end Level

namespace Exchanged

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

theorem size_ (K : Exchanged x y f m o c) : f x.size = x.size := by
  obtain ⟨hmo, -, -, hf⟩ := K.places
  obtain ⟨q, h1, -⟩ := K.quiet
  have h2 : m < x.size := (K.wf.domain m).mp (by rw [h1]; rfl)
  exact hf _ (by omega) (by omega)

theorem nextIndex (K : Exchanged x y f m o c) (evs : List (Nat × Ev)) :
    Axiomatic.nextIndex y (evs.map (moved f)) = f (Axiomatic.nextIndex x evs) := by
  cases evs with
  | nil => exact K.size.trans K.size_.symm
  | cons p rest => rfl

theorem silent (K : Exchanged x y f m o c) {hash : Nat → Nat → Nat} {d : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hn : n = m → ins.readsArrival = false) (h : Silent x hash d n t ins t') :
    Silent y hash d (f n) (t.recite f) ins (t'.recite f) := by
  have L := K.level
  have at_ : AtTick x d n → AtTick y d (f n) := fun h0 msg h => h0 msg (by
    have := (L.back h rfl rfl).1
    rwa [L.inv] at this)
  cases h with
  | const r v => exact .const r v
  | arith o r a b => exact .arith o r a b
  | jump k => exact .jump k
  | branchTaken r k h => exact .branchTaken r k h
  | branchNext r k h => exact .branchNext r k h
  | hash r a b => exact .hash r a b
  | flushTiming => exact .flushTiming
  | take a q j msg h1 h2 h3 h4 h5 hq h0 =>
      have hn : n ≠ m := fun h => Bool.false_ne_true (hn h).symm
      have hj := L.ne h1 rfl
      have h6 := Silent.take (x := y) (hashf := hash) (c := d) (n := f n) (t := t.recite f) a q (f j) msg
        (K.same rfl h1) h2 ((L.hb _ _ hn).mpr h3) (fun h => h4 (L.crashBetween_back hn h))
        (fun j' msg' k1 k2 k3 k4 => ?_) (fun h => hq ((L.openAsk hn).mp h)) (at_ h0)
      · refine (congrArg (Silent y hash d (f n) (t.recite f) (.take a q)) ?_).mp h6
        refine congrArg (fun M => ({ t with msg := M, msgLab := _, pc := t.pc + 1 } : TCtl)) (funext fun r => ?_)
        show (if r = a then some (f j, msg) else (t.msg r).map _) = (if r = a then some (j, msg) else t.msg r).map _
        by_cases hr : r = a
        · rw [if_pos hr, if_pos hr]; rfl
        · rw [if_neg hr, if_neg hr]
      · obtain ⟨b1, b2⟩ := L.back k1 rfl rfl
        refine (h5 (f j') msg' b1 k2 ((L.hb _ _ hn).mp (by rw [L.inv]; exact k3)) fun h => k4 ?_).imp
          (fun h => by rw [← h, L.inv]) fun h => ?_
        · have := L.crashBetween hn h; rw [L.inv] at this; exact this
        · have := (L.hb _ _ hj).mpr h; rw [L.inv] at this; exact this
  | takeNone a q h5 h0 =>
      have hn : n ≠ m := fun h => Bool.false_ne_true (hn h).symm
      have h6 := Silent.takeNone (x := y) (hashf := hash) (c := d) (n := f n) (t := t.recite f) a q
        (h5.imp (L.openAsk hn).mpr fun h5 j' msg' k1 k2 k3 => ?_) (at_ h0)
      · refine (congrArg (Silent y hash d (f n) (t.recite f) (.take a q)) ?_).mp h6
        refine congrArg (fun M => ({ t with msg := M, msgLab := _, pc := t.pc + 1 } : TCtl)) (funext fun r => ?_)
        show (if r = a then none else (t.msg r).map _) = (if r = a then none else t.msg r).map _
        by_cases hr : r = a
        · rw [if_pos hr, if_pos hr]; rfl
        · rw [if_neg hr, if_neg hr]
      · obtain ⟨b1, b2⟩ := L.back k1 rfl rfl
        have := L.crashBetween hn (h5 (f j') msg' b1 k2 ((L.hb _ _ hn).mp (by rw [L.inv]; exact k3)))
        rw [L.inv] at this
        exact this
  | msgPresent r a =>
      have h1 := Silent.msgPresent (x := y) (hashf := hash) (c := d) (n := f n) (t := t.recite f) r a
      have h2 : ((t.recite f).msg a).isSome = (t.msg a).isSome := Option.isSome_map
      rw [h2] at h1
      exact h1
  | msgPayload r a =>
      have h1 := Silent.msgPayload (x := y) (hashf := hash) (c := d) (n := f n) (t := t.recite f) r a
      have h2 : ∀ g : Message → Nat, ((t.recite f).msg a).elim 0 (fun p => g p.2) = (t.msg a).elim 0 fun p => g p.2 :=
        fun g => by
          show ((t.msg a).map _).elim 0 _ = _
          cases t.msg a <;> rfl
      rw [h2 fun g => g.payload, h2 fun g => g.label] at h1
      exact h1
  | pick k i h0 =>
      have hn : n ≠ m := fun h => Bool.false_ne_true (hn h).symm
      rw [← L.held d hn, ← L.shape hn]
      exact .pick k i (at_ h0)

theorem lateAt (K : Exchanged x y f m o c) {evs : List (Nat × Ev)} (h : x.LateAt evs) :
    y.LateAt (evs.map (moved f)) := by
  intro as j d' dt rd rest fr h1 h2 h3
  obtain ⟨l₁, l₂, rfl, rfl, h4⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨p, l₃, rfl, h5, rfl⟩ := List.map_eq_cons_iff.mp h4
  obtain ⟨k, e⟩ := p
  have h6 : e = .tick d' dt rd := Ev.recite_eq (congrArg Prod.snd h5) rfl
  have h7 : f k = j := congrArg Prod.fst h5
  subst h6
  rw [List.length_map]
  refine h l₁ k d' dt rd l₃ fr rfl (fun p hp => ?_) ((K.free k).symm.trans (by rw [h7]; exact h3))
  obtain ⟨c', msg, h8⟩ := h2 _ (List.mem_map_of_mem hp)
  exact ⟨c', msg, Ev.recite_eq h8 rfl⟩

theorem restart_recite {code : Code} {d : Ctx} {k : Nat} {t : TCtl} (h : x.RestartsAt code d k t) :
    t.recite f = t := by
  have h1 : ∀ r, t.msg r = none := by
    rcases h.1 with h | h
    · exact fun r => (h.2.1 r).2.2.2.2.1
    · rw [h]; exact fun _ => rfl
  have h2 : (fun r => (t.msg r).map fun p => (f p.1, p.2)) = t.msg := funext fun r => by rw [h1]; rfl
  show ({ t with msg := _ } : TCtl) = t
  rw [h2]

theorem tail {hw : Hw} {d : Ctx} {evs : List (Nat × Ev)} (h : TailAny hw d evs) :
    TailAny hw d (evs.map (moved f)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun p hp => ?_, fun p hp q hq hp' hq' => ?_, fun p hp q hq hp' hq' => ?_⟩
  · obtain ⟨p', h4, rfl⟩ := List.mem_map.mp hp
    rcases h1 p' h4 with ⟨m, h5⟩ | ⟨w, v, h5⟩ | ⟨cell, w, a, h5⟩
    · exact Or.inl ⟨m, by show Ev.recite _ p'.2 = _; rw [h5]; rfl⟩
    · exact Or.inr (Or.inl ⟨w, v, by show Ev.recite _ p'.2 = _; rw [h5]; rfl⟩)
    · exact Or.inr (Or.inr ⟨cell, w, a, by show Ev.recite _ p'.2 = _; rw [h5]; rfl⟩)
  all_goals
    obtain ⟨p', h4, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', h5, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a, b, h6⟩ := hp'
    obtain ⟨a', b', h7⟩ := hq'
  · exact congrArg f (h2 _ h4 _ h5 ⟨a, b, Ev.recite_eq h6 rfl⟩ ⟨a', b', Ev.recite_eq h7 rfl⟩)
  · exact congrArg f (h3 _ h4 _ h5 ⟨a, b, Ev.recite_eq h6 rfl⟩ ⟨a', b', Ev.recite_eq h7 rfl⟩)

theorem restarts (K : Exchanged x y f m o c) {code : Code} {d : Ctx} {k : Nat} {t : TCtl} {e : Ev}
    (h : (e = .crash ∨ e = .crashWarm) ∧ x.RestartsAt code d k t ∨ e = .resetDev d ∧ t = TCtl.init code d) :
    ((e.recite (cite f k) = .crash ∨ e.recite (cite f k) = .crashWarm) ∧ y.RestartsAt code d (f k) (t.recite f) ∨
      e.recite (cite f k) = .resetDev d ∧ t.recite f = TCtl.init code d) := by
  rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨h1.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl, ?_⟩
    rw [restart_recite h2]
    exact ⟨h2.1, fun fr h3 => h2.2 fr (by rw [← K.free]; exact h3)⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem thread (K : Exchanged x y f m o c) (P : Passing x m o) (hs : StartsOnce x) {code : Code} {hw : Hw} {d : Ctx}
    {t : TCtl} {evs : List (Nat × Ev)} (h : ThreadAny x code hw d t evs) (hev : ∀ p ∈ evs, x.event p.1 = some p.2) :
    ThreadAny y code hw d (t.recite f) (evs.map (moved f)) := by
  induction h with
  | done t => exact .done _
  | @silent t t' ins evs p h1 h2 h3 h4 h5 h6 h7 ih =>
      refine .silent (t' := t'.recite f) p h1 h2 ?_ (K.lateAt h4) h5 h6 (ih hev)
      rw [K.nextIndex]
      refine K.silent (fun hn => ?_) h3
      cases evs with
      | nil =>
          obtain ⟨q, h8, -⟩ := K.quiet
          have h9 : m < x.size := (K.wf.domain m).mp (by rw [h8]; rfl)
          exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq h9 hn)).elim
      | cons q rest =>
          rw [← h5]
          exact h7.owes rfl h6 rfl (K.still_at (hev q List.mem_cons_self) hn)
  | emit p dur w h1 h2 h3 h4 h5 _ ih =>
      obtain ⟨v, h6⟩ := K.emits P hs (hev _ List.mem_cons_self) h3
      exact .emit p dur (fun _ => v) h1 h2 h6 h4 h5 (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | tick h1 h2 _ ih => exact .tick h1 h2 (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | touch w h1 h2 _ ih => exact .touch w h1 h2 (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | spec h1 h2 h3 _ ih => exact .spec h1 h2 h3 (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | stop h1 h2 h3 => exact .stop (t := TCtl.recite f _) h1 h2 (tail h3)
  | stopAgain h1 h2 h3 h4 _ ih =>
      rw [List.map_cons, List.map_append, List.map_cons]
      exact .stopAgain (t := TCtl.recite f _) h1 h2 (tail h3) (K.restarts h4)
        (ih fun q hq => hev q (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hq))))
  | answer _ ih => exact .answer (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | again h1 _ ih => exact .again (K.restarts h1) (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | glitch h1 h2 _ ih =>
      exact .glitch (t := TCtl.recite f _) h1 h2 (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | glitchPc h1 h2 h3 _ ih =>
      exact .glitchPc (t := TCtl.recite f _) h1 h2 h3 (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))
  | undSet h1 h2 _ ih =>
      exact .undSet (t := TCtl.recite f _) h1 h2 (ih fun q hq => hev q (List.mem_cons_of_mem _ hq))

end Exchanged

end Gabbro.Core.Axiomatic
