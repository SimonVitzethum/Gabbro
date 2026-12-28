module

public import Core.Trusted.Proofs.Ideal.Later.Steps
public import Core.Trusted.Proofs.Ideal.Later.Threads
public import Core.Trusted.Proofs.Ideal.Later.Extend
public import Core.Trusted.Goal.Legs2

/-
  No execution of B is stuck with a tick or a touch pending: an execution in which a started context has not ended
  goes on, inside the executions of B, to one where the context has paid what it owes and can follow the code further
  (`ExecutionOfFrom.pays`, `CodeModel.execsB_pays`, `CodeModel.execsBFrom_pays`). Only a tick and a touch of that
  context are added: no crash, no fault and no event of another context.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Context `c` stands between two instructions at the end of `x`: it owes nothing, and whatever the code lets it do
    from there it can do after its events. -/
def Execution.Rests (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (t0 : TCtl) : Prop :=
  ∃ evs t, x.EventsOf c evs ∧ t.owed = none ∧
    ∀ rest, Thread x code hw c t rest → Thread x code hw c t0 (evs ++ rest)

section
variable {x y : Execution} {c : Ctx} {D : List (Nat × Ev)} {code : Code} {hw : Hw} {outside device : Ctx → Bool}
  {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}

/-- **An execution of B that goes on with such events is one of B**, where the noise is what the hardware admits and the
    contexts of the program follow their code with the new events. -/
theorem ExecutionOfFrom.idles (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (L : Later x y) (hwf : y.WellFormed) (hh : y.handoff = canonicalHandoff y.event)
    (hnoise : ∀ i cell w, x.size ≤ i → y.event i = some (.noise cell w) → hw.outsideTouches cell = true)
    (own : ∀ d, (∀ evs, x.EventsOf d evs → y.EventsOf d evs) ∨ (outside d = false ∧ ∃ evs, y.EventsOf d evs ∧
      Thread y code hw d (t0 d) evs ∧ Kept.Inside y d evs) ∨ outside d = true ∧ ∃ i a b, ∀ evs, x.EventsOf d evs →
      y.EventsOf d (evs ++ [(i, .flushDev d a b)])) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, _⟩ := h
  refine ⟨L.img0.trans h1, L.ua0.trans h2, hwf, L.domain0.trans h4, L.runtime hwf h5, by simp only [L.ev]; exact h6,
    by simp only [L.ev]; exact h7, by simp only [DeviceWord, L.ev]; exact h8, by simp only [L.ev]; exact h9,
    by simp only [L.ev]; exact h10, by simp only [L.ev]; exact h11, by simp only [L.ev]; exact h12,
    by simp only [L.ev]; exact h13, by simp only [L.ev]; exact h14, by simp only [L.ev]; exact h15,
    by simp only [L.ev]; exact h16, by simp only [L.ev]; exact h17, by simp only [L.ev]; exact h18,
    by simp only [L.ev]; exact h19, fun h => L.multiCopy h5.readsFrom (h20 h), fun i cell w he => ?_,
    by simp only [L.ev]; exact h22, by simp only [L.ev]; exact h23, by simp only [L.ev]; exact h24,
    by simp only [L.ev, L.newest]; exact h25, fun i hd e v h => ?_, by simp only [L.ev]; exact h27, fun d => ?_, hh⟩
  · rcases Nat.lt_or_ge i x.size with hi | hi
    · exact h21 i cell w ((L.event i hi).symm.trans he)
    · exact .inl (hnoise i cell w hi he)
  · have h := L.ev.mp h
    rw [L.pending, L.durRegion, L.upTo (Nat.le_of_lt (L.lt h)), L.updateValue, L.seedVal]
    exact h26 i hd e v h
  · rcases own d with hd | ⟨hc, evs, h30, h31⟩ | ⟨hc, n, a, b, hd⟩
    · obtain ⟨evs', h30, h31, h32⟩ := h28 d
      refine ⟨evs', hd _ h30, fun h => ?_, fun h p hp => ?_⟩
      · have h33 := h31 h
        exact ⟨(h33.1.pays fun p hp => L.lt (h30.2.1 p hp).1).1 (L.carries h3), L.inside h30 h33.2⟩
      · have hp' := L.lt (h30.2.1 p hp).1
        simp only [L.ev, L.unflushed (Nat.le_of_lt hp'), L.holds hp', L.staleBefore hp', L.endedBefore, L.liveAt hp',
          L.readValue, L.startedAt,
          L.heldList, L.createdLabelAt, L.cellsAt, L.durRegion, ne_eq]
        exact h32 h p hp
    · exact ⟨evs, h30, fun _ => h31, fun h => absurd (hc.symm.trans h) Bool.false_ne_true⟩
    · obtain ⟨evs', h30, -, h32⟩ := h28 d
      refine ⟨_, hd _ h30, fun h => absurd (hc.symm.trans h) (Ne.symm Bool.false_ne_true), fun h p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · have hp' := L.lt (h30.2.1 p hp).1
        simp only [L.ev, L.unflushed (Nat.le_of_lt hp'), L.holds hp', L.staleBefore hp', L.endedBefore, L.liveAt hp',
          L.readValue, L.startedAt,
          L.heldList, L.createdLabelAt, L.cellsAt, L.durRegion, ne_eq]
        exact h32 h p hp
      · cases List.mem_singleton.mp hp
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))))))))

/-- An execution of B that goes on with ticks and touches of a started context, following its code, is one of B. -/
theorem ExecutionOfFrom.later (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (L : Later x y) (hwf : y.WellFormed) (hh : y.handoff = canonicalHandoff y.event) (T : Tail x y c D)
    (hc : outside c = false) (hs : x.StartedThisStart c) (hn : x.NotEnded c) {evs : List (Nat × Ev)}
    (he : x.EventsOf c evs) (hi : Kept.Inside x c evs) (ht : Thread y code hw c (t0 c) (evs ++ D)) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 y := by
  refine h.idles L hwf hh (fun i cell w h1 h2 => ?_) fun d => ?_
  · exact absurd (T.new _ ((T.mem i _ h1).mp h2)).2.2 Bool.noConfusion
  · by_cases hd : d = c
    · subst hd
      exact .inr (.inl ⟨hc, _, L.own hwf T he, ht, L.inside_own T hs hn he hi⟩)
    · exact .inl fun evs' h30 => L.others T hd h30

/-- **Where the outside shares a timing cell, an execution of B goes on with a change of it.** -/
theorem ExecutionOfFrom.noisy (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) {cell : Nat}
    (ho : hw.outsideTouches cell = true) (hc : ∀ i e, x.event i = some e → e.ctx = c → e.ofHw = true) (w : Nat) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 (x.grow c [.noise cell w]) := by
  have hx := h.2.2.1
  have hh : x.handoff = canonicalHandoff x.event := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := h
    exact hh
  have L := grow_later (c := c) (es := [.noise cell w]) hx hh fun e he => by cases List.mem_singleton.mp he; rfl
  have new : ∀ {i e}, x.size ≤ i → (x.grow c [.noise cell w]).event i = some e → e = .noise cell w := fun hi he =>
    List.mem_singleton.mp (grow_event_new hi he).1
  refine h.idles L (noise_wellFormed hx hh hc cell w) rfl (fun i cell' w' h1 h2 => ?_) fun d => .inl fun evs he => ?_
  · cases new h1 h2; exact ho
  · refine ⟨fun i e h1 h2 => ?_, fun p hp => ⟨L.old (he.2.1 p hp).1, (he.2.1 p hp).2⟩, he.2.2.imp_of_mem fun hp hq h1 =>
      (L.hb (L.lt (he.2.1 _ hp).1) (L.lt (he.2.1 _ hq).1)).mpr h1⟩
    rcases Nat.lt_or_ge i x.size with hi | hi
    · exact he.1 i e ((L.event i hi).symm.trans h1) h2
    · cases new hi h1
      rcases h2 with h2 | h2 | h2 <;> first | exact absurd h2.2 Bool.noConfusion | cases h2

/-- **An outside party may go on in every execution of B with a flush of its translations.** -/
theorem ExecutionOfFrom.flushed (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (hc : outside c = true) : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0
      (x.grow c [.flushDev c 0 0]) := by
  have hx := h.2.2.1
  have hh : x.handoff = canonicalHandoff x.event := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := h
    exact hh
  have hes : ∀ e ∈ [Ev.flushDev c 0 0], e.owing = true ∧ e.ctx = c := fun e he => by
    cases List.mem_singleton.mp he; exact ⟨rfl, rfl⟩
  have L := grow_later (c := c) hx hh fun e he => Ev.aside_of_owing (hes e he).1
  have T : Tail x (x.grow c [.flushDev c 0 0]) c [(x.size, .flushDev c 0 0)] := by
    refine ⟨fun k e hk => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun p hp => ?_, .cons (fun _ h => by cases h) .nil⟩
    · obtain ⟨h2, h3⟩ := grow_event_new hk h1
      cases List.mem_singleton.mp h2
      have h4 : k = x.size := Nat.le_antisymm (Nat.le_of_lt_succ h3.2) hk
      exact h4 ▸ List.mem_singleton_self _
    · cases List.mem_singleton.mp h1
      exact (if_neg (Nat.lt_irrefl _)).trans (by rw [Nat.sub_self]; rfl)
    · rw [List.mem_singleton.mp hp]; exact ⟨Nat.le_refl _, rfl, rfl⟩
  have hwf := grow_wellFormed hx hh hes
  refine h.idles L hwf rfl (fun i cell w h1 h2 => ?_) fun d => ?_
  · cases List.mem_singleton.mp (grow_event_new h1 h2).1
  · by_cases hd : d = c
    · subst hd
      exact .inr (.inr ⟨hc, _, _, _, fun evs he => L.own hwf T he⟩)
    · exact .inl fun evs he => L.others T hd he

/-- The events a context still owes, without their indices. -/
def owes (x : Execution) (hw : Hw) (c : Ctx) : Option Pending → List Ev
  | none => []
  | some p => (if p.ticked then [] else [.tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival]) ++
      [.touch c p.cell (hw.touch (x.uarchAt x.size p.cell) p.ins p.touch)]

theorem owes_owing {o : Option Pending} : ∀ e ∈ owes x hw c o, e.owing = true ∧ e.ctx = c := by
  intro e he
  cases o with
  | none => cases he
  | some p =>
      rcases List.mem_append.mp he with he | he
      · split at he
        · cases he
        · rw [List.mem_singleton.mp he]; exact ⟨rfl, rfl⟩
      · rw [List.mem_singleton.mp he]; exact ⟨rfl, rfl⟩

/-- At the end of the longer execution stand the tick and the touch the context owes there. -/
theorem owes_tail (L : Later x (x.grow c (owes x hw c o))) :
    ∃ j, Tail x (x.grow c (owes x hw c o)) c (dues (x.grow c (owes x hw c o)) hw c x.size j o) := by
  have at_ : ∀ k, x.size ≤ k → (x.grow c (owes x hw c o)).event k = (owes x hw c o)[k - x.size]? :=
    fun k hk => if_neg (Nat.not_lt.mpr hk)
  cases o with
  | none =>
      refine ⟨0, fun k e hk => ?_, fun p hp => (by cases hp), .nil⟩
      rw [at_ k hk]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | some p =>
      obtain ⟨ins, v, tch, cell, w, ticked⟩ := p
      cases ticked with
      | true =>
          have hu := L.uarchAt (Nat.le_refl x.size) cell
          refine ⟨x.size, fun k e hk => ?_, fun p hp => ?_, .cons (fun _ h => by cases h) .nil⟩
          · rw [at_ k hk]
            change [Ev.touch c cell (hw.touch (x.uarchAt x.size cell) ins tch)][k - x.size]? = some e ↔
              (k, e) ∈ [(x.size, Ev.touch c cell (hw.touch ((x.grow c _).uarchAt x.size cell) ins tch))]
            rw [hu, List.mem_singleton]
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
            rw [Nat.add_sub_cancel_left]
            cases m with
            | zero => exact ⟨fun h => (by cases h; rfl), fun h => by cases h; rfl⟩
            | succ m => exact ⟨fun h => (by cases h), fun h => (by injection h with h; omega)⟩
          · rw [List.mem_singleton.mp hp]; exact ⟨Nat.le_refl _, rfl, rfl⟩
      | false =>
          have hu : (x.grow c (owes x hw c (some ⟨ins, v, tch, cell, w, false⟩))).uarchAt (x.size + 1) cell =
              x.uarchAt x.size cell := by
            rw [← L.uarchAt (Nat.le_refl x.size) cell, Execution.uarchAt, Execution.uarchAt, List.range_succ,
              List.foldl_append, List.foldl_cons, List.foldl_nil, at_ _ (Nat.le_refl _), Nat.sub_self]
            rfl
          refine ⟨x.size + 1, fun k e hk => ?_, fun p hp => ?_, ?_⟩
          · rw [at_ k hk]
            change [Ev.tick c (hw.dur ins w v) ins.readsArrival,
                Ev.touch c cell (hw.touch (x.uarchAt x.size cell) ins tch)][k - x.size]? = some e ↔
              (k, e) ∈ [(x.size, Ev.tick c (hw.dur ins w v) ins.readsArrival),
                (x.size + 1, Ev.touch c cell (hw.touch ((x.grow c _).uarchAt (x.size + 1) cell) ins tch))]
            rw [hu, List.mem_cons, List.mem_singleton]
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
            rw [Nat.add_sub_cancel_left]
            match m with
            | 0 =>
                exact ⟨fun h => (by cases h; exact Or.inl rfl), fun h => h.elim (fun h => by cases h; rfl)
                  fun h => (by injection h with h; omega)⟩
            | 1 =>
                exact ⟨fun h => (by cases h; exact Or.inr rfl), fun h => h.elim
                  (fun h => (by injection h with h; omega)) fun h => by cases h; rfl⟩
            | m + 2 =>
                exact ⟨fun h => (by cases h), fun h => h.elim
                  (fun h => (by injection h with h; omega))
                  fun h => (by injection h with h; omega)⟩
          · rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨Nat.le_refl _, rfl, rfl⟩
            · rw [List.mem_singleton.mp hp]; exact ⟨Nat.le_succ _, rfl, rfl⟩
          · refine .cons (fun q hq => ?_) (.cons (fun _ h => by cases h) .nil)
            rw [List.mem_singleton.mp hq]
            exact Nat.lt_succ_self _

theorem owes_length {o : Option Pending} : (owes x hw c o).length ≤ 2 := by
  cases o with
  | none => exact Nat.zero_le _
  | some p =>
      obtain ⟨_, _, _, _, _, ticked⟩ := p
      cases ticked
      · exact Nat.le_refl 2
      · exact Nat.le_succ 1

/-- What `y` adds to `x`: at most a tick and a touch of `c`. -/
def Execution.AddsOwed (x y : Execution) (c : Ctx) : Prop :=
  x.Extends y ∧ y.size ≤ x.size + 2 ∧ ∀ i e, x.size ≤ i → y.event i = some e →
    (∃ d r, e = .tick c d r) ∨ ∃ cell w, e = .touch c cell w

/-- An execution of B in which a started context has not ended goes on, inside the executions of B, to one where the
    context has paid what it owes: at most its tick and its touch are added, and it can follow the code further. -/
theorem ExecutionOfFrom.pays (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (hc : outside c = false) (hs : x.StartedThisStart c) (hn : x.NotEnded c) :
    ∃ y, ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 y ∧ Later x y ∧ x.AddsOwed y c ∧
      y.Rests code hw c (t0 c) := by
  have hx := h.2.2.1
  have hh : x.handoff = canonicalHandoff x.event := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := h
    exact hh
  obtain ⟨evs, he, ht, hi⟩ : ∃ evs, x.EventsOf c evs ∧ Thread x code hw c (t0 c) evs ∧ Kept.Inside x c evs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h28, _⟩ := h
    obtain ⟨evs, he, h, _⟩ := h28 c
    exact ⟨evs, he, h hc⟩
  have hb : ∀ p ∈ evs, p.1 < x.size := fun p hp => (hx.domain p.1).mp (by rw [(he.2.1 p hp).1]; rfl)
  obtain ⟨t₁, -, hp⟩ := (ht.pays hb).2.resolve_left (not_stopped hx he hn)
  obtain ⟨o, ho⟩ : ∃ o, t₁.owed = o := ⟨_, rfl⟩
  have hes := owes_owing (x := x) (hw := hw) (c := c) (o := o)
  have L := grow_later (c := c) hx hh fun e he => Ev.aside_of_owing (hes e he).1
  have hwf := grow_wellFormed hx hh hes
  obtain ⟨j, T⟩ := owes_tail L
  have hy := h.later L hwf rfl T hc hs hn he hi (by
    have := hp (L.carries hx) _ (Thread.pay x.size j (.done _))
    rw [List.append_nil, ho] at this
    exact this)
  refine ⟨_, hy, L, ⟨⟨Nat.le_add_right _ _, rfl, L.event, fun i j hi hj => ⟨L.po hi hj, ?_⟩⟩,
    Nat.add_le_add_left owes_length _, fun i e hi he => ?_⟩, _, { t₁ with owed := none }, L.own hwf T he, rfl,
        fun rest hr => ?_⟩
  · rw [hh]
    exact L.canonical hi hj
  · have h1 := (grow_event_new hi he).1
    cases o with
    | none => cases h1
    | some p =>
      rcases List.mem_append.mp h1 with h1 | h1
      · split at h1
        · cases h1
        · cases List.mem_singleton.mp h1; exact Or.inl ⟨_, _, rfl⟩
      · cases List.mem_singleton.mp h1; exact Or.inr ⟨_, _, rfl⟩
  · rw [List.append_assoc]
    have := hp (L.carries hx) _ (Thread.pay x.size j hr)
    rw [ho] at this
    exact this

theorem Later.recvCount (L : Later x y) {i q : Nat} (hi : i < x.size) : y.recvCount i c q = x.recvCount i c q := by
  rw [recvCount_eq, recvCount_eq]
  exact L.picked_at (L.at_ i hi) (fun e he => by cases e <;> first | rfl | cases he) rfl

theorem Later.askCount (L : Later x y) {i q : Nat} (hi : i < x.size) : y.askCount i c q = x.askCount i c q := by
  rw [askCount_eq, askCount_eq]
  exact L.picked_at (L.at_ i hi) (fun e he => by cases e <;> first | rfl | cases he) rfl

end

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Goal

open Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

variable {M : CodeModel} {p : String} {h : Hw} {x : Execution} {c : Ctx}

/-- The executions of B the goal speaks of: one in which a started context has not ended goes on inside them to one
    where the context owes nothing, by at most a tick and a touch of its own. -/
theorem CodeModel.execsB_pays (hx : M.execsB p h x) (hc : (M.decl p).outside c = false) (hs : x.StartedThisStart c)
    (hn : x.NotEnded c) :
    ∃ y, M.execsB p h y ∧ x.AddsOwed y c ∧ y.Rests (M.code p) h c (TCtl.init (M.code p) c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  obtain ⟨y, h11, L, h12, h13⟩ := ExecutionOfFrom.pays h1 hc hs hn
  refine ⟨y, ⟨h11, L.durRegion.trans h2, by simp only [L.ev]; exact h3, fun hf i d m hr hq => ?_,
    by simp only [L.ev]; exact h5, by simp only [L.ev]; exact h6, by simp only [L.ev]; exact h7,
    by simp only [DeviceWord, L.ev]; exact h8, by simp only [L.ev]; exact h9, by simp only [L.ev]; exact h10⟩, h12, h13⟩
  have hr := L.ev.mp hr
  rw [L.recvCount (L.lt hr), L.askCount (L.lt hr)]
  exact h4 hf i d m hr hq

/-- The events of an execution are of finitely many contexts. -/
theorem fresh_ctx (hx : x.WellFormed) : ∃ c, ∀ i e, x.event i = some e → e.ctx ≠ c := by
  have : ∀ n, ∃ c, ∀ i e, i < n → x.event i = some e → e.ctx < c := by
    intro n
    induction n with
    | zero => exact ⟨0, fun i _ h => absurd h (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨c, h⟩ := ih
      cases hn : x.event n with
      | none =>
        refine ⟨c, fun i e h1 h2 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h3 | rfl
        · exact h i e h3 h2
        · cases hn.symm.trans h2
      | some d =>
        refine ⟨max c (d.ctx + 1), fun i e h1 h2 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h3 | rfl
        · exact Nat.lt_of_lt_of_le (h i e h3 h2) (Nat.le_max_left _ _)
        · cases hn.symm.trans h2
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  obtain ⟨c, h⟩ := this x.size
  exact ⟨c, fun i e h1 => Nat.ne_of_lt (h i e ((hx.domain i).mp (by rw [h1]; rfl)) h1)⟩

/-- **Where the outside shares a timing cell, every execution of B the goal speaks of goes on inside them with a change
    of it.** -/
theorem CodeModel.execsB_noisy (hx : M.execsB p h x) {cell : Nat} (ho : h.outsideTouches cell = true) (w : Nat) :
    ∃ y, M.execsB p h y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some (.noise cell w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  have hw := h1.2.2.1
  have hh : x.handoff = canonicalHandoff x.event := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := h1
    exact hh
  obtain ⟨c, hc⟩ := fresh_ctx hw
  have L := grow_later (c := c) (es := [.noise cell w]) hw hh fun e he => by cases List.mem_singleton.mp he; rfl
  refine ⟨_, ⟨ExecutionOfFrom.noisy h1 ho (fun i e he hi => absurd hi (hc i e he)) w, L.durRegion.trans h2,
    by simp only [L.ev]; exact h3, fun hf i d m hr hq => ?_,
    by simp only [L.ev]; exact h5, by simp only [L.ev]; exact h6, by simp only [L.ev]; exact h7,
    by simp only [DeviceWord, L.ev]; exact h8, by simp only [L.ev]; exact h9, by simp only [L.ev]; exact h10⟩,
    ⟨Nat.le_succ _, rfl, L.event, fun i j hi hj => ⟨L.po hi hj, ?_⟩⟩, rfl, ?_⟩
  · have hr := L.ev.mp hr
    rw [L.recvCount (L.lt hr), L.askCount (L.lt hr)]
    exact h4 hf i d m hr hq
  · rw [hh]
    exact L.canonical hi hj
  · show (if x.size < x.size then _ else [Ev.noise cell w][x.size - x.size]?) = _
    rw [if_neg (Nat.lt_irrefl _), Nat.sub_self]
    rfl

/-- **In every execution of B the goal speaks of, an outside party may go on inside them with a flush.** -/
theorem CodeModel.execsB_flushed (hx : M.execsB p h x) (hc : (M.decl p).outside c = true) :
    ∃ y, M.execsB p h y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some (.flushDev c 0 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  have hw := h1.2.2.1
  have hh : x.handoff = canonicalHandoff x.event := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := h1
    exact hh
  have L := grow_later (c := c) (es := [.flushDev c 0 0]) hw hh fun e he => by cases List.mem_singleton.mp he; rfl
  refine ⟨_, ⟨ExecutionOfFrom.flushed h1 hc, L.durRegion.trans h2,
    by simp only [L.ev]; exact h3, fun hf i d m hr hq => ?_,
    by simp only [L.ev]; exact h5, by simp only [L.ev]; exact h6, by simp only [L.ev]; exact h7,
    by simp only [DeviceWord, L.ev]; exact h8, by simp only [L.ev]; exact h9, by simp only [L.ev]; exact h10⟩,
    ⟨Nat.le_succ _, rfl, L.event, fun i j hi hj => ⟨L.po hi hj, ?_⟩⟩, rfl, ?_⟩
  · have hr := L.ev.mp hr
    rw [L.recvCount (L.lt hr), L.askCount (L.lt hr)]
    exact h4 hf i d m hr hq
  · rw [hh]
    exact L.canonical hi hj
  · show (if x.size < x.size then _ else [Ev.flushDev c 0 0][x.size - x.size]?) = _
    rw [if_neg (Nat.lt_irrefl _), Nat.sub_self]
    rfl

/-- The same for the executions from any admissible start. -/
theorem CodeModel.execsBFrom_pays {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} (hx : M.execsBFrom p h t0 img ua0 x)
    (hc : (M.decl p).outside c = false) (hs : x.StartedThisStart c) (hn : x.NotEnded c) :
    ∃ y, M.execsBFrom p h t0 img ua0 y ∧ x.AddsOwed y c ∧ y.Rests (M.code p) h c (t0 c) := by
  obtain ⟨h1, h2, h0, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  obtain ⟨y, h11, L, h12, h13⟩ := ExecutionOfFrom.pays h1 hc hs hn
  refine ⟨y, ⟨h11, L.durRegion.trans h2, h0, by simp only [L.ev]; exact h3, fun hf i d m hr hq => ?_,
    by simp only [L.ev]; exact h5, by simp only [L.ev]; exact h6, by simp only [L.ev]; exact h7,
    by simp only [DeviceWord, L.ev]; exact h8, by simp only [L.ev]; exact h9, by simp only [L.ev]; exact h10⟩, h12, h13⟩
  have hr := L.ev.mp hr
  rw [L.recvCount (L.lt hr), L.askCount (L.lt hr)]
  exact h4 hf i d m hr hq

end Gabbro.Core.Goal
