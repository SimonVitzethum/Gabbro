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

/-- An execution of B that goes on with ticks and touches of a started context, following its code, is one of B. -/
theorem ExecutionOfFrom.later (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (L : Later x y) (hwf : y.WellFormed) (hh : y.handoff = canonicalHandoff y.event) (T : Tail x y c D)
    (hc : outside c = false) (hs : x.StartedThisStart c) (hn : x.NotEnded c) {evs : List (Nat × Ev)}
    (he : x.EventsOf c evs) (hi : Kept.Inside x c evs) (ht : Thread y code hw c (t0 c) (evs ++ D)) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, _⟩ := h
  refine ⟨L.img0.trans h1, L.ua0.trans h2, hwf, L.domain0.trans h4, L.runtime hwf h5, by simp only [L.ev]; exact h6,
    by simp only [L.ev]; exact h7, by simp only [L.ev]; exact h8, by simp only [L.ev]; exact h9,
    by simp only [L.ev]; exact h10, by simp only [L.ev]; exact h11, by simp only [L.ev]; exact h12,
    by simp only [L.ev]; exact h13, by simp only [L.ev]; exact h14, by simp only [L.ev]; exact h15,
    by simp only [L.ev]; exact h16, by simp only [L.ev]; exact h17, by simp only [L.ev]; exact h18,
    by simp only [L.ev]; exact h19, fun h => L.multiCopy h5.readsFrom (h20 h), by simp only [L.ev]; exact h21,
    by simp only [L.ev]; exact h22, fun i c d h => ?_, by simp only [L.ev]; exact h24,
    by simp only [L.ev, L.newest]; exact h25, fun i hd e v h => ?_, by simp only [L.ev]; exact h27, fun d => ?_, hh⟩
  · have h := L.ev.mp h
    rw [L.timelineBefore (Nat.le_of_lt (L.lt h))]
    exact h23 i c d h
  · have h := L.ev.mp h
    rw [L.pending, L.durRegion, L.upTo (Nat.le_of_lt (L.lt h)), L.updateValue, L.seedVal]
    exact h26 i hd e v h
  · by_cases hd : d = c
    · subst hd
      exact ⟨evs ++ D, L.own hwf T he, fun _ => ⟨ht, L.inside_own T hs hn he hi⟩,
        fun h => absurd (hc.symm.trans h) Bool.false_ne_true⟩
    · obtain ⟨evs', h30, h31, h32⟩ := h28 d
      refine ⟨evs', L.others T hd h30, fun h => ?_, fun h p hp => ?_⟩
      · have h33 := h31 h
        exact ⟨(h33.1.pays fun p hp => L.lt (h30.2.1 p hp).1).1 (L.carries h3), L.inside h30 h33.2⟩
      · have hp' := L.lt (h30.2.1 p hp).1
        simp only [L.ev, L.holds hp', L.staleBefore hp', L.endedBefore, L.liveAt hp', L.readValue, L.startedAt,
          L.heldList, L.createdLabelAt, L.cellsAt, L.durRegion, ne_eq]
        exact h32 h p hp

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
  have L := grow_later (c := c) hx hh fun e he => (hes e he).1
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
  · have h1 := T.new _ ((T.mem i e hi).mp he)
    have h2 := h1.2.1
    have h3 := h1.2.2
    dsimp only at h2 h3
    cases e <;> first | (cases h3; done) | skip
    · cases h2; exact Or.inl ⟨_, _, rfl⟩
    · cases h2; exact Or.inr ⟨_, _, rfl⟩
  · rw [List.append_assoc]
    have := hp (L.carries hx) _ (Thread.pay x.size j hr)
    rw [ho] at this
    exact this

theorem Later.recvCount (L : Later x y) {i q : Nat} (hi : i < x.size) : y.recvCount i c q = x.recvCount i c q := by
  rw [Execution.recvCount, Execution.recvCount]
  refine List.countP_congr fun k hk => ?_
  have hk := Nat.lt_trans (List.mem_range.mp hk) hi
  rw [L.event k hk]
  cases x.event k with
  | none => rfl
  | some e =>
      cases e <;> first
        | exact Iff.rfl
        | exact iff_of_eq (congrArg (fun b => (_ && !b) = true) (decide_eq_decide.mpr (L.crashB hk hi)))

theorem Later.askCount (L : Later x y) {i q : Nat} (hi : i < x.size) : y.askCount i c q = x.askCount i c q := by
  rw [Execution.askCount, Execution.askCount]
  refine List.countP_congr fun k hk => ?_
  have hk := Nat.lt_trans (List.mem_range.mp hk) hi
  rw [L.event k hk]
  cases x.event k with
  | none => rfl
  | some e =>
      cases e <;> first
        | exact Iff.rfl
        | exact iff_of_eq (congrArg (fun b => (_ && !b) = true) (decide_eq_decide.mpr (L.crashB hk hi)))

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
    by simp only [L.ev]; exact h8, by simp only [L.ev]; exact h9, by simp only [L.ev]; exact h10⟩, h12, h13⟩
  have hr := L.ev.mp hr
  rw [L.recvCount (L.lt hr), L.askCount (L.lt hr)]
  exact h4 hf i d m hr hq

/-- The same for the executions from any admissible start. -/
theorem CodeModel.execsBFrom_pays {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} (hx : M.execsBFrom p h t0 img ua0 x)
    (hc : (M.decl p).outside c = false) (hs : x.StartedThisStart c) (hn : x.NotEnded c) :
    ∃ y, M.execsBFrom p h t0 img ua0 y ∧ x.AddsOwed y c ∧ y.Rests (M.code p) h c (t0 c) := by
  obtain ⟨h1, h2, h0, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  obtain ⟨y, h11, L, h12, h13⟩ := ExecutionOfFrom.pays h1 hc hs hn
  refine ⟨y, ⟨h11, L.durRegion.trans h2, h0, by simp only [L.ev]; exact h3, fun hf i d m hr hq => ?_,
    by simp only [L.ev]; exact h5, by simp only [L.ev]; exact h6, by simp only [L.ev]; exact h7,
    by simp only [L.ev]; exact h8, by simp only [L.ev]; exact h9, by simp only [L.ev]; exact h10⟩, h12, h13⟩
  have hr := L.ev.mp hr
  rw [L.recvCount (L.lt hr), L.askCount (L.lt hr)]
  exact h4 hf i d m hr hq

end Gabbro.Core.Goal
