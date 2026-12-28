module

public import Core.Trusted.Proofs.Memory.Litmus.ForbidB
public import Core.Trusted.Proofs.Memory.Order.Parts
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega

/-
  Executions of machine B built from a list of accesses, for the outcomes it allows: accesses of whole words, before
  them at most the creation of a device cell. Such an execution is one of the memory of B (`Memory`) when every read
  names an earlier write or the start word that no write in between, by happens-before, has replaced, and the
  sequentially consistent reads and the read-modify-writes take the last write of the list.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

/-- What machine B asks of memory: a well-formed execution with the runtime of the language, faithful reads and
    multi-copy atomic sequentially consistent accesses, whoever is an outside party. -/
@[expose] def Memory (x : Execution) : Prop :=
  x.WellFormed ∧ Runtime x ∧ FaithfulB x ∧ ∀ outside, x.MultiCopyAtomic outside

/-- The access of context `c` to the word `l`, a cell of its own, with its value and the write it reads. -/
@[expose] def acc (c : Ctx) (k : AccessKind) (l : Loc) (o : Order) (v : Nat) (rf : Option Nat) : Ev :=
  .access ⟨l, 0, true⟩ { ctx := c, kind := k, loc := l, order := o, value := v, rf := rf, width := 1, ty := 0 } none 0

/-- The creation of the device word `l`. -/
@[expose] def reg (c : Ctx) (l : Loc) : Ev := .alloc c l 1 0 0 0 .device 0 0 (rawLayout 1) 0

/-- The execution of a list of events from the start image `img` of the durable region `dur`. -/
@[expose] def run (es : List Ev) (dur : Option (Nat × Nat)) (img : Nat → Nat) : Execution :=
  Execution.ofList es (fun _ => 0) dur img

/-- The word `l` at the start. -/
@[expose] def start (dur : Option (Nat × Nat)) (img : Nat → Nat) (l : Loc) : Nat := (run [] dur img).seedVal l

/-- The events of these executions. -/
@[expose] def Small (es : List Ev) : Prop :=
  ∀ (i : Nat) e, es[i]? = some e → (∃ c k l o v rf, e = acc c k l o v rf ∧ (k = .write → rf = none)) ∨
    (i = 0 ∧ ∃ c l, l < 2 ^ 64 ∧ e = reg c l)

/-- Event `u` writes the word `l`. -/
@[expose] def Writes (es : List Ev) (u l : Nat) : Prop :=
  ∃ c k o v rf, es[u]? = some (acc c k l o v rf) ∧ k.writes = true

/-- Event `u` sets the word `l`: a write, or its creation. -/
@[expose] def Sets (es : List Ev) (u l : Nat) : Prop := Writes es u l ∨ ∃ c, es[u]? = some (reg c l)

variable {es : List Ev} {dur : Option (Nat × Nat)} {img : Nat → Nat}

theorem Small.access (S : Small es) {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : es[i]? = some (.access h e a d)) :
    es[i]? = some (acc e.ctx e.kind e.loc e.order e.value e.rf) ∧ e.part = {} ∧ e.base = none ∧
      (e.kind = .write → e.rf = none) := by
  rcases S i _ hi with ⟨c, k, l, o, v, rf, h1, h2⟩ | ⟨-, c, l, -, h1⟩
  · cases h1
    exact ⟨hi, rfl, rfl, h2⟩
  · cases h1

/-- The same, said of the execution. -/
theorem Small.accessR (S : Small es) {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : (run es dur img).event i = some (.access h e a d)) :
    es[i]? = some (acc e.ctx e.kind e.loc e.order e.value e.rf) ∧ e.part = {} ∧ e.base = none ∧
      (e.kind = .write → e.rf = none) := S.access hi

/-- An event that is neither an access nor a creation. -/
@[expose] def other : Ev → Bool
  | .access .. | .alloc .. => false
  | _ => true

/-- No such event is in the list. -/
theorem Small.noR (S : Small es) {i : Nat} {e : Ev} (hi : (run es dur img).event i = some e)
    (h : other e = true) : False := by
  rcases S i _ hi with ⟨c, k, l, o, v, rf, rfl, -⟩ | ⟨-, c, l, -, rfl⟩ <;> cases h

theorem Small.writesAt (S : Small es) {u l : Nat} (h : (run es dur img).WritesAt u l) : Writes es u l := by
  rcases h with ⟨h, e, a, d, h1, h2, rfl⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · exact ⟨_, _, _, _, _, (S.accessR h1).1, h2⟩
  · exact (S.noR h1 rfl).elim
  · exact (S.noR h1 rfl).elim
  · exact (S.noR h1 rfl).elim

theorem Small.zeroes (S : Small es) {u l : Nat} (h : (run es dur img).Zeroes u l) : Sets es u l := by
  rcases h with ⟨_, b, _, _, _, _, _, _, _, _, _, h, h1, h2, -⟩ | ⟨_, _, h, -⟩
  · rcases S u _ h with ⟨_, _, _, _, _, _, h3, -⟩ | ⟨-, c, m, -, h3⟩
    · cases h3
    · cases h3
      cases (Nat.le_antisymm h1 (Nat.le_of_lt_succ h2) : b = l)
      exact .inr ⟨_, h⟩
  · exact (S.noR h rfl).elim

theorem Small.updates (S : Small es) {u l : Nat} (h : (run es dur img).Updates u l) : Sets es u l := by
  rcases h with h | h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩
  · exact .inl (S.writesAt h)
  · exact S.zeroes h
  all_goals exact (S.noR h rfl).elim

theorem Small.noCrash (S : Small es) : NoCrash (run es dur img) := fun _ h =>
  h.elim (fun h => S.noR h rfl) fun h => S.noR h rfl

theorem Small.created (S : Small es) {a b s g o l : Nat} {k : CellKind} {p : Nat}
    (h : (run es dur img).Created a b s g o l k p) : a = 0 ∧ s = 1 ∧ b < 2 ^ 64 := by
  rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · rcases S a _ h with ⟨_, _, _, _, _, _, h3, -⟩ | ⟨h0, c, m, hm, h3⟩
    · cases h3
    · cases h3
      exact ⟨h0, rfl, hm⟩
  · rcases S a _ h with ⟨_, _, _, _, _, _, h3, -⟩ | ⟨-, _, _, -, h3⟩ <;> cases h3

/-- What a read has to name. -/
@[expose] def Reads (es : List Ev) (dur : Option (Nat × Nat)) (img : Nat → Nat) (j : Nat) (k : AccessKind) (l v : Nat) :
    Option Nat → Prop
  | none => (k = .read → v = start dur img l) ∧ ∀ u, Sets es u l → ¬ Hb (run es dur img) u j
  | some w => w < j ∧ (∃ c k' o v' rf, es[w]? = some (acc c k' l o v' rf) ∧ k'.writes = true ∧ (k = .read → v = v')) ∧
      ∀ u, Sets es u l → Hb (run es dur img) w u → ¬ Hb (run es dur img) u j

theorem run_forward {i j : Nat} (h : Hb (run es dur img) i j) : i < j := hb_forward _ _ _ _ _ h

theorem Small.uncrashed (S : Small es) {a b : Nat} : ¬ (run es dur img).CrashBetween a b :=
  fun ⟨k, hk, _⟩ => S.noCrash k hk

/-- Every access of the list that reads names what it has to. -/
@[expose] def Named (es : List Ev) (dur : Option (Nat × Nat)) (img : Nat → Nat) : Prop :=
  ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → k ≠ .write → Reads es dur img j k l v rf

/-- The sequentially consistent reads and the read-modify-writes of the list take its last write. -/
@[expose] def Latest (es : List Ev) : Prop :=
  ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → k ≠ .write → o = .sc ∨ k = .rmw →
    ∀ u, Writes es u l → u < j → ∃ w, rf = some w ∧ u ≤ w

section named
variable (S : Small es)
include S

theorem Small.notWrite {j w d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run es dur img).event j = some (.access h e a d)) (hw : e.rf = some w) : e.kind ≠ .write := fun hk => by
  rw [(S.accessR hj).2.2.2 hk] at hw
  cases hw

theorem Small.last (hs : Latest es) {j u d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run es dur img).event j = some (.access h e a d)) (hk : e.kind ≠ .write) (ho : e.order = .sc ∨ e.kind = .rmw)
    (hu : (run es dur img).WritesAt u e.loc) (hl : u < j) : ∃ w, e.rf = some w ∧ u ≤ w :=
  hs _ _ _ _ _ _ _ (S.accessR hj).1 hk ho _ (S.writesAt hu) hl

theorem Small.reads (hr : Named es dur img) {j w d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run es dur img).event j = some (.access h e a d)) (hw : e.rf = some w) :
    Reads es dur img j e.kind e.loc e.value (some w) :=
  hw ▸ hr _ _ _ _ _ _ _ (S.accessR hj).1 (S.notWrite hj hw)

theorem Small.written (hr : Named es dur img) {j w d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run es dur img).event j = some (.access h e a d)) (hw : e.rf = some w) :
    w < j ∧ (run es dur img).WritesAt w e.loc ∧ (run es dur img).Meets w e.part := by
  obtain ⟨h1, ⟨c, k', o, v', rf, h2, h3, -⟩, -⟩ := S.reads hr hj hw
  exact ⟨h1, .inl ⟨_, _, _, _, h2, h3, rfl⟩, fun h' e' a' d' h4 => by rw [(S.accessR hj).2.1, (S.accessR h4).2.1]; rfl⟩

theorem Small.coherent (hr : Named es dur img) (j : Nat) (h : Handle) (e : Event) (a : Option Nat) (d w : Nat)
    (hj : (run es dur img).event j = some (.access h e a d)) (hw : e.rf = some w) :
    (run es dur img).Survives w e.loc j ∧ ∀ u, (run es dur img).Updates u e.loc → (run es dur img).Meets u e.part →
      Hb (run es dur img) w u → Hb (run es dur img) u j → ¬ (run es dur img).SurelySurvives u e.loc j :=
  ⟨fun k hk => (S.noCrash k hk).elim, fun u hu _ h2 h3 => ((S.reads hr hj hw).2.2 u (S.updates hu) h2 h3).elim⟩

theorem Small.seeded (hr : Named es dur img) {j d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run es dur img).event j = some (.access h e a d)) (hk : e.kind ≠ .write) (hn : e.rf = none) :
    Reads es dur img j e.kind e.loc e.value none := hn ▸ hr _ _ _ _ _ _ _ (S.accessR hj).1 hk

theorem Small.fresh (hr : Named es dur img) (j : Nat) (h : Handle) (e : Event) (a : Option Nat) (d : Nat)
    (hj : (run es dur img).event j = some (.access h e a d)) (hk : e.kind ≠ .write) (hn : e.rf = none) (u : Nat)
    (hu : (run es dur img).Updates u e.loc) (_ : (run es dur img).Meets u e.part) (h2 : Hb (run es dur img) u j) :
    ¬ (run es dur img).SurelySurvives u e.loc j := ((S.seeded hr hj hk hn).2 u (S.updates hu) h2).elim

theorem Small.partsInLine : (run es dur img).PartsInLine := partsInLine_whole fun _ _ _ _ _ hj =>
  ⟨(S.accessR hj).2.1, (S.accessR hj).2.2.1⟩

theorem Small.rmwOnce (hr : Named es dur img) (hs : Latest es) {i j d₁ d₂ : Nat} {h₁ h₂ : Handle} {e₁ e₂ : Event}
    {a₁ a₂ : Option Nat} (hi : (run es dur img).event i = some (.access h₁ e₁ a₁ d₁))
    (hj : (run es dur img).event j = some (.access h₂ e₂ a₂ d₂)) (k₁ : e₁.kind = .rmw) (k₂ : e₂.kind = .rmw)
    (hl : e₁.loc = e₂.loc) (hrf : e₁.rf = e₂.rf) : ¬ i < j := fun hlt => by
  obtain ⟨w, h1, h2⟩ := S.last hs hj (by rw [k₂]; nofun) (.inr k₂) (.inl ⟨_, _, _, _, hi, by rw [k₁]; rfl, hl⟩) hlt
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (S.written hr hi (hrf.trans h1)).1 h2)

/-- A sequentially consistent read that names its source takes the last write before it. -/
theorem Small.latest (hr : Named es dur img) (hs : Latest es) {j w v d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run es dur img).event j = some (.access h e a d)) (ho : e.order = .sc) (hk : e.kind ≠ .write)
    (hw : e.rf = some w) (hu : (run es dur img).WritesAt v e.loc) (hv : v < j) {P : Nat → Prop}
    (hc : P w → (run es dur img).WritesAt w e.loc → (run es dur img).Meets w e.part → v < w → w < j →
      (run es dur img).CrashBetween w j) : w = v ∨ ¬ P w ∧ ¬ Hb (run es dur img) w v := by
  obtain ⟨w', h1, h2⟩ := S.last hs hj hk (.inl ho) hu hv
  cases hw.symm.trans h1
  obtain ⟨h3, h4, h5⟩ := S.written hr hj hw
  rcases Nat.eq_or_lt_of_le h2 with h2 | h2
  · exact .inl h2.symm
  · exact .inr ⟨fun hP => S.uncrashed (hc hP h4 h5 h2 h3), fun h6 => Nat.lt_asymm h2 (run_forward h6)⟩

theorem Small.unseeded (hs : Latest es) {j v d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run es dur img).event j = some (.access h e a d)) (ho : e.order = .sc) (hk : e.kind ≠ .write)
    (hn : e.rf = none) (hu : (run es dur img).WritesAt v e.loc) (hv : v < j) : False := by
  obtain ⟨w', h1, -⟩ := S.last hs hj hk (.inl ho) hu hv
  cases hn.symm.trans h1

theorem Small.ordered (hr : Named es dur img) (hs : Latest es) (outside : Ctx → Bool) :
    (run es dur img).MultiCopyAtomic outside :=
  ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne, fun _ _ _ _ => run_forward,
    fun _ _ _ _ _ w _ hj ho hk hw hv => S.latest hr hs hj ho hk hw hv.2.1 hv.2.2.2.1 (hv.2.2.2.2.2 w),
    fun _ _ _ _ _ _ hj ho hk hn _ hv _ hl => (S.unseeded hs hj ho hk hn hv hl).elim⟩

theorem Small.readsFrom (hr : Named es dur img) (j : Nat) (h : Handle) (e : Event) (a : Option Nat) (d i : Nat)
    (hj : (run es dur img).event j = some (.access h e a d)) (hw : e.rf = some i) :
    ∃ h' e' a' d', (run es dur img).event i = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = e.loc ∧
      e'.part.meets e.part = true ∧ i < j ∧ ¬ Hb (run es dur img) j i ∧
        (e.kind = .read → e.value = e.part.keep e'.value) := by
  obtain ⟨h1, ⟨c, k', o, v', rf, h2, h3, h4⟩, -⟩ := S.reads hr hj hw
  exact ⟨_, _, _, _, h2, h3, rfl, by rw [(S.accessR hj).2.1]; rfl, h1, fun h => Nat.lt_asymm h1 (run_forward h),
    fun hk => by rw [(S.accessR hj).2.1, Bytes.keep_whole]; exact h4 hk⟩

theorem Small.runtime (hr : Named es dur img) (hs : Latest es) : Runtime (run es dur img) where
  disjoint := by
    refine ⟨fun a b s g o l k p h => ?_, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hne => ?_⟩
    · obtain ⟨-, rfl, h1⟩ := S.created h
      exact ⟨Nat.one_pos, h1⟩
    · exact (hne ((S.created h1).1.trans (S.created h2).1.symm)).elim
  freshGen := fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne h1 h2 =>
    hne ((S.created (.inl ⟨_, _, _, _, h1⟩)).1.trans (S.created (.inl ⟨_, _, _, _, h2⟩)).1.symm)
  readsFrom := fun j h e a d i hj hw => .inl (S.readsFrom hr j h e a d i hj hw)
  coherent := S.coherent hr
  lockExclusive := fun _ _ _ _ _ _ _ h => (S.noR h rfl).elim
  fresh := S.fresh hr
  crashTotal := fun k _ hk => (S.noCrash k hk).elim
  waitsOrdered := fun _ _ _ _ _ h => (S.noR h rfl).elim
  lockFifo := fun _ _ _ _ _ _ _ h => (S.noR h rfl).elim
  scOrder := ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne,
    fun _ _ _ _ => run_forward,
    fun _ _ _ _ _ w _ hj ho hk hw hv => S.latest hr hs hj ho hk hw hv.2.1 hv.2.2.2.1 (hv.2.2.2.2.2 w),
    fun _ _ _ _ _ _ hj ho hk hn _ hv _ hl => (S.unseeded hs hj ho hk hn hv hl).elim⟩
  rmwAtomic := fun _ _ _ _ _ _ _ _ _ _ hi hj k₁ k₂ hl _ hrf =>
    .inl (Nat.le_antisymm (Nat.le_of_not_lt (S.rmwOnce hr hs hj hi k₂ k₁ hl.symm hrf.symm))
      (Nat.le_of_not_lt (S.rmwOnce hr hs hi hj k₁ k₂ hl hrf)))
  joinEnded := fun _ _ _ h => (S.noR h rfl).elim
  waitBeforeAcquire := fun _ _ _ _ h => (S.noR h rfl).elim
  waitOnce := fun _ _ _ _ h => (S.noR h rfl).elim
  partsInLine := S.partsInLine
  leavesOne := fun k hk => (S.noCrash k hk).elim

end named

/-- **The execution of such a list is one of the memory of machine B.** -/
theorem memory_of (S : Small es)
    (hr : ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → k ≠ .write → Reads es dur img j k l v rf)
    (hs : ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → k ≠ .write → o = .sc ∨ k = .rmw →
      ∀ u, Writes es u l → u < j → ∃ w, rf = some w ∧ u ≤ w) : Memory (run es dur img) :=
  ⟨list_wellFormed es _, S.runtime hr hs, ⟨fun j h e a d hj hk hn => ⟨by
    rw [(S.accessR hj).2.1, Bytes.keep_whole]
    exact (S.seeded hr hj (by rw [hk]; nofun) hn).1 hk, S.fresh hr j h e a d hj (by rw [hk]; nofun) hn⟩,
    S.coherent hr, S.partsInLine⟩, S.ordered hr hs⟩

/-- None of these events hands anything over. -/
theorem Small.handoff (S : Small es) {i j : Nat} : ¬ (run es dur img).handoff i j := by
  rintro ⟨-, h⟩
  rcases h with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨-, h | h⟩ | ⟨_, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨h | h, -⟩ | ⟨_, _, _, h, -⟩ <;>
    exact S.noR (dur := dur) (img := img) h rfl

/-- The access `j` takes an order from the write `i` it reads. -/
@[expose] def Takes (es : List Ev) (i j : Nat) : Prop :=
  ∃ c k l o v rf c' k' o' v', i < j ∧ es[i]? = some (acc c k l o v rf) ∧ es[j]? = some (acc c' k' l o' v' (some i)) ∧
    k.writes = true ∧ ((o.releases = true ∧ o'.acquires = true ∧ ¬ DeviceAt (fun n => es[n]?) i ⟨l, 0, true⟩) ∨
      (o = .beforeDevice ∧ o' = .afterDevice))

/-- Only a read that names an earlier write takes an order from it: by the orders of both in normal memory, by the two
    device orders in a device word. -/
theorem Small.sw (S : Small es) {i j : Nat} (h : Sw (run es dur img) i j) : Takes es i j := by
  have no : ∀ {k : Nat} {e : Ev}, es[k]? = some e → other e = true → False := fun h =>
    S.noR (dur := dur) (img := img) h
  have key : ∀ {h1 e1 a1 d1 h2 e2 a2 d2}, es[i]? = some (.access h1 e1 a1 d1) → es[j]? = some (.access h2 e2 a2 d2) →
      e1.kind.writes = true → e2.rf = some i → e1.loc = e2.loc → i < j →
      ((e1.order.releases = true ∧ e2.order.acquires = true ∧ ¬ DeviceAt (fun n => es[n]?) i h1) ∨
        (e1.order = .beforeDevice ∧ e2.order = .afterDevice)) → Takes es i j := by
    intro h1 e1 a1 d1 h2 e2 a2 d2 hi hj hw hr hl hlt ho
    have hi' := (S.access hi).1
    have hj' := (S.access hj).1
    obtain rfl := (Ev.access.inj (Option.some.inj (hi.symm.trans hi'))).1
    rw [hr, ← hl] at hj'
    exact ⟨_, _, _, _, _, _, _, _, _, _, hlt, hi', hj', hw, ho⟩
  rcases h with ⟨_, e1, _, _, _, e2, _, _, hi, hj, hw, ho, ho', hr, hl, hlt, -, hd⟩ | h | ⟨_, _, _, _, _, h, -⟩ |
    ⟨_, _, _, h, -⟩ | ⟨-, ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩⟩ | ⟨_, _, _, _, _, _, _, -, h, -⟩ |
    ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, -, h⟩ |
    ⟨_, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | h
  · exact key hi hj hw hr hl hlt (.inl ⟨ho, ho', hd⟩)
  · exact (S.handoff h).elim
  iterate 11 exact (no h rfl).elim
  · obtain ⟨w, r, _, e1, _, _, _, e2, _, _, h1, h2, hw, hr, hl, -, hlt, -, ha, hb⟩ := h
    rcases ha with ⟨rfl, ha⟩ | ⟨-, ha⟩
    · rcases hb with ⟨rfl, hb⟩ | ⟨-, hb⟩
      · exact key h1 h2 hw hr hl hlt (.inr ⟨ha, hb⟩)
      · exact (no hb rfl).elim
    · exact (no ha rfl).elim

/-- Happens-before in such an execution lies in every transitive relation that has the program order and what reads
    take from writes by their orders. -/
theorem Small.hb (S : Small es) {P : Nat → Nat → Prop} (tr : ∀ i j k, P i j → P j k → P i k)
    (po : ∀ (i j : Nat) a b, i < j → es[i]? = some a → es[j]? = some b → a.ctx = b.ctx → P i j)
    (sw : ∀ i j, Takes es i j → P i j) {i j : Nat} (h : Hb (run es dur img) i j) : P i j := by
  induction h with
  | po h =>
    obtain ⟨hl, a, b, ha, hb, hc, -⟩ := h
    exact po _ _ a b hl ha hb hc
  | sw h => exact sw _ _ (S.sw h)
  | trans _ _ h1 h2 => exact tr _ _ _ h1 h2

/-- Where every access is atomic, such an execution has no race: all of them are of whole words. -/
theorem Small.raceFree (S : Small es)
    (ha : ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → o.atomic = true) : RaceFree (run es dur img)
      := by
  refine ⟨fun i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ h => ?_,
    fun _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ h => ?_⟩
  · rcases h with h | h | ⟨h, -⟩
    · rw [ha i _ _ _ _ _ _ (S.access hi).1] at h
      cases h
    · rw [ha j _ _ _ _ _ _ (S.access hj).1] at h
      cases h
    · exact (h ((S.access hi).2.1.trans (S.access hj).2.1.symm)).elim
  all_goals exact (S.noR (dur := dur) (img := img) h rfl).elim

end Gabbro.Core.Axiomatic.Litmus
