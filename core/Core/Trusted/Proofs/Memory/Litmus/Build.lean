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

/-- An event that is neither an access nor a creation is in none of them. -/
theorem Small.no (S : Small es) {i : Nat} {e : Ev} (hi : es[i]? = some e)
    (h1 : ∀ h v a d, e ≠ .access h v a d) (h2 : ∀ c b s g o l k p d y q, e ≠ .alloc c b s g o l k p d y q) : False := by
  rcases S i _ hi with ⟨c, k, l, o, v, rf, h, -⟩ | ⟨-, c, l, -, h⟩
  · exact h1 _ _ _ _ h
  · exact h2 _ _ _ _ _ _ _ _ _ _ _ h

theorem Small.writesAt (S : Small es) {u l : Nat} (h : (run es dur img).WritesAt u l) : Writes es u l := by
  rcases h with ⟨h, e, a, d, h1, h2, rfl⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · exact ⟨_, _, _, _, _, (S.access h1).1, h2⟩
  · exact (S.no h1 nofun nofun).elim
  · exact (S.no h1 nofun nofun).elim
  · exact (S.no h1 nofun nofun).elim

theorem Small.updates (S : Small es) {u l : Nat} (h : (run es dur img).Updates u l) : Sets es u l := by
  rcases h with h | (⟨_, b, _, _, _, _, _, _, _, _, _, h, h1, h2, -⟩ | ⟨_, _, h, -⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩
  · exact .inl (S.writesAt h)
  · rcases S u _ h with ⟨_, _, _, _, _, _, h3, -⟩ | ⟨-, c, m, -, h3⟩
    · cases h3
    · cases h3
      cases (Nat.le_antisymm h1 (Nat.le_of_lt_succ h2) : b = l)
      exact .inr ⟨_, h⟩
  all_goals exact (S.no h nofun nofun).elim

theorem Small.noCrash (S : Small es) : NoCrash (run es dur img) := fun _ h =>
  h.elim (fun h => S.no h nofun nofun) fun h => S.no h nofun nofun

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

/-- **The execution of such a list is one of the memory of machine B.** -/
theorem memory_of (S : Small es)
    (hr : ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → k ≠ .write → Reads es dur img j k l v rf)
    (hs : ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → k ≠ .write → o = .sc ∨ k = .rmw →
      ∀ u, Writes es u l → u < j → ∃ w, rf = some w ∧ u ≤ w) : Memory (run es dur img) := by
  have nc : NoCrash (run es dur img) := S.noCrash
  have fw : ∀ {i j}, Hb (run es dur img) i j → i < j := fun h => hb_forward _ _ _ _ _ h
  have cb : ∀ {a b}, ¬ (run es dur img).CrashBetween a b := fun ⟨k, hk, _⟩ => nc k hk
  have rd : ∀ {j h e a d}, (run es dur img).event j = some (.access h e a d) → e.kind ≠ .write →
      Reads es dur img j e.kind e.loc e.value e.rf := fun h hk => hr _ _ _ _ _ _ _ (S.access h).1 hk
  have nw : ∀ {j h e a d w}, (run es dur img).event j = some (.access h e a d) → e.rf = some w → e.kind ≠ .write :=
    fun h hw hk => by rw [(S.access h).2.2.2 hk] at hw; cases hw
  have pl : (run es dur img).PartsInLine := partsInLine_whole fun j h e a d hj =>
    ⟨(S.access hj).2.1, (S.access hj).2.2.1⟩
  have co : ∀ j h e a d w, (run es dur img).event j = some (.access h e a d) → e.rf = some w →
      (run es dur img).Survives w e.loc j ∧ ∀ u, (run es dur img).Updates u e.loc → (run es dur img).Meets u e.part →
        Hb (run es dur img) w u → Hb (run es dur img) u j → ¬ (run es dur img).SurelySurvives u e.loc j := by
    intro j h e a d w hj hw
    have h1 := rd hj (nw hj hw)
    rw [hw] at h1
    exact ⟨fun k hk => (nc k hk).elim, fun u hu _ h2 h3 => (h1.2.2 u (S.updates hu) h2 h3).elim⟩
  have fr : ∀ j h e a d, (run es dur img).event j = some (.access h e a d) → e.kind ≠ .write → e.rf = none →
      ∀ u, (run es dur img).Updates u e.loc → (run es dur img).Meets u e.part → Hb (run es dur img) u j →
        ¬ (run es dur img).SurelySurvives u e.loc j := by
    intro j h e a d hj hk hn u hu _ h2
    have h1 := rd hj hk
    rw [hn] at h1
    exact (h1.2 u (S.updates hu) h2).elim
  have la : ∀ {j h e a d u}, (run es dur img).event j = some (.access h e a d) → e.kind ≠ .write →
      e.order = .sc ∨ e.kind = .rmw → (run es dur img).WritesAt u e.loc → u < j → ∃ w, e.rf = some w ∧ u ≤ w :=
    fun h hk ho hu hl => hs _ _ _ _ _ _ _ (S.access h).1 hk ho _ (S.writesAt hu) hl
  have wr : ∀ {j h e a d w}, (run es dur img).event j = some (.access h e a d) → e.rf = some w →
      w < j ∧ (run es dur img).WritesAt w e.loc ∧ ∀ p, (run es dur img).Meets w p ∨ p ≠ {} := by
    intro j h e a d w hj hw
    have h1 := rd hj (nw hj hw)
    rw [hw] at h1
    obtain ⟨h1, ⟨c, k', o, v', rf, h2, h3, -⟩, -⟩ := h1
    refine ⟨h1, .inl ⟨_, _, _, _, h2, h3, rfl⟩, fun p => ?_⟩
    by_cases hp : p = {}
    · subst hp
      exact .inl fun h' e' a' d' h4 => by rw [(S.access h4).2.1]; rfl
    · exact .inr hp
  refine ⟨list_wellFormed es _, ?_, ⟨fun j h e a d hj hk hn => ⟨?_, fr j h e a d hj (by rw [hk]; nofun) hn⟩, co,
      pl⟩, ?_⟩
  · exact {
      disjoint := by
        refine ⟨fun a b s g o l k p h => ?_, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hne => ?_⟩
        · obtain ⟨-, rfl, h1⟩ := S.created h
          exact ⟨Nat.one_pos, h1⟩
        · exact (hne ((S.created h1).1.trans (S.created h2).1.symm)).elim
      freshGen := fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne h1 h2 =>
        hne ((S.created (.inl ⟨_, _, _, _, h1⟩)).1.trans (S.created (.inl ⟨_, _, _, _, h2⟩)).1.symm)
      readsFrom := by
        intro j h e a d i hj hw
        have h1 := rd hj (nw hj hw)
        rw [hw] at h1
        obtain ⟨h1, ⟨c, k', o, v', rf, h2, h3, h4⟩, -⟩ := h1
        exact .inl ⟨_, _, _, _, h2, h3, rfl, by rw [(S.access hj).2.1]; rfl, h1, fun h => Nat.lt_asymm h1 (fw h),
          fun hk => by rw [(S.access hj).2.1, Bytes.keep_whole]; exact h4 hk⟩
      coherent := co
      lockExclusive := fun _ _ _ _ _ _ _ h => (S.no h nofun nofun).elim
      fresh := fr
      crashTotal := fun k _ hk => (nc k hk).elim
      waitsOrdered := fun _ _ _ _ _ h => (S.no h nofun nofun).elim
      lockFifo := fun _ _ _ _ _ _ _ h => (S.no h nofun nofun).elim
      scOrder := by
        refine ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne, fun _ _ _ _ => fw,
          fun j h e a d w v hj ho hk hw hv => ?_, fun j h e a d v hj ho hk hn _ hv _ hl => ?_⟩
        · obtain ⟨w', h1, h2⟩ := la hj hk (.inl ho) hv.2.1 hv.2.2.2.1
          cases hw.symm.trans h1
          rcases Nat.eq_or_lt_of_le h2 with h2 | h2
          · exact .inl h2.symm
          · refine .inr ⟨fun h3 => cb (hv.2.2.2.2.2 w h3 (wr hj hw).2.1 ?_ h2 (wr hj hw).1), fun h3 =>
              Nat.lt_asymm h2 (fw h3)⟩
            exact ((wr hj hw).2.2 e.part).resolve_right fun h => h (S.access hj).2.1
        · obtain ⟨w', h1, -⟩ := la hj hk (.inl ho) hv hl
          rw [hn] at h1
          cases h1
      rmwAtomic := by
        intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi hj k₁ k₂ hl _ hrf
        have key : ∀ {i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂}, (run es dur img).event i = some (.access h₁ e₁ a₁ d₁) →
            (run es dur img).event j = some (.access h₂ e₂ a₂ d₂) → e₁.kind = .rmw → e₂.kind = .rmw → e₁.loc = e₂.loc →
              e₁.rf = e₂.rf → ¬ i < j := by
          intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi hj k₁ k₂ hl hrf hlt
          obtain ⟨w, h1, h2⟩ := la hj (by rw [k₂]; nofun) (.inr k₂) (.inl ⟨_, _, _, _, hi, by rw [k₁]; rfl, hl⟩) hlt
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (wr hi (hrf.trans h1)).1 h2)
        exact .inl (Nat.le_antisymm (Nat.le_of_not_lt (key hj hi k₂ k₁ hl.symm hrf.symm))
          (Nat.le_of_not_lt (key hi hj k₁ k₂ hl hrf)))
      joinEnded := fun _ _ _ h => (S.no h nofun nofun).elim
      waitBeforeAcquire := fun _ _ _ _ h => (S.no h nofun nofun).elim
      waitOnce := fun _ _ _ _ h => (S.no h nofun nofun).elim
      partsInLine := pl }
  · have h1 := rd hj (by rw [hk]; nofun)
    rw [hn] at h1
    rw [(S.access hj).2.1, Bytes.keep_whole]
    exact h1.1 hk
  · intro outside
    refine ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne, fun _ _ _ _ => fw,
      fun j h e a d w v hj ho hk hw hv => ?_, fun j h e a d v hj ho hk hn _ hv _ hl => ?_⟩
    · obtain ⟨w', h1, h2⟩ := la hj hk (.inl ho) hv.2.1 hv.2.2.2.1
      cases hw.symm.trans h1
      rcases Nat.eq_or_lt_of_le h2 with h2 | h2
      · exact .inl h2.symm
      · refine .inr ⟨fun h3 => cb (hv.2.2.2.2.2 w h3 (wr hj hw).2.1 ?_ h2 (wr hj hw).1), fun h3 =>
          Nat.lt_asymm h2 (fw h3)⟩
        exact ((wr hj hw).2.2 e.part).resolve_right fun h => h (S.access hj).2.1
    · obtain ⟨w', h1, -⟩ := la hj hk (.inl ho) hv hl
      rw [hn] at h1
      cases h1

/-- None of these events hands anything over. -/
theorem Small.handoff (S : Small es) {i j : Nat} : ¬ (run es dur img).handoff i j := by
  rintro ⟨-, h⟩
  rcases h with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨-, h | h⟩ | ⟨_, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨h | h, -⟩ | ⟨_, _, _, h, -⟩ <;>
    exact S.no h nofun nofun

/-- The access `j` takes an order from the write `i` it reads. -/
@[expose] def Takes (es : List Ev) (i j : Nat) : Prop :=
  ∃ c k l o v rf c' k' o' v', i < j ∧ es[i]? = some (acc c k l o v rf) ∧ es[j]? = some (acc c' k' l o' v' (some i)) ∧
    k.writes = true ∧ ((o.releases = true ∧ o'.acquires = true ∧ ¬ DeviceAt (fun n => es[n]?) i ⟨l, 0, true⟩) ∨
      (o = .beforeDevice ∧ o' = .afterDevice))

/-- Only a read that names an earlier write takes an order from it: by the orders of both in normal memory, by the two
    device orders in a device word. -/
theorem Small.sw (S : Small es) {i j : Nat} (h : Sw (run es dur img) i j) : Takes es i j := by
  have no : ∀ {k : Nat} {e : Ev}, es[k]? = some e → (∀ h v a d, e ≠ .access h v a d) →
      (∀ c b s g o l k p d y q, e ≠ .alloc c b s g o l k p d y q) → False := fun h => S.no h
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
  iterate 11 exact (no h nofun nofun).elim
  · obtain ⟨w, r, _, e1, _, _, _, e2, _, _, h1, h2, hw, hr, hl, -, hlt, -, ha, hb⟩ := h
    rcases ha with ⟨rfl, ha⟩ | ⟨-, ha⟩
    · rcases hb with ⟨rfl, hb⟩ | ⟨-, hb⟩
      · exact key h1 h2 hw hr hl hlt (.inr ⟨ha, hb⟩)
      · exact (no hb nofun nofun).elim
    · exact (no ha nofun nofun).elim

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
  all_goals exact (S.no h nofun nofun).elim

end Gabbro.Core.Axiomatic.Litmus
