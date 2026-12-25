module

public import Core.Trusted.Proofs.Ref.RaceSteps
public import Core.Trusted.Proofs.Solo.Walk
public import Core.Trusted.Reading

/-
  A run of A beside an execution of B with several contexts: every step of the run belongs to an event of the execution
  (`Track`), in the order of the indices. The tick and the touch of an instruction belong to its event, or to its tick
  where it has none, wherever B puts them. Happens-before of the run is then happens-before of the execution
  (`Track.hb`), so what the race freedom of A orders is ordered in B.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- The event needs no step: it changes nothing but time, the timing cells, what a crash would leave of
    memory and the translations a device keeps, or it is an answer, which A gives only to a context that was started. -/
def Ev.idle : Ev → Bool
  | .tick .. | .touch .. | .spec .. | .noise .. | .flushDev .. | .recv .. | .writeBack .. | .clockJump .. => true
  | _ => false

/-- The events a context makes by plain accesses, an outside party by relaxed ones, by creating, freeing and passing
    on cells, by locks, starts, joins, points, sends, questions, answers and clauses, by its end, those of time, and a
    crash of the machine. -/
def Ev.Shared : Ev → Prop
  | .access _ e a _ => (e.order = .na ∨ e.order = .rlx) ∧ e.kind ≠ .rmw ∧ a = none ∧ e.part = {} ∧ e.base = none
  | .lockWait .. | .lockAcquire .. | .lockRelease .. | .spawn .. | .spawnFail .. | .join .. | .endCtx ..
  | .tick .. | .touch .. | .spec .. | .noise .. | .flushDev .. | .alloc .. | .allocFail .. | .free .. |
    .share .. => True
  | .grant _ _ _ a _ => a = none
  | .send _ _ _ r a => r = false ∧ a = none
  | .ask .. | .recv .. | .clause .. | .mark .. | .require .. | .writeBack .. | .clockJump .. | .crash => True
  | _ => False

/-- The step does what the event does, up to the value of an access, its source and its duration, and up to the label
    and the type a relaxed access of an outside party has. A handle an outside party grants away may be shared by the
    step: that takes less from the party, so it can do no less. -/
inductive Does : Step → Ev → Prop where
  | access {c : Ctx} {via : Cap} {ev ev' : Event} {au : Option Msg} {d d' : Nat} {a : Option Nat} :
      ev.ctx = c → ev'.ctx = c → ev'.kind = ev.kind → ev'.loc = ev.loc → ev'.order = ev.order →
      ev'.part = ev.part →
      (ev'.order = .na → ev'.label = ev.label ∧ ev'.ty = ev.ty ∧ ev'.width = ev.width ∧ ev'.exch = ev.exch) →
      Does (.access c via ev au d) (.access (toHandle via) ev' a d')
  | lockWait (c l : Nat) : Does (.lockWait c l) (.lockWait c l)
  | lockAcquire (c l r : Nat) : Does (.lockAcquire c l r) (.lockAcquire c l r)
  | lockRelease (c l : Nat) : Does (.lockRelease c l) (.lockRelease c l)
  | spawn (c c' d : Nat) : Does (.spawn c c' d) (.spawn c c' d)
  | spawnFail (c c' d : Nat) : Does (.spawnFail c c' d) (.spawnFail c c' d)
  | join (c c' : Nat) : Does (.join c c') (.join c c')
  | endCtx (c shp : Nat) : Does (.endCtx c shp) (.endCtx c shp)
  | alloc {c b m lb pu d d' g o : Nat} {k : Kind} {k' : CellKind} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
      {shp : Nat} : Does (.alloc c b m lb k pu d ly ex shp) (.alloc c b m g o lb k' pu d' ly shp)
  | allocFail {c m lb pu d d' o o' : Nat} {k : Kind} {k' : CellKind} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
      {shp : Nat} : Does (.allocFail c m lb k pu d ly ex o shp) (.allocFail c m lb k' pu d' ly ex o' shp)
  | free {c d d' shp : Nat} {via : Cap} : Does (.free c via d shp) (.free c (toHandle via) d' shp)
  | grant {c c' shp : Nat} {cap : Cap} {a : Option Msg} {a' : Option Nat} :
      Does (.grant c c' cap a shp) (.grant c c' (toHandle cap) a' shp)
  | share {c c' shp : Nat} {cap : Cap} : Does (.share c c' cap shp) (.share c c' (toHandle cap) shp)
  | lend {c c' shp : Nat} {cap : Cap} {a : Option Nat} :
      Does (.share c c' cap shp) (.grant c c' (toHandle cap) a shp)
  | send {c ch : Nat} {m : Msg} {r r' : Bool} {au : Option Msg} {a : Option Nat} :
      Does (.send c m ch r au) (.send c (toMessage m) ch r' a)
  | ask (c q : Nat) : Does (.ask c q) (.ask c q)
  | recv (c : Nat) (m : Msg) : Does (.recv c m) (.recv c (toMessage m))
  | clause (c : Nat) (b : Bool) : Does (.clause c b) (.clause c b)
  | mark (c p : Nat) : Does (.mark c p) (.mark c p)
  | require (c p : Nat) : Does (.require c p) (.require c p)

/-- The execution starts anew at event `k`: with its first event, or right after a crash. -/
def Execution.Base (x : Execution) (k : Nat) : Prop := k = 0 ∨ ∃ j, k = j + 1 ∧ x.event j = some .crash

/-- A crash lies between what came before and what comes after. -/
theorem Execution.Base.cut {x : Execution} {k n i : Nat} {e : Ev} (hB : x.Base k) (hw : x.WellFormed)
    (he : x.event n = some e) (hk : k ≤ n) (hi : i < k) : x.CrashBetween i n ∨ ∃ e, x.event i = some e ∧
        e.ofHw = true := by
  rcases hB with rfl | ⟨j, rfl, hj⟩
  · exact absurd hi (Nat.not_lt_zero _)
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact .inl ⟨j, .inl hj, hw.crashIn j i (.inl hj) h, hw.crashOut j n (.inl hj) ⟨e, he⟩ hk⟩
    · exact .inr ⟨_, hj, rfl⟩

/-- What came before the last start is ordered before what comes after. -/
theorem Execution.Base.across {x : Execution} {k : Nat} (hB : x.Base k) (hw : x.WellFormed) (a b : Nat) (ha : a < k)
    (hb : k ≤ b) (hs : b < x.size) : Hb x a b := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hw.domain b).mpr hs)
  rcases hB with rfl | ⟨j, rfl, hj⟩
  · exact absurd ha (Nat.not_lt_zero _)
  · have h1 := hw.crashOut j b (.inl hj) ⟨e, he⟩ hb
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | rfl
    · exact .trans (hw.crashIn j a (.inl hj) h) h1
    · exact h1

/-- The tick or the touch of an instruction. -/
def _root_.Gabbro.Core.Ref.Step.Paces : Step → Prop
  | .tick .. | .touch .. => True
  | _ => False

/-- The steps a tracked run is made of. -/
def _root_.Gabbro.Core.Ref.Step.tracked : Step → Bool
  | .access .. | .lockWait .. | .lockAcquire .. | .lockRelease .. | .spawn .. | .spawnFail .. | .join .. | .endCtx ..
  | .tick .. | .touch .. | .alloc .. | .allocFail .. | .free .. | .grant .. | .share .. | .send .. | .ask ..
  | .recv .. | .clause .. | .mark .. | .require .. => true
  | _ => false

theorem Does.ctx {st : Step} {e : Ev} (h : Does st e) : st.ctx = e.ctx ∧ st.ofHw = false ∧ e.ofHw = false := by
  cases h with
  | access h1 h2 => exact ⟨h2.symm, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem Does.tracked {st : Step} {e : Ev} (h : Does st e) : st.tracked = true := by cases h <;> rfl

theorem Step.paces_tracked {st : Step} (h : st.Paces) : st.tracked = true := by
  cases st <;> first | rfl | exact h.elim

/-- Every step of `run` belongs to the event of `x` from `k` on and before `n` that `ix` names for it: in order, in its
    context, and every event that is more than time has its step. -/
structure Track (x : Execution) (k n : Nat) (run : Run) (ix : List Nat) : Prop where
  length : ix.length = run.length
  mono : ix.Pairwise (· ≤ ·)
  above : ∀ a ∈ ix, k ≤ a
  below : ∀ a ∈ ix, a < n
  step : ∀ (i : Nat) (st : Step) (a : Nat), run[i]? = some st → ix[i]? = some a →
    ∃ e, x.event a = some e ∧ st.ctx = e.ctx ∧ st.ofHw = false ∧ e.ofHw = false ∧ (Does st e ∨ st.Paces)
  event : ∀ (a : Nat) (e : Ev), k ≤ a → a < n → x.event a = some e → e.idle = false → ∃ (i : Nat) (st : Step),
    run[i]? = some st ∧ ix[i]? = some a ∧ Does st e

variable {x : Execution} {k n : Nat} {run : Run} {ix : List Nat}

theorem Track.nil (x : Execution) (k : Nat) : Track x k k [] [] :=
  ⟨rfl, .nil, nofun, nofun, nofun, fun _ _ h h' => absurd h' (Nat.not_lt.mpr h)⟩

/-- An event that is only time needs no step. -/
theorem Track.skip (T : Track x k n run ix) {e : Ev} (he : x.event n = some e) (hi : e.idle = true) :
    Track x k (n + 1) run ix where
  length := T.length
  mono := T.mono
  above := T.above
  below a h := Nat.lt_succ_of_lt (T.below a h)
  step := T.step
  event a e' h0 h h1 h2 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
    · exact T.event a e' h0 h3 h1 h2
    · cases he.symm.trans h1
      rw [hi] at h2
      cases h2

/-- The steps that belong to the next event. -/
theorem Track.append (T : Track x k n run ix) (hk : k ≤ n) {e : Ev} (he : x.event n = some e) (hh : e.ofHw = false)
    {rs : List Step} (h1 : ∀ st ∈ rs, st.ctx = e.ctx ∧ st.ofHw = false ∧ (Does st e ∨ st.Paces))
    (h2 : e.idle = false → ∃ st ∈ rs, Does st e) :
    Track x k (n + 1) (run ++ rs) (ix ++ List.replicate rs.length n) where
  length := by rw [List.length_append, List.length_append, List.length_replicate, T.length]
  mono := List.pairwise_append.mpr ⟨T.mono, List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), fun a ha b hb => by
    rw [(List.mem_replicate.mp hb).2]
    exact Nat.le_of_lt (T.below a ha)⟩
  above a h := by
    rcases List.mem_append.mp h with h | h
    · exact T.above a h
    · rw [(List.mem_replicate.mp h).2]
      exact hk
  below a h := by
    rcases List.mem_append.mp h with h | h
    · exact Nat.lt_succ_of_lt (T.below a h)
    · rw [(List.mem_replicate.mp h).2]
      exact Nat.lt_succ_self n
  step i st a h3 h4 := by
    by_cases hi : i < run.length
    · rw [List.getElem?_append_left hi] at h3
      rw [List.getElem?_append_left (by rw [T.length]; exact hi)] at h4
      exact T.step i st a h3 h4
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h3
      rw [List.getElem?_append_right (by rw [T.length]; exact Nat.le_of_not_lt hi)] at h4
      have h5 := (List.mem_replicate.mp (List.mem_of_getElem? h4)).2
      subst h5
      obtain ⟨h6, h7, h8⟩ := h1 st (List.mem_of_getElem? h3)
      exact ⟨e, he, h6, h7, hh, h8⟩
  event a e' h0 h h3 h4 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h5 | rfl
    · obtain ⟨i, st, h6, h7, h8⟩ := T.event a e' h0 h5 h3 h4
      refine ⟨i, st, ?_, ?_, h8⟩
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h6).1, h6]
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h7).1, h7]
    · cases he.symm.trans h3
      obtain ⟨st, h6, h7⟩ := h2 h4
      obtain ⟨i, hi, h8⟩ := List.mem_iff_getElem.mp h6
      refine ⟨run.length + i, st, ?_, ?_, h7⟩
      · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, h8]
      · rw [List.getElem?_append_right (by rw [T.length]; exact Nat.le_add_right _ _), T.length,
          Nat.add_sub_cancel_left, List.getElem?_replicate, if_pos hi]

theorem Track.tracked (T : Track x k n run ix) {i : Nat} {st : Step} (h : run[i]? = some st) : st.tracked = true := by
  have h1 : i < ix.length := by
    rw [T.length]
    exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨_, _, _, _, _, h2 | h2⟩ := T.step i st _ h (List.getElem?_eq_getElem h1)
  · exact h2.tracked
  · exact Step.paces_tracked h2

/-- A later step belongs to no earlier event. -/
theorem Track.le (T : Track x k n run ix) {i j a b : Nat} (hi : ix[i]? = some a) (hj : ix[j]? = some b) (h : i < j) :
    a ≤ b := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact List.pairwise_iff_getElem.mp T.mono i j h1 h2 h

theorem Track.lt (T : Track x k n run ix) {i j a b : Nat} (hi : ix[i]? = some a) (hj : ix[j]? = some b) (h : a < b) :
    i < j := by
  rcases Nat.lt_trichotomy i j with h1 | rfl | h1
  · exact h1
  · cases hi.symm.trans hj
    exact absurd h (Nat.lt_irrefl _)
  · exact absurd (T.le hj hi h1) (Nat.not_le.mpr h)

/-- The event of a step that is more than the pace of an instruction. -/
theorem Track.does (T : Track x k n run ix) {i a : Nat} {st : Step} (h1 : run[i]? = some st) (h2 : ix[i]? = some a)
    (h3 : ¬ st.Paces) : ∃ e, x.event a = some e ∧ Does st e := by
  obtain ⟨e, h4, _, _, _, h5⟩ := T.step i st a h1 h2
  exact ⟨e, h4, h5.resolve_right h3⟩

/-- Every step has its event. -/
theorem Track.at (T : Track x k n run ix) {i : Nat} {st : Step} (h : run[i]? = some st) : ∃ a, ix[i]? = some a :=
  ⟨_, List.getElem?_eq_getElem (by rw [T.length]; exact (List.getElem?_eq_some_iff.mp h).1)⟩

end Gabbro.Core.Axiomatic
