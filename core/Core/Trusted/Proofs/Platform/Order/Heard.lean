module

public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Proofs.Platform.Order.Conserved
public import Core.Trusted.Proofs.Platform.S.Trace

/-
  No race is hidden by the order of arrivals. A thread that takes nothing in from the others (`Deaf`) has nothing of
  them before it, neither a step nor an arrival. So two threads that both take nothing in race wherever they touch the
  same bytes, one of them writing and not both atomic: a plain store against a plain access, and an atomic arrival
  against a plain access, whatever has drained in between.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Up to the step `n` the thread `k` takes nothing in from the others: it does no locked access and no atomic read,
    waits for no end, makes no system call, was not started in the run, and there is no restart and no stop by it. -/
structure STrace.Deaf (tr : STrace) (img : SImage) (k n : Nat) : Prop where
  access : ∀ j ≤ n, ∀ b, tr.access img j = some b → b.thread = k → b.atomic = true → b.writes = true ∧ b.locked = false
  join : ∀ j ≤ n, tr.thread j = some k → ∀ c, tr.op img j ≠ some (.join c)
  call : ∀ j ≤ n, ∀ s n' args r ps, tr[j]? ≠ some (s, SEv.call k n' args r ps)
  born : ∀ j ≤ n, ¬ tr.starts j k
  whole : ∀ j ≤ n, ∀ s, tr[j]? ≠ some (s, SEv.crash) ∧ tr[j]? ≠ some (s, SEv.crashWarm)
  stop : ∀ j ≤ n, ∀ s t, tr[j]? ≠ some (s, SEv.stopNow t k)

/-- The thread whose step the step at `i` is, or whose buffered store it brings to memory. -/
def STrace.actor (tr : STrace) (i : Nat) : Option Nat := (tr.thread i).or (tr.arrives i)

variable {tr : STrace} {img : SImage} {i j k n : Nat}

theorem actor_thread (h : tr.thread i = some k) : tr.actor i = some k := by rw [STrace.actor, h]; rfl

theorem actor_drain {s : SState} {p : Pending} (h : tr[i]? = some (s, .drain k p)) : tr.actor i = some k := by
  rw [STrace.actor, thread_drain h, arrives_drain h]
  rfl

/-- A step of a thread, or an arrival from its buffer. -/
theorem actor_some (h : tr.actor i = some k) : tr.thread i = some k ∨ ∃ s p, tr[i]? = some (s, .drain k p) := by
  rw [STrace.actor] at h
  cases h1 : tr.thread i with
  | some k' => rw [h1] at h; exact .inl h
  | none => rw [h1] at h; exact .inr (arrives_some h)

theorem access_thread {b : SAccess} (h : tr.access img i = some b) : tr.thread i = some b.thread := by
  rw [STrace.access] at h
  rw [STrace.thread]
  split at h
  · rename_i s k rip h1
    rw [h1]
    obtain ⟨t, _, h2⟩ := Option.bind_eq_some_iff.mp h
    split at h2 <;> cases h2 <;> rfl
  · cases h

/-- What happens before a step of a thread that takes nothing in, or before the arrival of a store of it, is its own. -/
theorem STrace.Deaf.heard (hd : tr.Deaf img k n) (h : SHb tr img i j) :
    j ≤ n → tr.actor j = some k → tr.actor i = some k := by
  induction h with
  | po _ h1 h2 _ =>
    intro _ h3
    rw [actor_thread h2] at h3
    exact actor_thread (h1.trans h3)
  | trans _ h1 ih1 ih2 => exact fun h2 h3 => ih1 (Nat.le_trans (Nat.le_of_lt h1.lt) h2) (ih2 h2 h3)
  | @sync i j h =>
    intro hn ha
    have hin : i ≤ n := Nat.le_trans (Nat.le_of_lt h.1) hn
    have hthr : tr.thread j ≠ none → tr.thread j = some k := fun h1 => (actor_some ha).elim id fun ⟨_, _, h2⟩ =>
      absurd (thread_drain h2) h1
    have own : ∀ {b}, tr.access img j = some b → b.thread = k := fun h1 => by
      have h2 := access_thread h1
      exact Option.some.inj (h2.symm.trans (hthr (by rw [h2]; exact nofun)))
    obtain ⟨_, h1 | ⟨_, _, b, _, _, _, h1, h2, h3, _⟩ | ⟨_, b, _, _, h1, h2, _, h3⟩ | ⟨_, k', _, h1, h2⟩ |
      ⟨_, t, _, _, _, _, h1, h2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, kk, _, ⟨_, h1, _⟩, _⟩ | ⟨_, h1⟩ |
      ⟨_, h1⟩ | ⟨_, _, _, _, _, _, _, k', _, _, _, _, _, _, _, h1, _⟩⟩ := h
    · obtain ⟨k', _, _, _, _, _, _, h1, _, _, _, _, _, _, ⟨_, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _⟩⟩ := h1
      · rw [actor_drain h2] at ha
        cases ha
        exact actor_thread (by rw [STrace.thread, h1]; rfl)
      · have h3 : tr.thread j = some k' := by rw [STrace.thread, h2]; rfl
        rw [actor_thread h3] at ha
        cases ha
        exact absurd h2 (hd.call j hn _ _ _ _ _)
    · have h4 := hd.access j hn b h1 (own h1) h2
      rw [h4.1, h4.2] at h3
      exact h3.elim nofun nofun
    · have h4 := hd.access j hn b h1 (own h1) h2
      rw [h4.1, h4.2] at h3
      exact h3.elim nofun fun h3 => absurd h3.1 nofun
    · rcases h2 with ⟨_, _, h2⟩ | ⟨_, h2, _⟩
      · exact (actor_drain h1).trans ((actor_drain h2).symm.trans ha)
      · exact (actor_drain h1).trans ((actor_thread h2).symm.trans ha)
    · rw [actor_thread h2] at ha
      cases ha
      exact absurd h1 (hd.born i hin)
    · refine absurd h1 (hd.join j hn (hthr fun h2 => ?_) _)
      rw [STrace.op] at h1
      rw [STrace.thread] at h2
      split at h1 <;> rename_i h3 <;> first | (rw [h3] at h2; cases h2) | cases h1
    · have h3 : tr.thread j = some kk := by rw [STrace.thread, h1]; rfl
      rw [actor_thread h3] at ha
      cases ha
      exact absurd h1 (hd.stop j hn _ _)
    · exact absurd h1 (not_or.mpr (hd.whole j hn _))
    · exact absurd h1 (not_or.mpr (hd.whole i hin _))
    · have h3 : tr.thread j = some k' := by rw [STrace.thread, h1]; rfl
      rw [actor_thread h3] at ha
      cases ha
      exact absurd h1 (hd.call j hn _ _ _ _ _)

/-- An access of a thread is a step of it or an arrival from its buffer. -/
theorem touch_actor {x : STouch} (h : x ∈ tr.touches img i) (ho : x.outside = false) : tr.actor i = some x.who := by
  rw [STrace.touches] at h
  split at h
  · rename_i k _ _ _ _ h1
    have h2 : tr.thread i = some k := by rw [STrace.thread, h1]; rfl
    rw [actor_thread h2]
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl
  · rename_i h1
    rw [List.mem_singleton.mp h, actor_drain h1]
  · rw [List.mem_singleton.mp h] at ho
    cases ho
  · rw [List.mem_singleton.mp h] at ho
    cases ho
  · obtain ⟨b, h1, rfl⟩ := List.mem_map.mp h
    exact actor_thread (access_thread (Option.mem_toList.mp h1))

/-- Two threads that take nothing in race: accesses of the same bytes, one writing and not both atomic, whether they are
    instructions or arrivals and whatever the buffers held in between. -/
theorem STrace.Deaf.races {x y : STouch} {b : Nat} (hx : x ∈ tr.touches img i) (hy : y ∈ tr.touches img j) (hi : i ≤ n)
    (hj : j ≤ n)
    (h1 : tr.Deaf img x.who n) (h2 : tr.Deaf img y.who n) (h3 : x.outside = false) (h4 : y.outside = false)
    (h5 : x.who ≠ y.who) (h6 : x.addr ≤ b ∧ b < x.addr + x.len) (h7 : y.addr ≤ b ∧ b < y.addr + y.len)
    (h8 : x.writes = true ∨ y.writes = true) (h9 : x.atomic = false ∨ y.atomic = false) :
    ¬ RaceFree tr img := fun hr => by
  have hxa := touch_actor hx h3
  have hya := touch_actor hy h4
  rcases hr i j x y b hx hy (fun h => h5 (congrArg Prod.fst h)) h6 h7 h8 (fun h => by
    rcases h9 with h9 | h9
    · rw [h9] at h; cases h.1
    · rw [h9] at h; cases h.2.1) with h | h
  · exact h5 (Option.some.inj (hxa.symm.trans (h2.heard h hj hya)))
  · exact h5 (Option.some.inj (hya.symm.trans (h1.heard h hi hxa)).symm)

/-- Where the order without the clause leaves two accesses open that are both no arrival, the race stays, whatever
    synchronises elsewhere in the run. -/
theorem BareHb.races {x y : STouch} {b : Nat} (hw : tr.Cold) (hi : tr.arrives i = none) (hj : tr.arrives j = none)
    (hx : x ∈ tr.touches img i) (hy : y ∈ tr.touches img j) (h5 : (x.who, x.outside) ≠ (y.who, y.outside))
    (h6 : x.addr ≤ b ∧ b < x.addr + x.len) (h7 : y.addr ≤ b ∧ b < y.addr + y.len)
    (h8 : x.writes = true ∨ y.writes = true) (h9 : ¬ (x.atomic = true ∧ y.atomic = true ∧
      (x.outside = true ∨ y.outside = true ∨ (x.addr = y.addr ∧ x.len = y.len))))
    (h1 : ¬ BareHb tr img i j) (h2 : ¬ BareHb tr img j i) : ¬ RaceFree tr img := fun hr =>
  (hr i j x y b hx hy h5 h6 h7 h8 h9).elim (fun h => h1 ((SHb.conserved hw hi hj).mp h)) fun h =>
    h2 ((SHb.conserved hw hj hi).mp h)

/-- A plain store of thread `0`, its arrival, and then a plain load of the same word by thread `1`. -/
def crossed : STrace :=
  let s : SState := { witWrapState 0 with threads := fun _ => some witWrapThread }
  [(s, .exec 0 3), (s, .drain 0 ⟨8192, bytesOf 0⟩), (s, .exec 1 4)]

theorem crossed_deaf (k : Nat) : crossed.Deaf witWrapImg k 2 := by
  have step : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → ∀ j ≤ 2, P j := fun h0 h1 h2 j hj => by
    match j with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | j + 3 => exact absurd hj (by omega)
  refine ⟨step ?_ ?_ ?_, step ?_ ?_ ?_, step ?_ ?_ ?_, step ?_ ?_ ?_, step ?_ ?_ ?_, step ?_ ?_ ?_⟩
  · exact fun b h _ h1 => by cases h; cases h1
  · exact fun b h _ _ => by cases h
  · exact fun b h _ h1 => by cases h; cases h1
  · exact fun _ c h => by cases h
  · exact fun _ c h => by cases h
  · exact fun _ c h => by cases h
  · exact fun _ _ _ _ _ h => by cases h
  · exact fun _ _ _ _ _ h => by cases h
  · exact fun _ _ _ _ _ h => by cases h
  · exact fun ⟨_, _, _, _, _, _, h, _⟩ => by cases h
  · exact fun ⟨_, _, _, _, _, _, h, _⟩ => by cases h
  · exact fun ⟨_, _, _, _, _, _, h, _⟩ => by cases h
  · exact fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact fun _ _ h => by cases h
  · exact fun _ _ h => by cases h
  · exact fun _ _ h => by cases h

/-- The premises of `STrace.Deaf.races` hold together, with the arrival between the two accesses. -/
theorem races_erfuellbar : ¬ RaceFree crossed witWrapImg :=
  STrace.Deaf.races (i := 0) (j := 2) (n := 2) (x := ⟨0, false, 8192, 8, true, false⟩)
    (y := ⟨1, false, 8192, 8, false, false⟩) (List.mem_singleton_self _) (List.mem_singleton_self _) (Nat.zero_le 2)
    (Nat.le_refl 2) (crossed_deaf 0) (crossed_deaf 1) rfl rfl Nat.zero_ne_one
    ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩ ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩
    (.inl rfl) (.inl rfl)

end Gabbro.Core.S
