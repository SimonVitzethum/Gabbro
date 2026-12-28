module

public import Core.Trusted.Proofs.Memory.Litmus.Build

/-
  What a word holds after a crash on machine B. A context stores `1` and then `2`, the machine crashes, and the context
  loads the word twice. No store was made durable, so the crash may leave either, but one of them: loads that find the
  same are an execution of B (`revived_memory`), loads that find first the later and then the earlier store are none
  (`revived_refused`), and neither are loads of two bytes of the word that find different stores (`mixed_refused`).
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

/-- Two stores, a crash, and two loads, of which the first finds the later store and the second the store `w`. -/
@[expose] def revived (l : Loc) (w : Nat) : List Ev :=
  [acc 0 .write l .na 1 none, acc 0 .write l .na 2 none, .crash, acc 0 .read l .na 2 (some 1),
    acc 0 .read l .na (w + 1) (some w)]

variable {l : Loc} {w : Nat} {dur : Option (Nat × Nat)} {img : Nat → Nat}

theorem revived_at {i : Nat} {e : Ev} (h : (run (revived l w) dur img).event i = some e) :
    (i = 0 ∧ e = acc 0 .write l .na 1 none) ∨ (i = 1 ∧ e = acc 0 .write l .na 2 none) ∨ (i = 2 ∧ e = .crash) ∨
      (i = 3 ∧ e = acc 0 .read l .na 2 (some 1)) ∨ (i = 4 ∧ e = acc 0 .read l .na (w + 1) (some w)) := by
  match i, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)))
  | 4, h => exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)))
  | n + 5, h => cases h

/-- An event that is neither an access nor a crash. -/
@[expose] def apart : Ev → Bool
  | .access .. | .crash => false
  | _ => true

theorem revived_no {i : Nat} {e : Ev} (h : (run (revived l w) dur img).event i = some e) (ha : apart e = true) :
    False := by
  rcases revived_at h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases ha

theorem revived_crash {k : Nat} (h : (run (revived l w) dur img).event k = some .crash ∨
    (run (revived l w) dur img).event k = some .crashWarm) : k = 2 := by
  rcases h with h | h
  · rcases revived_at h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h | cases h
  · exact (revived_no h rfl).elim

/-- An access is one of the four, of the whole word, in plain order. -/
theorem revived_access {i d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hi : (run (revived l w) dur img).event i = some (.access h e a d)) : e.loc = l ∧ e.order = .na ∧ e.part = {} ∧
      e.base = none ∧ ((i < 2 ∧ e.kind = .write ∧ e.rf = none ∧ e.value = i + 1) ∨
        (i = 3 ∧ e.kind = .read ∧ e.rf = some 1 ∧ e.value = 2) ∨
        (i = 4 ∧ e.kind = .read ∧ e.rf = some w ∧ e.value = w + 1)) := by
  rcases revived_at hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inl ⟨Nat.succ_pos _, rfl, rfl, rfl⟩⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inl ⟨Nat.one_lt_two, rfl, rfl, rfl⟩⟩
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- Only the stores update a word. -/
theorem revived_updates {u m : Nat} (h : (run (revived l w) dur img).Updates u m) : u < 2 := by
  rcases h with h | h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩
  · rcases h with ⟨h, e, a, d, h1, h2, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
    · rcases (revived_access h1).2.2.2.2 with ⟨h3, -⟩ | ⟨_, h3, -⟩ | ⟨_, h3, -⟩
      · exact h3
      · rw [h3] at h2; cases h2
      · rw [h3] at h2; cases h2
    all_goals exact (revived_no h1 rfl).elim
  · rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> exact (revived_no h rfl).elim
  all_goals exact (revived_no h rfl).elim

theorem revived_forward {i j : Nat} (h : Hb (run (revived l w) dur img) i j) : i < j := run_forward h

/-- What a load names may be what the crash left. -/
theorem revived_survives {v j : Nat} (hw : v < 2) : (run (revived l w) dur img).Survives v l j := fun k hk _ _ => by
  cases revived_crash hk
  refine .inr (.inr (.inr (.inr (.inr (.inl ⟨?_, fun m hm h1 h2 => ?_⟩)))))
  · match v, hw with
    | 0, _ => exact .inl ⟨_, _, _, _, rfl, rfl, rfl⟩
    | 1, _ => exact .inl ⟨_, _, _, _, rfl, rfl, rfl⟩
  · cases revived_crash hm
    exact Nat.lt_irrefl _ (revived_forward h2)

/-- No store is certain to be what it left. -/
theorem revived_unsure {u j : Nat} (hu : u < 2) (hj : 2 < j) (hj' : j < 5) :
    ¬ (run (revived l w) dur img).SurelySurvives u l j := fun h => by
  have W : (run (revived l w) dur img).WellFormed := list_wellFormed _ _
  have hc : (run (revived l w) dur img).event 2 = some .crash := rfl
  obtain ⟨_, _, _, h1, -⟩ := h 2 (.inl hc) (W.crashIn _ _ (.inl hc) hu)
    (W.crashOut _ _ (.inl hc) (Option.isSome_iff_exists.mp ((W.domain j).mpr hj')) hj)
  exact revived_no h1 rfl

theorem revived_coherent (hw2 : w < 2) (j : Nat) (h : Handle) (e : Event) (a : Option Nat) (d v : Nat)
    (hj : (run (revived l w) dur img).event j = some (.access h e a d)) (hw : e.rf = some v) :
    (run (revived l w) dur img).Survives v e.loc j ∧ ∀ u, (run (revived l w) dur img).Updates u e.loc →
      (run (revived l w) dur img).Meets u e.part → Hb (run (revived l w) dur img) v u →
        Hb (run (revived l w) dur img) u j →
        ¬ (run (revived l w) dur img).SurelySurvives u e.loc j := by
  obtain ⟨h1, -, -, -, h2⟩ := revived_access hj
  rw [h1]
  rcases h2 with ⟨-, -, h3, -⟩ | ⟨rfl, -, h3, -⟩ | ⟨rfl, -, h3, -⟩
  · cases h3.symm.trans hw
  · cases h3.symm.trans hw
    exact ⟨revived_survives Nat.one_lt_two, fun u hu _ _ _ =>
      revived_unsure (revived_updates hu) (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))⟩
  · cases h3.symm.trans hw
    exact ⟨revived_survives hw2, fun u hu _ _ _ =>
      revived_unsure (revived_updates hu) (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (Nat.lt_succ_self _)⟩

theorem revived_named {j d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run (revived l w) dur img).event j = some (.access h e a d)) (hk : e.kind ≠ .write) : e.rf ≠ none := by
  rcases (revived_access hj).2.2.2.2 with ⟨-, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
  · exact (hk h3).elim
  · rw [h3]; nofun
  · rw [h3]; nofun

theorem revived_plain {j d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run (revived l w) dur img).event j = some (.access h e a d)) : e.order ≠ .sc ∧ e.kind ≠ .rmw := by
  obtain ⟨-, h1, -, -, h2⟩ := revived_access hj
  refine ⟨by rw [h1]; nofun, ?_⟩
  rcases h2 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> · rw [h2]; nofun

theorem revived_parts : (run (revived l w) dur img).PartsInLine := partsInLine_whole fun _ _ _ _ _ hj =>
  ⟨(revived_access hj).2.2.1, (revived_access hj).2.2.2.1⟩

theorem revived_store {v : Nat} (h : v < 2) :
    (run (revived l w) dur img).event v = some (acc 0 .write l .na (v + 1) none) := by
  match v, h with
  | 0, _ => rfl
  | 1, _ => rfl

theorem revived_to {i : Nat} (h : i < 2) : Hb (run (revived l w) dur img) i 2 :=
  (list_wellFormed _ _).crashIn 2 i (.inl rfl) h

theorem revived_value {u v : Nat} (hu : u < 2) (h : (run (revived l w) dur img).UpdateValue u l v) : v = u + 1 := by
  have hs := revived_store (l := l) (w := w) (dur := dur) (img := img) hu
  have R {e : Ev} (h1 : (run (revived l w) dur img).event u = some e) (h2 : apart e = true) : False :=
    revived_no h1 h2
  rcases h with ⟨_, _, _, _, h1, rfl⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, h1⟩, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩, _⟩ | ⟨_, h1⟩ |
    ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · cases hs.symm.trans h1; rfl
  all_goals exact (R h1 rfl).elim

/-- The crash may leave the later store. -/
theorem revived_image : (run (revived l w) dur img).DurableImage 2
    (fun l' => if l' = l then 2 else (run (revived l w) dur img).seedVal l') true := by
  have sure {u l' : Nat} : ¬ (run (revived l w) dur img).MustPersist u l' 2 := fun ⟨_, _, _, h, _⟩ => revived_no h rfl
  intro l'
  by_cases h : l' = l
  · subst h
    refine .inl ⟨1, .inl (.inl ⟨_, _, _, _, rfl, rfl, rfl⟩), .inl ⟨_, _, _, _, rfl, (if_pos rfl).symm⟩,
      revived_to Nat.one_lt_two, ?_, fun _ _ _ _ h => sure h⟩
    exact revived_survives Nat.one_lt_two 2 (.inl rfl) (revived_to Nat.one_lt_two)
      ((list_wellFormed _ _).crashOut 2 3 (.inl rfl) ⟨_, rfl⟩ (Nat.lt_succ_self _))
  · exact .inr ⟨if_neg h, fun _ _ _ h => sure h⟩

theorem revived_runtime (hw : w < 2) (hl : (run (revived l w) dur img).LeavesOne) :
    Runtime (run (revived l w) dur img) where
  disjoint := by
    refine ⟨fun a b s g o l k p h => ?_, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩ <;>
      rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact (revived_no h rfl).elim
  freshGen := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (revived_no h rfl).elim
  readsFrom := fun j h e a d i hj hi => by
    obtain ⟨h1, -, h2, -, h3⟩ := revived_access hj
    rcases h3 with ⟨-, -, h3, -⟩ | ⟨rfl, -, h3, h4⟩ | ⟨rfl, -, h3, h4⟩
    · cases h3.symm.trans hi
    · cases h3.symm.trans hi
      exact .inl ⟨_, _, _, _, rfl, rfl, h1.symm, by rw [h2]; rfl, Nat.lt_of_sub_eq_succ rfl,
        fun h => Nat.lt_asymm (revived_forward h) (Nat.lt_of_sub_eq_succ rfl), fun _ => by
          rw [h2, Bytes.keep_whole, h4]⟩
    · cases h3.symm.trans hi
      have h5 : w < 4 := Nat.lt_trans hw (Nat.lt_of_sub_eq_succ rfl)
      exact .inl ⟨_, _, _, _, revived_store hw, rfl, h1.symm, by rw [h2]; rfl, h5,
        fun h => Nat.lt_asymm (revived_forward h) h5, fun _ => by rw [h2, Bytes.keep_whole, h4]⟩
  coherent := revived_coherent hw
  lockExclusive := fun _ _ _ _ _ _ _ h => (revived_no h rfl).elim
  fresh := fun _ _ _ _ _ hj hk hn => (revived_named hj hk hn).elim
  crashTotal := fun k i hk hi hne => by
    have W : (run (revived l w) dur img).WellFormed := list_wellFormed _ _
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact .inl (W.crashIn _ _ hk h)
    · exact .inr (W.crashOut _ _ hk (Option.isSome_iff_exists.mp ((W.domain i).mpr hi)) h)
  waitsOrdered := fun _ _ _ _ _ h => (revived_no h rfl).elim
  lockFifo := fun _ _ _ _ _ _ _ h => (revived_no h rfl).elim
  scOrder := ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne,
    fun _ _ _ _ => revived_forward, fun _ _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim,
    fun _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim⟩
  rmwAtomic := fun _ _ _ _ _ _ _ _ _ _ hi _ k₁ => ((revived_plain hi).2 k₁).elim
  joinEnded := fun _ _ _ h => (revived_no h rfl).elim
  waitBeforeAcquire := fun _ _ _ _ h => (revived_no h rfl).elim
  waitOnce := fun _ _ _ _ h => (revived_no h rfl).elim
  partsInLine := revived_parts
  leavesOne := hl

/-- Two loads that find the same find what the crash left. -/
theorem revived_leaves : (run (revived l 1) dur img).LeavesOne := fun k hk => by
  cases revived_crash hk
  refine ⟨_, revived_image, fun j e l' r p hj ht hkj hr => ?_⟩
  have W : (run (revived l 1) dur img).WellFormed := list_wellFormed _ _
  have h2 := W.hbForward _ _ hkj
  cases e with
  | access hd e a d =>
    obtain ⟨h3, -, h4, h5, h6⟩ := revived_access hj
    obtain ⟨rfl, ⟨rfl, rfl, h7⟩ | ⟨rfl, rfl, h7⟩⟩ := ht
    · have h8 : e.rf = some 1 := by
        rcases h6 with ⟨h6, -⟩ | ⟨-, -, h6, -⟩ | ⟨-, -, h6, -⟩
        · omega
        · exact h6
        · exact h6
      rw [h8, h4, h3]
      exact ⟨2, .inl ⟨_, _, _, _, rfl, rfl⟩, by rw [if_pos rfl]⟩
    · exact absurd h5 (h7 (.inr h4))
  | ctEq => exact (revived_no hj rfl).elim
  | crypto => exact (revived_no hj rfl).elim
  | _ => exact ht.elim

/-- **Machine B allows two loads after a crash that find the same store**, though none was made durable. -/
theorem revived_memory : Memory (run (revived l 1) dur img) :=
  ⟨list_wellFormed _ _, revived_runtime Nat.one_lt_two revived_leaves, ⟨fun _ _ _ _ _ hj hk hn =>
    (revived_named hj (by rw [hk]; nofun) hn).elim, revived_coherent Nat.one_lt_two, revived_parts⟩, fun _ =>
    ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne,
      fun _ _ _ _ => revived_forward, fun _ _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim,
      fun _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim⟩⟩

/-- **Machine B has no execution in which they find different stores.** -/
theorem revived_refused : ¬ Runtime (run (revived l 0) dur img) := fun R => by
  have W : (run (revived l 0) dur img).WellFormed := list_wellFormed _ _
  obtain ⟨left, -, h⟩ := R.leavesOne 2 (.inl rfl)
  obtain ⟨v, h1, h2⟩ := h 3 _ l (some 1) {} rfl ⟨rfl, .inl ⟨rfl, rfl, nofun⟩⟩
    (W.crashOut 2 3 (.inl rfl) ⟨_, rfl⟩ (Nat.lt_succ_self _)) fun w hw => by cases hw; exact revived_to Nat.one_lt_two
  obtain ⟨v', h3, h4⟩ := h 4 _ l (some 0) {} rfl ⟨rfl, .inl ⟨rfl, rfl, nofun⟩⟩
    (W.crashOut 2 4 (.inl rfl) ⟨_, rfl⟩ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))) fun w hw => by
      cases hw; exact revived_to Nat.two_pos
  rw [Bytes.keep_whole, Bytes.keep_whole] at h2 h4
  have e1 := revived_value Nat.one_lt_two h1
  have e2 := revived_value Nat.two_pos h3
  omega

/-- An execution without a crash leaves nothing to agree on. -/
theorem leavesOne_of_no_crash {x : Execution}
    (h : ∀ k, x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) : x.LeavesOne :=
  fun k hk => (hk.elim (h k).1 (h k).2).elim

/-- The load of the byte `n` of the word `l`. -/
@[expose] def loadByte (l : Loc) (n v : Nat) (rf : Option Nat) : Ev :=
  let e : Event := { ctx := 0, kind := .read, loc := l, order := .na, value := v, rf := rf, width := 1, ty := 0 }
  .access ⟨l, 0, true⟩ { e with part := ⟨n, 1⟩ } none 0

/-- Stores of `a` and of `b`, a crash, and the loads of the two low bytes: the first finds the later store, the second the
earlier one. -/
@[expose] def mixed (l : Loc) (a b : Nat) : List Ev :=
  [acc 0 .write l .na a none, acc 0 .write l .na b none, .crash, loadByte l 0 ((⟨0, 1⟩ : Bytes).keep b) (some 1),
    loadByte l 1 ((⟨1, 1⟩ : Bytes).keep a) (some 0)]

theorem stored {x : Execution} {u l v n : Nat} (h : x.event u = some (acc 0 .write l .na n none))
    (hv : x.UpdateValue u l v) : v = n := by
  rcases hv with ⟨_, _, _, _, h1, rfl⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, h1⟩, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩, _⟩ | ⟨_, h1⟩ |
    ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ <;> cases h.symm.trans h1
  rfl

/-- **Nor do loads of two bytes find different stores**: the crash leaves the word of one store or the start word, and
where `a` and `b` differ in both bytes and the start word has not that of `b`, none of them has both. -/
theorem mixed_refused {a b : Nat} (h0 : (⟨0, 1⟩ : Bytes).keep b ≠ (⟨0, 1⟩ : Bytes).keep a)
    (h1 : (⟨1, 1⟩ : Bytes).keep a ≠ (⟨1, 1⟩ : Bytes).keep b)
    (hs : (⟨0, 1⟩ : Bytes).keep b ≠ (⟨0, 1⟩ : Bytes).keep (start dur img l)) :
    ¬ Runtime (run (mixed l a b) dur img) := fun R => by
  have W : (run (mixed l a b) dur img).WellFormed := list_wellFormed _ _
  have put {i : Nat} (h : i < 2) : Hb (run (mixed l a b) dur img) i 2 := W.crashIn 2 i (.inl rfl) h
  obtain ⟨left, hi, h⟩ := R.leavesOne 2 (.inl rfl)
  obtain ⟨v, h2, h3⟩ := h 3 _ l (some 1) ⟨0, 1⟩ rfl ⟨rfl, .inl ⟨rfl, rfl, nofun⟩⟩
    (W.crashOut 2 3 (.inl rfl) ⟨_, rfl⟩ (Nat.lt_succ_self _)) fun w hw => by cases hw; exact put Nat.one_lt_two
  obtain ⟨v', h4, h5⟩ := h 4 _ l (some 0) ⟨1, 1⟩ rfl ⟨rfl, .inl ⟨rfl, rfl, nofun⟩⟩
    (W.crashOut 2 4 (.inl rfl) ⟨_, rfl⟩ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))) fun w hw => by
      cases hw; exact put Nat.two_pos
  rw [stored rfl h2] at h3
  rw [stored rfl h4] at h5
  rcases hi l with ⟨u, -, h6, h7, -⟩ | ⟨h6, -⟩
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (W.hbForward _ _ h7)) with rfl | h8
    · exact h1 (h5.trans (congrArg _ (stored rfl h6)))
    · cases Nat.lt_one_iff.mp h8
      exact h0 (h3.trans (congrArg _ (stored rfl h6)))
  · exact hs (h3.trans (congrArg _ h6))

/-- Every update an event names as a source of what it reads is one it takes from memory; an operation of a key names
one only for a nonce it has (`Emits.crypto`). -/
theorem takes_of_readsFrom {e : Ev} {w : Nat} (h : e.ReadsFrom w)
    (hn : ∀ c k p a d nf, e ≠ .crypto c k none p a d nf) : ∃ l p, e.Takes l (some w) p := by
  cases e with
  | access _ e _ _ =>
    rcases h with h | h
    · exact ⟨_, _, rfl, .inl ⟨h.symm, rfl, nofun⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨h.symm, rfl, nofun⟩⟩
  | ctEq =>
    rcases h with h | h
    · exact ⟨_, _, rfl, .inl ⟨rfl, h.symm⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨rfl, h.symm⟩⟩
  | crypto c k n p a d nf =>
    cases n with
    | none => exact (hn _ _ _ _ _ _ rfl).elim
    | some n => exact ⟨_, _, rfl, h.symm, n.2, rfl⟩
  | _ => exact h.elim

end Gabbro.Core.Axiomatic.Litmus
