module

public import Core.Trusted.Proofs.K3.M1.Ref.RefRows.Visible
public import Core.Trusted.Goal.StatementNonVacuous

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefRows

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The visible-row conjuncts for catalogue rows `24` to `27` are not vacuous for the test model
  `M1`: a text without any of the rows is refused, and on hardware without the row's field the
  attacker step of the row occurs over A, B and S and breaks the leg named with it — an
  undeclared write, a copy out and a physical observation break memory safety over A
  (`MemorySafe`), B (`Typed`) and S (`MemSafe`); a restore breaks cryptographic hygiene,
  because it rewinds the key and nonce bookkeeping (`CryptoHygienic`, `CryptoHygiene`).
-/

/-- The rows of the empty-header refuter `r277` are none, and it is refused by `M1`. -/
theorem r277_rows : rowsOfText r277 = [] := by
  show rowsOfText (printTextOf [] r277S) = []
  rw [rowsOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
  rfl

/-- A text without row `24` is refused: the empty-header refuter `r277` selects no row. -/
theorem visible_row24_refuted :
    ∃ p, ¬ M1.accepts p ∧ 24 ∉ rowsOfText p :=
  ⟨r277, by simp only [m1_premises_erfuellbar.2.2.1, Bool.false_eq_true, not_false_eq_true],
    by rw [r277_rows]; exact List.not_mem_nil⟩

/-- A text without row `25` is refused, by the same refuter. -/
theorem visible_row25_refuted :
    ∃ p, ¬ M1.accepts p ∧ 25 ∉ rowsOfText p :=
  ⟨r277, by simp only [m1_premises_erfuellbar.2.2.1, Bool.false_eq_true, not_false_eq_true],
    by rw [r277_rows]; exact List.not_mem_nil⟩

/-- A text without row `26` is refused, by the same refuter. -/
theorem visible_row26_refuted :
    ∃ p, ¬ M1.accepts p ∧ 26 ∉ rowsOfText p :=
  ⟨r277, by simp only [m1_premises_erfuellbar.2.2.1, Bool.false_eq_true, not_false_eq_true],
    by rw [r277_rows]; exact List.not_mem_nil⟩

/-- A text without row `27` is refused, by the same refuter. -/
theorem visible_row27_refuted :
    ∃ p, ¬ M1.accepts p ∧ 27 ∉ rowsOfText p :=
  ⟨r277, by simp only [m1_premises_erfuellbar.2.2.1, Bool.false_eq_true, not_false_eq_true],
    by rw [r277_rows]; exact List.not_mem_nil⟩

/-- One outside step of machine A from the start state is a run of length one. -/
theorem reaches_env {p : String} {h : Hw} {r : Step}
    (ho : OutsideStep (M1.decl p) h h.confined h.faults h.crashes (M1.init p).ref r) :
    ReachesBy (M1.step p h) (M1.init p) [some (.env r)]
      ⟨r.apply (M1.init p).ref, afterOutside (M1.code p) r (M1.init p).ctl, (M1.init p).uarch,
        (M1.init p).timeline⟩ :=
  ReachesBy.cons _ (CStep.env ho) (ReachesBy.refl _)

/-- Without row `24` an undeclared write occurs on A and breaks `MemorySafe`. -/
theorem row24_breaks_a :
    ∃ p h es u, h.noUndeclaredAccess = false ∧ ReachesBy (M1.step p h) (M1.init p) es u ∧
      ¬ MemorySafe (M1.start p) (emitted CEv.emit es) := by
  refine ⟨"", { hwZero with noUndeclaredAccess := false }, _, _, rfl, ?_, ?_⟩
  · exact reaches_env ⟨rfl, by positivity, by positivity⟩
  · intro hm
    exact hm 0 _ rfl

/-- Without row `25` a copy out occurs on A and breaks `MemorySafe`. -/
theorem row25_breaks_a :
    ∃ p h es u, h.residentPrivate = false ∧ ReachesBy (M1.step p h) (M1.init p) es u ∧
      ¬ MemorySafe (M1.start p) (emitted CEv.emit es) := by
  refine ⟨"", { hwZero with residentPrivate := false }, _, _, rfl, ?_, ?_⟩
  · exact reaches_env ⟨rfl, by positivity⟩
  · intro hm
    exact hm 0 _ rfl

/-- Without row `26` a physical observation occurs on A and breaks `MemorySafe`. -/
theorem row26_breaks_a :
    ∃ p h es u, h.noPhysicalObservation = false ∧ ReachesBy (M1.step p h) (M1.init p) es u ∧
      ¬ MemorySafe (M1.start p) (emitted CEv.emit es) := by
  refine ⟨"", { hwZero with noPhysicalObservation := false }, _, _, rfl, ?_, ?_⟩
  · exact reaches_env ⟨rfl, by positivity⟩
  · intro hm
    exact hm 0 _ rfl

/-- Without row `27` a restore occurs on A and breaks `CryptoHygienic`. -/
theorem row27_breaks_a :
    ∃ p h es u, h.noRestore = false ∧ ReachesBy (M1.step p h) (M1.init p) es u ∧
      ¬ CryptoHygienic (M1.start p) (emitted CEv.emit es) := by
  refine ⟨"", { hwZero with noRestore := false }, _, _, rfl, ?_, ?_⟩
  · exact reaches_env rfl
  · intro hm
    exact hm.1 0 _ rfl

/-- The single event `e` of the execution `Execution.ofList [e] dom0 dur` at index `0` is `e`,
    and there is no other event. -/
theorem ofList_singleton_event {e : Ev} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} :
    ∀ i, (Execution.ofList [e] dom0 dur).event i = if i = 0 then some e else none := by
  intro i
  cases i <;> rfl


/-- The singleton execution above has, at every index, no event other than its one event. -/
theorem singleton_event_ne {e y : Ev} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)}
    (h : e ≠ y) (i : Nat) :
    (Execution.ofList [e] dom0 dur).event i ≠ some y := by
  intro hi
  rw [ofList_singleton_event] at hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact h hi
  · simp only [hi0, ↓reduceIte] at hi
    cases hi

/-- A one-event execution whose only event is a hardware event of none of the program forms is
    an execution of machine B: no access, allocation, lock or join event occurs, so every
    runtime clause is vacuous, and the event is in no context's program order. -/
theorem executionOf_singleton {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {e : Ev}
    (hofHw : e.ofHw = true) (hcrash : e ≠ .crash) (hfault : ∀ l v, e ≠ .fault l v)
    (hundR : ∀ l v, e ≠ .undRead l v) (hundW : ∀ l v, e ≠ .undWrite l v)
    (hundS : ∀ c pc r v h npc, e ≠ .undSet c pc r v h npc)
    (hcopy : ∀ l v, e ≠ .copyOut l v) (hphys : ∀ l v, e ≠ .physObs l v)
    (hrestore : e ≠ .restore)
    (halloc : ∀ c b s g o l k p d ly shp, e ≠ .alloc c b s g o l k p d ly shp)
    (haccess : ∀ h ev a d, e ≠ .access h ev a d)
    (hpre : ∀ c c' hs, e ≠ .preempt c c' hs)
    (hlacq : ∀ c l r, e ≠ .lockAcquire c l r)
    (hlwait : ∀ c l, e ≠ .lockWait c l)
    (hjoin : ∀ c c', e ≠ .join c c') :
    ExecutionOf code hw outside device dom0 (Execution.ofList [e] dom0 dur) := by
  have hev : ∀ i y, (Execution.ofList [e] dom0 dur).event i = some y → i = 0 ∧ y = e := by
    intro i y hi
    rw [ofList_singleton_event] at hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Option.some.injEq] at hi
      exact ⟨rfl, hi⟩
    · simp only [hi0, ↓reduceIte] at hi
      cases hi
  have hno : ∀ i, (Execution.ofList [e] dom0 dur).event i ≠ some .crash := by
    intro i hi
    exact hcrash (hev i _ hi).2.symm
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [ofList_singleton_event]
      cases i with
      | zero => exact ⟨fun _ => Nat.zero_lt_one, fun _ => rfl⟩
      | succ n => exact ⟨fun h => by cases h, fun h => by have h' : n + 1 < 1 := h; omega⟩
    · intro i j e1 e2 hpo hi hj
      obtain ⟨_, a, b, hai, hbj, hctx, _, _⟩ := hpo
      rw [show a = e1 from Option.some.inj (hai.trans hi.symm),
        show b = e2 from Option.some.inj (hbj.trans hj.symm)]
      exact hctx
    · intro i hpo
      exact Nat.lt_irrefl i hpo.1
    · intro i j k hai hbwj
      obtain ⟨hij, a, b, hai', hbj', hab, haH, _⟩ := hai
      obtain ⟨hjk, _, c, hbj'', hck', hbc, _, hcH⟩ := hbwj
      have hbb : b = _ := Option.some.inj (hbj'.trans hbj''.symm)
      subst hbb
      exact ⟨Nat.lt_trans hij hjk, a, c, hai', hck', hab.trans hbc, haH, hcH⟩
    · intro i j e1 e2 hij hi hj
      exact (hij ((hev i _ hi).1.trans (hev j _ hj).1.symm)).elim
    · intro i j e1 e2 hpo hi hj
      obtain ⟨_, a, b, hai, hbj, _, haH, hbH⟩ := hpo
      rw [show a = e1 from Option.some.inj (hai.trans hi.symm),
        show b = e2 from Option.some.inj (hbj.trans hj.symm)]
      exact ⟨haH, hbH⟩
    · intro i j hh
      obtain ⟨_, hdisj⟩ := hh
      rcases hdisj with h | h | h | h | h | h | h | h | h
      · obtain ⟨c, c', l, rank, hi, hj, _⟩ := h
        exact Or.inl ⟨c, c', l, rank, hi, hj⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · obtain ⟨c, h, d, sz, a, shp, c2, b, s, g, o, l, k, p, du, ly, hi, _, _, shp2, hj, _, _⟩ := h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨⟨c, h, d, shp, hi⟩, ⟨c2, b, s, g, o, l, k, p, du, ly, shp2, hj⟩⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · intro k i hk _
      exact absurd hk (hno k)
    · intro k j hk _
      exact absurd hk (hno k)
    · intro i j h
      induction h with
      | po h => exact h.1
      | sw h =>
        rcases h with h | h | h | h | h | h | h | h | h
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ := h
          exact hij
        · exact h.1
        · obtain ⟨_, _, _, _, hij, _, _, _⟩ := h
          exact hij
        · obtain ⟨_, _, _, hij⟩ := h
          exact hij
        · exact h.1
        · obtain ⟨_, _, _, _, _, _, _, _, hij, _, _⟩ := h
          exact hij
        · obtain ⟨_, _, _, _, _, _, _, _, hij, _, _⟩ := h
          exact hij
        · obtain ⟨_, _, _, _, _, _, _, _, hij, _, _⟩ := h
          exact hij
        · obtain ⟨_, _, _, _, _, _, _, _, hij, _, _⟩ := h
          exact hij
      | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2
  · refine { disjoint := ?_, freshGen := ?_, readsFrom := ?_, coherent := ?_,
      lockExclusive := ?_, fresh := ?_, crashTotal := ?_, waitsOrdered := ?_,
      lockFifo := ?_, scOrder := ?_, joinEnded := ?_, waitBeforeAcquire := ?_,
      waitOnce := ?_ }
    · constructor
      · intro a b s g o l k p ha
        obtain ⟨c, d, ly, shp, hev'⟩ := ha
        exact absurd (hev a _ hev').2.symm (halloc c b s g o l k p d ly shp)
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha _ _ _ _ _
        obtain ⟨c, d, ly, shp, hev'⟩ := ha
        exact absurd (hev a _ hev').2.symm (halloc c b1 s1 g1 o1 l1 k1 p1 d ly shp)
    · intro a b c1 c2 base s1 s2 g o1 o2 l1 l2 k1 k2 p1 p2 d1 d2 y1 y2 q1 q2 _ ha _
      exact absurd (hev a _ ha).2.symm (halloc c1 base s1 g o1 l1 k1 p1 d1 y1 q1)
    · intro j h ev a d i hj _
      exact absurd (hev j _ hj).2.symm (haccess h ev a d)
    · intro j h ev a d w hj _
      exact absurd (hev j _ hj).2.symm (haccess h ev a d)
    · intro i j c c' l r r' hi _
      exact absurd (hev i _ hi).2.symm (hlacq c l r)
    · intro j h ev a d hj _
      exact absurd (hev j _ hj).2.symm (haccess h ev a d)
    · intro k i hk _
      exact absurd hk (hno k)
    · intro i j c c' l hi _
      exact absurd (hev i _ hi).2.symm (hlwait c l)
    · intro w1 w2 c1 c2 l r1 r2 _ _ _ _ hacc _
      exact absurd (hev w2 _ hacc).2.symm (hlacq c2 l r2)
    · refine ⟨fun i j => i < j, fun i => Nat.lt_irrefl i, fun i j k hij hjk => Nat.lt_trans hij hjk,
        ?_, ?_, ?_, ?_⟩
      · intro i j hi _
        exact absurd (hev i _ hi).2.symm (haccess _ _ _ _)
      · intro i j hi _
        exact absurd (hev i _ hi).2.symm (haccess _ _ _ _)
      · intro j h ev a d _ hj _
        exact absurd (hev j _ hj).2.symm (haccess h ev a d)
      · intro j h ev a d _ hj _
        exact absurd (hev j _ hj).2.symm (haccess h ev a d)
    · intro j c c' hj
      exact absurd (hev j _ hj).2.symm (hjoin c c')
    · intro a c l r ha
      exact absurd (hev a _ ha).2.symm (hlacq c l r)
    · intro w1 w2 c l _ hw
      exact absurd (hev w1 _ hw).2.symm (hlwait c l)
  · intro i l v hi
    exact absurd (hev i _ hi).2.symm (hfault l v)
  · intro i l v hi
    exact absurd (hev i _ hi).2.symm (hundR l v)
  · intro i l v hi
    exact absurd (hev i _ hi).2.symm (hundW l v)
  · intro i c pc r v h npc hi
    exact absurd (hev i _ hi).2.symm (hundS c pc r v h npc)
  · intro i l v hi
    exact absurd (hev i _ hi).2.symm (hcopy l v)
  · intro i l v hi
    exact absurd (hev i _ hi).2.symm (hphys l v)
  · intro i hi
    exact absurd (hev i _ hi).2.symm hrestore
  · intro c
    refine ⟨[], ⟨?_, ?_, List.Pairwise.nil⟩, ⟨?_, ?_⟩⟩
    · intro i ev hi hmem
      rcases hmem with ⟨_, hf⟩ | hcr
      · rw [(hev i _ hi).2, hofHw] at hf
        cases hf
      · have hce : e = .crash := by
          rw [← (hev i _ hi).2]
          exact hcr
        exact (hcrash hce).elim
    · intro p hp _
      cases hp
    · intro _
      refine ⟨Thread.done _, ?_, ?_, ?_⟩
      · intro _ p hp _
        cases hp
      · intro j c0 hs hj p hp _
        cases hp
      · intro j c0 hs hj
        exact absurd (hev j _ hj).2.symm (hpre c0 c hs)
    · intro _ p hp _
      cases hp

/-- On hardware without row `24`, the execution consisting of one undeclared write is an
    execution of B (its field clauses hold: the event needs `noUndeclaredAccess = false`) and
    breaks `Typed`. -/
theorem row24_breaks_b :
    ∃ p h x, h.noUndeclaredAccess = false ∧ M1.execsB p h x ∧ ¬ Typed x := by
  refine ⟨"", { hwZero with noUndeclaredAccess := false },
    Execution.ofList [.undWrite 0 0] (M1.initDom "") (durableOfText ""), rfl, ?_, ?_⟩
  · refine ⟨executionOf_singleton rfl (fun h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i h ev a d hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i l v hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c base size gen owner label kind purpose dur ly shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h a shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
  · intro ht
    exact ht.2.2.2.2.2.1 0 0 0 rfl

/-- On hardware without row `25`, one copy out is an execution of B and breaks `Typed`. -/
theorem row25_breaks_b :
    ∃ p h x, h.residentPrivate = false ∧ M1.execsB p h x ∧ ¬ Typed x := by
  refine ⟨"", { hwZero with residentPrivate := false },
    Execution.ofList [.copyOut 0 0] (M1.initDom "") (durableOfText ""), rfl, ?_, ?_⟩
  · refine ⟨executionOf_singleton rfl (fun h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i h ev a d hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i l v hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c base size gen owner label kind purpose dur ly shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h a shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
  · intro ht
    exact ht.2.2.2.2.2.2.2.1 0 0 0 rfl

/-- On hardware without row `26`, one physical observation is an execution of B and breaks
    `Typed`. -/
theorem row26_breaks_b :
    ∃ p h x, h.noPhysicalObservation = false ∧ M1.execsB p h x ∧ ¬ Typed x := by
  refine ⟨"", { hwZero with noPhysicalObservation := false },
    Execution.ofList [.physObs 0 0] (M1.initDom "") (durableOfText ""), rfl, ?_, ?_⟩
  · refine ⟨executionOf_singleton rfl (fun h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i h ev a d hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i l v hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c base size gen owner label kind purpose dur ly shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h a shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
  · intro ht
    exact ht.2.2.2.2.2.2.2.2.1 0 0 0 rfl

/-- On hardware without row `27`, one restore is an execution of B and breaks `CryptoHygiene`. -/
theorem row27_breaks_b :
    ∃ p h x, h.noRestore = false ∧ M1.execsB p h x ∧ ¬ CryptoHygiene x := by
  refine ⟨"", { hwZero with noRestore := false },
    Execution.ofList [.restore] (M1.initDom "") (durableOfText ""), rfl, ?_, ?_⟩
  · refine ⟨executionOf_singleton rfl (fun h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i h ev a d hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i l v hi
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c base size gen owner label kind purpose dur ly shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h a shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
    · intro i c d h shp hi _
      exact absurd hi (singleton_event_ne (fun h => by cases h) i)
  · intro ht
    obtain ⟨_, _, _, _, _, _, _, hr⟩ := ht
    exact hr 0 rfl

/-- One undeclared-write step of S from the start is a run, and `MemSafe` breaks. -/
theorem row24_breaks_s :
    ∃ p os hw tr, hw.noUndeclaredAccess = false ∧ S.Runs (M1.simage p) os hw tr ∧
      ¬ S.MemSafe tr (M1.simage p) := by
  refine ⟨"", S.genericOs, { S.shwZero with noUndeclaredAccess := false },
    [(S.SState.start S.genericOs, .undWrite 0 0 0)], rfl, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨_, SRun.cons (SStep.undWrite rfl (by omega)) (SRun.nil _)⟩
  · constructor
    · intro i s party a v hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
    · intro i s party a hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
  · intro hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _, _, _, _, _⟩ := hm
    exact h11 0 _ 0 0 0 rfl

/-- One copy-out step of S from the start is a run, and `MemSafe` breaks. -/
theorem row25_breaks_s :
    ∃ p os hw tr, hw.residentPrivate = false ∧ S.Runs (M1.simage p) os hw tr ∧
      ¬ S.MemSafe tr (M1.simage p) := by
  refine ⟨"", S.genericOs, { S.shwZero with residentPrivate := false },
    [(S.SState.start S.genericOs, .copyOut 0 0)], rfl, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨_, SRun.cons (SStep.copyOut rfl rfl) (SRun.nil _)⟩
  · constructor
    · intro i s party a v hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
    · intro i s party a hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
  · intro hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _⟩ := hm
    exact h15 0 _ 0 0 rfl

/-- One physical-observation step of S from the start is a run, and `MemSafe` breaks. -/
theorem row26_breaks_s :
    ∃ p os hw tr, hw.noPhysicalObservation = false ∧ S.Runs (M1.simage p) os hw tr ∧
      ¬ S.MemSafe tr (M1.simage p) := by
  refine ⟨"", S.genericOs, { S.shwZero with noPhysicalObservation := false },
    [(S.SState.start S.genericOs, .physObs 0 0)], rfl, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨_, SRun.cons (SStep.physObs rfl rfl) (SRun.nil _)⟩
  · constructor
    · intro i s party a v hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
    · intro i s party a hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
  · intro hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16⟩ := hm
    exact h16 0 _ 0 0 rfl

/-- One restore step of S from the start is a run, and `CryptoHygiene` breaks. -/
theorem row27_breaks_s :
    ∃ p os hw tr, hw.noRestore = false ∧ S.Runs (M1.simage p) os hw tr ∧
      ¬ S.CryptoHygiene tr (M1.simage p) := by
  refine ⟨"", S.genericOs, { S.shwZero with noRestore := false },
    [(S.SState.start S.genericOs, .restore)], rfl, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨_, SRun.cons (SStep.restore rfl) (SRun.nil _)⟩
  · constructor
    · intro i s party a v hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
    · intro i s party a hi
      cases i with
      | zero => cases hi
      | succ n => cases hi
  · intro hm
    obtain ⟨_, _, _, _, _, _, _, hr⟩ := hm
    exact hr 0 _ rfl

end Gabbro.Core.Goal.M1.RefRows
