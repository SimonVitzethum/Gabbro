module

public import Core.Trusted.Proofs.Ideal.Later.Order

/-
  What a step reads from the words, the timing cells, the clock and the answers is the same in an execution and in one
  that goes on after it with ticks and touches.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

namespace Later

variable {x y : Execution} (L : Later x y)
include L

theorem below {i k : Nat} (hi : i ≤ x.size) (hk : k ∈ List.range i) : k < x.size :=
  Nat.lt_of_lt_of_le (List.mem_range.mp hk) hi

theorem upTo {i : Nat} (hi : i ≤ x.size) : y.upTo i = x.upTo i :=
  filterMap_agree fun k hk => L.event k (L.below hi hk)

theorem uarchAt {i : Nat} (hi : i ≤ x.size) (cell : Nat) : y.uarchAt i cell = x.uarchAt i cell := by
  rw [Execution.uarchAt, Execution.uarchAt, L.ua0]
  exact foldl_agree (fun a k hk => by rw [L.event k (L.below hi hk)]) _

theorem timelineBefore {i : Nat} (hi : i ≤ x.size) : y.timelineBefore i = x.timelineBefore i :=
  filterMap_agree fun k hk => by rw [L.event k (L.below hi hk)]

theorem elapsedWith {i : Nat} (hi : i ≤ x.size) {f g : Nat → Nat} (dm : Nat)
    (hf : ∀ k, k < i → f k = g k) : y.elapsedWith f dm i = x.elapsedWith g dm i := by
  rw [Execution.elapsedWith, Execution.elapsedWith]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [L.event k (L.below hi hk), hf k (List.mem_range.mp hk)]

theorem bypassAt {i : Nat} (hi : i ≤ x.size) : y.bypassAt i = x.bypassAt i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hi' : i < x.size := hi
      rw [Execution.bypassAt, Execution.bypassAt, ih (Nat.le_of_lt hi'), Execution.bypassStep, Execution.bypassStep,
        L.event i hi', L.durRegion, L.upTo hi, L.upTo (Nat.le_of_lt hi'), L.identAlive]
      cases x.event i with
      | none => rfl
      | some e =>
          cases e with
          | drainDev l =>
              dsimp only
              have h1 : ((List.range i).reverse.find? fun u => match y.event u with
                  | some (.devWrite hh e) => e.kind.writes && decide (e.loc = l) &&
                      ((List.range i).all fun k => !(decide (u < k) &&
                        !Axiomatic.identAlive x.event l hh e u (k + 1)))
                  | _ => false) = ((List.range i).reverse.find? fun u => match x.event u with
                  | some (.devWrite hh e) => e.kind.writes && decide (e.loc = l) &&
                      ((List.range i).all fun k => !(decide (u < k) &&
                        !Axiomatic.identAlive x.event l hh e u (k + 1)))
                  | _ => false) := by
                congr 1
                funext u
                rcases L.cases u with h | ⟨h, e, h', he⟩
                · rw [h]
                · cases e <;> first | (cases he; done) | rw [h, h']
              congr 1
              funext u
              rcases L.cases u with h | ⟨h, e, h', he⟩
              · rw [h]
              · cases e <;> first | (cases he; done) | rw [h, h']
          | _ => rfl

theorem lt_updates {u l : Nat} (h : x.Updates u l) : u < x.size := by
  rcases h with h | h | h | h | ⟨_, h⟩
  · rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact L.lt h
  · rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact L.lt h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := h; exact L.lt h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := h; exact L.lt h
  · exact L.lt h

theorem lt_persists {p l : Nat} (h : x.Persists p l) : p < x.size := by
  rcases h with ⟨_, _, h, _⟩ | h <;> exact L.lt h

theorem mayPersist {u l k : Nat} (hu : u < x.size) (hk : k < x.size) : y.MayPersist u l k ↔ x.MayPersist u l k := by
  simp only [Execution.MayPersist, L.zeroes, L.freshAt, L.resetsAt, L.faults, L.persists, L.writesAt, L.ev,
    L.noCrashBetween hu hk]
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr ?_ (or_congr_right
    (or_congr_left ?_))))))
  · refine exists_congr fun p => and_congr_right fun hp => ?_
    have hp := L.lt_persists hp
    rw [L.hb hp hu, L.hb hp hk, L.noCrashBetween hu hp]
  · refine exists_congr fun p => and_congr_right fun hp => ?_
    have hp := L.lt_persists hp
    rw [L.hb hu hp, L.hb hp hk, L.noCrashBetween hu hp]

theorem mustPersist {u l k : Nat} (hu : u < x.size) (hk : k < x.size) : y.MustPersist u l k ↔ x.MustPersist u l k := by
  simp only [Execution.MustPersist, L.covers, L.ev]
  refine exists_congr fun p => exists_congr fun c => exists_congr fun h => and_congr_right fun hp => ?_
  have hp := L.lt hp
  rw [L.hb hu hp, L.hb hp hk, L.noCrashBetween hu hp]

theorem survives {u l j : Nat} (hu : u < x.size) (hj : j < x.size) : y.Survives u l j ↔ x.Survives u l j := by
  simp only [Execution.Survives, L.ev]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have hk := L.ltc hk
  rw [L.hb hu hk, L.hb hk hj, L.mayPersist hu hk]

theorem surely {u l j : Nat} (hu : u < x.size) (hj : j < x.size) :
    y.SurelySurvives u l j ↔ x.SurelySurvives u l j := by
  simp only [Execution.SurelySurvives, L.ev]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have hk := L.ltc hk
  rw [L.hb hu hk, L.hb hk hj, L.mustPersist hu hk]

theorem coherent {w l j : Nat} (hw : w < x.size) (hj : j < x.size) :
    (∀ u, x.Updates u l → Hb y w u → Hb y u j → ¬ y.SurelySurvives u l j) ↔
      ∀ u, x.Updates u l → Hb x w u → Hb x u j → ¬ x.SurelySurvives u l j := by
  refine forall_congr' fun u => imp_congr_right fun h => ?_
  have hu := L.lt_updates h
  rw [L.hb hw hu, L.hb hu hj, L.surely hu hj]

theorem unwritten {l j : Nat} (hj : j < x.size) :
    (∀ u, x.Updates u l → Hb y u j → ¬ y.SurelySurvives u l j) ↔
      ∀ u, x.Updates u l → Hb x u j → ¬ x.SurelySurvives u l j := by
  refine forall_congr' fun u => imp_congr_right fun h => ?_
  have hu := L.lt_updates h
  rw [L.hb hu hj, L.surely hu hj]

theorem readsAt {i l v : Nat} {rf : Option Nat} (hi : i < x.size) : ReadsAt y i l rf v ↔ ReadsAt x i l rf v := by
  cases rf with
  | none => rw [ReadsAt, ReadsAt, L.seedVal, L.updates, L.unwritten hi]
  | some w =>
      rw [ReadsAt, ReadsAt, L.updates, L.updateValue]
      refine and_congr_right fun h => ?_
      have hw := L.lt_updates h
      rw [L.hb hi hw, L.survives hw hi, L.coherent hw hi]

theorem authIdx {c : Ctx} {i : Nat} {t : TCtl} {a : Option Reg} {j : Option Nat} (hi : i < x.size) :
    AuthIdx y c i t a j ↔ AuthIdx x c i t a j := by
  cases a with
  | none => rfl
  | some q =>
      simp only [AuthIdx, L.ev]
      refine or_congr ?_ ?_
      · refine exists_congr fun k => exists_congr fun msg => and_congr_right fun _ => and_congr_right fun hk =>
          and_congr_right fun _ => ?_
        have hk := L.lt hk
        rw [L.hb hk hi, L.crashB hk hi]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        refine forall_congr' fun k' => forall_congr' fun msg' => imp_congr_right fun hk' => ?_
        have hk' := L.lt hk'
        rw [L.hb hk' hi, L.crashB hk' hi, L.hb hk' hk]
      · refine and_congr_right fun _ => ?_
        refine forall_congr' fun k' => forall_congr' fun msg' => imp_congr_right fun hk' => ?_
        have hk' := L.lt hk'
        rw [L.hb hk' hi, L.crashB hk' hi]

/-- Past the end of `x` the handles held and the label of the shape no longer change. -/
theorem still (n : Nat) (hn : x.size ≤ n) (c : Ctx) :
    x.heldList c n = x.heldList c x.size ∧ x.shapeAt n = x.shapeAt x.size := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ n hn ih =>
      constructor
      · rw [← ih.1, Execution.heldList, Execution.heldList, List.range_succ, List.filterMap_append, List.foldl_append,
          List.filterMap_cons, L.none n hn]
        rfl
      · rw [← ih.2, Execution.shapeAt, L.none n hn]

theorem heldAt {c : Ctx} {j j' : Nat} (h : At x y j j') :
    y.heldList c j' = x.heldList c j ∧ y.shapeAt j' = x.shapeAt j := by
  rw [L.heldList, L.shapeAt]
  by_cases hj : j < x.size
  · rw [h.same hj]; exact ⟨rfl, rfl⟩
  · have h1 := Nat.le_of_not_lt hj
    rw [(L.still j h1 c).1, (L.still j h1 c).2, (L.still j' (h.past h1) c).1, (L.still j' (h.past h1) c).2]
    exact ⟨rfl, rfl⟩

theorem silent {hf : Nat → Nat → Nat} {c : Ctx} {j j' : Nat} (h : At x y j j') {t t' : TCtl} {ins : Instr}
    (hs : Silent x hf c j t ins t') : Silent y hf c j' t ins t' := by
  have at_ : AtTick x c j → AtTick y c j' := fun h0 m h6 => by
    have h7 := L.ev.mp h6
    by_cases hj : j < x.size
    · exact h0 m (by rw [← h.same hj]; exact h7)
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (L.lt h7) (h.past (Nat.le_of_not_lt hj)))
  cases hs with
  | const r v => exact .const r v
  | arith o r a b => exact .arith o r a b
  | jump k => exact .jump k
  | branchTaken r k h1 => exact .branchTaken r k h1
  | branchNext r k h1 => exact .branchNext r k h1
  | hash r a b => exact .hash r a b
  | msgPresent r m => exact .msgPresent r m
  | msgPayload r m => exact .msgPayload r m
  | flushTiming => exact .flushTiming
  | pick k i h0 =>
      rw [← (L.heldAt (c := c) h).1, ← (L.heldAt (c := c) h).2]
      exact .pick k i (at_ h0)
  | take m q i msg h1 h2 h3 h4 h5 h0 =>
      have hi := L.lt h1
      refine .take m q i msg (L.old h1) h2 ((h.hb i hi).mpr h3) (fun h6 => h4 ((L.crashBetween hi h).mp h6))
        (fun k msg' h6 h7 h8 h9 => ?_) (at_ h0)
      have h6 := L.ev.mp h6
      have hk := L.lt h6
      rw [L.hb hk hi]
      exact h5 k msg' h6 h7 ((h.hb k hk).mp h8) fun h10 => h9 ((L.crashBetween hk h).mpr h10)
  | takeNone m q h1 h0 =>
      refine .takeNone m q (fun k msg h2 h3 h4 => ?_) (at_ h0)
      have h2 := L.ev.mp h2
      have hk := L.lt h2
      exact (L.crashBetween hk h).mpr (h1 k msg h2 h3 ((h.hb k hk).mp h4))

end Later

end Gabbro.Core.Axiomatic
