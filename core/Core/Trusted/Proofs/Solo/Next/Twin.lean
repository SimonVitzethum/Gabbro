module
public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Runs.Flow.Same.Reads
public import Core.Trusted.Proofs.AB.Sim.Upto

/-
  Two executions of B that are the same below an index and hold no spawn, no domain switch and no creation of a cell
  with old contents (`Twin`): what an instruction reads at an event below the index is the same in both, and what an
  instruction without an event reads at any place of one it reads at some place of the other.
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- The event starts no context, moves none into another domain and creates no cell with old contents. -/
def Ev.Plain : Ev → Prop
  | .allocFresh .. | .spawn .. | .switchDomain .. => False
  | _ => True

/-- `x` and `y` are the same below `n`, and all their events are plain. -/
structure Twin (x y : Execution) (n : Nat) : Prop extends Kin x y n where
  px : ∀ k e, x.event k = some e → e.Plain
  py : ∀ k e, y.event k = some e → e.Plain

/-- Where every event is plain each context stays in the domain it starts in. -/
theorem domain_plain {x : Execution} (h : ∀ k e, x.event k = some e → e.Plain) {c : Ctx} {i d : Nat} :
    x.DomainAt c i d ↔ x.domain0 c = d := by
  constructor
  · rintro (⟨s, shp, _, h1, _⟩ | ⟨_, ⟨s, c0, h1, _⟩ | ⟨_, h1⟩⟩)
    · exact (h _ _ h1).elim
    · exact (h _ _ h1).elim
    · exact h1
  · intro h1
    exact Or.inr ⟨fun s d' shp _ h2 => (h _ _ h2).elim, Or.inr ⟨fun s c0 d' h2 => (h _ _ h2).elim, h1⟩⟩

theorem filterMap_none {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = none) → l.filterMap f = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a List.mem_cons_self]
    exact filterMap_none fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem domainDet_plain {x : Execution} (h : ∀ k e, x.event k = some e → e.Plain) (c : Ctx) (i : Nat) :
    x.domainAtDet c i = x.domain0 c := by
  unfold Execution.domainAtDet
  dsimp only
  rw [filterMap_none, filterMap_none]
  · rfl
  · intro s _
    split
    · rename_i h1; exact (h _ _ h1).elim
    · rfl
  · intro s _
    split
    · rename_i h1; exact (h _ _ h1).elim
    · rfl

theorem word_plain {x : Execution} (h : ∀ k e, x.event k = some e → e.Plain) (i l lb : Nat) :
    x.wordLabel i l lb = lb :=
  if_neg fun ⟨u, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩, _⟩ => (h u _ h1).elim

namespace Twin
variable {x y : Execution} {n : Nat}

theorem symm (T : Twin x y n) : Twin y x n := { T.toKin.symm with px := T.py, py := T.px }

variable (T : Twin x y n)
include T

theorem old {k : Nat} {e : Ev} (hk : k < n) (h : x.event k = some e) : y.event k = some e := (T.event k hk).trans h

theorem ltl {j k : Nat} (h : Hb x j k) (hk : k < n) : j < n := Nat.lt_trans (T.wx.hbForward _ _ h) hk

theorem crashBetween {a b : Nat} (hb : b < n) (h : x.CrashBetween a b) : y.CrashBetween a b := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have hk := T.ltl h3 hb
  exact ⟨k, T.crash hk h1, (T.hb _ _ hk).mpr h2, (T.hb _ _ hb).mpr h3⟩

theorem domainAt {c : Ctx} {i j d : Nat} (h : x.DomainAt c i d) : y.DomainAt c j d := by
  rw [domain_plain T.py, T.domain0]
  exact (domain_plain T.px).mp h

theorem domainDet (c : Ctx) (i j : Nat) : y.domainAtDet c i = x.domainAtDet c j := by
  rw [domainDet_plain T.py, domainDet_plain T.px, T.domain0]

theorem wordLabel (i l lb : Nat) : y.wordLabel i l lb = x.wordLabel i l lb := by
  rw [word_plain T.py, word_plain T.px]

theorem cellLabel {i : Nat} (hi : i < n) {h : Handle} {lb : Nat} (H : x.CellLabel i h lb) : y.CellLabel i h lb := by
  unfold Execution.CellLabel at H ⊢
  rw [T.cellsAt (Nat.le_of_lt hi)]
  rcases H with ⟨a, s, o, k, p, st, h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨a, s, o, k, p, st, h1, T.created (Nat.lt_trans h1 hi) h2, h3⟩
  · exact Or.inr ⟨fun a s o l k p st ⟨h3, h4, h5⟩ =>
      h1 a s o l k p st ⟨h3, T.symm.created (Nat.lt_trans h3 hi) h4, h5⟩, h2⟩

theorem authIdx {c : Ctx} {i : Nat} (hi : i < n) {t : TCtl} {a : Option Reg} {j : Option Nat}
    (h : AuthIdx x c i t a j) : AuthIdx y c i t a j := by
  cases a with
  | none => exact h
  | some q =>
    rcases h with ⟨k, msg, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩
    · have hk := T.ltl h4 hi
      refine Or.inl ⟨k, msg, h1, T.old hk h2, h3, (T.hb _ _ hi).mpr h4, fun h => h5 (T.symm.crashBetween hi h),
        fun k' msg' h7 h8 h9 h10 => ?_⟩
      have hk' := T.symm.ltl h9 hi
      exact (h6 k' msg' (T.symm.old hk' h7) h8 ((T.hb _ _ hi).mp h9) fun h => h10 (T.crashBetween hi h)).imp_right
        (T.hb _ _ hk).mpr
    · refine Or.inr ⟨h1, fun k' msg' h7 h8 h9 => ?_⟩
      have hk' := T.symm.ltl h9 hi
      exact T.crashBetween hi (h2 k' msg' (T.symm.old hk' h7) h8 ((T.hb _ _ hi).mp h9))

theorem readsAt {i l v : Nat} {rf : Option Nat} (hi : i < n) (h : ReadsAt x i l rf v) : ReadsAt y i l rf v := by
  have none_ : ∀ u, y.Updates u l → Hb y u i → (¬ x.SurelySurvives u l i) → ¬ y.SurelySurvives u l i :=
    fun u _ _ h h' => h (T.symm.surelyAt hi h')
  cases rf with
  | none =>
    refine ⟨h.1.trans (T.seedVal l).symm, fun u h1 h2 => none_ u h1 h2 ?_⟩
    have hu := T.symm.ltl h2 hi
    exact h.2 u (T.symm.updates hu h1) ((T.hb _ _ hi).mp h2)
  | some w =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hw := Nat.lt_trans h3 hi
    refine ⟨T.updates hw h1, T.updateValue hw h2, h3, fun h => Nat.lt_asymm h3 (T.wy.hbForward _ _ h),
      T.survivesAt hw hi h5, fun u h7 h8 h9 => none_ u h7 h9 ?_⟩
    have hu := T.symm.ltl h9 hi
    exact h6 u (T.symm.updates hu h7) ((T.hb _ _ hu).mp h8) ((T.hb _ _ hi).mp h9)

theorem openAsk {j c q : Nat} (hj : j ≤ n) : y.OpenAsk j c q ↔ x.OpenAsk j c q :=
  openAsk_congr (fun k hk => T.event k (Nat.lt_of_lt_of_le hk hj)) fun i k _ hk => T.hb i k (Nat.lt_of_lt_of_le hk hj)

/-- An instruction without an event reads at an index below `n` the same in both. -/
theorem silent {hf : Nat → Nat → Nat} {c : Ctx} {j : Nat} (hj : j < n) {t t' : TCtl} {ins : Instr}
    (h : Silent x hf c j t ins t') : Silent y hf c j t ins t' := by
  have at_ : AtTick x c j → AtTick y c j := fun h0 m h6 => h0 m (T.symm.old hj h6)
  cases h with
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
      rw [← T.heldList c (Nat.le_of_lt hj), ← T.shapeAt (Nat.le_of_lt hj)]
      exact .pick k i (at_ h0)
  | take m q i msg h1 h2 h3 h4 h5 hq h0 =>
      have hi := T.ltl h3 hj
      refine .take m q i msg (T.old hi h1) h2 ((T.hb _ _ hj).mpr h3) (fun h => h4 (T.symm.crashBetween hj h))
        (fun k msg' h6 h7 h8 h9 => ?_) (fun h => hq ((T.openAsk (Nat.le_of_lt hj)).mp h)) (at_ h0)
      have hk := T.symm.ltl h8 hj
      exact (h5 k msg' (T.symm.old hk h6) h7 ((T.hb _ _ hj).mp h8) fun h => h9 (T.crashBetween hj h)).imp_right
        (T.hb _ _ hi).mpr
  | takeNone m q h1 h0 =>
      refine .takeNone m q (h1.imp (T.openAsk (Nat.le_of_lt hj)).mpr fun h1 k msg h2 h3 h4 => ?_) (at_ h0)
      have hk := T.symm.ltl h4 hj
      exact T.crashBetween hj (h1 k msg (T.symm.old hk h2) h3 ((T.hb _ _ hj).mp h4))

end Twin
end Gabbro.Core.Axiomatic
