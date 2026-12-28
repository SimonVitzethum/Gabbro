module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Rolled

/-
  The executions of `rolled` are executions of a text of one context as soon as its events follow the code, step by
  step: an instruction without an event (`roll_silent`), one with an event (`roll_emit`), an answer (`roll_answer`),
  each cut wherever the execution ends.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt} {e : Nat → Ev} {hw : Hw} {code : Code} {t t' : TCtl} {k n : Nat}

/-- The context has done, before `n`, what the events of `e` from `k` on say. -/
abbrev RollsAt (ds : List DeclLine) (e : Nat → Ev) (code : Code) (hw : Hw) (n k : Nat) (t : TCtl) : Prop :=
  Thread (rolled ds e n) code hw 0 t (countOff e k n)

theorem rolls_past (h : n ≤ k) : RollsAt ds e code hw n k t := by
  unfold RollsAt
  rw [countOff_nil h]
  exact .done _

theorem roll_answer {m : Message} (h1 : e k = .recv 0 m) (h : RollsAt ds e code hw n (k + 1) t) :
    RollsAt ds e code hw n k t := by
  rcases Nat.lt_or_ge k n with h2 | h2
  · unfold RollsAt
    rw [countOff_cons h2, h1]
    exact .answer h
  · exact rolls_past h2

/-- From `k` on only answers come. -/
theorem rolls_answers (h : ∀ i, k ≤ i → ∃ m, e i = .recv 0 m) : RollsAt ds e code hw n k t := by
  generalize hd : n - k = d
  induction d generalizing k with
  | zero => exact rolls_past (Nat.le_of_sub_eq_zero hd)
  | succ d ih =>
    obtain ⟨m, h1⟩ := h k (Nat.le_refl k)
    exact roll_answer h1 (ih (fun i hi => h i (Nat.le_of_succ_le hi)) (by omega))

/-- The tick and the touch of an instruction that ran. -/
theorem roll_ends (hh : PlainHw hw) {p : Pending} {b : Bool} (h1 : e k = .tick 0 1 b)
    (h2 : e (k + 1) = .touch 0 0 0) (hb : p.ins.readsArrival = b) (hc : p.cell = 0) (hp : p.ticked = false)
    (h : RollsAt ds e code hw n (k + 2) { t with owed := none }) :
    RollsAt ds e code hw n k { t with owed := some p } := by
  obtain ⟨a, -, c⟩ := hh
  rcases Nat.lt_or_ge k n with h3 | h3
  · unfold RollsAt
    have h5 : Ev.tick 0 1 b = .tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival := by rw [a, hb]
    rw [countOff_cons h3, h1, h5]
    refine .tick rfl hp ?_
    rcases Nat.lt_or_ge (k + 1) n with h4 | h4
    · have h6 : countOff e (k + 1) n = (k + 1, .touch 0 0 0) :: countOff e (k + 2) n := by rw [countOff_cons h4, h2]
      rw [h6]
      have h5 := Thread.touch (x := rolled ds e n) (code := code) (hw := hw) (c := 0) (i := k + 1)
        (t := { t with owed := some { p with ticked := true } }) rfl rfl h
      have h7 : Ev.touch 0 p.cell (hw.touch ((rolled ds e n).uarchAt (k + 1) p.cell) p.ins p.touch) = .touch 0 0 0 := by
        rw [c, hc]
      rw [← h7]
      exact h5
    · have h5 : countOff e (k + 1) n = [] := countOff_nil h4
      rw [h5]
      exact .done _
  · exact rolls_past h3

theorem roll_silent (hh : PlainHw hw) (hT : ∀ i, Talks (e i)) {i : Instr} {b : Bool} (h0 : t.owed = none)
    (hi : code.instr t.pc = some i) (h1 : e k = .tick 0 1 b) (h2 : e (k + 1) = .touch 0 0 0)
    (hb : i.readsArrival = b)
    (hs : k < n → Silent (rolled ds e n) hw.hash 0 k (t.atJoin code.joinAt) i t') (h3 : t'.owed = none)
    (h : RollsAt ds e code hw n (k + 2) t') : RollsAt ds e code hw n k t := by
  rcases Nat.lt_or_ge k n with h4 | h4
  · have hn : nextIndex (rolled ds e n) (countOff e k n) = k := by rw [countOff_cons h4]; rfl
    refine .silent 0 _ h0 hi (by rw [hn]; exact hs h4) (by rw [hn]; exact rolled_domain hT n k) rfl ?_ ?_
    · intro as j c d rd rest f h5 h6 h7
      have h8 : f = leaves := by
        replace h7 : (if j < n then some leaves else none) = some f := h7
        split at h7
        · exact (Option.some.inj h7).symm
        · cases h7
      rw [h8]
      cases as with
      | nil => rfl
      | cons p as =>
        rw [countOff_cons h4, List.cons_append] at h5
        have h9 := (List.cons.inj h5).1
        obtain ⟨c', m, h10⟩ := h6 p (.head _)
        rw [← h9] at h10
        rw [h1] at h10
        cases h10
    · refine roll_ends hh h1 h2 hb (congrFun hh.cell 0) rfl ?_
      rw [show ({ t' with owed := none } : TCtl) = t' by rw [← h3]]
      exact h
  · exact rolls_past h4

theorem roll_emit (hh : PlainHw hw) (hT : ∀ i, Talks (e i)) {i : Instr} {b : Bool} (h0 : t.owed = none)
    (hi : code.instr t.pc = some i) (h1 : e (k + 1) = .tick 0 1 b) (h2 : e (k + 2) = .touch 0 0 0)
    (hb : i.readsArrival = b)
    (hs : k < n → Emits (rolled ds e n) hw (fun _ => 1) 0 k (t.atJoin code.joinAt) i (e k) t') (h3 : t'.owed = none)
    (h : RollsAt ds e code hw n (k + 3) t') : RollsAt ds e code hw n k t := by
  rcases Nat.lt_or_ge k n with h4 | h4
  · have hs := hs h4
    unfold RollsAt
    rw [countOff_cons h4]
    refine .emit 0 _ h0 hi (by rw [hh.dur]; exact hs) (rolled_domain hT n k) rfl ?_
    refine roll_ends hh h1 h2 hb (congrFun hh.cell 0) rfl ?_
    rw [show ({ t' with owed := none } : TCtl) = t' by rw [← h3]]
    exact h
  · exact rolls_past h4

section counts
variable (hT : ∀ i, Talks (e i))
include hT

theorem rolled_uncut {i j : Nat} : ¬ (rolled ds e n).CutBefore i j := by
  rintro ⟨_, _, h | h, _⟩ <;> exact rolled_no hT h id

open Classical in
theorem rolled_asks {j q : Nat} (hj : j ≤ n) : (rolled ds e n).askCount j 0 q =
    (List.range j).countP fun k => match e k with | .ask c' q' => c' == 0 && q' == q | _ => false := by
  unfold Execution.askCount
  refine List.countP_congr fun k hk => ?_
  rw [rolled_at (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hj), decide_eq_false (rolled_uncut hT)]
  cases e k <;> first | exact Iff.rfl | exact iff_of_eq (congrArg (· = true) (Bool.and_true _))

open Classical in
theorem rolled_answers {j q : Nat} (hj : j ≤ n) : (rolled ds e n).recvCount j 0 q =
    (List.range j).countP fun k => match e k with | .recv c' m => c' == 0 && m.qid == q | _ => false := by
  unfold Execution.recvCount
  refine List.countP_congr fun k hk => ?_
  rw [rolled_at (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hj), decide_eq_false (rolled_uncut hT)]
  cases e k <;> first | exact Iff.rfl | exact iff_of_eq (congrArg (· = true) (Bool.and_true _))

theorem rolled_runtime (n : Nat) : Runtime (rolled ds e n) := by
  have sc := rolled_noSc (ds := ds) hT n fun _ => false
  have wf := rolled_wf (ds := ds) (e := e) n
  refine ⟨⟨fun a b s g o l k p hc => ?_, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hne => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hc with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact (rolled_no hT h id).elim
  · rcases h1 with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact (rolled_no hT h id).elim
  · intro a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne h1 h2
    exact (rolled_no hT h1 id).elim
  · exact fun j h e a d i hj => (rolled_no hT hj id).elim
  · exact fun j h e a d w hj => (rolled_no hT hj id).elim
  · exact fun i j c c' l r r' hi => (rolled_no hT hi id).elim
  · exact fun j h e a d hj => (rolled_no hT hj id).elim
  · exact fun k i hk => (hk.elim (rolled_no hT · id) (rolled_no hT · id)).elim
  · exact fun i j c c' l hi => (rolled_no hT hi id).elim
  · exact fun w₁ w₂ a₂ c₁ c₂ l r₂ hi => (rolled_no hT hi id).elim
  · refine ⟨fun i j => i < j, Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun i j hs => (sc i (.inl hs)).elim,
      fun i j hs => (sc i (.inl hs)).elim, ?_, ?_⟩
    · exact fun j h e a d w v hj h1 => (rolled_no hT hj id).elim
    · exact fun j h e a d v hj h1 => (rolled_no hT hj id).elim
  · exact fun i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi => (rolled_no hT hi id).elim
  · exact fun j c c' hj => (rolled_no hT hj id).elim
  · exact fun a c l r hj => (rolled_no hT hj id).elim
  · exact fun w₁ w₂ c l hi => (rolled_no hT hi id).elim
  · exact partsInLine_whole fun _ _ _ _ _ hj => (rolled_no hT hj id).elim
  · exact fun k hk => (hk.elim (fun h => rolled_no hT h id) fun h => rolled_no hT h id : False).elim

/-- **They are executions of machine B** of a text of one context, as soon as the events follow its code and the answers
    are the ones its questions allow. -/
theorem rolled_execsB (S : Solo ds ss) (n : Nat)
    (hr : ∀ i m, i < n → e i = .recv 0 m → m.label = labelOfText (refText ds ss) m.qid ∧ m.payload < 2 ^ 64)
    (hf : hw.freshRandom = true → ∀ i m, i < n → e i = .recv 0 m →
      (stage.decl (refText ds ss)).random m.qid ≠ [] →
      (rolled ds e n).recvCount i 0 m.qid < (rolled ds e n).askCount i 0 m.qid)
    (ht : RollsAt ds e (stage.code (refText ds ss)) hw n 0 (TCtl.init (stage.code (refText ds ss)) 0)) :
    stage.execsB (refText ds ss) hw (rolled ds e n) := by
  have hm : ∀ {i c m}, (rolled ds e n).event i = some (.recv c m) → c = 0 ∧ i < n ∧ e i = .recv 0 m := by
    intro i c m hi
    obtain ⟨h1, h2⟩ := rolled_event hi
    have h3 := hT i
    rw [← h2] at h3
    cases (show c = 0 from h3)
    exact ⟨rfl, h1, h2.symm⟩
  refine ⟨?_, S.durable.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.dom]
    refine ⟨rfl, rfl, rolled_wf n, rfl, rolled_runtime hT n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · exact fun i l v hi => (rolled_no hT hi id).elim
    · exact fun i l v hi => (rolled_no hT hi id).elim
    · exact fun i l v hi => (rolled_no hT hi id).elim
    · exact fun i c pc r v h npc hi => (rolled_no hT hi id).elim
    · exact fun i c r v hi => (rolled_no hT hi id).elim
    · exact fun i vp ps sz hi => (rolled_no hT hi id).elim
    · exact fun i l v hi => (rolled_no hT hi id).elim
    · exact fun i l v hi => (rolled_no hT hi id).elim
    · exact fun i c pc nxt hi => (rolled_no hT hi id).elim
    · exact fun i hi => (rolled_no hT hi id).elim
    · exact fun i hi => (rolled_no hT hi id).elim
    · exact fun i k v hi => (rolled_no hT hi id).elim
    · exact fun i hi => (rolled_no hT hi id).elim
    · exact fun i hi => (rolled_no hT hi id).elim
    · have sc := rolled_noSc (ds := ds) hT n (stage.decl (refText ds ss)).outside
      exact fun _ => ⟨fun i j => i < j, Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun i j hs => (sc i hs).elim,
        fun i j hs => (sc i hs).elim, fun j h e a d w v hj h1 => (rolled_no hT hj id).elim,
        fun j h e a d v hj h1 => (rolled_no hT hj id).elim⟩
    · exact fun i cell w hi => (rolled_no hT hi id).elim
    · exact fun i l hi => (rolled_no hT hi id).elim
    · exact fun i c d hi => (rolled_no hT hi id).elim
    · exact fun i d hi => (rolled_no hT hi id).elim
    · exact fun i l hi => (rolled_no hT hi id).elim
    · exact fun i h e v hi => (rolled_no hT hi id).elim
    · exact fun i h e hi => (rolled_no hT hi id).elim
    · intro c
      by_cases h0 : c = 0
      · subst h0
        exact ⟨_, rolled_events hT n, fun hc => ⟨ht, fun h0 => (h0 rfl).elim,
          fun j _ _ _ hj => (rolled_no hT hj id).elim, fun j _ _ _ hj => (rolled_no hT hj id).elim⟩,
          fun hc => by rw [S.inside] at hc; cases hc⟩
      · exact ⟨_, rolled_others hT h0 n, fun hc => ⟨.done _, fun _ _ hp => (nomatch hp),
          fun j _ _ _ hj => (rolled_no hT hj id).elim, fun j _ _ _ hj => (rolled_no hT hj id).elim⟩,
          fun _ _ hp => (nomatch hp)⟩
  · intro i c m hi
    obtain ⟨-, h1, h2⟩ := hm hi
    exact hr i m h1 h2
  · intro h i c m hi hq
    obtain ⟨rfl, h1, h2⟩ := hm hi
    exact hf h i m h1 h2 hq
  · exact fun i h e' a d hi => (rolled_no hT hi id).elim
  · exact fun i l v hi => (rolled_no hT hi id).elim
  · exact fun i c base size gen owner label kind purpose dur ly shp hi => (rolled_no hT hi id).elim
  · exact fun i c base size gen owner label kind purpose dur ly shp content hi => (rolled_no hT hi id).elim
  · exact fun i c d h a shp hi => (rolled_no hT hi id).elim
  · exact fun i c d h shp hi => (rolled_no hT hi id).elim

end counts

end Gabbro.Core.Lang.M0a
