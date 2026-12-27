module

public import Core.Trusted.Proofs.Platform.S.Whole.Apart.Duo
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  The ticket of a lock: which number a context draws is the scheduler's. The leg is false of a lock whose word the image
  does not name as its own, and has nothing against these runs where it names the word.
-/

@[expose] public section

namespace Gabbro.Core.S.Apart

/-- Both contexts draw a number at the word `0`, by the instruction the template of `lock` draws it with; `locks` are
    the words the image says it keeps for locks. -/
def tickImg (locks : List (Nat × Nat × Nat)) : SImage :=
  { duoImg (.locked .xadd ⟨.rbx, 0⟩ .rsi) (.locked .xadd ⟨.rbx, 0⟩ .rsp) with
    decl := { (duoImg (.jmp 0) (.jmp 0)).decl with locks := locks } }

/-- The state after thread `k` drew a number with the register `r`. -/
def drew (s : SState) (k : Nat) (t : Thread) (r : GReg) : SState :=
  ⟨fun j => if j = k then some (t.locked .xadd r (read64 s.mem (t.addr ⟨.rbx, 0⟩)) ⟨false, false, false, false, false,
      false⟩) else s.threads j, write64 s.mem (t.addr ⟨.rbx, 0⟩)
      (LockOp.xadd.put (read64 s.mem (t.addr ⟨.rbx, 0⟩)) (t.reg r) (t.reg .rax)), s.durable,
    (wordsOf (t.addr ⟨.rbx, 0⟩) 8).map (fun w => (some k, w, read64 s.mem w, [])) ++ s.stale, s.starts, s.quot,
    s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩

variable {locks : List (Nat × Nat × Nat)}

theorem draws {s : SState} {k rip : Nat} {t : Thread} {r : GReg} (h1 : s.threads k = some t) (h2 : t.rip = rip)
    (h3 : t.done = false) (h4 : t.blocked = false) (h5 : (tickImg locks).code rip = some (.locked .xadd ⟨.rbx, 0⟩ r))
    (h6 : t.buf = []) (h7 : t.addr ⟨.rbx, 0⟩ = 0) (h8 : s.stopping = [])
    (h9 : (SInstr.locked .xadd ⟨.rbx, 0⟩ r).encodable = true) :
    SStep (tickImg locks).code duoOs quietHw s (.exec k rip) (drew s k t r) := by
  subst h2
  exact .exec h1 h3 h4 h5 h9 (.locked .xadd ⟨.rbx, 0⟩ r _ h6)
    (fun _ _ => by rw [show (t.locked .xadd r _ _).buf = t.buf from rfl, h6]; exact Nat.zero_le _) nofun
    (fun l o r' h => by cases h; exact .inr (by rw [h7]; exact Nat.zero_le _)) (by rw [h8]; exact List.not_mem_nil)

def r2' : SState := drew r1 1 v1 .rsp
def mine : STrace := [(r0, .call 0 3 u0.args 1 []), (r1, .exec 0 1)]
def yours : STrace := [(r0, .call 0 3 u0.args 1 []), (r1, .exec 1 8), (r2', .exec 0 1)]

theorem runs_mine : RunsWithin (tickImg locks) duoOs quietHw mine :=
  ⟨⟨⟨_, .cons spawns_ (.cons (draws (t := u1) rfl rfl rfl rfl rfl rfl rfl rfl rfl) (.nil _))⟩, never_out _ _ rfl⟩,
    fun _ _ h => nomatch h⟩

theorem runs_yours : RunsWithin (tickImg locks) duoOs quietHw yours :=
  ⟨⟨⟨_, .cons spawns_ (.cons (draws (t := v1) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (.cons (draws (t := u1) rfl rfl rfl rfl rfl rfl rfl rfl rfl) (.nil _)))⟩, never_out _ _ rfl⟩,
    fun _ _ h => nomatch h⟩

section
variable (tr' : STrace)

theorem free_own {tr : STrace} {i x : Nat} : ¬ OwnWord (tickImg []) tr i x := no_own (fun _ => rfl) rfl

theorem told_mine : toldIn (tickImg []) mine tr' 0 0 = [some (0, [], 1, []), none] := by
  show toldAt _ _ _ _ [0, 1] = _
  exact tells rfl (blanks (locked_silent rfl rfl rfl rfl rfl)
    ((if_pos rfl).trans ((if_pos rfl).trans (if_neg free_own))) rfl)

theorem told_yours : toldIn (tickImg []) yours tr' 0 0 = [some (0, [], 1, []), none] := by
  show toldAt _ _ _ _ [0, 1, 2] = _
  exact tells rfl (skips (locked_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg nofun))
    (blanks (locked_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans ((if_pos rfl).trans (if_neg free_own))) rfl))

theorem told_mine_other {c : Nat} (h : c ≠ 0) : toldIn (tickImg []) mine tr' c 0 = [] := by
  show toldAt _ _ _ _ [0, 1] = _
  exact skips ((if_pos rfl).trans (if_neg (hn h))) ((if_pos rfl).trans (if_neg (hn h)))
    (skips (locked_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg (hn h))) rfl)

theorem number_mine : ∃ a b, behaviourIn (tickImg []) mine tr' 0 0 = [a, b] ∧ b.2.2.2.1 = 0 := by
  unfold behaviourIn
  show ∃ a b, List.filterMap _ [0, 1] = _ ∧ _
  exact ⟨_, _, keep_some rfl (keep_some ((if_pos rfl).trans ((if_pos rfl).trans (if_neg free_own))) rfl), rfl⟩

theorem number_yours : ∃ a b, behaviourIn (tickImg []) yours tr' 0 0 = [a, b] ∧ b.2.2.2.1 = 64 := by
  unfold behaviourIn
  show ∃ a b, List.filterMap _ [0, 1, 2] = _ ∧ _
  exact ⟨_, _, keep_some rfl (keep_none ((if_pos rfl).trans (if_neg nofun)) (keep_some ((if_pos rfl).trans
    ((if_pos rfl).trans (if_neg free_own))) rfl)), rfl⟩

/-- The word `0` is the image's own where it names the lock at it. -/
theorem word_own {tr : STrace} {i : Nat} : OwnWord (tickImg [(0, 0, 8)]) tr i 0 :=
  .inr ⟨_, .head _, Nat.zero_le _, Nat.lt_of_sub_eq_succ rfl⟩

theorem shows_mine : behaviourIn (tickImg [(0, 0, 8)]) mine tr' 0 0 =
    [(none, 3, argsIn (tickImg [(0, 0, 8)]) mine tr' 0 0 3 u0.args, 1, [])] := by
  unfold behaviourIn
  show List.filterMap _ [0, 1] = _
  exact keep_some rfl (keep_none ((if_pos rfl).trans ((if_pos rfl).trans (if_pos word_own))) rfl)

theorem shows_yours : behaviourIn (tickImg [(0, 0, 8)]) yours tr' 0 0 =
    [(none, 3, argsIn (tickImg [(0, 0, 8)]) mine tr' 0 0 3 u0.args, 1, [])] := by
  unfold behaviourIn
  show List.filterMap _ [0, 1, 2] = _
  exact keep_some rfl (keep_none ((if_pos rfl).trans (if_neg nofun)) (keep_none ((if_pos rfl).trans ((if_pos rfl).trans
    (if_pos word_own))) rfl))

theorem shows_mine_other {c : Nat} (h : c ≠ 0) : behaviourIn (tickImg [(0, 0, 8)]) mine tr' c 0 = [] := by
  unfold behaviourIn
  show List.filterMap _ [0, 1] = _
  exact keep_none ((if_pos rfl).trans (if_neg (hn h))) (keep_none ((if_pos rfl).trans (if_neg (hn h))) rfl)

theorem shows_yours_other {c : Nat} (h : c ≠ 0) : behaviourIn (tickImg [(0, 0, 8)]) yours tr' c 0 = [] := by
  unfold behaviourIn
  show List.filterMap _ [0, 1, 2] = _
  refine keep_none ((if_pos rfl).trans (if_neg (hn h))) (keep_none ?_
    (keep_none ((if_pos rfl).trans (if_neg (hn h))) rfl))
  by_cases h' : c = 1
  · subst h'
    exact (if_pos rfl).trans ((if_pos rfl).trans (if_pos word_own))
  · exact (if_pos rfl).trans (if_neg (hn h'))

end

/-- **The leg is false of a lock whose word the image does not name**: it compares the numbers the contexts draw. -/
theorem ticket_breaks : ¬ Deterministic (tickImg []) duoOs duoOs quietHw quietHw := by
  intro h
  have h1 := (h rfl rfl rfl rfl rfl _ _ runs_mine runs_yours 0 (keys_agree_of (fun _ => rfl) _ _ _ _ _) (fun c => by
    by_cases hc : c = 0
    · subst hc
      rw [told_mine, told_yours]
      exact .inl ⟨[], rfl⟩
    · rw [told_mine_other _ hc]
      exact .inl ⟨_, rfl⟩) 0).1
  obtain ⟨a, b, e, hb⟩ := number_mine yours
  obtain ⟨a', b', e', hb'⟩ := number_yours yours
  exact second_apart (f := fun p => p.2.2.2.1) h1 e e' (by rw [hb, hb']; exact nofun)

/-- Where the image names the word, every context shows the same in both runs. -/
theorem ticket_kept (tr' : STrace) (c : Nat) :
    behaviourIn (tickImg [(0, 0, 8)]) mine tr' c 0 = behaviourIn (tickImg [(0, 0, 8)]) yours tr' c 0 := by
  by_cases hc : c = 0
  · subst hc
    rw [shows_mine, shows_yours]
  · rw [shows_mine_other _ hc, shows_yours_other _ hc]

end Gabbro.Core.S.Apart
