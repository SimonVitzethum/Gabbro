module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.AlikeB
public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Bounds

/-
  A refused text on machine B under an adversary that plays plain events (`Solo.plays`), and three texts that jump on
  the spot for ever: one declares that it ends in one step, one that it ends, one that it is expected to take no step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (Ev Execution onward history playing Fated Thread TCtl)

variable {ds : List DeclLine} {ss : List Stmt}

/-- The first `n` events of `ev` on the machine of a text with one domain. -/
abbrev playedOn (ds : List DeclLine) (ev : Nat → Ev) (n : Nat) : Execution :=
  Axiomatic.played (fun _ => 0) (durableIn ds) ev n

/-- The statement number `k` of the text. -/
theorem Solo.stands (S : Solo ds ss) (k : Nat) : (stage.code (refText ds ss)).instr
    ((stage.code (refText ds ss)).entry 0 + k) = ss[k]?.map (elaborateStmt []) := by
  rw [S.entry 0, S.instr, refInstr, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ k)), Nat.add_sub_cancel_left]

/-- **A sequence of plain events in which the text is followed is one of its executions**, where the answers are such
the machine gives. -/
theorem Solo.plays (S : Solo ds ss) {h : Hw} {ev : Nat → Ev} (hp : ∀ i, (ev i).plain = true)
    (ha : ∀ i c m, ev i = .recv c m → m.label = labelOfText (refText ds ss) m.qid ∧ m.payload < 2 ^ 64)
    (hf : h.freshRandom = true → ∀ n i c m, i < n → ev i = .recv c m →
      (stage.decl (refText ds ss)).random m.qid ≠ [] →
        (playedOn ds ev n).recvCount i c m.qid < (playedOn ds ev n).askCount i c m.qid)
    (ht : ∀ n, Thread (playedOn ds ev n) (stage.code (refText ds ss)) h 0 (TCtl.init (stage.code (refText ds ss)) 0)
      (onward ev 0 n)) (n : Nat) :
    InEnvelopeB (stage.decl (refText ds ss)) (stage.execsB (refText ds ss) h) (playedOn ds ev n) := by
  have hx := Axiomatic.played_execution (dom := fun _ => 0) (dur := durableIn ds) (n := n)
    (device := (stage.decl (refText ds ss)).device) (clearance := (stage.decl (refText ds ss)).clearance)
    (t0 := TCtl.init (stage.code (refText ds ss))) hp S.inside (by rw [← Axiomatic.onward_all]; exact ht n)
  refine ⟨⟨by rw [S.dom]; exact hx, S.durable.symm, fun i c m h1 => ha i c m (Axiomatic.played_some h1).2,
    fun h0 i c m h1 h2 => hf h0 n i c m (Axiomatic.played_some h1).1 (Axiomatic.played_some h1).2 h2,
    fun _ _ _ _ _ h => Axiomatic.played_no hp h rfl, fun _ _ _ h => Axiomatic.played_no hp h rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => Axiomatic.played_no hp h rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => Axiomatic.played_no hp h rfl,
    fun _ _ _ _ _ _ h => Axiomatic.played_no hp h rfl, fun _ _ _ _ _ h => Axiomatic.played_no hp h rfl⟩,
    fun _ _ _ => ⟨[], Nat.zero_le _, fun _ _ _ h => Axiomatic.played_no hp h rfl⟩⟩

/-- The jump on the spot, a tick and a touch, for ever. -/
def spun (i : Nat) : Ev := if i % 2 = 0 then .tick 0 1 false else .touch 0 0 0

theorem spun_plain (i : Nat) : (spun i).plain = true := by unfold spun; split <;> rfl

theorem spun_quiet {i : Nat} {c : Ctx} {m : Axiomatic.Message} : spun i ≠ .recv c m := by unfold spun; split <;> nofun

theorem spun_even (m : Nat) : spun (2 * m) = .tick 0 1 false := if_pos (Nat.mul_mod_right 2 m)

theorem spun_odd (m : Nat) : spun (2 * m + 1) = .touch 0 0 0 := if_neg (by
  rw [Nat.mul_add_mod]
  exact Nat.one_ne_zero)

theorem spun_thread {dur : Option (Nat × Nat)} {code : Code} {h : Hw} (hh : PlainHw h) {p : Nat}
    (hc : code.instr p = some (.jump p)) (n : Nat) : ∀ l m, n ≤ 2 * m + l → ∀ t : TCtl, t.pc = p → t.owed = none →
      Thread (Axiomatic.played (fun _ => 0) dur spun n) code h 0 t (onward spun (2 * m) n) := by
  intro l
  induction l with
  | zero => exact fun m hm _ _ _ => Axiomatic.follow_from fun h => absurd h (Nat.not_lt.mpr hm)
  | succ l ih =>
      intro m hm t h1 h2
      exact Axiomatic.follow_quiet spun_plain hh rfl h2 (h1 ▸ hc) (fun _ => .jump p) (spun_even m) (spun_odd m)
        (ih (m + 1) (Nat.le_trans hm (by
          show 2 * m + (l + 1) ≤ 2 * m + 2 + l
          rw [Nat.add_assoc, Nat.add_comm 2 l]
          exact Nat.add_le_add_left (Nat.le_succ _) _)) _ rfl rfl)

open Classical in
/-- What the context does while it jumps. -/
theorem spun_acts (n : Nat) {dur : Option (Nat × Nat)} : ∀ k, k ≤ n →
    ((List.range (2 * k)).filter fun i => decide (∃ d rd, (Axiomatic.played (fun _ => 0) dur spun (2 * n)).event i =
      some (.tick 0 d rd))).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      have h1 : ∀ i, i < 2 * n → (Axiomatic.played (fun _ => 0) dur spun (2 * n)).event i = some (spun i) := fun i hi =>
        Axiomatic.played_event hi
      have h2 : 2 * k + 1 < 2 * n := Nat.mul_le_mul_left 2 hk
      have h3 : ∃ d rd, (Axiomatic.played (fun _ => 0) dur spun (2 * n)).event (2 * k) = some (.tick 0 d rd) :=
        ⟨1, false, (h1 _ (Nat.lt_of_succ_lt h2)).trans (congrArg some (spun_even k))⟩
      have h4 : ¬ ∃ d rd, (Axiomatic.played (fun _ => 0) dur spun (2 * n)).event (2 * k + 1) = some (.tick 0 d rd) :=
        fun ⟨_, _, h⟩ => by
          rw [h1 _ h2, spun_odd] at h
          cases h
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 from rfl, List.range_succ, List.range_succ, List.filter_append,
        List.filter_append, List.length_append, List.length_append, spun_acts n k (Nat.le_of_succ_le hk),
        List.filter_singleton, List.filter_singleton,
        @decide_eq_true _ (Classical.propDecidable _) h3, @decide_eq_false _ (Classical.propDecidable _) h4]
      rfl

theorem spun_goes {E : Execution → Prop} {outside : Ctx → Bool} {dur : Option (Nat × Nat)} (n : Nat) :
    Axiomatic.StepsWithoutEndB E outside (fun _ => 0) 0 n
      (Axiomatic.beforeHwB (history (fun _ => 0) dur spun (2 * (n + 1)))) := by
  rw [Axiomatic.playing_before spun_plain, Axiomatic.StepsWithoutEndB, Axiomatic.history_last (Nat.mul_pos Nat.two_pos
      (Nat.succ_pos n))]
  refine ⟨.inr fun _ _ _ _ h => Axiomatic.played_no spun_plain h rfl, .inl ?_,
    fun _ _ h => Axiomatic.played_no spun_plain h rfl⟩
  exact Nat.le_trans (Nat.le_succ n) (Nat.le_of_eq (spun_acts (n + 1) (n + 1) (Nat.le_refl _)).symm)

theorem spun_valid (S : Solo ds spinText) (hl : ds.length = 26) {h : Hw} (hh : PlainHw h) {fresh : Bool} :
    (playing (fun _ => 0) (durableIn ds) spun).ValidF fresh
      (InEnvelopeB (stage.decl (refText ds spinText)) (stage.execsB (refText ds spinText) h))
      (stage.decl (refText ds spinText)) (fun _ => 0) := by
  refine Axiomatic.playing_valid spun_plain (fun _ _ _ h => absurd h spun_quiet) (S.plays spun_plain
    (fun _ _ _ h => absurd h spun_quiet) (fun _ _ _ _ _ _ h => absurd h spun_quiet) fun n => ?_)
  refine spun_thread hh (p := 26) ?_ n n 0 (Nat.le_add_left n _) _ ((S.entry 0).trans hl) rfl
  have h1 := S.stands 0
  rw [Nat.add_zero, S.entry 0, hl] at h1
  exact h1

theorem spun_fated {fresh : Bool} {d : Decl} : Fated fresh d spun := fun _ _ _ h => absurd h spun_quiet

end Gabbro.Core.Lang.M0a
