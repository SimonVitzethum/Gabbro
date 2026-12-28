module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Choices
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Both
public import Core.Lang.M0a.Proofs.B.Alone
public import Core.Trusted.Proofs.Ideal.Later.Pays

/-
  A fair chain of executions of B of an accepted text (`open_fairB`): its context and the party beside it are
  served in turn, and where neither can act a timing cell the outside shares changes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic
open Gabbro.Core

/-- The hardware whose timing cells the outside shares. -/
def sharedHw (h : Hw) : Hw := { h with outsideTouches := fun _ => true }

/-- No row of an accepted text speaks of who else touches a timing cell. -/
theorem accepted_shared {p : String} (ha : accepts p = true) :
    ∃ h, stage.rowsHold p (sharedHw h) ∧ CalmHw (sharedHw h) := by
  obtain ⟨h₀, hc₀⟩ := Hw.CryptoOk_erfuellbar
  have hk := accepted_kept ha
  have hr := rowsHold_good hc₀ stage p hk
  refine ⟨goodHw h₀ _ _ _, ⟨fun i hi => ?_, hr.2⟩, ⟨rfl, rfl, rfl, rfl, Nat.one_pos, rfl, rfl, rfl, rfl⟩⟩
  have hold := hr.1 i hi
  rcases accepted_row ha hi with h1 | h1 | rfl | rfl
  · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold
  · unfold catalogue at hold ⊢
    rw [h1] at hold ⊢
    exact hold
  · exact hold
  · exact hold

/-- An execution that goes on from everywhere goes on for ever, with what is kept beside it. -/
theorem chain_exists {E : Execution → Prop} {σ : Type} {Q : Execution → σ → Axiomatic.Ev → σ → Prop} {x : Execution}
    (s : σ) (h0 : E x) (next : ∀ x s, E x → ∃ y e s', E y ∧ x.Extends y ∧ y.size = x.size + 1 ∧
      y.event x.size = some e ∧ Q x s e s') :
    ∃ xs, ∃ ss : Nat → σ, xs 0 = x ∧ ChainB E xs ∧
      ∀ n, ∃ e, chainEvent xs n = some e ∧ Q (xs n) (ss n) e (ss (n + 1)) := by
  classical
  have hs : ∀ u : {x // E x} × σ, ∃ v : {x // E x} × σ, ∃ e, u.1.1.Extends v.1.1 ∧ v.1.1.size = u.1.1.size + 1 ∧
      v.1.1.event u.1.1.size = some e ∧ Q u.1.1 u.2 e v.2 := fun u => by
    obtain ⟨y, e, s', h1, h2, h3, h4, h5⟩ := next u.1.1 u.2 u.1.2
    exact ⟨(⟨y, h1⟩, s'), e, h2, h3, h4, h5⟩
  let go : Nat → {x // E x} × σ := fun n => Nat.rec (⟨x, h0⟩, s) (fun _ u => (hs u).choose) n
  have h : ∀ n, ∃ e, (go n).1.1.Extends (go (n + 1)).1.1 ∧ (go (n + 1)).1.1.size = (go n).1.1.size + 1 ∧
      (go (n + 1)).1.1.event (go n).1.1.size = some e ∧ Q (go n).1.1 (go n).2 e (go (n + 1)).2 :=
    fun n => (hs (go n)).choose_spec
  refine ⟨fun n => (go n).1.1, fun n => (go n).2, rfl, fun n => ?_, fun n => ?_⟩
  · obtain ⟨e, h1, h2, -⟩ := h n
    exact ⟨(go n).1.2, h1, h2⟩
  · obtain ⟨e, -, -, h3, h4⟩ := h n
    exact ⟨e, h3, h4⟩

/-- One of two contexts. -/
def one (b : Bool) : Ctx := if b then 1 else 0

/-- Context `c` does the event, as `EnabledB` counts it. -/
def Doing (c : Ctx) (e : Axiomatic.Ev) : Prop := e.ctx = c ∧ (e.acts = true ∨ ∃ cell w, e = .touch c cell w)

/-- What a fair chain with two contexts adds, `b` being the one served last: the other one goes first. -/
def Serves (E : Execution → Prop) (x : Execution) (b : Bool) (e : Axiomatic.Ev) (b' : Bool) : Prop :=
  (EnabledB E x (one !b) → Doing (one !b) e) ∧ (EnabledB E x (one b) → Doing (one b) e ∨ b' = !b) ∧
    (b' = b ∨ Doing (one b') e) ∧ ((∃ c, Doing c e) ∨ ∃ cell w, e = .noise cell w)

/-- What the chain adds is no fault and no crash. -/
theorem Serves.clean {E : Execution → Prop} {x : Execution} {b b' : Bool} {e : Axiomatic.Ev} (h : Serves E x b e b') :
    (∀ l v, some e ≠ some (.fault l v)) ∧ (∀ c pc r v h, some e ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, some e ≠ some (.glitchPc c pc r v h npc)) ∧ some e ≠ some .crash ∧
      some e ≠ some .crashWarm := by
  refine ⟨fun _ _ h1 => ?_, fun _ _ _ _ _ h1 => ?_, fun _ _ _ _ _ _ h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩ <;>
  · cases h1
    rcases h.2.2.2 with ⟨_, -, h | ⟨_, _, h⟩⟩ | ⟨_, _, h⟩ <;> cases h

/-- **Where executions of B go on by noise and only two contexts can act, a chain serves both of them.** -/
theorem served_chain {E : Execution → Prop} {x : Execution} (h0 : E x)
    (noise : ∀ x, E x → ∃ y, E y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some (.noise 0 0)) :
    ∃ xs, ∃ ss : Nat → Bool, xs 0 = x ∧ ChainB E xs ∧
      ∀ n, ∃ e, chainEvent xs n = some e ∧ Serves E (xs n) (ss n) e (ss (n + 1)) := by
  refine chain_exists false h0 fun x b hx => ?_
  by_cases h1 : EnabledB E x (one !b)
  · obtain ⟨y, e, g1, g2, g3, g4, g5⟩ := h1
    exact ⟨y, e, !b, g1, g2, g3, g4, fun _ => g5, fun _ => .inr rfl, .inr g5, .inl ⟨_, g5⟩⟩
  · by_cases h2 : EnabledB E x (one b)
    · obtain ⟨y, e, g1, g2, g3, g4, g5⟩ := h2
      exact ⟨y, e, b, g1, g2, g3, g4, fun h => absurd h h1, fun _ => .inl g5, .inl rfl, .inl ⟨_, g5⟩⟩
    · obtain ⟨y, g1, g2, g3, g4⟩ := noise x hx
      exact ⟨y, _, b, g1, g2, g3, g4, fun h => absurd h h1, fun h => absurd h h2, .inl rfl, .inr ⟨0, 0, rfl⟩⟩

/-- Such a chain is fair to both: the one passed over is served when it can act the next time. -/
theorem served_fair {E : Execution → Prop} {xs : Nat → Execution} {ss : Nat → Bool}
    (h : ∀ n, ∃ e, chainEvent xs n = some e ∧ Serves E (xs n) (ss n) e (ss (n + 1))) (b : Bool)
    (hb : ∀ n, ∃ m, n ≤ m ∧ EnabledB E (xs m) (one b)) (n : Nat) :
    ∃ m e, n ≤ m ∧ chainEvent xs m = some e ∧ Doing (one b) e := by
  have stays : ∀ k m, ss m = (!b) → (∃ j e, m ≤ j ∧ chainEvent xs j = some e ∧ Doing (one b) e) ∨ ss (m + k) = !b := by
    intro k m hm
    induction k with
    | zero => exact .inr hm
    | succ k ih =>
      refine ih.elim .inl fun hk => ?_
      obtain ⟨e, h1, -, -, h2, -⟩ := h (m + k)
      by_cases h3 : ss (m + k + 1) = b
      · rcases h2 with h2 | h2
        · rw [h3, hk] at h2
          cases b <;> cases h2
        · rw [h3] at h2
          exact .inl ⟨_, e, Nat.le_add_right _ _, h1, h2⟩
      · exact .inr (Bool.eq_not_of_ne h3)
  have now : ∀ m, ss m = (!b) → EnabledB E (xs m) (one b) → ∃ e, chainEvent xs m = some e ∧ Doing (one b) e := by
    intro m hm he
    obtain ⟨e, h1, h2, -⟩ := h m
    rw [hm, Bool.not_not] at h2
    exact ⟨e, h1, h2 he⟩
  obtain ⟨m, h1, h2⟩ := hb n
  by_cases hm : ss m = b
  · obtain ⟨e, h3, -, h4, -⟩ := h m
    rw [hm] at h4
    rcases h4 h2 with h4 | h4
    · exact ⟨m, e, h1, h3, h4⟩
    · obtain ⟨m', h5, h6⟩ := hb (m + 1)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h5
      rcases stays k _ h4 with ⟨j, e', h7, h8⟩ | h7
      · exact ⟨j, e', by omega, h8⟩
      · obtain ⟨e', h8⟩ := now _ h7 h6
        exact ⟨_, e', by omega, h8⟩
  · obtain ⟨e, h3⟩ := now m (Bool.eq_not_of_ne hm) h2
    exact ⟨m, e, h1, h3⟩

/-- Only the first context and the parties a program names act. -/
theorem Prog.Lone.acting {p : Prog} (hp : p.Lone) {h : Hw} (hr : stage.rowsHold p.text h) {x : Execution} {c : Ctx}
    (hc : EnabledB (stage.execsB p.text h) x c) : c = 0 ∨ (Decl.ofText p.text).outside c = true := by
  obtain ⟨y, e, g1, -, -, g4, g5, g6⟩ := hc
  refine Classical.or_iff_not_imp_left.mpr fun hn => ?_
  have ho : e.ofHw = false := by
    rcases g6 with g6 | ⟨_, _, rfl⟩
    · cases e <;> first | rfl | cases g6
    · rfl
  have := Ran.others hp ⟨hr.1, hr.2.1⟩ (hp.toOk.ranInit stage (fun _ => rfl) hr g1) g4 ho (by rw [g5]; exact hn)
  rwa [g5] at this

/-- **A fair chain of executions of B of an accepted text.** -/
theorem open_fairB : ∃ p h xs n c, stage.accepts p ∧ stage.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    h.crashes = false ∧ h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ stage.rowsOf p ∧ ChainB (stage.execsB p h) xs ∧
    FairChainB (stage.execsB p h) xs ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
      (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, chainEvent xs m ≠ some (.glitchPc c pc r v h npc)) ∧
      chainEvent xs m ≠ some .crash ∧ chainEvent xs m ≠ some .crashWarm) ∧
    (stage.decl p).outside c = false ∧ deviceCtx p c = false ∧ (xs n).StartedThisStart c ∧ (xs n).NotEnded c := by
  have hl := Prog.storer_ok
  have hp := hl.toOk
  obtain ⟨h, hr, H⟩ := accepted_shared hp.accepts
  have h0 := asked_execB hp.accepts hr H.dma (.refl _) fun o ho => absurd ho List.not_mem_nil
  obtain ⟨xs, ss, h1, h2, h3⟩ := served_chain h0 fun x hx => CodeModel.execsB_noisy hx (cell := 0) rfl 0
  have h4 : ∀ i, (xs 0).event i = none := fun i => by rw [h1]; rfl
  refine ⟨_, sharedHw h, xs, 0, 0, hp.accepts, hr, H.faults, H.cpuFaults, H.crashes, H.fair, H.bound,
    goal_always stage (fun _ => rfl) _ hp.accepts 19 (.tail _ (.tail _ (.head _))), h2,
    ⟨fun _ _ _ _ _ _ h => (by cases h), fun c _ hc n => ?_⟩, ⟨0, fun m _ => ?_⟩, hp.home_inside, ?_, .inl rfl,
    fun i shp h => ?_⟩
  · have two : ∃ b, c = one b := by
      obtain ⟨m, -, h6⟩ := hc 0
      rcases hl.acting hr h6 with rfl | h7
      · exact ⟨false, rfl⟩
      · have h8 := hp.headed.outside h7
        exact ⟨true, Nat.le_antisymm h8.2 h8.1⟩
    obtain ⟨b, rfl⟩ := two
    exact served_fair h3 b hc n
  · obtain ⟨e, h7, h8⟩ := h3 m
    rw [h7]
    exact h8.clean
  · unfold deviceCtx
    rw [hp.headed.devices]
    rfl
  · rcases h with h | ⟨_, _, _, h⟩ <;> cases (h4 i).symm.trans h

end Gabbro.Core.Lang.M0a
