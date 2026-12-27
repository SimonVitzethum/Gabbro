module

public import Core.Lang.M0a.Proofs.Refuted.Reading
public import Core.Trusted.Proofs.Satisfied.Raise.Stray

/-
  Executions of machine B of one event: the first instruction of a refused text, done by context `0`. Machine B admits
  them although the instruction uses a handle the context does not hold, so they break the legs that forbid it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt} {e : Ev}

/-- An event of context `0` that needs no other event: an access without order, source or part, a handle passed on or a
    start. -/
inductive Alone : Ev → Prop
  | access {h : Handle} {v : Ref.Event} {a : Option Nat} {d : Nat} : v.ctx = 0 → v.order = .na → v.rf = none →
      v.kind ≠ .rmw → v.part = {} → v.base = none → Alone (.access h v a d)
  | grant {d : Ctx} {h : Handle} {a : Option Nat} {shp : Nat} : Alone (.grant 0 d h a shp)
  | share {d : Ctx} {h : Handle} {shp : Nat} : Alone (.share 0 d h shp)
  | spawn {c d : Nat} : Alone (.spawn 0 c d)

theorem Alone.ctx (ha : Alone e) : e.ctx = 0 ∧ e.ofHw = false := by
  cases ha with
  | access h => exact ⟨h, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- What is synchronised with is an event. -/
theorem sw_target {x : Execution} (hh : ∀ i j, x.handoff i j → canonicalHandoff x.event i j) {i j : Nat}
    (h : Sw x i j) : ∃ e, x.event j = some e := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | h | ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ |
    ⟨-, ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h⟩⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h, -, -, -, -, -, -, -, h1⟩
  · exact ⟨_, h⟩
  · obtain ⟨-, h⟩ := hh i j h
    rcases h with ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨-, h | h⟩ | ⟨_, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h | ⟨_, h⟩, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, h⟩ |
      ⟨_, _, _, _, h⟩ <;> first | exact h | exact ⟨_, h⟩
  all_goals first
    | exact ⟨_, h⟩
    | rcases h1 with ⟨rfl, -⟩ | ⟨-, h1⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h1⟩

theorem hb_target {x : Execution} (hh : ∀ i j, x.handoff i j → canonicalHandoff x.event i j) {i j : Nat}
    (h : Hb x i j) (hp : ∀ i j, x.po i j → ∃ e, x.event j = some e := by
      exact fun _ _ h => ⟨_, h.2.choose_spec.choose_spec.2.1⟩) : ∃ e, x.event j = some e := by
  induction h with
  | po h => exact hp _ _ h
  | sw h => exact sw_target hh h
  | trans _ _ _ h => exact h

/-- The execution of that one event. -/
abbrev aloneX (ds : List DeclLine) (e : Ev) : Execution := Execution.ofList [e] (fun _ => 0) (durableIn ds)

theorem alone_at {i : Nat} {e' : Ev} (h : (aloneX ds e).event i = some e') : i = 0 ∧ e = e' := by
  match i, h with
  | 0, h => exact ⟨rfl, Option.some.inj h⟩

theorem aloneX_wf : (aloneX ds e).WellFormed := list_wellFormed _ _

theorem alone_first {i j : Nat} (h : Hb (aloneX ds e) i j) : False := by
  have h1 := aloneX_wf.hbForward i j h
  obtain ⟨_, h2⟩ := hb_target (fun _ _ h => h) h
  obtain ⟨rfl, -⟩ := alone_at h2
  exact Nat.not_lt_zero _ h1

/-- Closes a clause about an event the execution does not have. -/
local macro "none_such" ha:ident h:ident : tactic =>
  `(tactic| (obtain ⟨-, he⟩ := alone_at $h; subst he; cases $ha:ident))

theorem aloneX_noSc (ha : Alone e) {outside : Ctx → Bool} (h0 : outside 0 = false) (i : Nat) :
    ¬ (aloneX ds e).IsScOrOutside outside i := by
  rintro (⟨_, _, _, _, hi, h1⟩ | ⟨_, _, _, _, hi, _, h1⟩)
  · obtain ⟨-, rfl⟩ := alone_at hi
    cases ha with
    | access _ h2 => rw [h2] at h1; cases h1
  · obtain ⟨-, rfl⟩ := alone_at hi
    cases ha with
    | access h2 => rw [h2, h0] at h1; cases h1

theorem aloneX_runtime (ha : Alone e) : Runtime (aloneX ds e) := by
  have made : ∀ {a b s g o l k p}, ¬ (aloneX ds e).Created a b s g o l k p := by
    rintro a b s g o l k p (⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩) <;> none_such ha hc
  refine ⟨⟨fun a b s g o l k p hc => absurd hc made, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 => absurd h1
    made⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb; none_such ha hb
  · intro j h e a d i hj h1
    obtain ⟨-, rfl⟩ := alone_at hj
    cases ha with
    | access _ _ h2 => rw [h2] at h1; cases h1
  · intro j h e a d w hj h1
    obtain ⟨-, rfl⟩ := alone_at hj
    cases ha with
    | access _ _ h2 => rw [h2] at h1; cases h1
  · intro i j c c' l r r' hi; none_such ha hi
  · intro j h e a d _ _ _ u _ _ h1; exact (alone_first h1).elim
  · rintro k i (hk | hk) <;> none_such ha hk
  · intro i j c c' l hi; none_such ha hi
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ hi; none_such ha hi
  · refine ⟨fun i j => i < j, fun i => Nat.lt_irrefl i, fun _ _ _ => Nat.lt_trans,
      fun i j hs => absurd (Or.inl hs) (aloneX_noSc ha (outside := fun _ => false) rfl i),
      fun i j hs => absurd (Or.inl hs) (aloneX_noSc ha (outside := fun _ => false) rfl i), ?_, ?_⟩
    · intro j h e a d w v hj h1
      exact absurd (Or.inl ⟨_, _, _, _, hj, h1⟩) (aloneX_noSc ha (outside := fun _ => false) rfl j)
    · intro j h e a d v hj h1
      exact absurd (Or.inl ⟨_, _, _, _, hj, h1⟩) (aloneX_noSc ha (outside := fun _ => false) rfl j)
  · intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi _ h1
    obtain ⟨-, rfl⟩ := alone_at hi
    cases ha with
    | access _ _ _ h2 => exact absurd h1 h2
  · intro j c c' hj; none_such ha hj
  · intro a c l r hj; none_such ha hj
  · intro w₁ w₂ c l hi; none_such ha hi
  · refine ⟨?_, ?_, ?_⟩
    · intro j h e a d hj _ h1
      obtain ⟨-, rfl⟩ := alone_at hj
      cases ha with
      | access _ _ _ _ h2 => exact absurd h2 h1
    · intro i j _ _ _ _ _ _ _ _ hi _ _ _ h1
      obtain ⟨-, rfl⟩ := alone_at hi
      cases ha with
      | access _ _ _ _ h2 => exact absurd h2 h1
    · intro j h e a d w u _ _ _ h1; exact (alone_first h1).elim

theorem alone_domain (c i : Nat) : (aloneX ds e).DomainAt c i 0 :=
  .inr ⟨fun _ _ _ h => (alone_first (.po h)).elim, .inr ⟨fun _ _ _ _ h => (alone_first h).elim, rfl⟩⟩

/-- The first instruction of a text and its event are an execution of B. -/
theorem alone_executes (S : Solo ds ss) (x y : Bool) (ha : Alone e) {i : Instr} {t : TCtl}
    (hi : refInstr ds.length ss ds.length = some i)
    (he : Emits (aloneX ds e) (refHw (refText ds ss) x y) (fun _ => 1) 0 0
      ((TCtl.init (stage.code (refText ds ss)) 0).atJoin (stage.code (refText ds ss)).joinAt) i e t) :
    stage.execsB (refText ds ss) (refHw (refText ds ss) x y) (aloneX ds e) := by
  have hen : (stage.code (refText ds ss)).entry 0 = ds.length := congrArg (fun u => (u.ctl 0).pc) S.init
  have hcode : (stage.code (refText ds ss)).instr (TCtl.init (stage.code (refText ds ss)) 0).pc = some i := by
    show (stage.code (refText ds ss)).instr ((stage.code (refText ds ss)).entry 0) = _
    rw [hen, S.instr, hi]
  refine ⟨?_, S.durable.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.dom]
    refine ⟨rfl, rfl, aloneX_wf, rfl, aloneX_runtime ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i l v hi; none_such ha hi
    · intro i l v hi; none_such ha hi
    · intro i l v hi; none_such ha hi
    · intro i c pc r v h npc hi; none_such ha hi
    · intro i c r v hi; none_such ha hi
    · intro i vp ps sz hi; none_such ha hi
    · intro i l v hi; none_such ha hi
    · intro i l v hi; none_such ha hi
    · intro i c pc nxt hi; none_such ha hi
    · intro i hi; none_such ha hi
    · intro i hi; none_such ha hi
    · intro i k v hi; none_such ha hi
    · intro i hi; none_such ha hi
    · intro i hi; none_such ha hi
    · intro _
      refine ⟨fun i j => i < j, fun i => Nat.lt_irrefl i, fun _ _ _ => Nat.lt_trans,
        fun i j hs => absurd hs (aloneX_noSc ha S.inside i), fun i j hs => absurd hs (aloneX_noSc ha S.inside i),
        ?_, ?_⟩
      · intro j h e a d w v hj h1
        exact absurd (Or.inl ⟨_, _, _, _, hj, h1⟩) (aloneX_noSc ha S.inside j)
      · intro j h e a d v hj h1
        exact absurd (Or.inl ⟨_, _, _, _, hj, h1⟩) (aloneX_noSc ha S.inside j)
    · intro i cell w hi; none_such ha hi
    · intro i l hi; none_such ha hi
    · intro i c d hi; none_such ha hi
    · intro i d hi; none_such ha hi
    · intro i l hi; none_such ha hi
    · intro i h e v hi; none_such ha hi
    · intro i h e hi; none_such ha hi
    · intro c
      have silent : ∀ {j c₀ hs shp}, (aloneX ds e).event j ≠ some (.preempt c₀ c hs shp) := by
        intro j c₀ hs shp hj; none_such ha hj
      by_cases hc : c = 0
      · subst hc
        refine ⟨[(0, e)], ⟨fun i e' h1 _ => ?_, fun p hp => ?_, List.pairwise_singleton _ _⟩, fun _ => ⟨?_, ?_, ?_⟩,
          fun ho => ?_⟩
        · obtain ⟨rfl, rfl⟩ := alone_at h1
          exact .head _
        · rcases List.mem_singleton.mp hp with rfl
          exact ⟨rfl, .inl ha.ctx⟩
        · exact .emit 0 _ rfl hcode he (alone_domain 0 0) rfl (.done _)
        · exact fun h => absurd rfl h
        · exact ⟨fun j _ _ _ hj => absurd hj silent, fun j _ _ _ hj => absurd hj silent⟩
        · rw [S.inside] at ho
          cases ho
      · refine ⟨[], ⟨fun i e' h1 h2 => ?_, fun p hp => (nomatch hp), .nil⟩, fun _ => ⟨.done _, ?_, ?_⟩, fun _ p hp =>
          (nomatch hp)⟩
        · obtain ⟨-, rfl⟩ := alone_at h1
          rcases h2 with ⟨h2, -⟩ | rfl | rfl
          · exact absurd (h2.symm.trans ha.ctx.1) hc
          · cases ha
          · cases ha
        · exact fun _ p hp => (nomatch hp)
        · exact ⟨fun j _ _ _ hj => absurd hj silent, fun j _ _ _ hj => absurd hj silent⟩
  · intro i c m hi; none_such ha hi
  · intro _ i c m hi; none_such ha hi
  · intro i h e' a d hi ho
    obtain ⟨-, rfl⟩ := alone_at hi
    rw [show e'.ctx = 0 from ha.ctx.1, S.inside] at ho
    cases ho
  · intro i l v hi; none_such ha hi
  · intro i c base size gen owner label kind purpose dur ly shp hi; none_such ha hi
  · intro i c base size gen owner label kind purpose dur ly shp content hi; none_such ha hi
  · intro i c d h a shp hi ho
    obtain ⟨-, rfl⟩ := alone_at hi
    rw [show c = 0 from ha.ctx.1, S.inside] at ho
    cases ho
  · intro i c d h shp hi ho
    obtain ⟨-, rfl⟩ := alone_at hi
    rw [show c = 0 from ha.ctx.1, S.inside] at ho
    cases ho

theorem brokenB_alone {j : Nat} (ds : List DeclLine) (ss : List Stmt) (e : Ev) {i : Instr} {t : Code → TCtl}
    (ht : testText ds ss = true) (hi : refInstr ds.length ss ds.length = some i) (ha : Alone e)
    (he : ∀ (h : Hw) (code : Code), Emits (aloneX ds e) h (fun _ => 1) 0 0
      ((TCtl.init code 0).atJoin code.joinAt) i e (t code))
    (hb : ¬ (stage.BList (refText ds ss) (refHw (refText ds ss) false true) (aloneX ds e)).getD j True) :
    BrokenB j := by
  obtain ⟨h1, h2, h3, h4⟩ := testText_iff ht
  refine ⟨_, _, fun h => ?_, refText_well h1, refHw_rows h1 h3 false true, rfl, rfl, rfl, rfl, rfl, _,
    alone_executes (solo_of h1 h2) false true ha hi (he _ _), hb⟩
  have h : accepts (refText ds ss) = true := h
  rw [h4] at h
  cases h

/-- No handle is held before the first event. -/
theorem alone_holds {c i : Nat} {h : Handle} : ¬ (aloneX ds e).Holds c h i := fun ⟨_, h1, _⟩ => alone_first h1

/-- A load through no handle. -/
def blindText : List Stmt := [.load (.num 0) (.num 0) (.num 0) .na 0 1, .stop]

def blindEv : Ev := .access ⟨0, 0, false⟩
  { ctx := 0, kind := .read, loc := 0, order := .na, value := 0, rf := none, width := 1, ty := 0 } none 1

theorem brokenB_blind {j : Nat} (hb : ¬ (stage.BList (refText [.budget 0 0] blindText)
    (refHw (refText [.budget 0 0] blindText) false true) (aloneX [.budget 0 0] blindEv)).getD j True) : BrokenB j :=
  brokenB_alone [.budget 0 0] blindText blindEv rfl rfl (.access rfl rfl rfl nofun rfl rfl)
    (fun _ _ => .load 0 0 0 .na 0 1 none 0 (1 <<< 64) rfl nofun
      (.inr ⟨fun _ _ _ _ _ _ _ h => Nat.not_lt_zero _ h.1, rfl⟩)) hb

theorem brokenB_1 : BrokenB 1 := brokenB_blind fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ := (h.1.1 0 _ _ _ _ rfl).2.2
  exact Nat.not_lt_zero _ h1

theorem brokenB_2 : BrokenB 2 := brokenB_blind fun h => by
  rcases h.1 0 _ 0 _ rfl ⟨rfl, rfl⟩ with h1 | ⟨_, ⟨_, _, _, _, h1, _⟩, _⟩
  · exact alone_holds h1.1
  · obtain ⟨-, h2⟩ := alone_at h1
    cases h2

theorem brokenB_26 : BrokenB 26 := brokenB_blind fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := h.1 0 _ _ _ _ rfl
  exact Nat.not_lt_zero _ h1

/-- A store that cites an answer that never came. -/
def unaskedText : List Stmt := [.store (.num 0) (.num 0) (.num 0) .na 0 1 (some (.num 0)), .stop]

theorem brokenB_5 : BrokenB 5 :=
  brokenB_alone [.budget 0 0] unaskedText (.access ⟨0, 0, false⟩
      { ctx := 0, kind := .write, loc := 0, order := .na, value := Bytes.set {} 0 0, rf := none, width := 1, ty := 0,
        label := joinLabel (joinLabel 0 0) (joinLabel 0 0) } (some 1) 1)
    rfl rfl (.access rfl rfl rfl nofun rfl rfl)
    (fun _ _ => .store 0 0 0 .na 0 1 (some 0) (some 1) none 0
      (.inr ⟨rfl, fun _ _ _ _ h => (alone_first h).elim⟩) rfl)
    fun h => by
      obtain ⟨_, _, h1, _⟩ := h.1 0 _ _ 1 _ rfl
      cases h1

theorem brokenB_7 : BrokenB 7 :=
  brokenB_alone [.budget 0 0] [.grant (.num 0) (.num 0) none, .stop]
    (.grant 0 0 ⟨0, 0, false⟩ none (joinLabel (joinLabel (1 <<< 64) 0) 0)) rfl rfl .grant
    (fun _ _ => .grant 0 0 none none rfl) fun h => alone_holds (h 0 _ _ _ _ _ rfl).1

theorem brokenB_23 : BrokenB 23 :=
  brokenB_alone [.budget 0 0] [.share (.num 0) (.num 0), .stop]
    (.share 0 0 ⟨0, 0, false⟩ (joinLabel (joinLabel (1 <<< 64) 0) 0)) rfl rfl .share
    (fun _ _ => .share 0 0) fun h => alone_holds (h 0 _ _ _ _ rfl).1

theorem brokenB_30 : BrokenB 30 :=
  brokenB_alone [.budget 0 0] [.spawn (.num 0) (.num 0) 0, .stop] (.spawn 0 0 0) rfl rfl .spawn
    (fun _ _ => .spawn 0 0 0) fun h => h.1 0 _ _ rfl

end Gabbro.Core.Lang.M0a
