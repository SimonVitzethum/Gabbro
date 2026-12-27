module
public import Core.Lang.M0a.Proofs.NonVacuous.Open
public import Core.Trusted.Proofs.AB.Read.Facts

@[expose] public section

/-!
What the premise `BlindAtF` asks of an adversary after a secret answer. `lowObs` shows no arrival of an answer above the
level, and the adversary may decide only from `lowObs`. So once it lets such an answer arrive, it sees what it saw
before, has to make the same choice again, and does nothing else for the rest of the run: no context acts after a secret
answer that is not the first event of the run.
-/

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {fresh : Bool} {ℓ : Nat}

/-- The choice lets an answer to `q` arrive at `c` that the observer at `ℓ` may not see. -/
def Hides (ℓ : Nat) (c : Ctx) (q : Nat) (ch : Choice) : Prop :=
  ∃ m : Msg, ch.1 = some (.env (.recv c m)) ∧ m.qid = q ∧ ¬ Flows m.label ℓ

/-- A choice that looks like a hidden arrival is one. -/
theorem Hides.of_match {c : Ctx} {q : Nat} {a b : Choice} (hb : Hides ℓ c q b) (h : PickMatch ℓ a b) :
    Hides ℓ c q a := by
  obtain ⟨m, h1, h2, h3⟩ := hb
  obtain ⟨g1, -, g2, g3, -⟩ := h
  rw [h1] at g1 g2
  have g4 := g3 g1 g2
  unfold pickOf at g4
  rw [h1] at g4
  simp only [if_neg h3] at g4
  split at g4
  · injection g4 with g4
    cases g4
  · injection g4 with g4
    cases g4
  · rename_i c' m' he
    split at g4
    · rw [he] at g4
      injection g4 with g4
      injection g4 with g4
      injection g4 with g5 g6
      subst g5 g6
      exact ⟨_, he, h2, h3⟩
    · rename_i hn
      injection g4 with g4
      injection g4 with g4
      injection g4 with g5 g6
      injection g6 with g6 _ _
      subst g5
      exact ⟨m', he, g6.trans h2, hn⟩
  · split at g4
    · rename_i he _
      rw [he] at g4
      injection g4 with g4
      injection g4 with g4
      cases g4
    · injection g4 with g4
      injection g4 with g4
      cases g4
  · rename_i h5 _
    exact absurd g4 (h5 _ _)

/-- After a hidden arrival a blind adversary lets the same question be answered for ever, where the arrival changes
    nothing in what it sees. -/
theorem blind_repeats {Obs : Type} {obs : List Choice → Obs} {A : Adversary} (hb : A.BlindAtF fresh decl u₀ ℓ obs)
    {h : List Choice} (hh : ReachedF fresh decl u₀ A h) {c : Ctx} {q : Nat} (he : Hides ℓ c q (A h))
    (hr : decl.random q = [])
    (inv : ∀ h', ReachedF fresh decl u₀ A h' → h <+: h' → Hides ℓ c q (A h') → obs (h' ++ [A h']) = obs h') :
    ∀ h', ReachedF fresh decl u₀ A h' → h <+: h' → obs h' = obs h ∧ Hides ℓ c q (A h') := by
  intro h' hh'
  induction hh' with
  | nil => intro hp; rw [List.prefix_nil.mp hp] at he ⊢; exact ⟨rfl, he⟩
  | @step h1 d hd h2 ih =>
    intro hp
    have reach := ReachedG.step d hd h2
    rcases List.prefix_concat_iff.mp hp with hp | hp
    · rw [← hp]; exact ⟨rfl, he⟩
    · obtain ⟨h3, h4⟩ := ih hp
      have h5 : rndF fresh decl (A h1).1 = none := by
        obtain ⟨m, g1, g2, -⟩ := h4
        rw [g1]
        cases fresh
        · rfl
        · simp only [rndF, randomDraw, g2, hr, if_true, Option.map_none]
      rw [h5] at reach ⊢
      have h6 := (inv h1 h2 hp h4).trans h3
      exact ⟨h6, he.of_match (hb _ _ reach hh h6)⟩

/-- An instruction runs with or without an answer that arrived. -/
theorem exec_answered {s : State} {c : Ctx} {l l' : Ctl} {d d' : Nat} {tl tl' : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} (h : Exec hw s c l d tl i r l') (rs ps : List (Ctx × Msg)) :
    ∃ r' l'', Exec hw { s with received := rs, prompted := ps } c l d' tl' i r' l'' := by
  cases h
  case clock => exact ⟨_, _, .clock _ _ rfl⟩
  case ctEq a b v h1 h2 => exact ⟨_, _, .ctEq _ _ _ v h1 h2⟩
  case branchNext h1 => exact ⟨_, _, .branchNext _ _ h1⟩
  case rmwFail g h1 => exact ⟨_, _, .rmwFail _ _ _ _ _ _ _ _ g h1⟩
  case lockWait h1 => exact ⟨_, _, .lockWait _ _ h1⟩
  case lock h1 h2 => exact ⟨_, _, .lock _ _ h1 h2⟩
  all_goals
    apply Exists.intro
    apply Exists.intro
    first
    | exact .allocFail ..
    | exact .allocSFail ..
    | exact .allocPFail ..
    | constructor
      done
    | constructor <;> assumption

theorem enabled_answered {u : CSys} {c : Ctx} (rs ps : List (Ctx × Msg))
    (h : Enabled code decl hw u c) :
    Enabled code decl hw ⟨{ u.ref with received := rs, prompted := ps }, u.ctl, u.uarch, u.timeline⟩ c := by
  obtain ⟨r, v, d, cell, w, rd, t, h⟩ := h
  cases h with
  | act h1 h2 h3 h4 h5 h6 =>
    obtain ⟨r', l', h7⟩ := exec_answered h6 rs ps
    exact ⟨_, _, _, _, _, _, _, .act h1 h2 h3 h4 h5 h7⟩

/-- The state after an answer. -/
def answered (u : CSys) (c : Ctx) (m : Msg) : CSys := ⟨(Step.recv c m).apply u.ref, u.ctl, u.uarch, u.timeline⟩

theorem enabled_same (u : CSys) (c' : Ctx) (m : Msg) :
    (fun c => Enabled code decl hw (answered u c' m) c) = fun c => Enabled code decl hw u c :=
  funext fun _ => propext ⟨fun h => enabled_answered (u := answered u c' m) u.ref.received u.ref.prompted h,
    fun h => enabled_answered _ _ h⟩

theorem changesOf_same {α : Type} {f : α} {t : Nat} : ∀ {l : List (α × Nat)}, (l.getLast?.map Prod.fst) = some f →
    changesOf (l ++ [(f, t)]) = changesOf l
  | [], h => by cases h
  | [a], h => by
    injection h with h
    have h1 : a.1 = f := h
    simp only [changesOf, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, if_pos h1]
  | a :: b :: l, h => by
    have h1 : ((b :: l).getLast?.map Prod.fst) = some f := by
      rw [List.getLast?_cons_cons] at h
      exact h
    have h2 := changesOf_same (t := t) h1
    rw [List.cons_append]
    unfold changesOf at h2 ⊢
    rw [List.foldr_cons, h2, List.foldr_cons (a := a)]

/-- An event whose look at the outside does not depend on the rest of the run. -/
def talk : Ev → Bool
  | .send .. | .ask .. | .recv .. | .tick .. | .touch .. | .endCtx .. => true
  | _ => false

section
variable {x x' : Execution} {c : Ctx} {m : Message}

theorem timeline_same (he : ∀ i, i < x.size → x'.event i = x.event i) {k : Nat} (hk : k ≤ x.size) :
    x'.timelineBefore k = x.timelineBefore k := by
  unfold Execution.timelineBefore
  refine List.filterMap_congr fun i hi => ?_
  rw [he i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk)]

theorem wall_same (hs : x'.size = x.size + 1) (he : ∀ i, i < x.size → x'.event i = x.event i)
    (hl : x'.event x.size = some (.recv c m)) (wall : List (Ctx × Nat) → Nat) {i : Nat} (hi : i < x.size) :
    x'.wallAt wall i = x.wallAt wall i := by
  have h1 : ((List.range x'.size).filter fun j => decide (i ≤ j ∧ ((x'.event j).bind Ev.tickOf).any fun p =>
      decide (p.1 = (x'.event i).elim 0 Ev.ctx))) =
      (List.range x.size).filter fun j => decide (i ≤ j ∧ ((x.event j).bind Ev.tickOf).any fun p =>
        decide (p.1 = (x.event i).elim 0 Ev.ctx)) := by
    rw [hs, List.range_succ, List.filter_append, he i hi]
    have h2 : ([x.size].filter fun j => decide (i ≤ j ∧ ((x'.event j).bind Ev.tickOf).any fun p =>
        decide (p.1 = (x.event i).elim 0 Ev.ctx))) = [] := by
      rw [List.filter_cons, hl, if_neg]
      · rfl
      · intro h
        exact absurd (decide_eq_true_iff.mp h).2 nofun
    rw [h2, List.append_nil]
    refine List.filter_congr fun j hj => ?_
    rw [he j (List.mem_range.mp hj)]
  unfold Execution.wallAt
  rw [h1, he i hi]
  split
  · refine congrArg wall (timeline_same he ?_)
    generalize hf : (List.range x.size).filter _ = f
    cases f with
    | nil => exact Nat.le_of_lt hi
    | cons a f =>
      have h3 : a ∈ (List.range x.size).filter _ := hf ▸ List.mem_cons_self
      exact List.mem_range.mp (List.mem_of_mem_filter h3)
  · exact congrArg wall (timeline_same he (Nat.le_of_lt hi))

/-- A hidden answer adds nothing to the outputs the observer sees. -/
theorem outputs_same (hs : x'.size = x.size + 1) (he : ∀ i, i < x.size → x'.event i = x.event i)
    (hl : x'.event x.size = some (.recv c m)) (hp : ∀ i e, i < x.size → x.event i = some e → talk e = true)
    (h : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (release : Ctx → Nat → Bool)
    (chan level : Nat → Nat) (isolated : Nat → Bool) (ℓ : Nat) :
    x'.lowOutputs h outside conf clearance release chan level isolated ℓ =
      x.lowOutputs h outside conf clearance release chan level isolated ℓ := by
  unfold Execution.lowOutputs
  rw [hs, List.range_succ, List.flatMap_append]
  have h1 : ([x.size].flatMap fun i =>
      (x'.obsOf h outside conf clearance release chan ℓ i (x'.event i)).toList.map (fun o => (o, x'.wallAt h.wall i)) ++
        (x'.viewOf outside level ℓ i).toList.map (fun o => (o, x'.timeAt h.wall isolated i))) = [] := by
    rw [List.flatMap_cons, List.flatMap_nil, hl]
    unfold Execution.viewOf
    rw [hl]
    rfl
  rw [h1, List.append_nil]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [he i hi, wall_same hs he hl h.wall hi]
  have h2 : x'.viewOf outside level ℓ i = none ∧ x.viewOf outside level ℓ i = none := by
    unfold Execution.viewOf
    rw [he i hi]
    cases h3 : x.event i with
    | none => exact ⟨rfl, rfl⟩
    | some e =>
      have h4 := hp i e hi h3
      cases e
      all_goals first
        | exact ⟨rfl, rfl⟩
        | cases h4
  rw [h2.1, h2.2]
  refine congrArg (fun o : Option Obs => o.toList.map _ ++ _) ?_
  cases h3 : x.event i with
  | none => rfl
  | some e =>
    have h4 := hp i e hi h3
    cases e
    all_goals first
      | rfl
      | cases h4

/-- Nor to the inputs. -/
theorem inputs_same (hs : x'.size = x.size + 1) (he : ∀ i, i < x.size → x'.event i = x.event i)
    (hl : x'.event x.size = some (.recv c m)) (hp : ∀ i e, i < x.size → x.event i = some e → talk e = true)
    {ℓ : Nat} (hm : ¬ Flows m.label ℓ) (outside : Ctx → Bool) (clearance : Ctx → Nat)
    (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) :
    x'.lowInputs outside clearance wall isolated ℓ = x.lowInputs outside clearance wall isolated ℓ := by
  unfold Execution.lowInputs
  rw [hs, List.range_succ, List.filterMap_append]
  have h1 : ([x.size].filterMap fun i =>
      (x'.inputOf outside clearance ℓ i (x'.event i)).map fun o => (o, x'.wallAt wall i)) = [] := by
    rw [List.filterMap_cons, hl]
    simp only [Execution.inputOf, if_neg hm, Option.map_none, List.filterMap_nil]
  rw [h1, List.append_nil]
  refine List.filterMap_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [he i hi, wall_same hs he hl wall hi]
  refine congrArg (Option.map _) ?_
  cases h3 : x.event i with
  | none => rfl
  | some e =>
    have h4 := hp i e hi h3
    cases e
    all_goals first
      | rfl
      | cases h4

end

/-- What an observer sees of a run of `M` does not change when an answer it may not see arrives: after a first event,
    where no event before touches memory. -/
theorem lowObs_same (M : CodeModel) (p : String) (h : Hw) {tr : List Choice} {l : Choice}
    (h0 : tr.getLast? = some l) {c : Ctx} {m : Msg} (hm : ¬ Flows m.label ℓ)
    (hp : ∀ e ∈ readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)), talk e = true) :
    M.lowObs p h ℓ (tr ++ [(some (.env (.recv c m)), answered l.2 c m)]) = M.lowObs p h ℓ tr := by
  have read : ∀ s ua, (M.readOfFrom p s ua (tr ++ [(some (.env (.recv c m)), answered l.2 c m)])).event =
      fun i => (readRun s [] (emitted CEv.emit (tr.map Prod.fst)) ++ [Ev.recv c (toMessage m)])[i]? := by
    intro s ua
    unfold CodeModel.readOfFrom
    rw [List.map_append, emitted, List.flatMap_append]
    show (fun i => (readRun s [] (_ ++ [Step.recv c m]))[i]?) = _
    rw [readRun_snoc]
    rfl
  have size : ∀ s ua, (M.readOfFrom p s ua (tr ++ [(some (.env (.recv c m)), answered l.2 c m)])).size =
      (M.readOfFrom p s ua tr).size + 1 := by
    intro s ua
    unfold CodeModel.readOfFrom
    rw [List.map_append, emitted, List.flatMap_append]
    show (readRun s [] (_ ++ [Step.recv c m])).length = _
    rw [readRun_snoc, List.length_append]
    rfl
  have he : ∀ i, i < (M.readOfFrom p (M.start p) (M.init p).uarch tr).size →
      (M.readOfFrom p (M.start p) (M.init p).uarch (tr ++ [(some (.env (.recv c m)), answered l.2 c m)])).event i =
        (M.readOfFrom p (M.start p) (M.init p).uarch tr).event i := by
    intro i hi
    rw [read]
    exact List.getElem?_append_left hi
  have hl : (M.readOfFrom p (M.start p) (M.init p).uarch (tr ++ [(some (.env (.recv c m)), answered l.2 c m)])).event
      (M.readOfFrom p (M.start p) (M.init p).uarch tr).size = some (.recv c (toMessage m)) := by
    rw [read]
    exact List.getElem?_concat_length
  have hq : ∀ i e, i < (M.readOfFrom p (M.start p) (M.init p).uarch tr).size →
      (M.readOfFrom p (M.start p) (M.init p).uarch tr).event i = some e → talk e = true :=
    fun i e _ h1 => hp e (List.mem_of_getElem? h1)
  unfold CodeModel.lowObs CodeModel.lowObsFrom
  refine Prod.ext (outputs_same (size _ _) he hl hq h _ _ _ _ _ _ h.isolated _) (Prod.ext ?_ (Prod.ext ?_
    (inputs_same (size _ _) he hl hq hm _ _ _ h.isolated)))
  · show sharedSeen h _ = sharedSeen h tr
    unfold sharedSeen
    rw [List.map_append]
    refine changesOf_same ?_
    rw [List.getLast?_map, h0]
    rfl
  · show enabledChanges _ _ h _ ℓ _ = enabledChanges _ _ h _ ℓ tr
    unfold enabledChanges
    have h1 : enabledSeen (M.code p) (M.decl p) h (M.init p) ℓ (tr ++ [(some (.env (.recv c m)), answered l.2 c m)]) =
        enabledSeen (M.code p) (M.decl p) h (M.init p) ℓ tr ++
          [((fun c => Enabled (M.code p) (M.decl p) h l.2 c), obsTimeA (M.decl p) h ℓ l.2)] := by
      unfold enabledSeen
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton]
      refine congr (congrArg _ (List.map_congr_left fun j hj => ?_)) ?_
      · rw [List.take_append_of_le_length (Nat.le_of_lt_succ (List.mem_range.mp hj))]
      · have h3 : (tr ++ [(some (CEv.env (.recv c m)), answered l.2 c m)]).take (tr.length + 1) =
            tr ++ [(some (CEv.env (.recv c m)), answered l.2 c m)] :=
          List.take_of_length_le (Nat.le_of_eq List.length_append)
        rw [h3]
        have h2 : lastState (M.init p) (tr ++ [(some (.env (.recv c m)), answered l.2 c m)]) = answered l.2 c m := by
          unfold lastState
          rw [List.getLast?_concat]
          rfl
        rw [h2, enabled_same]
        rfl
    rw [h1]
    refine changesOf_same ?_
    unfold enabledSeen
    rw [List.getLast?_map, List.range_succ, List.getLast?_concat]
    simp only [Option.map_some, List.take_length]
    unfold lastState
    rw [h0]
    rfl

/-- **A secret answer is the last thing that happens.** An adversary the leg speaks of, which decides from what the
    observer sees, lets a secret answer arrive after the first event of a run: then every later step of it is the
    arrival of an answer to the same question, no context ever acts again, and the observer sees nothing new. So
    `ProbNoninterferent` says nothing about what a program does with a secret answer it asked for. -/
theorem secret_answer_last (M : CodeModel) {p : String} {h h' : Hw} {A : Adversary}
    (hv : A.ValidF fresh (M.code p) (M.decl p) h' (M.init p))
    (hb : A.BlindAtF fresh (M.decl p) (M.init p) ℓ (M.lowObs p h ℓ)) {tr : List Choice} (h0 : tr ≠ [])
    (hh : ReachedF fresh (M.decl p) (M.init p) A tr) {c : Ctx} {q : Nat} (he : Hides ℓ c q (A tr))
    (hr : (M.decl p).random q = [])
    (hp : ∀ e ∈ readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)), talk e = true) :
    ∀ tr', ReachedF fresh (M.decl p) (M.init p) A tr' → tr <+: tr' →
      M.lowObs p h ℓ tr' = M.lowObs p h ℓ tr ∧ Hides ℓ c q (A tr') := by
  suffices key : ∀ tr', ReachedF fresh (M.decl p) (M.init p) A tr' → tr <+: tr' →
      (∀ e ∈ readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)), talk e = true) ∧
        M.lowObs p h ℓ tr' = M.lowObs p h ℓ tr ∧ Hides ℓ c q (A tr') from fun tr' h1 h2 => (key tr' h1 h2).2
  intro tr' hh'
  induction hh' with
  | nil => intro h1; exact absurd (List.prefix_nil.mp h1) h0
  | @step tr1 d hd h2 ih =>
    intro h3
    have reach := ReachedG.step d hd h2
    rcases List.prefix_concat_iff.mp h3 with h3 | h3
    · rw [← h3]; exact ⟨hp, rfl, he⟩
    obtain ⟨g1, g2, g3⟩ := ih h3
    obtain ⟨m, k1, k2, k3⟩ := g3
    have k4 : rndF fresh (M.decl p) (A tr1).1 = none := by
      rw [k1]
      cases fresh
      · rfl
      · simp only [rndF, randomDraw, k2, hr, if_true, Option.map_none]
    have k5 : withDrawF fresh (M.decl p) (lastState (M.init p) tr1) (A tr1) d = A tr1 := by
      cases fresh
      · rfl
      · simp only [withDrawF, withDraw, k1, randomDraw, k2, hr, if_true]
    have k6 := hv tr1 d h2 hd
    rw [k5, k1] at k6
    obtain ⟨l, k7⟩ : ∃ l, tr1.getLast? = some l := by
      cases h4 : tr1.getLast? with
      | some l => exact ⟨l, rfl⟩
      | none =>
        rw [List.getLast?_eq_none_iff.mp h4] at h3
        exact absurd (List.prefix_nil.mp h3) h0
    have k8 : A tr1 = (some (.env (.recv c m)), answered l.2 c m) := by
      refine Prod.ext k1 ?_
      show (A tr1).2 = _
      generalize (A tr1).2 = v at k6 ⊢
      rcases k6 with k6 | ⟨k6, -⟩
      · cases k6 with
        | env _ k9 =>
          have k11 := k9.2 ⟨nofun, nofun⟩
          have k12 : lastState (M.init p) tr1 = l.2 := by unfold lastState; rw [k7]; rfl
          rw [k12] at k11 ⊢
          rw [k11]
          rfl
      · cases k6
    rw [k4] at reach ⊢
    simp only [k8] at reach ⊢
    have k13 := lowObs_same M p h (c := c) k7 k3 g1
    refine ⟨fun e h5 => ?_, k13.trans g2, he.of_match (hb _ _ reach hh (k13.trans g2))⟩
    rw [List.map_append, emitted, List.flatMap_append] at h5
    change e ∈ readRun _ [] (_ ++ [Step.recv c m]) at h5
    rw [readRun_snoc] at h5
    rcases List.mem_append.mp h5 with h5 | h5
    · exact g1 e h5
    · rw [List.mem_singleton.mp h5]; rfl

end Gabbro.Core.Goal
