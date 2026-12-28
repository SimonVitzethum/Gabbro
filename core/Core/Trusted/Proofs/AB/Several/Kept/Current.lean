module

public import Core.Trusted.Proofs.AB.Several.Kept.Again
public import Core.Trusted.Proofs.AB.Several.Kept.Public
public import Core.Trusted.Proofs.Answers.Mentions

/-
  The answer leg on B for several contexts (`Watch.answers`): what an effect depends on are answers that are the last
  their question got in the context that received them. No answer is replaced before the next crash, and a crash leaves
  the program none; the outside brings none into the shape of memory.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {t0 : Ctx → TCtl}
  {img ua : Nat → Nat} {c : Ctx} {n m i : Nat} {sh sh' : Shadow Nat} {t t' s : TCtl} {evs rest pre : List (Nat × Ev)}
  {ins : Instr} {e : Ev}

/-- Receipt `j` is the last answer a context of the program took to its question before `n`. -/
def LastHeard (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (n j : Nat) : Prop :=
  ∃ d msg, outside d = false ∧ x.event j = some (.recv d msg) ∧ TakenByB x code hw outside d msg.qid j n

/-- What a context names before `n` is current, and nothing before the last crash is still to be planted. -/
structure Names (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (n : Nat) (t : TCtl) (sh : Shadow Nat) :
    Prop where
  ans : Mentions (LastHeard x code hw outside n) sh
  msg : ∀ m a, t.msg m = some a → LastHeard x code hw outside n a.1
  sown : ∀ k, k < n → x.event k = some .crash → k ≤ sh.faultsTo

theorem Names.msgs {outside : Ctx → Bool} (H : Names x code hw outside n t sh) :
    ∀ m, ∀ a ∈ ((t.msg m).map Prod.fst).toList, LastHeard x code hw outside n a := by
  intro m a ha
  cases hm : t.msg m with
  | none => rw [hm] at ha; cases ha
  | some b => rw [hm] at ha; cases List.mem_singleton.mp ha; exact H.msg m b hm

theorem _root_.Gabbro.Core.Ref.Mentions.cleared {P : Nat → Prop} {dm : Nat} (h : Mentions P sh) :
    Mentions P (ShadowVisits.clearFor x n dm sh ins t t') := by
  cases ins with
  | alloc | allocS | allocP =>
    unfold ShadowVisits.clearFor
    dsimp only
    repeat' split
    all_goals first | exact h | exact h.clearMem _ _
  | erase => exact h.clearMem _ _
  | _ => exact h

theorem _root_.Gabbro.Core.Ref.Mentions.clearedEv {P : Nat → Prop} {dm : Nat} (h : Mentions P sh) :
    Mentions P (ShadowVisits.clearForEv x n dm sh e ins t t') := by
  unfold ShadowVisits.clearForEv
  split
  · exact h.cleared
  · exact h.cleared
  · exact h

theorem cleared_sown {dm : Nat} : (ShadowVisits.clearFor x n dm sh ins t t').faultsTo = sh.faultsTo := by
  cases ins with
  | alloc | allocS | allocP =>
    unfold ShadowVisits.clearFor
    dsimp only
    repeat' split
    all_goals rfl
  | _ => rfl

theorem clearedEv_sown {dm : Nat} : (ShadowVisits.clearForEv x n dm sh e ins t t').faultsTo = sh.faultsTo := by
  unfold ShadowVisits.clearForEv
  split
  · exact cleared_sown
  · exact cleared_sown
  · rfl

theorem step_sown {pc : Nat} {join : Option Nat} {post postCap : Reg → Nat} {msgAns : Reg → List Nat}
    {took : Option (Nat × Option Nat)} {words : List Nat} {freeLab ph phQ : Nat} :
    (sh.step pc ins join post postCap msgAns took words freeLab ph phQ).faultsTo = sh.faultsTo := by
  cases ins with
  | store => cases words <;> rfl
  | rmw op => cases words <;> cases op <;> rfl
  | take => cases took <;> rfl
  | _ => rfl

/-- The way with its answers. -/
theorem ShadowVisits.taken {outside : Ctx → Bool} {u : TCtl}
    (h : ShadowVisits x code hw outside c t sh evs u sh' rest) :
    ∀ tk, ∃ tk', TakenVisitsB x code hw c t tk evs u tk' rest := by
  induction h with
  | here h => exact fun tk => ⟨tk, .here h⟩
  | silent dm w h1 h2 h3 h4 h5 _ ih => exact fun tk => have ⟨tk', h⟩ := ih _; ⟨tk', .silent dm w h1 h2 h3 h4 h5 rfl h⟩
  | emit dm w h1 h2 h3 h4 h5 _ ih => exact fun tk => have ⟨tk', h⟩ := ih _; ⟨tk', .emit dm w h1 h2 h3 h4 h5 rfl h⟩
  | tick h1 h2 _ ih => exact fun tk => have ⟨tk', h⟩ := ih tk; ⟨tk', .tick h1 h2 h⟩
  | touch h1 h2 _ ih => exact fun tk => have ⟨tk', h⟩ := ih tk; ⟨tk', .touch h1 h2 h⟩
  | spec dm h1 h2 h3 h4 _ ih => exact fun tk => have ⟨tk', h⟩ := ih tk; ⟨tk', .spec dm h1 h2 h3 h4 h⟩
  | answer _ ih => exact fun tk => have ⟨tk', h⟩ := ih tk; ⟨tk', .answer h⟩
  | crash h1 h2 _ ih => exact fun _ => have ⟨tk', h⟩ := ih _; ⟨tk', .crash h1 h2 h⟩
  | glitch h1 h2 _ ih => exact fun tk => have ⟨tk', h⟩ := ih tk; ⟨tk', .glitch h1 h2 h⟩
  | glitchPc h1 h2 h3 _ ih => exact fun tk => have ⟨tk', h⟩ := ih tk; ⟨tk', .glitchPc h1 h2 h3 h⟩
  | stopCrash dm h1 h2 h3 h4 h5 h6 _ ih =>
    exact fun _ => have ⟨tk', h⟩ := ih _; ⟨tk', .stopCrash dm h1 h2 h3 h4 h5 h6 h⟩

/-- What the text of the program keeps of its answers in every context. -/
def Program (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Prop :=
  code.WritesFirst ∧ hw.stableHw = true ∧
    ∀ c, decl.outside c = false → ∃ Told : Nat → CSys → Prop, Recalls code decl hw dom c Told

section watch

variable (W : Watch code decl hw dom t0 img ua x) (hP : Program code decl hw dom)
include W hP

theorem Watch.still {j : Nat} (h : LastHeard x code hw decl.outside n j) (hm : n ≤ m)
    (hn : ∀ k, n ≤ k → k < m → x.event k ≠ some .crash) : LastHeard x code hw decl.outside m j :=
  have ⟨d, msg, h1, h2, h3⟩ := h
  have ⟨_, T⟩ := hP.2.2 d h1
  ⟨d, msg, h1, h2, W.remains h1 T hP.1 hP.2.1 h3 hm hn⟩

theorem Watch.onward (H : Names x code hw decl.outside n t sh) (hm : n ≤ m)
    (hn : ∀ k, n ≤ k → k < m → x.event k ≠ some .crash) : Names x code hw decl.outside m t sh :=
  ⟨H.ans.mono fun _ h => W.still hP h hm hn, fun m a h => W.still hP (H.msg m a h) hm hn, fun k hk he =>
    H.sown k (Nat.lt_of_not_le fun h => hn k h hk he) he⟩

/-- What the shape of memory takes over from other contexts is current. -/
theorem Watch.plants (h : Mentions (LastHeard x code hw decl.outside i) sh)
    (hs : ∀ k, k < i → x.event k = some .crash → k ≤ sh.faultsTo) :
    Mentions (LastHeard x code hw decl.outside i) (Shadow.plantTo x code hw decl.outside c i sh) ∧
      i ≤ (Shadow.plantTo x code hw decl.outside c i sh).faultsTo := by
  have S := W.several
  unfold Shadow.plantTo
  suffices key : ∀ (f : Shadow Nat → Nat → Shadow Nat), (∀ sh j, j < i → sh.faultsTo ≤ j →
      Mentions (LastHeard x code hw decl.outside i) sh → (∀ k, k < i → x.event k = some .crash → k ≤ sh.faultsTo) →
        Mentions (LastHeard x code hw decl.outside i) (f sh j) ∧ (f sh j).faultsTo = j + 1) →
      (∀ sh j, ¬ sh.faultsTo ≤ j → f sh j = sh) → ∀ m, m ≤ i →
        Mentions (LastHeard x code hw decl.outside i) ((List.range m).foldl f sh) ∧
          m ≤ ((List.range m).foldl f sh).faultsTo ∧ sh.faultsTo ≤ ((List.range m).foldl f sh).faultsTo by
    refine (fun h => ⟨h.1, h.2.1⟩) (key _ (fun sh j hj h1 h2 h3 => ?_) (fun sh j h => ite_eq_right h) i (Nat.le_refl _))
    rw [ite_eq_left h1]
    split
    · rename_i he
      exact (S.plain _ _ he).elim
    · rename_i e _ he
      split
      · rename_i hc
        refine ⟨⟨h2.ans, h2.cap, h2.ctl, h2.mem, ?_⟩, rfl⟩
        dsimp only
        split
        · exact h2.shape
        · rename_i ho
          have ho : decl.outside e.ctx = false := Bool.eq_false_iff.mpr fun h => ho ⟨h, W.shapeless he⟩
          intro a ha
          refine (List.mem_append.mp ha).elim (h2.shape a) fun ha => ?_
          obtain ⟨r, hr, h4⟩ := List.mem_filterMap.mp ha
          split at h4
          · rename_i d msg h5
            split at h4
            · rename_i h6
              cases h4
              obtain ⟨rfl, h6⟩ := h6
              refine W.still hP ⟨_, msg, ho, h5, h6⟩ (Nat.le_of_lt hj) fun k h7 h8 h9 => ?_
              have h10 := Nat.le_antisymm (Nat.le_trans (h3 k h8 h9) h1) h7
              subst h10
              rw [he] at h9
              cases h9
              cases hc
            · cases h4
          · cases h4
      · exact ⟨⟨h2.ans, h2.cap, h2.ctl, h2.mem, h2.shape⟩, rfl⟩
    · exact ⟨⟨h2.ans, h2.cap, h2.ctl, h2.mem, h2.shape⟩, rfl⟩
  intro f h1 h2 m hm
  induction m with
  | zero => exact ⟨h, Nat.zero_le _, Nat.le_refl _⟩
  | succ m ih =>
    obtain ⟨h3, h4, h5⟩ := ih (Nat.le_of_succ_le hm)
    rw [List.range_succ, List.foldl_append]
    change Mentions _ (f _ m) ∧ m + 1 ≤ (f _ m).faultsTo ∧ sh.faultsTo ≤ (f _ m).faultsTo
    by_cases h6 : ((List.range m).foldl f sh).faultsTo ≤ m
    · obtain ⟨h7, h8⟩ := h1 _ m hm h6 h3 fun k h9 h10 => Nat.le_trans (hs k h9 h10) h5
      rw [h8]
      exact ⟨h7, Nat.le_refl _, Nat.le_succ_of_le (Nat.le_trans h5 h6)⟩
    · rw [h2 _ _ h6]
      exact ⟨h3, Nat.lt_of_not_le h6, h5⟩

/-- A crash forgets every answer. -/
theorem Watch.forgets {lab capLab : Reg → Nat} (hs : i ≤ sh.faultsTo) (h0 : RestartTCtlOk code c t) :
    Names x code hw decl.outside (i + 1) t (sh.keepDur (fun l => match x.durRegion with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) lab capLab) := by
  refine ⟨⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun l a h => ?_,
    fun _ h => (by cases h)⟩, fun m a h => ?_, fun k hk _ => Nat.le_trans (Nat.le_of_lt_succ hk) hs⟩
  · rw [W.several.dur] at h
    cases h
  · rcases h0 with ⟨-, h2, -⟩ | rfl
    · rw [(h2 m).2.2.2.2.1] at h; cases h
    · cases h

/-- **Along every way through its code a context names current answers only.** -/
theorem Watch.names (hc : decl.outside c = false) {u : TCtl} (h0 : RestartTCtlOk code c s)
    (h : ShadowVisits x code hw decl.outside c t sh evs u sh' rest) :
    ∀ n pre, x.EventsOf c (pre ++ evs) → (∀ p ∈ pre, p.1 < n) → Left x c n evs →
      (∀ t₁ l l', evs = l ++ l' → Walks x code hw c (some t₁) (.run t) l → t₁.owed = none →
        Walks x code hw c (some t₁) (.run s) (pre ++ l)) → Names x code hw decl.outside n t sh →
      ∃ m, Left x c m rest ∧ Names x code hw decl.outside m u sh' := by
  have S := W.several
  -- to the next event
  have here : ∀ {n i : Nat} {e : Ev} {evs : List (Nat × Ev)} {t : TCtl} {sh : Shadow Nat}, Left x c n ((i, e) :: evs) →
      Names x code hw decl.outside n t sh → n ≤ i ∧ x.event i = some e ∧ Left x c (i + 1) evs ∧
        Names x code hw decl.outside i t sh := fun L H => by
    obtain ⟨-, h2, h3⟩ := L.drop S.wf (l := [])
    obtain ⟨h4, -, h5⟩ := L.next S.wf
    exact ⟨h4, h2, h3, W.onward hP H h4 fun k h6 h7 h8 => h5 k _ h6 h7 h8 (.inr (.inl rfl))⟩
  -- an event that changes no message
  have goes : ∀ {i : Nat} {e : Ev} {t t' : TCtl} {sh : Shadow Nat}, x.event i = some e → e ≠ .crash →
      Names x code hw decl.outside i t sh → t'.msg = t.msg → Names x code hw decl.outside (i + 1) t' sh :=
    fun he hn H hm => by
      have H := W.onward hP H (Nat.le_succ _) fun k h1 h2 h3 => by
        rw [Nat.le_antisymm (Nat.le_of_lt_succ h2) h1, he] at h3
        exact hn (Option.some.inj h3)
      exact ⟨H.ans, by rw [hm]; exact H.msg, H.sown⟩
  -- the events so far
  have more : ∀ {n i : Nat} {e : Ev} {pre : List (Nat × Ev)}, (∀ p ∈ pre, p.1 < n) → n ≤ i →
      ∀ p ∈ pre ++ [(i, e)], p.1 < i + 1 := fun h1 h2 p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (h1 p hp) h2)
    · rw [List.mem_singleton.mp hp]; exact Nat.lt_succ_self _
  have walk : ∀ {i : Nat} {e : Ev} {pre evs : List (Nat × Ev)} {t t' : TCtl},
      (∀ t₁ l l', (i, e) :: evs = l ++ l' → Walks x code hw c (some t₁) (.run t) l → t₁.owed = none →
        Walks x code hw c (some t₁) (.run s) (pre ++ l)) → Moves x code hw c i (.run t) e (.run t') →
      ∀ t₁ l l', evs = l ++ l' → Walks x code hw c (some t₁) (.run t') l → t₁.owed = none →
        Walks x code hw c (some t₁) (.run s) ((pre ++ [(i, e)]) ++ l) := fun h1 h2 t₁ l l' h h3 h4 => by
    rw [List.append_assoc]
    exact h1 t₁ _ l' (congrArg (_ :: ·) h) (.go _ _ _ _ _ h2 h3) h4
  induction h with
  | here => exact fun n _ _ _ L _ H => ⟨n, L, H⟩
  | @silent t t' u sh sh' ins evs rest dm w ho hi h1 h2 h3 hv ih =>
    intro n pre hE hp L G H
    subst h3
    obtain ⟨h4, L', h5⟩ := L.next S.wf
    have H := W.onward hP H h4 fun k h6 h7 h8 => h5 k _ h6 h7 h8 (.inr (.inl rfl))
    obtain ⟨k1, k2⟩ := W.plants hP (c := c) H.ans H.sown
    have hth := S.threaded _ _ hi
    refine ih _ pre hE (fun p h => Nat.lt_of_lt_of_le (hp p h) h4) L' (fun t₁ l l' hl h6 h7 => ?_)
      ⟨?_, ?_, fun k h6 _ => ?_⟩
    · obtain ⟨p, l, rfl⟩ := h6.owes nofun h7
      refine G t₁ _ l' hl (.ran _ _ _ ?_ h6) h7
      rw [show nextIndex x (p :: l) = nextIndex x evs by rw [hl]; rfl]
      exact ⟨ho, ins, t', dm, hi, h1, h2, rfl⟩
    · exact Mentions.cleared (k1.step H.msgs fun r h => by subst h; exact hth.elim)
    · intro r a ha
      by_cases ht : ∃ m z, ins = .take m z
      · obtain ⟨m, z, rfl⟩ := ht
        obtain ⟨_, T⟩ := hP.2.2 c hc
        have h1' := h1
        have hA : AtTick x c (nextIndex x evs) := by cases h1 <;> assumption
        cases h1 with
        | take _ _ j msg g1 g2 g3 =>
          replace ha : (if r = m then some (j, msg) else t.msg r) = some a := ha
          split at ha
          · cases ha
            obtain ⟨_, h7⟩ := hv.taken fun _ => none
            refine ⟨c, msg, hc, g1, W.found hc T hP.1 hP.2.1 hE h0
              (List.append_nil pre ▸ G t [] evs rfl (.done _ fun v h => by cases h; rfl) ho)
              ⟨ho, ⟨m, z, _, hi, g2.symm, h1', congrArg _ (ite_eq_left rfl)⟩, ⟨dm, h2⟩,
                fun i e l' hl => ?_⟩ (fun p h => Nat.lt_of_lt_of_le (hp p h) h4)
              (fun p h h' => absurd h' (Nat.not_lt.mpr (L'.is p h).1)) (S.wf.hbForward _ _ g3)⟩
            subst hl
            have h8 := (hE.2.1 (i, e) (List.mem_append_right _ List.mem_cons_self)).1
            exact h7.waits rfl rfl h8 (S.plain _ _ h8) hA
          · exact H.msg r a ha
        | takeNone =>
          replace ha : (if r = m then none else t.msg r) = some a := ha
          split at ha
          · cases ha
          · exact H.msg r a ha
      · exact H.msg r a (by cases h1 <;> first | exact ha | exact (ht ⟨_, _, rfl⟩).elim)
    · rw [cleared_sown, step_sown]
      exact Nat.le_trans (Nat.le_of_lt h6) k2
  | @emit t t' u sh sh' ins i e evs rest dm w ho hi h1 h2 h3 _ ih =>
    intro n pre hE hp L G H
    subst h3
    obtain ⟨h4, he, L', H⟩ := here L H
    obtain ⟨k1, k2⟩ := W.plants hP (c := c) H.ans H.sown
    have hth := S.threaded _ _ hi
    have hm : t'.msg = t.msg := by cases h1 <;> first | rfl | exact hth.elim
    have hn : e ≠ .crash := fun h => by subst h; cases h1
    refine ih _ (pre ++ [(i, e)]) (by rw [List.append_assoc]; exact hE) (more hp h4) L'
      (walk G (.inl (.emit _ _ _ _ dm ho hi h1 h2))) (goes he hn ⟨?_, H.msg, fun k h6 _ => ?_⟩ hm)
    · exact Mentions.clearedEv (k1.step H.msgs fun r h => by subst h; exact hth.elim)
    · rw [clearedEv_sown, step_sown]
      exact Nat.le_trans (Nat.le_of_lt h6) k2
  | tick h1 h2 _ ih =>
    intro n pre hE hp L G H
    obtain ⟨h4, he, L', H⟩ := here L H
    exact ih _ _ (by rw [List.append_assoc]; exact hE) (more hp h4) L' (walk G (.inl (.tick _ _ h1 h2)))
      (goes he nofun H rfl)
  | touch h1 h2 _ ih =>
    intro n pre hE hp L G H
    obtain ⟨h4, he, L', H⟩ := here L H
    exact ih _ _ (by rw [List.append_assoc]; exact hE) (more hp h4) L' (walk G (.inl (.touch _ _ h1 h2)))
      (goes he nofun H rfl)
  | spec dm h1 h2 h3 h5 _ ih =>
    intro n pre hE hp L G H
    obtain ⟨h4, he, L', H⟩ := here L H
    exact ih _ _ (by rw [List.append_assoc]; exact hE) (more hp h4) L'
      (walk G (.inl (.spec _ _ _ _ _ _ dm h1 h2 h3 (.inl h5)))) (goes he nofun H rfl)
  | answer _ ih =>
    intro n pre hE hp L G H
    obtain ⟨h4, he, L', H⟩ := here L H
    exact ih _ _ (by rw [List.append_assoc]; exact hE) (more hp h4) L' (walk G (.inl (.answer _ _)))
      (goes he nofun H rfl)
  | crash hc' h1 _ ih =>
    intro n pre hE hp L G H
    obtain ⟨h4, he, L', H⟩ := here L H
    rcases hc' with rfl | rfl
    swap
    · exact (S.plain _ _ he).elim
    exact ih _ _ (by rw [List.append_assoc]; exact hE) (more hp h4) L' (walk G (.inr ⟨rfl, _, h1, rfl⟩))
      (W.forgets hP (W.plants hP H.ans H.sown).2 h1)
  | glitch | glitchPc =>
    intro n pre hE hp L G H
    exact (S.plain _ _ (here L H).2.1).elim
  | @stopCrash t t0 u sh sh' i k e evs rest rest' dm ho hi h1 h2 hc' h3 _ ih =>
    intro n pre hE hp L G H
    obtain ⟨-, he, L'⟩ := L.drop S.wf (l := _ :: _)
    rcases hc' with rfl | rfl
    swap
    · exact (S.plain _ _ he).elim
    have h4 := (List.pairwise_append.mp (hE.sorted S.wf)).2.1
    have h5 : ∀ p ∈ (i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: evs, p.1 < k := by
      intro p h
      rw [← List.cons_append] at h4
      exact (List.pairwise_append.mp h4).2.2 p h _ List.mem_cons_self
    have hnk : n ≤ k := Nat.le_of_lt (Nat.lt_of_le_of_lt (L.is _ List.mem_cons_self).1 (h5 _ List.mem_cons_self))
    have H : Names x code hw decl.outside k t sh := by
      refine W.onward hP H hnk fun j h6 h7 h8 => ?_
      have h9 := L.all j _ h6 h8 (.inr (.inl rfl))
      rw [← List.cons_append] at h9
      rcases List.mem_append.mp h9 with h9 | h9
      · rcases List.mem_cons.mp h9 with h9 | h9
        · cases h9
        · rcases h2.1 _ h9 with ⟨_, h⟩ | h | h <;> cases h
      · rcases List.mem_cons.mp h9 with h9 | h9
        · cases h9; exact Nat.lt_irrefl _ h7
        · exact Nat.lt_asymm h7 ((List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_cons.mp h4).2).2.1).1 _
            h9)
    refine ih _ (pre ++ (i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ [(k, .crash)])) ?_ ?_ L' ?_
      (W.forgets hP (W.plants hP H.ans H.sown).2 h3)
    · rw [List.append_assoc, List.cons_append, List.append_assoc]
      exact hE
    · intro p h
      rcases List.mem_append.mp h with h | h
      · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (hp p h) hnk)
      rw [← List.cons_append] at h
      rcases List.mem_append.mp h with h | h
      · exact Nat.lt_succ_of_lt (h5 p h)
      · rw [List.mem_singleton.mp h]; exact Nat.lt_succ_self _
    · intro t₁ l l' hl h6 h7
      rw [List.append_assoc, List.cons_append, List.append_assoc]
      exact G t₁ _ l' (by rw [hl, List.cons_append, List.append_assoc]; rfl)
        (.go _ _ _ _ _ (.inl (.stop _ dm ho hi h1)) (.over h2.1 (.go _ _ _ _ _ (.inr ⟨rfl, _, h3, rfl⟩) h6)))
        h7

/-- **The answer leg on B for several contexts.** -/
theorem Watch.answers (hc : decl.outside c = false) (hE : x.EventsOf c evs) (h0 : RestartTCtlOk code c s)
    (h : ShadowVisits x code hw decl.outside c s (.start s.lab s.capLab) evs t sh ((i, e) :: rest)) :
    ∀ j ∈ (sh.at t.pc).deps ins (fun m => ((t.msg m).map Prod.fst).toList),
      LastHeard x code hw decl.outside i j := by
  have S := W.several
  obtain ⟨m, L, H⟩ := W.names hP hc h0 h 0 [] hE nofun (hE.left S.wf) (fun _ _ _ _ h _ => h)
    ⟨.start _ _, fun m a h => (by
      rcases h0 with ⟨-, h2, -⟩ | rfl
      · rw [(h2 m).2.2.2.2.1] at h; cases h
      · cases h), nofun⟩
  obtain ⟨h1, -, h2⟩ := L.next S.wf
  have H := W.onward hP H h1 fun k h3 h4 h5 => h2 k _ h3 h4 h5 (.inr (.inl rfl))
  exact (H.ans.at _).deps H.msgs

end watch

/-- And as the goal states it. -/
theorem answersCurrent_of {E : Execution → Prop} (hP : Program code decl hw dom)
    (hE : ∀ x, E x → ∃ t0 img ua, Watch code decl hw dom t0 img ua x) :
    AnswersCurrentB E code hw decl := by
  have key : ∀ {x c evs t0 u sh i e rest} (ins : Instr), E x → decl.outside c = false → x.EventsOf c evs →
      RestartTCtlOk code c t0 → ShadowVisits x code hw decl.outside c t0 (.start t0.lab t0.capLab) evs u sh
        ((i, e) :: rest) → ∀ j ∈ (sh.at u.pc).deps ins (fun m => ((u.msg m).map Prod.fst).toList), j = x.size + 1 ∨
        ∃ c' msg, x.event j = some (.recv c' msg) ∧
          (TakenByB x code hw decl.outside c' msg.qid j i ∨ decl.mayKeep msg.qid) :=
    fun ins hx ho hev h0 hv j hj =>
      have ⟨_, _, _, W⟩ := hE _ hx
      have ⟨d, msg, _, h1, h2⟩ := W.answers hP ho hev h0 hv j hj
      .inr ⟨d, msg, h1, .inl h2⟩
  exact ⟨fun x hx c evs t0 u sh i e rest ins w t' ho hev h0 hv _ _ _ => key ins hx ho hev h0 hv,
    fun x hx c evs t0 u sh i rest shp ho hev h0 hv _ _ => key .stop hx ho hev h0 hv⟩

end Gabbro.Core.Axiomatic
