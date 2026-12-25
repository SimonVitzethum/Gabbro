module

public import Core.Trusted.Proofs.Solo.Answers
public import Core.Trusted.Proofs.Solo.Shade
public import Core.Lang.M0a.Proofs.A.Shadow.Shade
public import Core.Lang.M0a.Proofs.B.Kept

/-
  The answer leg of B: every effect depends only on answers that are the last their question got (`goal_answersB`,
  `goal_answersBFrom`). A question is asked once and nothing looks for its answer after it was found, so no answer is
  ever replaced; a crash leaves the program no answer, and the outside brings none into the shape of memory.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

theorem answered_more : ∀ {A : List Nat} {t : List Exchange} {q : Nat}, q ∈ A → q ∈ answered A t
  | _, [], _, h => h
  | _, .look _ none :: t, _, h | _, .send .. :: t, _, h | _, .ask _ :: t, _, h | _, .room .. :: t, _, h
  | _, .start .. :: t, _, h | _, .wait _ :: t, _, h | _, .mark _ :: t, _, h | _, .require _ :: t, _, h
  | _, .hand .. :: t, _, h
  | _, .back _ :: t, _, h
  | _, .lock .. :: t, _, h | _, .unlock .. :: t, _, h =>
    answered_more (t := t) h
  | _, .look _ (some _) :: t, _, h => answered_more (t := t) (List.mem_cons_of_mem _ h)

/-- Nothing looks for an answer it found. -/
theorem look_once : ∀ {A : List Nat} {t : List Exchange} {q : Nat}, Steady A (t ++ [.look q none]) → q ∉ answered A t
  | _, [], _, h => h.1
  | _, .look _ none :: t, _, h => look_once (t := t) h.2
  | _, .look _ (some _) :: t, _, h | _, .send .. :: t, _, h | _, .ask _ :: t, _, h | _, .room .. :: t, _, h
  | _, .start .. :: t, _, h | _, .wait _ :: t, _, h | _, .mark _ :: t, _, h | _, .require _ :: t, _, h
  | _, .hand .. :: t, _, h
  | _, .back _ :: t, _, h
  | _, .lock .. :: t, _, h | _, .unlock .. :: t, _, h =>
    look_once (t := t) h

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n m : Nat} {t t' : TCtl} {tk tk' : Nat → Option Nat}
  {sh sh' : Shadow Nat}

/-- Receipt `j` is the answer the program took last for its question. -/
def Newly (x : Execution) (tk : Nat → Option Nat) (j : Nat) : Prop :=
  ∃ m, x.event j = some (.recv 0 m) ∧ tk m.qid = some j

/-- The program names only answers it took last for their question, each found by a look since the last start. -/
structure Heard (p : Prog) (x : Execution) (n : Nat) (t : TCtl) (tk : Nat → Option Nat) (sh : Shadow Nat) :
    Prop where
  path : ∃ z len M0 M tr, Joined p x n t z len M0 M tr ∧ ∀ q, tk q ≠ none → q ∈ answered [] tr
  ans : Mentions (Newly x tk) sh
  msg : ∀ m a, t.msg m = some a → Newly x tk a.1
  past : ∀ q j, tk q = some j → j < n

theorem Heard.msgs (H : Heard p x n t tk sh) : ∀ m, ∀ a ∈ ((t.msg m).map Prod.fst).toList, Newly x tk a := by
  intro m a ha
  cases hm : t.msg m with
  | none => rw [hm] at ha; cases ha
  | some b => rw [hm] at ha; cases List.mem_singleton.mp ha; exact H.msg m b hm

theorem Heard.new (hp : p.Accepted) (h : RestartTCtlOk (elaborateText p.text) 0 t) (hz : n = 0 ∨ x.Down (n - 1))
    (ht : x.Tidy n) (hs : Mentions (Newly x fun _ => none) sh) : Heard p x n t (fun _ => none) sh := by
  obtain ⟨z, len, M0, M, tr, J⟩ := Joined.new hp h hz ht
  refine ⟨⟨z, len, M0, M, tr, J, fun _ h => absurd rfl h⟩, hs, fun m a h' => ?_, fun _ _ h => by cases h⟩
  rcases h with ⟨-, h2, -⟩ | rfl
  · rw [(h2 m).2.2.2.2.1] at h'; cases h'
  · cases h'

/-- The program does nothing. -/
theorem Heard.idle (S : Solo x hw) (H : Heard p x n t tk sh) (hn : n ≤ m)
    (h : ∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of 0) : Heard p x m t tk sh := by
  obtain ⟨z, len, M0, M, tr, J, h1⟩ := H.path
  refine ⟨⟨z, len, M0, M, tr, J.still S hn fun k h1 h2 => ?_, h1⟩, H.ans, H.msg,
    fun q j h => Nat.lt_of_lt_of_le (H.past q j h) hn⟩
  cases he : x.event k with
  | none => exact ⟨.of_none he, fun _ h => by cases h⟩
  | some e => exact ⟨.of_other he (h k e h1 h2 he), fun q h' => h k e h1 h2 he (by cases h'; exact .inl ⟨rfl, rfl⟩)⟩

/-- An event of the program that changes no cell and asks nothing. -/
theorem Heard.calm (S : Solo x hw) (H : Heard p x n t tk sh) {e : Ev} (he : x.event n = some e) (h : Ev.Calm e)
    (hq : ∀ q, e ≠ .ask 0 q) (h1 : t'.pc = t.pc) (h2 : t'.reg = t.reg) (h3 : t'.msg = t.msg) (h4 : t'.cap = t.cap) :
    Heard p x (n + 1) t' tk sh := by
  obtain ⟨z, len, M0, M, tr, J, h5⟩ := H.path
  exact ⟨⟨z, len, M0, M, tr, (J.calm S he h hq).same h1 h2 h3 h4, h5⟩, H.ans, by rw [h3]; exact H.msg,
    fun q j h => Nat.lt_succ_of_lt (H.past q j h)⟩

theorem mentions_clear {P : Nat → Prop} {dm : Nat} {ins : Instr} (h : Mentions P sh) :
    Mentions P (ShadowVisits.clearFor x n dm sh ins t t') := by
  cases ins with
  | alloc | allocS | allocP =>
    unfold ShadowVisits.clearFor
    dsimp only
    repeat' split
    all_goals first | exact h | exact h.clearMem _ _
  | erase => exact h.clearMem _ _
  | _ => exact h

theorem mentions_clearEv {P : Nat → Prop} {dm : Nat} {ins : Instr} {e : Ev} (h : Mentions P sh) :
    Mentions P (ShadowVisits.clearForEv x n dm sh e ins t t') := by
  unfold ShadowVisits.clearForEv
  split
  · exact mentions_clear h
  · exact mentions_clear h
  · exact h

theorem Solo.no_fault (S : Solo x hw) (i l v : Nat) : x.event i ≠ some (.fault l v) := fun h => by
  rcases S.ev _ _ h with h | h | h <;> cases h

theorem mentions_plant (S : Solo x hw) {code : Code} {out : Ctx → Bool} (Q : OnlyMain x out) {P : Nat → Prop}
    (h : Mentions P sh) : Mentions P (Shadow.plantTo x code hw out 0 n sh) := by
  obtain ⟨h1, h2, h3, h4⟩ := Shadow.plantTo_same (code := code) (hw := hw) (outside := out) (c := 0)
    (Solo.no_fault S) n sh
  exact ⟨by rw [h1]; exact h.ans, by rw [h2]; exact h.cap, by rw [h3]; exact h.ctl, by rw [h4]; exact h.mem,
    by rw [S.plant_shape Q]; exact h.shape⟩

/-- A crash forgets every answer. -/
theorem mentions_crash (S : Solo x hw) {P : Nat → Prop} {lab capLab : Reg → Nat} :
    Mentions P (sh.keepDur (fun l => match x.durRegion with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) lab capLab) := by
  refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun l a h => ?_,
    fun _ h => (by cases h)⟩
  rw [S.dur] at h
  cases h

/-- An instruction without an event names no answer but those before it, or takes the one of a question the program has
    not found yet. -/
theorem Heard.silent (hp : p.Accepted) (R : Ran p hw t0 x) (S : Solo x hw) {out : Ctx → Bool}
    (Q : OnlyMain x out) (H : Heard p x n t tk sh) {ins : Instr} {dm : Nat} {o : Pending}
    {words : List Nat} {join : Option Nat} {post postCap : Reg → Nat} {freeLab ph phQ : Nat}
    (ho : t.owed = none) (h1 : (elaborateText p.text).instr t.pc = some ins)
    (h2 : Axiomatic.Silent x hw.hash 0 n (t.atJoin (elaborateText p.text).joinAt) ins t') (h3 : x.DomainAt 0 n dm)
    (h4 : o = ⟨ins, t.view x n ins, t.touchOf x n t' ins, hw.timingCell dm, x.uarchAt n (hw.timingCell dm), false⟩) :
    Heard p x n { t' with owed := some o } (takenStepB x tk ins t t') (ShadowVisits.clearFor x n dm
      ((Shadow.plantTo x (elaborateText p.text) hw out 0 n sh).step t.pc ins join post postCap
        (fun m => ((t.msg m).map Prod.fst).toList) (tookB t t' ins) words freeLab ph phQ) ins t t') := by
  have hf := hp.instrForm h1
  have hm := (mentions_plant S Q (code := elaborateText p.text) (n := n) H.ans).step (i := ins) (pc := t.pc)
    (join := join) (post := post) (postCap := postCap) (took := tookB t t' ins) (words := words)
    (freeLab := freeLab) (ph := ph) (phQ := phQ) H.msgs
    fun r h => by subst h; exact hf.elim
  obtain ⟨z, len, M0, M, tr, J, h5⟩ := H.path
  -- a take
  have look : ∀ {m q : Reg} (b : Option (Nat × Message)), (elaborateText p.text).instr t.pc = some (.take m q) →
      (∀ a, b = some a → x.event a.1 = some (.recv 0 a.2) ∧ a.2.qid = t.reg q ∧ a.1 < n) → t'.pc = t.pc + 1 →
      t'.reg = t.reg → t'.cap = t.cap → t'.msg = (fun r => if r = m then b else t.msg r) →
      ∀ {sh' : Shadow Nat}, Mentions (Newly x tk) sh' → Heard p x n { t' with owed := some o }
        (fun qq => if qq = t.reg q then (t'.msg m).map Prod.fst else tk qq) sh' := by
    intro m q b hi hb e1 e2 e3 e4 sh' hs
    have hb' : (t'.msg m).map Prod.fst = b.map Prod.fst := by rw [e4]; exact congrArg _ (if_pos rfl)
    rw [hb']
    have J' := J.look (t' := t') hi b (fun a h => ⟨(hb a h).1, (R.msgs _ _ _ (hb a h).1).2⟩) e1 e2 e3 e4
    obtain ⟨o', h6⟩ := (J.stand hp (s := .take m q) hi).2 _ _ (.take (w := none) nofun)
    have h7 := look_once (hp.steady h6)
    have more : ∀ j, Newly x tk j → Newly x (fun qq => if qq = t.reg q then b.map Prod.fst else tk qq) j :=
      fun j ⟨a, h8, h9⟩ => ⟨a, h8, by
        dsimp only
        rw [if_neg fun h => h7 (by rw [J.num, ← h]; exact h5 _ (by rw [h9]; nofun))]
        exact h9⟩
    refine ⟨⟨z, _, M0, _, _, J'.same rfl rfl rfl rfl, fun qq h => ?_⟩, hs.mono more, fun r a h => ?_, fun qq j h => ?_⟩
    · rw [answered_append]
      split at h
      · rename_i hq
        subst hq
        cases b with
        | none => exact absurd rfl h
        | some a => exact List.mem_cons_self
      · exact answered_more (h5 _ h)
    · change t'.msg r = some a at h
      rw [e4] at h
      dsimp only at h
      split at h
      · subst h
        exact ⟨a.2, (hb a rfl).1, if_pos (hb a rfl).2.1⟩
      · exact more _ (H.msg r a h)
    · split at h
      · obtain ⟨a, h8, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hb a h8).2.2
      · exact H.past _ _ h
  -- any other instruction
  have rest : takenStepB x tk ins t t' = tk → t'.msg = t.msg → Heard p x n { t' with owed := some o }
      (takenStepB x tk ins t t') (ShadowVisits.clearFor x n dm
        ((Shadow.plantTo x (elaborateText p.text) hw out 0 n sh).step t.pc ins join post postCap
          (fun m => ((t.msg m).map Prod.fst).toList) (tookB t t' ins) words freeLab ph phQ) ins t t') := by
    intro e1 e2
    obtain ⟨M', ev, J'⟩ := J.ran hp R ⟨ho, ins, t', dm, h1, h2, h3, congrArg (fun o => { t' with owed := some o }) h4⟩
    rw [e1]
    exact ⟨⟨z, _, M0, M', _, J', fun q h => by rw [answered_append]; exact answered_more (h5 q h)⟩, mentions_clear hm,
      fun m a h => H.msg m a (by rw [← e2]; exact h), H.past⟩
  cases h2 with
  | take m q j msg h6 h7 h8 =>
    exact look (some (j, msg)) h1 (fun a h => by cases h; exact ⟨h6, h7, R.wf.hbForward _ _ h8⟩) rfl rfl rfl rfl hm
  | takeNone m q => exact look none h1 (fun _ h => by cases h) rfl rfl rfl rfl hm
  | hash | pick | flushTiming => exact hf.elim
  | _ => exact rest rfl rfl

/-- An instruction with an event takes no answer. -/
theorem Heard.emit (hp : p.Accepted) (S : Solo x hw) {out : Ctx → Bool}
    (Q : OnlyMain x out) (H : Heard p x n t tk sh) {ins : Instr} {dm : Nat}
    {dur : Instr → Nat} {o : Option Pending} {e : Ev} {words : List Nat} {join : Option Nat} {post postCap : Reg → Nat}
    {freeLab ph phQ : Nat} (he : x.event n = some e) (h1 : (elaborateText p.text).instr t.pc = some ins)
    (h2 : Axiomatic.Emits x hw dur 0 n (t.atJoin (elaborateText p.text).joinAt) ins e t') :
    Heard p x (n + 1) { t' with owed := o } (takenStepB x tk ins t t') (ShadowVisits.clearForEv x n dm
      ((Shadow.plantTo x (elaborateText p.text) hw out 0 n sh).step t.pc ins join post postCap
        (fun m => ((t.msg m).map Prod.fst).toList) (tookB t t' ins) words freeLab ph phQ) e ins t t') := by
  have hf := hp.instrForm h1
  have hm := (mentions_plant S Q (code := elaborateText p.text) (n := n) H.ans).step (i := ins) (pc := t.pc)
    (join := join) (post := post) (postCap := postCap) (took := tookB t t' ins) (words := words)
    (freeLab := freeLab) (ph := ph) (phQ := phQ) H.msgs
    fun r h => by subst h; exact hf.elim
  obtain ⟨z, len, M0, M, tr, J, h5⟩ := H.path
  obtain ⟨⟨N, ev, J'⟩, -⟩ := J.emit hp S he h1 h2
  have key : takenStepB x tk ins t t' = tk ∧ t'.msg = t.msg := by
    cases h2 <;> first | exact ⟨rfl, rfl⟩ | exact hf.elim
  rw [key.1]
  exact ⟨⟨z, _, M0, N, _, J'.same rfl rfl rfl rfl, fun q h => by rw [answered_append]; exact answered_more (h5 q h)⟩,
    mentions_clearEv hm, fun m a h => H.msg m a (by rw [← key.2]; exact h),
    fun q j h => Nat.lt_succ_of_lt (H.past q j h)⟩

section Walk

variable (hp : p.Accepted) (hs : Selected p.text hw)
include hp hs

/-- Along every walk of its code the program names only answers it took last for their question. -/
theorem Ran.heard (R : Ran p hw t0 x) {t u : TCtl}
    {sh sh' : Shadow Nat} {evs rest : List (Nat × Ev)}
    (h : ShadowVisits x (elaborateText p.text) hw (Decl.ofText p.text).outside 0 t sh evs u sh' rest) :
    ∀ n tk, Left x 0 n evs →
      Heard p x n t tk sh → ∃ tk' m, TakenVisitsB x (elaborateText p.text) hw 0 t tk evs u tk' rest ∧ Left x 0 m rest ∧
        Heard p x m u tk' sh' := by
  have S := R.solo hp hs
  have Q : OnlyMain x (Decl.ofText p.text).outside := fun _ _ => R.others hp hs
  have ht := (R.dutiful hp hs).tidy
  have hf := (hp.calm hs).cpuFaults
  -- the program does nothing before the next event
  have here : ∀ {n i : Nat} {e : Ev} {evs : List (Nat × Ev)} {t : TCtl} {tk : Nat → Option Nat} {sh : Shadow Nat},
      Left x 0 n ((i, e) :: evs) → Heard p x n t tk sh →
        x.event i = some e ∧ Left x 0 (i + 1) evs ∧ Heard p x i t tk sh := fun L H => by
    obtain ⟨-, h2, h3⟩ := L.drop R.wf (l := [])
    obtain ⟨h4, -, h5⟩ := L.next R.wf
    exact ⟨h2, h3, H.idle S h4 h5⟩
  have anew : ∀ {k : Nat} {e : Ev} {t₀ : TCtl} {sh : Shadow Nat}, x.event k = some e → e = .crash ∨ e = .crashWarm →
      RestartTCtlOk (elaborateText p.text) 0 t₀ → Heard p x (k + 1) t₀ (fun _ => none) (sh.keepDur (fun l =>
        match x.durRegion with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) t₀.lab t₀.capLab) := fun he hc h0 =>
    .new hp h0 (.inr (by rcases hc with rfl | rfl; exacts [.inl he, .inr he])) (ht _) (mentions_crash S)
  induction h with
  | here h => exact fun n tk L H => ⟨tk, n, .here h, L, H⟩
  | silent dm w ho hi h1 h2 h3 _ ih =>
    intro n tk L H
    obtain ⟨h4, L', h5⟩ := L.next R.wf
    subst h3
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' ((H.idle S h4 h5).silent hp R S Q ho hi h1 h2 rfl)
    exact ⟨tk', m, .silent dm _ ho hi h1 h2 rfl rfl h6, h7⟩
  | emit dm w ho hi h1 h2 h3 _ ih =>
    intro n tk L H
    obtain ⟨he, L', H'⟩ := here L H
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' (H'.emit hp S Q he hi h1)
    exact ⟨tk', m, .emit dm w ho hi h1 h2 h3 rfl h6, h7⟩
  | tick h1 h2 _ ih =>
    intro n tk L H
    obtain ⟨he, L', H'⟩ := here L H
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' (H'.calm S he trivial nofun rfl rfl rfl rfl)
    exact ⟨tk', m, .tick h1 h2 h6, h7⟩
  | touch h1 h2 _ ih =>
    intro n tk L H
    obtain ⟨he, L', H'⟩ := here L H
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' (H'.calm S he trivial nofun rfl rfl rfl rfl)
    exact ⟨tk', m, .touch h1 h2 h6, h7⟩
  | spec dm h1 h2 h3 h4 _ ih =>
    intro n tk L H
    obtain ⟨he, L', H'⟩ := here L H
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' (H'.calm S he trivial nofun rfl rfl rfl rfl)
    exact ⟨tk', m, .spec dm h1 h2 h3 h4 h6, h7⟩
  | answer _ ih =>
    intro n tk L H
    obtain ⟨he, L', H'⟩ := here L H
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' (H'.calm S he trivial nofun rfl rfl rfl rfl)
    exact ⟨tk', m, .answer h6, h7⟩
  | crash hc h0 _ ih =>
    intro n tk L H
    obtain ⟨he, L', -⟩ := here L H
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' (anew he hc h0)
    exact ⟨tk', m, .crash hc h0 h6, h7⟩
  | glitch h | glitchPc h => rw [hf] at h; cases h
  | stopCrash dm ho hi h1 h2 hc h0 _ ih =>
    intro n tk L H
    obtain ⟨-, he, L'⟩ := L.drop R.wf (l := _ :: _)
    obtain ⟨tk', m, h6, h7⟩ := ih _ _ L' (anew he hc h0)
    exact ⟨tk', m, .stopCrash dm ho hi h1 h2 hc h0 h6, h7⟩

/-- The answer leg over the executions of an accepted text, from any start. -/
theorem answers_current {E : Execution → Prop} (hE : ∀ x, E x → ∃ t0, Ran p hw t0 x) :
    AnswersCurrentB E (elaborateText p.text) hw (Decl.ofText p.text).outside := by
  have main := (hp.calm hs).main
  have key : ∀ {x c evs t0 u sh i e rest} (ins : Instr), E x → (Decl.ofText p.text).outside c = false →
      x.EventsOf c evs → RestartTCtlOk (elaborateText p.text) c t0 →
      ShadowVisits x (elaborateText p.text) hw (Decl.ofText p.text).outside c t0 (.start t0.lab t0.capLab) evs u sh
        ((i, e) :: rest) → e.ctx = c → e.ofHw = false →
      ∀ j ∈ (sh.at u.pc).deps ins (fun m => ((u.msg m).map Prod.fst).toList), j = x.size + 1 ∨
        ∃ c' msg, x.event j = some (.recv c' msg) ∧
          TakenByB x (elaborateText p.text) hw (Decl.ofText p.text).outside c' msg.qid j i := by
    intro x c evs t0 u sh i e rest ins hx ho hev h0 hv hc hh j hj
    obtain ⟨_, R⟩ := hE x hx
    have he := (hev.2.1 _ (hv.suffix.mem List.mem_cons_self)).1
    have : c = 0 := by
      by_cases h : c = 0
      · exact h
      · have := R.others hp hs he hh (by rw [hc]; exact h)
        rw [hc, ho] at this
        cases this
    subst this
    obtain ⟨tk, m, h1, h2, H⟩ := R.heard hp hs hv 0 _ (hev.left R.wf)
      (.new hp h0 (.inl rfl) ((R.dutiful hp hs).tidy 0) (.start _ _))
    obtain ⟨h3, -, h4⟩ := h2.next R.wf
    have H := H.idle (R.solo hp hs) h3 h4
    obtain ⟨a, h5, h6⟩ := (H.ans.at _).deps H.msgs j hj
    obtain ⟨pre, rfl⟩ := hv.suffix
    obtain ⟨-, h7, h8⟩ := List.pairwise_append.mp (hev.sorted R.wf)
    refine .inr ⟨0, a, h5, .inr ⟨main, H.past _ _ h6, _, _, _, _, tk, hev, h0, h1,
      fun q hq' => ?_, fun q hq' hn => ?_, h6⟩⟩
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp h7).1 q hq')
    · rcases List.mem_append.mp hq' with hq' | hq'
      · exact h8 q hq' _ List.mem_cons_self
      · exact absurd hq' hn
  exact ⟨fun x hx c evs t0 u sh i e rest ins w t' ho hev h0 hv _ _ hem =>
      key ins hx ho hev h0 hv hem.own.1 hem.own.2,
    fun x hx c evs t0 u sh i rest shp ho hev h0 hv _ _ => key .stop hx ho hev h0 hv rfl rfl⟩

end Walk

section Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
include ha he

/-- Current answers in B, from the canonical start. -/
theorem goal_answersB : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p).outside := by
  intro t h hac hr _ _
  obtain ⟨p, hp, rfl, hs, hc, h1, -⟩ := on_text M ha he hac hr
  rw [hc]
  exact answers_current hp hs fun x hx => h1 x hx

/-- Current answers in B, from every free start. -/
theorem goal_answersBFrom : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
      AnswersCurrentB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside := by
  intro t h hac hr _ _ t0 img ua0 _
  obtain ⟨p, hp, rfl, hs, hc, -, h1⟩ := on_text M ha he hac hr
  rw [hc]
  exact answers_current hp hs fun x hx => h1 t0 img ua0 x hx

end Goal

end Gabbro.Core.Lang.M0a
