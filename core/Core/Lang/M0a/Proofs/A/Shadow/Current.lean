module

public import Core.Lang.M0a.Proofs.A.Shadow.Follow
public import Core.Lang.M0a.Proofs.A.Shadow.Newest
public import Core.Trusted.Proofs.Answers.AfterCrash

/-
  The answer leg on A: every effect depends only on answers that are the last their question got. Between two crashes a
  question is asked once and no look comes after the one that finds its answer, so no answer is ever replaced; a crash
  leaves the program no answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} {hw : Hw} {u v w u₀ : CSys}

theorem answered_sub : ∀ {A : List Nat} {t : List Exchange} {q : Nat}, q ∈ A → q ∈ answered A t
  | _, [], _, h => h
  | _, .look _ none :: t, _, h | _, .send .. :: t, _, h | _, .ask _ :: t, _, h | _, .room .. :: t, _, h
  | _, .start .. :: t, _, h | _, .wait _ :: t, _, h | _, .mark _ :: t, _, h | _, .require _ :: t, _, h
  | _, .hand .. :: t, _, h
  | _, .back _ :: t, _, h
  | _, .lock .. :: t, _, h | _, .unlock .. :: t, _, h =>
    answered_sub (t := t) h
  | _, .look _ (some _) :: t, _, h => answered_sub (t := t) (List.mem_cons_of_mem _ h)

theorem steady_look : ∀ {A : List Nat} {t : List Exchange} {q : Nat}, Steady A (t ++ [.look q none]) → q ∉ answered A t
  | _, [], _, h => h.1
  | _, .look _ none :: t, _, h => steady_look (t := t) h.2
  | _, .look _ (some _) :: t, _, h | _, .send .. :: t, _, h | _, .ask _ :: t, _, h | _, .room .. :: t, _, h
  | _, .start .. :: t, _, h | _, .wait _ :: t, _, h | _, .mark _ :: t, _, h | _, .require _ :: t, _, h
  | _, .hand .. :: t, _, h
  | _, .back _ :: t, _, h
  | _, .lock .. :: t, _, h | _, .unlock .. :: t, _, h =>
    steady_look (t := t) h

/-- The answer is the last its question got in the context that received it. -/
def Now (shs : Ctx → Shadow Ans) (a : Ans) : Prop :=
  ∃ c ep i m, a = .receipt c ep i m ∧ (shs c).taken m.qid = some a

/-- The shadows of the contexts name only answers that are current, each found by a look of this start: `tr c` are the
    exchanges of context `c` since then. -/
structure Told (shs : Ctx → Shadow Ans) (s : State) (ep : Nat) (l : Ctx → Ctl) (tr : Ctx → List Exchange) : Prop where
  ans : ∀ c, Mentions (Now shs) (shs c)
  own : ∀ c q a, (shs c).taken q = some a → q ∈ answered [] (tr c) ∧ ∃ i m, a = .receipt c ep i m ∧ m.qid = q
  msg : ∀ c m x, (l c).msg m = some x → (l c).taken m ≤ s.received.length ∧
    ∃ i, lastReceivedIdx s ((l c).taken m) (fun e => decide (e.1 = c ∧ e.2 = x)) = some (i, x) ∧
      Now shs (.receipt c ep i x)

variable {shs shs' : Ctx → Shadow Ans} {s s' : State} {ep : Nat} {l l' : Ctx → Ctl} {tr tr' : Ctx → List Exchange}
  {c d : Ctx}

theorem Told.msgs (h : Told shs s ep l tr) (c : Ctx) : ∀ m, ∀ a ∈ msgAnsOf s ep c (l c) m, Now shs a := by
  intro m a ha
  rw [msgAnsOf] at ha
  cases hx : (l c).msg m with
  | none =>
    rw [hx] at ha
    cases ha
  | some x =>
    obtain ⟨_, i, h1, h2⟩ := h.msg c m x hx
    rw [hx] at ha
    dsimp only at ha
    rw [h1] at ha
    rw [List.mem_singleton.mp ha]
    exact h2

theorem last_more {b i : Nat} {x : Msg} {f : Ctx × Msg → Bool} (h : lastReceivedIdx s b f = some (i, x))
    (hb : b ≤ s.received.length) (hr : s'.received = s.received ∨ ∃ e, s'.received = s.received ++ [e]) :
    lastReceivedIdx s' b f = some (i, x) := by
  rw [lastReceived_eq] at h ⊢
  rcases hr with hr | ⟨e, hr⟩
  · rw [hr]
    exact h
  · obtain ⟨j, h5, h6⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h7, h8⟩ := Option.map_eq_some_iff.mp h6
    rw [hr, last_push hb, h5, Option.bind_some, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h7).1, h7]
    exact congrArg some h8

theorem more_le (hr : s'.received = s.received ∨ ∃ e, s'.received = s.received ++ [e]) :
    s.received.length ≤ s'.received.length := by
  rcases hr with hr | ⟨e, hr⟩
  · rw [hr]
  · rw [hr, List.length_append]
    exact Nat.le_add_right _ _

/-- Every step but a look keeps it. -/
theorem Told.next (h : Told shs s ep l tr) (h1 : ∀ c, (shs' c).taken = (shs c).taken)
    (h2 : ∀ c, Mentions (Now shs) (shs' c))
    (h3 : ∀ c m x, (l' c).msg m = some x → (l c).msg m = some x ∧ (l' c).taken m = (l c).taken m)
    (h4 : s'.received = s.received ∨ ∃ e, s'.received = s.received ++ [e])
    (h5 : ∀ c, ∃ ys, tr' c = tr c ++ ys) : Told shs' s' ep l' tr' := by
  have more : ∀ a, Now shs a → Now shs' a := fun a ⟨c, e, i, m, h6, h7⟩ => ⟨c, e, i, m, h6, by rw [h1]; exact h7⟩
  refine ⟨fun c => (h2 c).mono more, fun c q a hq => ?_, fun c m x hx => ?_⟩
  · rw [h1] at hq
    obtain ⟨h6, h7⟩ := h.own c q a hq
    obtain ⟨ys, hy⟩ := h5 c
    exact ⟨by rw [hy, answered_append]; exact answered_sub h6, h7⟩
  · obtain ⟨h6, h7⟩ := h3 c m x hx
    obtain ⟨h8, i, h9, h10⟩ := h.msg c m x h6
    rw [h7]
    exact ⟨Nat.le_trans h8 (more_le h4), i, last_more h9 h8 h4, more _ h10⟩

/-- A look of context `d` takes an answer nothing depends on yet. -/
theorem Told.look (h : Told shs s ep l tr) {m : Reg} {z : Nat} (hz : z ∉ answered [] (tr d))
    (h1 : (shs' d).taken = fun x => if x = z then shownTagged s ep d z else (shs d).taken x)
    (h1' : ∀ c, c ≠ d → (shs' c).taken = (shs c).taken) (h2 : ∀ c, Mentions (Now shs) (shs' c))
    (h3 : (l' d).msg = upd (l d).msg m (shownAnswer s d z)) (h4 : (l' d).taken = upd (l d).taken m s.received.length)
    (h3' : ∀ c, c ≠ d → l' c = l c) (h5 : s'.received = s.received)
    (h6 : tr' d = tr d ++ [.look z ((shownAnswer s d z).map Msg.payload)]) (h6' : ∀ c, c ≠ d → tr' c = tr c) :
    Told shs' s' ep l' tr' := by
  have more : ∀ a, Now shs a → Now shs' a := fun a ⟨c, e, i, x, h7, h8⟩ => ⟨c, e, i, x, h7, by
    by_cases hcd : c = d
    · subst hcd
      rw [h1]
      dsimp only
      rw [if_neg (show x.qid ≠ z from fun he => hz (he ▸ (h.own c _ a h8).1))]
      exact h8
    · rw [h1' c hcd]
      exact h8⟩
  have hr : s'.received = s.received ∨ ∃ e, s'.received = s.received ++ [e] := .inl h5
  refine ⟨fun c => (h2 c).mono more, fun c q a hq => ?_, fun c k x hx => ?_⟩
  · by_cases hcd : c = d
    · subst hcd
      rw [h1] at hq
      dsimp only at hq
      rw [h6, answered_append]
      split at hq
      · rename_i he
        subst he
        rcases shown_spec s ep c q with ⟨h6, _⟩ | ⟨i, x, h6, h7, h8, _⟩
        · rw [h6] at hq
          cases hq
        · rw [h6] at hq
          cases hq
          rw [h7]
          exact ⟨List.mem_cons_self, i, x, rfl, h8⟩
      · obtain ⟨h6, h7⟩ := h.own c q a hq
        exact ⟨answered_sub h6, h7⟩
    · rw [h1' c hcd] at hq
      rw [h6' c hcd]
      exact h.own c q a hq
  · by_cases hcd : c = d
    · subst hcd
      rw [h3, upd] at hx
      rw [h4, upd, h5]
      split at hx
      · rename_i he
        rw [if_pos he]
        rcases shown_spec s ep c z with ⟨_, h6⟩ | ⟨i, y, h6, h7, h8, h9⟩
        · rw [h6] at hx
          cases hx
        · rw [h7] at hx
          cases hx
          refine ⟨Nat.le_refl _, i, last_more h9 (Nat.le_refl _) hr, c, ep, i, _, rfl, ?_⟩
          rw [h1]
          exact (if_pos h8).trans h6
      · rename_i he
        rw [if_neg he]
        obtain ⟨h7, i, h8, h9⟩ := h.msg c k x hx
        exact ⟨h7, i, last_more h8 h7 hr, more _ h9⟩
    · rw [h3' c hcd] at hx ⊢
      obtain ⟨h7, i, h8, h9⟩ := h.msg c k x hx
      exact ⟨by rw [h5]; exact h7, i, last_more h8 h7 hr, more _ h9⟩

variable {code : Code} {decl : Decl} {i : Instr} {r : Option Step}

/-- Only a look fills a message register. -/
theorem exec_msgs {k k' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} (hf : TeamForm i) (ht : ∀ m z, i ≠ .take m z)
    (h : Exec hw s c k n tl i r k') : ∀ m x, k'.msg m = some x → k.msg m = some x ∧ k'.taken m = k.taken m := by
  cases h with
  | take m z => exact (ht m z rfl).elim
  | stop => exact fun _ _ h => by cases h
  | const | arith | jump | branchTaken | branchNext | load | store | send | ask | msgPayload | msgPresent | free |
  assert
    | allocS | allocSFail | allocSFresh | spawn | spawnFail | join | mark | require | lock | lockWait | unlock | share
    | pick | grant => exact fun _ _ h => ⟨h, rfl⟩
  | _ => exact hf.elim

/-- No step of the program changes which answers have arrived. -/
theorem act_received (hf : ∀ i, code.instr (u.ctl c).pc = some i → TeamForm i) {b rd : Bool} {n cell w : Nat}
    (h : CStep code decl hw u (some (.act c r b n cell w rd)) v) : v.ref.received = u.ref.received := by
  cases h with
  | act _ _ _ _ hi he =>
    have hf := hf _ hi
    show (applyOpt u.ref r).received = _
    cases he with
    | const | arith | jump | branchTaken | branchNext | load | store | send | ask | msgPayload | msgPresent | free |
    assert
      | allocS | allocSFail | allocSFresh | stop | take | spawn | spawnFail | join | mark | require | lock | lockWait
      | unlock | share | pick | grant => rfl
    | _ => exact hf.elim

/-- Every other step but a crash brings at most one answer. -/
theorem idle_received {cs qs : List Nat} {e : Option CEv} (hs : CStep code decl hw u e v)
    (hn : e ≠ some (.env .crash)) (hm : ∀ r, e = some (.env r) → Mild decl.outside cs qs u.ref r)
    (ha : ∀ c r b d cell w rd, e ≠ some (.act c r b d cell w rd)) (hr : ∀ s, e ≠ some (.restore s)) :
    v.ref.received = u.ref.received ∨ ∃ x, v.ref.received = u.ref.received ++ [x] := by
  cases hs with
  | act => exact (ha _ _ _ _ _ _ _ rfl).elim
  | @env r ctl' h6 h7 =>
    have hm := hm r rfl
    cases r with
    | crash => exact (hn rfl).elim
    | recv c m => exact .inr ⟨(c, m), rfl⟩
    | alloc | access | free | send | ask | grant | share | endCtx | clause | allocFail | tick | touch | flushDev |
    writeBack | spec | noise | clockJump | spawn | spawnFail | join | mark | require | lockAcquire | lockWait |
    lockRelease => exact .inl rfl
    | _ => exact hm.elim
  | restore => exact (hr _ rfl).elim
  | _ => exact .inl rfl

theorem restore_row {x : Snap} (h : CStep code decl hw u (some (.restore x)) v) : hw.noRestore = false := by
  cases h
  assumption

theorem crashEpoch_same {tr : List (Option CEv × CSys)} {k : Nat} {e : Option CEv} (hk : (tr[k]?).map Prod.fst = some e)
    (hn : ¬ Crash e) : crashEpoch tr (k + 1) = crashEpoch tr k := by
  rw [crashEpoch, crashEpoch, List.range_succ, List.filter_append, List.length_append, List.filter_cons, hk]
  split
  · exact (hn (.inl (Option.some.inj (by assumption)))).elim
  · exact (hn (.inr (Option.some.inj (by assumption)))).elim
  · rfl

theorem no_warm (hc : Calm decl hw) (h : CStep code decl hw u (some (.env .crashWarm)) v) : False := by
  cases h with
  | env h1 _ =>
    have := h1.2
    rw [hc.reset] at this
    cases this

/-- A crash leaves the shadows no answer: nothing of the program lies in durable memory. -/
theorem Told.crash {inDur : Nat → Bool} {lab capLab : Ctx → Reg → Nat} (hd : ∀ x, inDur x = false)
    (hl : ∀ c m, (l c).msg m = none) : Told (fun c => (shs c).keepDur inDur (lab c) (capLab c)) s ep l tr where
  ans c := by
    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun x a ha => ?_,
      fun _ h => (by cases h)⟩
    replace ha : a ∈ if inDur x then (shs c).memAns x else [] := ha
    rw [hd x, if_neg Bool.false_ne_true] at ha
    cases ha
  own _ _ _ h := by cases h
  msg c m x hx := by
    rw [hl] at hx
    cases hx

section current

variable {G : Rig} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {see : Ctx → List Nat}

/-- No context looks for an answer it has found: what is decided of the lines of each. -/
def Rig.Looks (G : Rig) : Prop := ∀ c ∈ G.crew, ∀ {R tr o}, R.New (G.gifts c) → Lines R (G.tree c) tr o → Steady [] tr

variable (hG : G.Ok code decl hw ρ t W)

include hG

/-- Where a context looks for an answer, it has not found it yet. -/
theorem Rig.Looks.unanswered (hq : G.Looks) (h : Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see)
    (hs : u.ref.started c = true) (he : u.ref.ended c = false) {m z : Reg}
    (hi : code.instr (u.ctl c).pc = some (.take m z)) : (u.ctl c).reg z ∉ answered [] (tr c) := by
  have hg : ¬ G.AtGate tr c := fun hg => by
    obtain ⟨n, h1⟩ := h.at_gate hG.ok hs hg
    rw [hi] at h1
    cases h1
  obtain ⟨hm, hnew, ⟨h3, _⟩ | ⟨S, h3, ⟨⟨j, h4, h5⟩, _⟩ | ⟨a, h4, h5⟩⟩⟩ := h.stand hG.ok hG.calm hs hg
  · rw [he] at h3
    cases h3
  · rw [hi] at h4
    cases h4
    exact h5.elim
  · rw [hi] at h5
    have h5 := Option.some.inj h5
    cases a with
    | take m' z' =>
      injection h5 with _ h6
      have h7 := hq c hm hnew (h4.cut (.take (w := none) nofun))
      rw [h6, h3.1.num z' (hG.ok.regs c hm _ (h4.regs _ (List.mem_append_right _ (.head _))))]
      exact steady_look h7
    | more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        cases h5
    | _ => cases h5

/-- Along a run the shadows name current answers only. -/
theorem Rig.Alive.told {es : List (Option CEv × CSys)} (h : G.Alive code decl hw see u₀) (hq : G.Looks)
    (h0 : ∀ c m, (u₀.ctl c).msg m = none) (ht : Trace (CStep code decl hw) u₀ es) :
    ∀ k, k ≤ es.length → (∃ see, G.Alive code decl hw see (preState u₀ es k)) ∧
      ∃ w tr see, Crew G.toTeam (· ∈ G.crew) code decl hw w (preState u₀ es k) tr see ∧
        Told (shadowOf code u₀ es k) (preState u₀ es k).ref (crashEpoch es k) (preState u₀ es k).ctl tr := by
  refine trace_follow (P := fun k u => (∃ see, G.Alive code decl hw see u) ∧
    ∃ w tr see, Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see ∧
      Told (shadowOf code u₀ es k) u.ref (crashEpoch es k) u.ctl tr) ht
    ⟨⟨_, h⟩, ?_⟩ fun k e hk hs hu => ?_
  · obtain ⟨w, tr, h1, _⟩ := h.seg
    exact ⟨w, tr, _, h1, fun _ => .start _ _, fun _ _ _ h => (by cases h), fun c m x hx => by
      rw [h0] at hx; cases hx⟩
  obtain ⟨⟨see, h1⟩, w, tr, see', h2, h3⟩ := hu
  obtain ⟨h4, h5, _⟩ := h1.step hG hs
  refine ⟨⟨_, h4⟩, ?_⟩
  have hc := hG.calm
  by_cases hn' : e = some (.env .crash)
  · subst hn'
    obtain ⟨w', tr', h6, _⟩ := h4.seg
    refine ⟨w', tr', _, h6, ?_⟩
    rw [show shadowOf code u₀ es (k + 1) = fun c => (shadowOf code u₀ es k c).keepDur (preState u₀ es k).ref.inDurable
      ((preState u₀ es (k + 1)).ctl c).lab ((preState u₀ es (k + 1)).ctl c).capLab from
        funext fun c => by rw [shadowOf, hk]]
    exact .crash (fun x => by rw [State.inDurable, h2.world.durable]) fun c => (crash_starts hs c).2
  have hn : ¬ Crash e := fun h => h.elim hn' fun h => no_warm hc (h ▸ hs)
  obtain ⟨tr', h6, h7⟩ := h2.step hG.ok hc hs hn
  refine ⟨w, tr', _, h6, ?_⟩
  rw [crashEpoch_same hk hn]
  have more : ∀ c, ∃ ys, tr' c = tr c ++ ys := fun c => by
    rcases h7 with ⟨rfl, _⟩ | ⟨d, _, ev, _, _, _, _, rfl, _⟩
    · exact ⟨[], (List.append_nil _).symm⟩
    · rw [upd]
      split
      · rename_i hcd
        exact ⟨ev, by rw [hcd]⟩
      · exact ⟨[], (List.append_nil _).symm⟩
  by_cases ha : ∃ c r b d cell w rd, e = some (.act c r b d cell w rd)
  · obtain ⟨d, r, b, n, cell, y, rd, rfl⟩ := ha
    obtain ⟨_, i, _, _, h8, h9, h10, _, h11, h12⟩ := h1.wrote hG hs
    have he : (preState u₀ es k).ref.ended d = false := by cases hs; assumption
    have hr := act_received (fun i => hG.ok.form) hs
    obtain ⟨sh, words, fl, h13, h14⟩ := shadow_act hk h9 h10
    have h15 : Mentions (Now (shadowOf code u₀ es k)) sh := by
      rw [h13]
      exact (h3.ans d).step (h3.msgs d) fun r h => by subst h; exact h10.elim
    have h16 : (shadowOf code u₀ es (k + 1) d).taken = sh.taken := by
      rcases h14 with h14 | ⟨b, n, h14⟩ <;> rw [h14] <;> rfl
    have h17 : ∀ c, c ≠ d → (shadowOf code u₀ es (k + 1) c).taken = (shadowOf code u₀ es k c).taken := fun c hcd => by
      obtain ⟨m, xs, h18, _⟩ := shadow_other hk h9 hcd
      rw [h18]
    have h18 : ∀ c, Mentions (Now (shadowOf code u₀ es k)) (shadowOf code u₀ es (k + 1) c) := fun c => by
      by_cases hcd : c = d
      · rw [hcd]
        rcases h14 with h14 | ⟨b, n, h14⟩ <;> rw [h14]
        · exact h15
        · exact h15.clearMem b n
      · obtain ⟨m, xs, g1, g2⟩ := shadow_other hk h9 hcd
        have g3 := h3.ans c
        rw [g1]
        exact ⟨g3.ans, g3.cap, g3.ctl, g3.mem, fun a ha => (List.mem_append.mp ha).elim (g3.shape a) fun ha =>
          (h3.ans d).shapeAnsOf (h3.msgs d) a (g2 a ha)⟩
    by_cases hl : ∃ m z, i = .take m z
    · obtain ⟨m, z, rfl⟩ := hl
      have hz := hq.unanswered hG h2 h8 he h9
      generalize hv : (preState u₀ es (k + 1)).ctl = l' at *
      have h19 : (l' d).msg = upd ((preState u₀ es k).ctl d).msg m (shownAnswer (preState u₀ es k).ref d
          (((preState u₀ es k).ctl d).reg z)) ∧ (l' d).taken = upd ((preState u₀ es k).ctl d).taken m
            (preState u₀ es k).ref.received.length ∧ r = none ∧
              (l' d).pc = ((preState u₀ es k).ctl d).pc + 1 := by
        generalize l' d = k' at *
        cases h11
        exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨g1, g2, rfl, g3⟩ := h19
      refine h3.look hz (h16.trans (by rw [h13]; rfl)) h17 h18 g1 g2 h12 hr ?_ fun c hcd => ?_
      · rcases h7 with ⟨_, _, _, k0⟩ | ⟨d', i', ev, _, _, k1, _, rfl, _, _, _, _, _, _, k2, rfl⟩
        · rw [hv] at k0
          exact absurd ((k0 d).symm.trans g3) (Nat.ne_of_lt (Nat.lt_succ_self _))
        · cases k2
          rw [h9] at k1
          cases k1
          exact if_pos rfl
      · rcases h7 with ⟨rfl, _⟩ | ⟨d', i', ev, _, _, _, _, rfl, _, _, _, _, _, _, k2, _⟩
        · rfl
        · cases k2
          exact if_neg hcd
    · have hl : ∀ m z, i ≠ .take m z := fun m z h => hl ⟨m, z, h⟩
      have h19 := exec_msgs h10 hl h11
      refine h3.next (fun c => ?_) h18 (fun c => ?_) (.inl hr) more
      · by_cases hcd : c = d
        · rw [hcd]
          exact h16.trans (by rw [h13]; exact step_taken h10 hl)
        · exact h17 c hcd
      · by_cases hcd : c = d
        · rw [hcd]
          exact h19
        · rw [h12 c hcd]
          exact fun _ _ h => ⟨h, rfl⟩
  · have ha : ∀ c r b d cell w rd, e ≠ some (.act c r b d cell w rd) :=
      fun c r b d cell w rd h => ha ⟨c, r, b, d, cell, w, rd, h⟩
    have henv : ∀ r, e = some (.env r) → Mild decl.outside G.links G.questions (preState u₀ es k).ref r :=
      fun r hr => by
        subst hr
        exact h5.mild 0 r rfl
    obtain ⟨h8, h9⟩ := idle_step (code := code) hc hk hs hn' henv ha
    rw [funext h9, h8]
    refine h3.next (fun _ => rfl) h3.ans (fun _ _ _ h => ⟨h, rfl⟩) (idle_received hs hn' henv ha fun s h => ?_) more
    have h := restore_row (h ▸ hs)
    rw [hc.restore] at h
    cases h

/-- The answer leg on A for a program of several contexts: an answer an effect depends on, of whichever context, is the
    last its question got in the context that received it. -/
theorem Rig.Alive.current (h : G.Alive code decl hw see u₀) (hq : G.Looks) (h0 : ∀ c m, (u₀.ctl c).msg m = none) :
    AnswersCurrent (CStep code decl hw) code u₀ decl.outside := by
  intro es ht k c r b d cell w rd ins hk hi a ha
  have hl : k < es.length := by
    obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp hk
    exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨_, w, tr, _, h2, h3⟩ := h.told hG hq h0 ht k (Nat.le_of_lt hl)
  obtain ⟨c', _, i, m, rfl, h5⟩ := ((h3.ans c).at _).deps (h3.msgs c) a ha
  refine .inr ?_
  have h6 := h2.lined hG.ok hG.calm (c := c') fun hn => by
    have := (h3.own c' _ _ h5).1
    rw [hn] at this
    cases this
  rw [takenBy]
  rw [if_neg (by rw [hG.ok.inside c' h6.2.1]; exact Bool.false_ne_true)]
  exact h5

end current

/-- No context of a program in order looks for an answer it has found. -/
theorem Prog.Ok.looks (hp : p.Ok) : p.rig.Looks := fun c hc R tr o hR h => by
  obtain ⟨t, t', o, rfl, h1, h2⟩ := hp.parts hc hR h
  have h3 : Still t := fun x hx q a he => by
    rcases h1.mem x hx with h | h <;> rw [he] at h <;> exact h.elim
  obtain ⟨h4, h5⟩ := h3.steady []
  refine steady_join h4 ?_
  rw [h5]
  rcases h2 with rfl | ⟨_, _, h2, _⟩
  · exact trivial
  · exact hp.steadyAt hc h2

/-- The answer leg on A from every start of an accepted text. -/
theorem Starts.current (hp : p.Ok) (hw' : Selected p.text hw) (h : Starts p hw u₀) :
    AnswersCurrent (CStep (elaborateText p.text) (Decl.ofText p.text) hw)
      (elaborateText p.text) u₀ (Decl.ofText p.text).outside :=
  (h.rig hp hw').current (hp.rig hw') hp.looks fun c m => (h.begins.ctl c).elim (fun h => (h.2.1 m).2.2.2.2.1) fun h =>
    by rw [h]; rfl

end Gabbro.Core.Lang.M0a
