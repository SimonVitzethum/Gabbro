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

variable {p : Prog} {hw : Hw} {u v u₀ : CSys} {xs ys : List Exchange}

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

/-- Since its last start the program has done the exchanges `xs`. -/
def Stretch (p : Prog) (hw : Hw) (xs : List Exchange) (u : CSys) : Prop := ∃ w n,
  Begins (elaborateText p.text) (Decl.ofText p.text) hw w ∧ Goes (elaborateText p.text) (Decl.ofText p.text) hw n w xs u

theorem Stretch.step (h : Stretch p hw xs u) {e : Option CEv}
    (hs : CStep (elaborateText p.text) (Decl.ofText p.text) hw u e v) (hn : ¬ Crash e) :
    Stretch p hw (xs ++ seen (elaborateText p.text) u e) v := by
  obtain ⟨w, n, h1, h2⟩ := h
  obtain ⟨m, h3⟩ := h2.trans (.step hs hn (.refl v))
  rw [List.append_nil] at h3
  exact ⟨w, m, h1, h3⟩

/-- Where the program looks for an answer, it has not found it yet. -/
theorem Stretch.unanswered (hp : p.Accepted) (hw' : Selected p.text hw) (h : Stretch p hw xs u)
    (he : u.ref.ended 0 = false)
    {m z : Reg} (hi : (elaborateText p.text).instr (u.ctl 0).pc = some (.take m z)) :
    (u.ctl 0).reg z ∉ answered [] xs := by
  obtain ⟨w, n, h1, h2⟩ := h
  rcases hp.stands hw' h1 h2 with ⟨h3, _⟩ | ⟨S, h3, ⟨⟨j, h4, h5⟩, _⟩ | ⟨a, h4, h5⟩⟩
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
      obtain ⟨o, h7⟩ := hp.traceNew (h1.new _) (h4.cut (.take (w := none) nofun))
      rw [h6, h3.1.num z' (h4.regs _ (List.mem_append_right _ (.head _)))]
      exact steady_look (hp.steady h7)
    | more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        cases h5
    | _ => cases h5

/-- The answer is the last its question got. -/
def Now (sh : Shadow Ans) (a : Ans) : Prop := sh.taken a.qid = some a

/-- The shadow of the program names only answers that are current, each found by a look of this start. -/
structure Told (sh : Shadow Ans) (s : State) (ep : Nat) (l : Ctl) (xs : List Exchange) : Prop where
  ans : Mentions (Now sh) sh
  own : ∀ q a, sh.taken q = some a → q ∈ answered [] xs ∧ ∃ i m, a = .receipt 0 ep i m ∧ m.qid = q
  msg : ∀ m x, l.msg m = some x → l.taken m ≤ s.received.length ∧
    ∃ i, lastReceivedIdx s (l.taken m) (fun e => decide (e.1 = 0 ∧ e.2 = x)) = some (i, x) ∧ Now sh (.receipt 0 ep i x)

variable {sh sh' : Shadow Ans} {s s' : State} {ep : Nat} {l l' : Ctl}

theorem Told.msgs (h : Told sh s ep l xs) : ∀ m, ∀ a ∈ msgAnsOf s ep 0 l m, Now sh a := by
  intro m a ha
  rw [msgAnsOf] at ha
  cases hx : l.msg m with
  | none =>
    rw [hx] at ha
    cases ha
  | some x =>
    obtain ⟨_, i, h1, h2⟩ := h.msg m x hx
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
theorem Told.next (h : Told sh s ep l xs) (h1 : sh'.taken = sh.taken) (h2 : Mentions (Now sh) sh')
    (h3 : ∀ m x, l'.msg m = some x → l.msg m = some x ∧ l'.taken m = l.taken m)
    (h4 : s'.received = s.received ∨ ∃ e, s'.received = s.received ++ [e]) : Told sh' s' ep l' (xs ++ ys) where
  ans := h2.mono fun a ha => by rw [Now, h1]; exact ha
  own q a hq := by
    rw [h1] at hq
    obtain ⟨h5, h6⟩ := h.own q a hq
    exact ⟨by rw [answered_append]; exact answered_sub h5, h6⟩
  msg m x hx := by
    obtain ⟨h5, h6⟩ := h3 m x hx
    obtain ⟨h7, i, h8, h9⟩ := h.msg m x h5
    rw [h6]
    exact ⟨Nat.le_trans h7 (more_le h4), i, last_more h8 h7 h4, by rw [Now, h1]; exact h9⟩

/-- A look takes an answer no register depends on yet. -/
theorem Told.look (h : Told sh s ep l xs) {m : Reg} {z : Nat} (hz : z ∉ answered [] xs)
    (h1 : sh'.taken = fun x => if x = z then shownTagged s ep 0 z else sh.taken x) (h2 : Mentions (Now sh) sh')
    (h3 : l'.msg = upd l.msg m (shownAnswer s 0 z)) (h4 : l'.taken = upd l.taken m s.received.length)
    (h5 : s'.received = s.received) :
    Told sh' s' ep l' (xs ++ [.look z ((shownAnswer s 0 z).map Msg.payload)]) := by
  have more : ∀ a, Now sh a → Now sh' a := fun a ha => by
    rw [Now, h1]
    dsimp only
    rw [if_neg (show a.qid ≠ z from fun he => hz (he ▸ (h.own _ a ha).1))]
    exact ha
  have hr : s'.received = s.received ∨ ∃ e, s'.received = s.received ++ [e] := .inl h5
  refine ⟨h2.mono more, fun q a hq => ?_, fun k x hx => ?_⟩
  · rw [h1] at hq
    dsimp only at hq
    rw [answered_append]
    split at hq
    · rename_i he
      subst he
      rcases shown_spec s ep 0 q with ⟨h6, _⟩ | ⟨i, x, h6, h7, h8, _⟩
      · rw [h6] at hq
        cases hq
      · rw [h6] at hq
        cases hq
        rw [h7]
        exact ⟨List.mem_cons_self, i, x, rfl, h8⟩
    · obtain ⟨h6, h7⟩ := h.own q a hq
      exact ⟨answered_sub h6, h7⟩
  · rw [h3, upd] at hx
    rw [h4, upd, h5]
    split at hx
    · rename_i he
      rw [if_pos he]
      rcases shown_spec s ep 0 z with ⟨_, h6⟩ | ⟨i, y, h6, h7, h8, h9⟩
      · rw [h6] at hx
        cases hx
      · rw [h7] at hx
        cases hx
        refine ⟨Nat.le_refl _, i, last_more h9 (Nat.le_refl _) hr, ?_⟩
        rw [Now, h1]
        exact (if_pos h8).trans h6
    · rename_i he
      rw [if_neg he]
      obtain ⟨h7, i, h8, h9⟩ := h.msg k x hx
      exact ⟨h7, i, last_more h8 h7 hr, more _ h9⟩

variable {code : Code} {decl : Decl} {i : Instr} {r : Option Step} {d : Nat} {tl : List (Ctx × Nat)}

/-- Only a look fills a message register. -/
theorem exec_msgs (hf : InstrForm i) (ht : ∀ m z, i ≠ .take m z) (h : Exec hw s 0 l d tl i r l') :
    ∀ m x, l'.msg m = some x → l.msg m = some x ∧ l'.taken m = l.taken m := by
  cases h with
  | take m z => exact (ht m z rfl).elim
  | stop => exact fun _ _ h => by cases h
  | const | arith | jump | branchTaken | branchNext | load | store | send | ask | msgPayload | msgPresent | free |
  assert
    | allocS | allocSFail | allocSFresh => exact fun _ _ h => ⟨h, rfl⟩
  | _ => exact hf.elim

/-- No step of the program changes which answers have arrived. -/
theorem act_received (hf : ∀ i, code.instr (u.ctl 0).pc = some i → InstrForm i) {b rd : Bool} {d cell w : Nat}
    (h : CStep code decl hw u (some (.act 0 r b d cell w rd)) v) : v.ref.received = u.ref.received := by
  cases h with
  | act _ _ _ _ hi he =>
    have hf := hf _ hi
    show (applyOpt u.ref r).received = _
    cases he with
    | const | arith | jump | branchTaken | branchNext | load | store | send | ask | msgPayload | msgPresent | free |
    assert
      | allocS | allocSFail | allocSFresh | stop | take => rfl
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

/-- After a crash the program is at a start. -/
theorem crash_begins (hu : World decl hw.pageWords u.ref) (h : CStep code decl hw u (some (.env .crash)) v) :
    Begins code decl hw v := by
  cases h with
  | env _ h2 => exact .crash hu (h2.1 (.inl rfl))

theorem no_warm (hc : Calm decl hw) (h : CStep code decl hw u (some (.env .crashWarm)) v) : False := by
  cases h with
  | env h1 _ =>
    have := h1.2
    rw [hc.reset] at this
    cases this

/-- A crash leaves the shadow no answer: nothing of the program lies in durable memory. -/
theorem Told.crash {inDur : Nat → Bool} {lab capLab : Reg → Nat} (hd : ∀ x, inDur x = false)
    (hl : ∀ m, l.msg m = none) : Told (sh.keepDur inDur lab capLab) s ep l [] where
  ans := by
    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun x a ha => ?_,
      fun _ h => (by cases h)⟩
    replace ha : a ∈ if inDur x then sh.memAns x else [] := ha
    rw [hd x, if_neg Bool.false_ne_true] at ha
    cases ha
  own _ _ h := by cases h
  msg m x hx := by
    rw [hl] at hx
    cases hx

section current

variable (hp : p.Accepted) (hw' : Selected p.text hw)

include hp hw'

/-- Along a run of an accepted text the shadow names current answers only. -/
theorem Starts.told {tr : List (Option CEv × CSys)} (h : Starts p hw u₀)
    (ht : Trace (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u₀ tr) :
    ∀ k, k ≤ tr.length → Alive p hw (preState u₀ tr k) ∧ ∃ xs, Stretch p hw xs (preState u₀ tr k) ∧
      Told (shadowOf (elaborateText p.text) u₀ tr k 0) (preState u₀ tr k).ref (crashEpoch tr k)
        ((preState u₀ tr k).ctl 0) xs := by
  refine trace_follow (P := fun k u => Alive p hw u ∧ ∃ xs, Stretch p hw xs u ∧
    Told (shadowOf (elaborateText p.text) u₀ tr k 0) u.ref (crashEpoch tr k) (u.ctl 0) xs) ht
    ⟨h.alive, [], ⟨u₀, 0, h.begins, .refl u₀⟩, .start _ _, fun _ _ h => (by cases h), fun m x hx => ?_⟩
    fun k e hk hs hu => ?_
  · rw [h.begins.msg] at hx
    cases hx
  obtain ⟨h1, xs, h2, h3⟩ := hu
  obtain ⟨h4, h5⟩ := h1.step hp hw' hs
  by_cases hn' : e = some (.env .crash)
  · subst hn'
    have hu := h1.world hp hw'
    have hb := crash_begins hu hs
    refine ⟨h4, [], ⟨_, 0, hb, .refl _⟩, ?_⟩
    rw [shadowOf, hk]
    exact .crash (fun x => by rw [State.inDurable, hu.durable]) hb.msg
  have hn : ¬ Crash e := fun h => h.elim hn' fun h => no_warm (hp.calm hw') (h ▸ hs)
  refine ⟨h4, _, h2.step hs hn, ?_⟩
  rw [crashEpoch_same hk hn]
  have henv : ∀ r, e = some (.env r) → Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers
      (preState u₀ tr k).ref r := fun r hr => by
    subst hr
    exact h5.mild 0 r rfl
  by_cases ha : ∃ c r b d cell w rd, e = some (.act c r b d cell w rd)
  · obtain ⟨c, r, b, d, cell, w, rd, rfl⟩ := ha
    obtain ⟨rfl, i, _, _, h0, h6, h7, h8, h9⟩ := h1.wrote hp hw' hs
    have hr := act_received (fun i => hp.instrForm) hs
    obtain ⟨sh, words, fl, h10, h11⟩ := shadow_act hk h6 h7
    have h12 : Mentions (Now (shadowOf (elaborateText p.text) u₀ tr k 0)) sh := by
      rw [h10]
      exact h3.ans.step h3.msgs fun r h => by subst h; exact h7.elim
    have h13 : (shadowOf (elaborateText p.text) u₀ tr (k + 1) 0).taken = sh.taken ∧
        Mentions (Now (shadowOf (elaborateText p.text) u₀ tr k 0))
          (shadowOf (elaborateText p.text) u₀ tr (k + 1) 0) := by
      rcases h11 with h11 | ⟨b, n, h11⟩
      · rw [h11]
        exact ⟨rfl, h12⟩
      · rw [h11]
        exact ⟨rfl, h12.clearMem b n⟩
    by_cases hl : ∃ m z, i = .take m z
    · obtain ⟨m, z, rfl⟩ := hl
      have hz := h2.unanswered hp hw' h0 h6
      rw [seen, h6]
      generalize elaborateText p.text = code at *
      generalize (preState u₀ tr (k + 1)).ctl 0 = l' at *
      cases h9 with
      | take => exact h3.look hz (h13.1.trans (by rw [h10]; rfl)) h13.2 rfl rfl hr
    · have hl : ∀ m z, i ≠ .take m z := fun m z h => hl ⟨m, z, h⟩
      have h14 := exec_msgs h7 hl h9
      exact h3.next (h13.1.trans (by rw [h10]; exact step_taken h7.crew hl)) h13.2 h14 (.inl hr)
  · have ha : ∀ c r b d cell w rd, e ≠ some (.act c r b d cell w rd) :=
      fun c r b d cell w rd h => ha ⟨c, r, b, d, cell, w, rd, h⟩
    have hc := hp.calm hw'
    obtain ⟨h6, h7⟩ := idle_step (code := elaborateText p.text) hc hk hs hn' henv ha
    rw [h7, h6]
    refine h3.next rfl h3.ans (fun _ _ h => ⟨h, rfl⟩) (idle_received hs hn' henv ha fun s h => ?_)
    have h := restore_row (h ▸ hs)
    rw [hc.restore] at h
    cases h

/-- The answer leg on A from every start of an accepted text. -/
theorem Starts.current (h : Starts p hw u₀) :
    AnswersCurrent (CStep (elaborateText p.text) (Decl.ofText p.text) hw)
      (elaborateText p.text) u₀ (Decl.ofText p.text).outside := by
  intro tr ht k c r b d cell w rd ins hk hi a ha
  have hl : k < tr.length := by
    obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp hk
    exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨h1, xs, _, h3⟩ := h.told hp hw' ht k (Nat.le_of_lt hl)
  obtain ⟨rfl, _⟩ := h1.wrote hp hw' (ht.step_at hk)
  have h4 := (h3.ans.at _).deps h3.msgs a ha
  obtain ⟨_, i, m, rfl, _⟩ := h3.own _ a h4
  refine .inr ?_
  rw [takenBy]
  rw [if_neg (by rw [hp.meek.main]; exact Bool.false_ne_true)]
  exact h4

end current

end Gabbro.Core.Lang.M0a
