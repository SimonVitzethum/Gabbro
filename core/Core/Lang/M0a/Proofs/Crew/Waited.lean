module

public import Core.Lang.M0a.Proofs.Crew.Joined

/-
  A context that was started is waited for: the statements with several blocks, and whole bodies.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {g : Decls} {num : Numbers} {vars vars' : List Slot} {s s1 s' : Vals} {b e h k t : Body} {p q : Place}
  {ws : List Place} {tr t1 t2 : List Exchange} {o : Outcome} {x : Name}

section cases

theorem joins_alt {c : Cond} (iht : JoinsAll g num t) (ihe : JoinsAll g num e) (ih : JoinsAll g num k) :
    JoinsAll g num (.alt c t e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check, hs.length] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨us, h1, hc⟩ := bind_ok hc
  obtain ⟨us', h2, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨vs, h3, hc⟩ := bind_ok hc
  obtain ⟨vs', h4, hc⟩ := bind_ok hc
  have rest : ∀ {s1 : Vals} {t2 : List Exchange}, (∃ q ∈ us' ++ vs', Shapes q.vars s1) → Run num s1 k t2 o →
      After2 ws s1 t2 o := fun hq hr => by
    split at hc
    · rename_i h0
      obtain ⟨q, hq, _⟩ := hq
      rw [h0] at hq
      cases hq
    · rename_i h0
      rw [h0] at hq
      obtain ⟨m, h5, hc⟩ := bind_ok hc
      exact after2_ways ih hc (fun q hq s h => h.merge h5 (List.mem_cons.mp hq)) hq hr
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | @alt _ _ _ b _ _ _ _ _ _ _ hr hk =>
    cases b with
    | true =>
      obtain ⟨⟨w, hw, h5⟩, h6⟩ := joins_leave iht h1 hs h2 hr
      exact .seq h6 (rest ⟨w, List.mem_append_left _ hw, h5⟩ hk)
    | false =>
      obtain ⟨⟨w, hw, h5⟩, h6⟩ := joins_leave ihe h3 hs h4 hr
      exact .seq h6 (rest ⟨w, List.mem_append_right _ hw, h5⟩ hk)
  | @altStop _ _ b _ _ _ _ _ _ hr ho =>
    refine ⟨fun s' he => by rw [he] at ho; exact ho.elim, ?_⟩
    cases b with
    | true => exact (iht h1 hs hr).2
    | false => exact (ihe h3 hs hr).2

theorem loopWay_shape {invs : List Cond} {m : Num} {w : Place} {u : Unit} (h : loopWay invs m p w = .ok u) :
    skeleton p.vars = skeleton w.vars := by
  obtain ⟨_, h1, _⟩ := bind_ok h
  exact (beq_iff_eq.mp (need_ok h1)).symm

theorem loopHead_shape {c : Cond} {invs : List Cond} {m : Num} {xs : List Name} (h : loopHead g c invs m xs p = .ok q) :
    skeleton q.vars = skeleton p.vars := by
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨f, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact forget_skeleton xs f _

theorem joins_loop {c : Cond} {invs : List Cond} {m : Num} (ihb : JoinsAll g num b) (ih : JoinsAll g num k) :
    JoinsAll g num (.loop c invs m b k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨q, h1, hc⟩ := bind_ok hc
  obtain ⟨q', h2, hc⟩ := bind_ok hc
  obtain ⟨us, h3, hc⟩ := bind_ok hc
  obtain ⟨vs, h4, hc⟩ := bind_ok hc
  obtain ⟨_, h5, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  replace hs := hs.congr (loopHead_shape h1)
  have body : ∀ {s : Vals}, Shapes q.vars s → Shapes q'.vars s := fun h => by rw [loopBody_vars h2]; exact h
  generalize hl : Body.loop c invs m b k = l at hr
  induction hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | loopEnd _ _ hr => cases hl; exact ih hc hs hr
  | loopPass _ _ _ hr _ _ _ _ _ ih' =>
    cases hl
    obtain ⟨⟨w, hw, h6⟩, h7⟩ := joins_leave ihb h3 (body hs) (by rw [← hs.length]; exact h4) hr
    exact .seq h7 (ih' (h6.congr (loopWay_shape (forM_ok h5 w hw))) rfl)
  | loopStop _ _ _ hr ho =>
    cases hl
    exact ⟨fun s' he => by rw [he] at ho; exact ho.elim, (ihb h3 (body hs) hr).2⟩
  | loopWrong => exact after2_no nofun nofun
  | _ => cases hl

theorem joins_start {on : Form.start.on = true} {j f : Name} {es : List Num} (ihe : JoinsAll g num e)
    (ih : JoinsAll g num k) : JoinsAll g num (.more .start on [j, f] es b e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨us, h1, hc⟩ := bind_ok hc
  obtain ⟨_, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | startCut => exact after2_no nofun nofun
  | startHeld => exact after2_no nofun nofun
  | startRefusedOn => exact after2_no nofun nofun
  | startRefused hr => exact .next (fun _ _ => id) (startsOf_began _ false) (joins_never ihe h1 (need_ok h2) hs hr)
  | started hr =>
    refine .seq (s1 := (j, .ctx (num j)) :: s) (fun c h => .inr ?_)
      (ih hc (hs.cons (y := ⟨j, _, _⟩) h3 fun _ _ => rfl) hr)
    rcases h with ⟨y, h⟩ | h
    · exact ⟨y, List.mem_cons_of_mem _ h⟩
    · rw [startsOf_began, if_pos rfl] at h
      rw [List.mem_singleton.mp h]
      exact ⟨j, List.mem_cons_self⟩

theorem joins_wait {on : Form.wait.on = true} {j : Name} {es : List Num} (ih : JoinsAll g num k) :
    JoinsAll g num (.more .wait on [j] es b e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  have hc : k.check g { p with vars := goneSlot p.vars j } = .ok ws := by
    split at hc
    · obtain ⟨_, _, hc⟩ := bind_ok hc
      exact hc
    · cases hc
    · cases hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | @waited _ _ _ _ _ _ _ c _ _ hj hr =>
    refine .seq (t1 := [.wait c]) (fun d h => ?_) (ih hc (hs.put (fun _ => rfl) fun _ h => by cases h) hr)
    rcases h with ⟨y, h⟩ | h
    · rcases mem_put (x := j) (v := .gone) h with h | h
      · exact .inr ⟨y, h⟩
      · rw [find_context hj] at h
        cases h
        exact .inl List.mem_cons_self
    · cases h

theorem joins_lock {on : Form.lock.on = true} {z y : Name} {es : List Num} (ihb : JoinsAll g num b)
    (ih : JoinsAll g num k) : JoinsAll g num (.more .lock on [z, y] es b e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check, hs.length] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  split at hc
  · cases hc
  rename_i l _
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨_, h2, hc⟩ := bind_ok hc
  obtain ⟨us, h3, hc⟩ := bind_ok hc
  obtain ⟨vs, h4, hc⟩ := bind_ok hc
  have hs2 : ∀ w, Shapes (⟨guarded z, .word true .u64, p.facts.fresh.1⟩ :: ⟨z, .cell l, .const 0⟩ :: p.vars)
      ((guarded z, .word w) :: (z, .cell (num y)) :: s) := fun w => by
    have h5 := hs.cons (y := ⟨z, .cell l, .const 0⟩) (v := .cell (num y)) h1 fun _ h => by cases h
    refine ⟨.cons ⟨rfl, fun _ h => by cases h⟩ h5.at_, List.nodup_cons.mpr ⟨fun h => ?_, h5.once⟩⟩
    rcases List.mem_cons.mp h with h | h
    · exact Nat.succ_ne_self z.length (congrArg List.length h)
    · exact newName_ok h2 h
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | lockWrong => exact after2_no nofun nofun
  | lockedCut => exact after2_no nofun nofun
  | lockedStop _ hr ho =>
    refine ⟨fun s' he => by rw [he] at ho; exact ho.elim, fun he => ?_⟩
    have h5 := (ihb h3 (hs2 _) hr).2 he
    refine Rejoined.seq (t1 := [_]) (s1 := (guarded z, .word _) :: (z, .cell (num y)) :: s) (.of_sub ?_ rfl) h5
    exact kept_trans kept_cons kept_cons
  | @locked _ u _ _ _ x _ _ _ _ w v c t1 t2 _ _ hr hl hk =>
    obtain ⟨q, hq, h5, h6⟩ := (ihb h3 (hs2 w) hr).1 u rfl
    obtain ⟨q', hq', h7⟩ := mapM_there h4 q hq
    obtain ⟨q2, h8, h9⟩ := bind_ok h7
    cases h9
    obtain ⟨h10, h11⟩ := h5.leave h8
    have hst := run_stays hr u rfl
    change Stays _ _ (u.leave (s.length + 2)) at hst
    rw [hl] at h10 h11 hst
    have hkept : ∀ x c, (x, .ctx c) ∈ u → (x, .ctx c) ∈ u.leave s.length := fun x d h => by
      rcases List.mem_cons.mp (h11 x d h) with h | h
      · cases h
      · rcases List.mem_cons.mp h with h | h
        · obtain _ | ⟨_, hst⟩ := hst
          obtain _ | ⟨h12, _⟩ := hst
          rw [← h] at h12
          exact h12.2.elim
        · exact h
    have h12 : Rejoined s (.lock (num y) (some w) :: (t1 ++ [.unlock (num y) (some v)])) (u.leave s.length) := by
      refine Rejoined.seq (t1 := [_]) (s1 := (guarded z, .word w) :: (z, .cell (num y)) :: s) (.of_sub ?_ rfl) ?_
      · exact kept_trans kept_cons kept_cons
      · exact h6.seq (.of_sub hkept rfl)
    have h13 := h10.drop 2
    split at hc
    · cases hq'
    · obtain ⟨m, h14, hc⟩ := bind_ok hc
      have h15 := After2.seq h12 (after2_ways ih hc (fun q hq s h => h.merge h14 (List.mem_cons.mp hq)) ⟨_, hq', h13⟩
        hk)
      rw [List.cons_append, List.append_assoc] at h15
      exact h15

end cases

/-- Every context a block starts is waited for in it, or stands at a variable behind it. -/
theorem joins_all : ∀ b : Body, JoinsAll g num b
  | .done => joins_done
  | .ret => joins_ret
  | .letNum _ _ _ _ k => joins_letNum (joins_all k)
  | .setNum _ _ k => joins_setNum (joins_all k)
  | .letLoad _ _ _ _ k => joins_letLoad (joins_all k)
  | .setLoad _ _ _ k => joins_setLoad (joins_all k)
  | .store _ _ _ k => joins_store (joins_all k)
  | .alloc _ _ _ h k => joins_alloc (joins_all h) (joins_all k)
  | .free _ k => joins_free (joins_all k)
  | .send _ _ k => joins_send (joins_all k)
  | .ask _ _ _ k => joins_ask (joins_all k)
  | .poll _ _ _ _ h k => joins_poll (joins_all h) (joins_all k)
  | .ite _ t k => joins_ite (joins_all t) (joins_all k)
  | .alt _ t e k => joins_alt (joins_all t) (joins_all e) (joins_all k)
  | .loop _ _ _ b k => joins_loop (joins_all b) (joins_all k)
  | .assert _ k => joins_assert (joins_all k)
  | .more f on xs es b e k => by
    intro hc hs hr
    have h1 := hc
    unfold Body.check at hc
    split at hc
    · exact joins_start (joins_all e) (joins_all k) h1 hs hr
    · exact joins_wait (joins_all k) h1 hs hr
    · exact joins_lock (joins_all b) (joins_all k) h1 hs hr
    · cases hc

/-- A body that ran to its end waited for every context it started. -/
theorem started_waited (hc : b.check g p = .ok ws) (hp : p.vars = [])
    (hw : ∀ q ∈ ws, q.vars.all (fun s => !s.living) = true)
    (hr : Run num [] b tr o) (ho : (∃ s, o = .fin s) ∨ o = .ret) {c : Nat} (h : c ∈ startsOf tr) : .wait c ∈ tr := by
  obtain ⟨h1, h2⟩ := joins_all b hc (hp ▸ Shapes.start) hr
  rcases ho with ⟨s, rfl⟩ | rfl
  · obtain ⟨q, hq, h3, h4⟩ := h1 s rfl
    refine (h4 c (.inr h)).resolve_right fun ⟨x, h5⟩ => ?_
    have := h3.dead (n := q.vars.length) (by rw [List.take_length]; exact hw q hq) h5
    rw [h3.length, List.drop_length] at this
    cases this
  · exact (h2 rfl c (.inr h)).resolve_right fun ⟨_, h⟩ => nomatch h

end Gabbro.Core.Lang.M0a
