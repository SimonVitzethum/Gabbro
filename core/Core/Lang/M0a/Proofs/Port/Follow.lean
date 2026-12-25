module

public import Core.Lang.M0a.Proofs.Port.Thread

/-
  Every context of the stage that follows its code in an execution of B follows it in one at another time, whose events
  a recipe gives (`thread_port`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

variable {x : Execution} {f : Nat → Nat} {code : Code} {hw hw' : Hw} {c : Ctx}

theorem Listed.sub {evs evs' : List (Nat × Ev)} (L : Listed x evs) (h : evs'.Sublist evs) : Listed x evs' :=
  ⟨fun p hp => L.ev p (h.subset hp), fun p hp => L.simple p (h.subset hp), fun p hp => L.stays p (h.subset hp),
    L.sorted.sublist h⟩

/-- An instruction without an event. -/
theorem silent_port {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} {dm j dm' : Nat} {o : Pending}
    (hi : TeamForm ins) (L : Listed x evs) (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
    (h3 : Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t') (h4 : x.DomainAt c (nextIndex x evs) dm)
    (ho : o.ins = ins ∧ o.view = t.view x (nextIndex x evs) ins ∧ o.touch = t.touchOf x (nextIndex x evs) t' ins ∧
      o.ticked = false)
    (ih : Carried x f code hw' c (ctlAt f hw' (f (nextIndex x evs)) dm { t' with owed := some o }) evs) :
    Carried x f code hw' c (ctlAt f hw' j dm' t) evs := by
  obtain ⟨ρ, k1, k2⟩ := ih
  refine ⟨ρ, k1, fun y g P H => ?_⟩
  have h := k2 y g P H
  obtain ⟨n1, n2⟩ := L.next P
  have key := P.silent (h' := hw'.hash) (n := f (nextIndex x evs)) hi (by rw [n2]; exact h3)
  rw [← n1] at key
  rw [ctlAt_none h1]
  refine Thread.silent dm _ rfl h2 key (by rw [n1]; exact P.domainAt (by rw [n2]; exact h4)) rfl
    (fun as j c d rd rest q _ _ hq => nomatch hq.symm.trans (P.free j)) ?_
  obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆⟩ := o
  dsimp only at ho
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
  rw [n1, P.view hi, P.touchOf hi, n2]
  exact h

/-- An instruction with an event. -/
theorem emit_port (W : SameWorld hw hw') {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} {i dm j dm' : Nat} {e : Ev}
    {o : Pending} {dur : Instr → Nat} (hi : TeamForm ins) (L : Listed x ((i, e) :: evs)) (h1 : t.owed = none)
    (h2 : code.instr t.pc = some ins) (h3 : Emits x hw dur c i (t.atJoin code.joinAt) ins e t')
    (h4 : x.DomainAt c i dm)
    (ho : o.ins = ins ∧ o.view = t.view x i ins ∧ o.touch = t.touchOf x i t' ins ∧ o.ticked = false)
    (ih : Carried x f code hw' c (ctlAt f hw' (f i) dm { t' with owed := some o }) evs) :
    Carried x f code hw' c (ctlAt f hw' j dm' t) ((i, e) :: evs) := by
  refine Carried.cons (fun U => timed f (hw'.dur ins (U (f i) (hw'.timingCell dm)) (t.view x i ins)) e) L.lt
    (fun U => told_timed f _ (L.simple _ List.mem_cons_self) (L.stays _ List.mem_cons_self)) ih fun y g P h => ?_
  have hb : g (f i) = i := L.back P List.mem_cons_self
  have key := P.emits W (i := f i) (dur' := fun ins' => hw'.dur ins' (y.uarchAt (f i) (hw'.timingCell dm))
    ((moved f none t).view y (f i) ins')) hi (by rw [hb]; exact h3)
  rw [ctlAt_none h1]
  have k : Thread y code hw' c (moved f none t) ((f i, timed f (hw'.dur ins (y.uarchAt (f i) (hw'.timingCell dm))
      ((moved f none t).view y (f i) ins)) e) :: evs.map (put y f)) := by
    refine Thread.emit dm _ rfl h2 key (P.domainAt (by rw [hb]; exact h4)) rfl ?_
    obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆⟩ := o
    dsimp only at ho
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
    rw [P.view hi, P.touchOf hi, hb]
    exact h
  rw [P.view hi, hb] at k
  show Thread y code hw' c _ ((f i, timed f (hw'.dur ins (cut (f i) y.uarchAt (f i) (hw'.timingCell dm)) _) e) :: _)
  rw [cut_of (Nat.le_refl _)]
  exact k

/-- The end of a context with nothing after it. -/
theorem stop_port {t : TCtl} {evs : List (Nat × Ev)} {i dm j dm' : Nat} (fm : ∀ a b, a ≤ b → f a ≤ f b)
    (L : Listed x ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: evs)) (h1 : t.owed = none)
    (h2 : code.instr t.pc = some .stop) (h3 : x.DomainAt c i dm) (h4 : Ended x hw c dm i t evs) :
    Carried x f code hw' c (ctlAt f hw' j dm' t) ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: evs) := by
  obtain ⟨k1, k2⟩ := ended_port (f := f) (hw' := hw') h1 (fun p hp => fm _ _ (Nat.le_of_lt (L.lt p hp))) h4
  refine ⟨stopRecipe f hw' c (hw'.timingCell dm) (f i) (t.view x i .stop) (t.touchOf x i t.cleared .stop),
    fun p hp U => ?_, fun y g P H => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact .endCtx ..
    · exact k1 p hp U
  · rw [ctlAt_none h1, List.map_cons, put, H _ List.mem_cons_self]
    exact Thread.stop dm rfl h2 (P.domainAt (by rw [L.back P List.mem_cons_self]; exact h3))
      (k2 y g P (L.back P List.mem_cons_self) fun p hp => H p (List.mem_cons_of_mem _ hp))

/-- The end of a context with a crash after it. -/
theorem stopCrash_port {t t' : TCtl} {evs rest : List (Nat × Ev)} {i k dm j dm' : Nat} (fm : ∀ a b, a ≤ b → f a ≤ f b)
    (L : Listed x ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, .crash) :: rest)))
    (h1 : t.owed = none) (h2 : code.instr t.pc = some .stop) (h3 : x.DomainAt c i dm) (h4 : Ended x hw c dm i t evs)
    (h5 : RestartTCtlOk code c t') (ih : Carried x f code hw' c (ctlAt f hw' 0 0 t') rest) :
    Carried x f code hw' c (ctlAt f hw' j dm' t)
      ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, .crash) :: rest)) := by
  obtain ⟨-, s1, s2⟩ := List.pairwise_append.mp L.tail.sorted
  have hk : ∀ p ∈ evs, p.1 < k := fun p hp => s2 p hp _ List.mem_cons_self
  have hr : ∀ p ∈ rest, k < p.1 := (List.pairwise_cons.mp s1).1
  have hik : i < k := L.lt (k, .crash) (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨k1, k2⟩ := ended_port (f := f) (hw' := hw') h1
    (fun p hp => fm _ _ (Nat.le_of_lt (L.lt p (List.mem_append_left _ hp)))) h4
  obtain ⟨ρ, k3, k4⟩ := ih
  refine ⟨fun q U e => if q < k then stopRecipe f hw' c (hw'.timingCell dm) (f i) (t.view x i .stop)
    (t.touchOf x i t.cleared .stop) q U e else if q = k then e else ρ q U e, fun p hp U => ?_, fun y g P H => ?_⟩
  · dsimp only
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [if_pos hik]; exact .endCtx ..
    · rcases List.mem_append.mp hp with hp | hp
      · rw [if_pos (hk p hp)]; exact k1 p hp U
      · rcases List.mem_cons.mp hp with rfl | hp
        · rw [if_neg (Nat.lt_irrefl _), if_pos rfl]; exact .crash
        · rw [if_neg (Nat.lt_asymm (hr p hp)), if_neg (Nat.ne_of_gt (hr p hp))]; exact k3 p hp U
  · dsimp only at H
    have e1 : y.event (f i) = some (.endCtx c (t.atJoin code.joinAt).ctlLab) := by
      have := H _ List.mem_cons_self
      dsimp only at this
      rwa [if_pos hik] at this
    have e2 : y.event (f k) = some .crash := by
      have := H (k, .crash) (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      dsimp only at this
      rwa [if_neg (Nat.lt_irrefl _), if_pos rfl] at this
    have e3 := k2 y g P (L.back P List.mem_cons_self) fun p hp => by
      have := H p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
      rwa [if_pos (hk p hp)] at this
    have e4 := k4 y g P fun p hp => by
      have := H p (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
      rwa [if_neg (Nat.lt_asymm (hr p hp)), if_neg (Nat.ne_of_gt (hr p hp))] at this
    rw [ctlAt_none (restart_owed h5), moved_restart h5] at e4
    rw [ctlAt_none h1, List.map_cons, List.map_append, List.map_cons, put, e1, put, e2]
    exact Thread.stopCrash dm rfl h2 (P.domainAt (by rw [L.back P List.mem_cons_self]; exact h3)) e3 (P.restarts h5) e4

/-- A context that follows its code in the first execution follows it in the second. -/
theorem thread_port (W : SameWorld hw hw') (hi : ∀ pc i, code.instr pc = some i → TeamForm i)
    (fm : ∀ a b, a ≤ b → f a ≤ f b) {t : TCtl} {evs : List (Nat × Ev)} (H : Thread x code hw c t evs) :
    Listed x evs → ∀ j dm, (∀ q ∈ evs, j ≤ f q.1) → Carried x f code hw' c (ctlAt f hw' j dm t) evs := by
  induction H with
  | done t => exact fun _ _ _ _ => ⟨fun _ _ e => e, nofun, fun _ _ _ _ => .done _⟩
  | @silent t t' ins evs dm w h1 h2 h3 h4 h5 h6 _ ih =>
    intro L j dm' _
    refine silent_port (hi _ _ h2) L h1 h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩ (ih L _ dm fun q hq => ?_)
    cases evs with
    | nil => cases hq
    | cons p evs =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact fm _ _ (Nat.le_of_lt (L.lt q hq))
  | emit dm w h1 h2 h3 h4 h5 _ ih =>
    intro L j dm' _
    exact emit_port W (hi _ _ h2) L h1 h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩
      (ih L.tail _ dm fun q hq => fm _ _ (Nat.le_of_lt (L.lt q hq)))
  | @tick t p i evs h1 h2 _ ih =>
    intro L j dm hj
    refine Carried.cons (fun U => .tick c (hw'.dur p.ins (U j (hw'.timingCell dm)) p.view) p.ins.readsArrival) L.lt
      (fun _ => .tick ..) (ih L.tail j dm fun q hq => hj q (List.mem_cons_of_mem _ hq)) fun y g P h => ?_
    show Thread y code hw' c _ ((f i, .tick c (hw'.dur p.ins (cut (f i) y.uarchAt j _) p.view) _) :: _)
    rw [cut_of (hj _ List.mem_cons_self)]
    exact Thread.tick (p := ⟨p.ins, p.view, p.touch, hw'.timingCell dm, y.uarchAt j (hw'.timingCell dm), p.ticked⟩)
      (by show owe hw' y j dm t = _; rw [owe, h1]; rfl) h2 h
  | @touch t p i evs h1 h2 _ ih =>
    intro L j dm hj
    refine Carried.cons (fun U => .touch c (hw'.timingCell dm) (hw'.touch (U (f i) (hw'.timingCell dm)) p.ins p.touch))
      L.lt (fun _ => .touch ..) (ih L.tail j dm fun q hq => hj q (List.mem_cons_of_mem _ hq)) fun y g P h => ?_
    show Thread y code hw' c _ ((f i, .touch c _ (hw'.touch (cut (f i) y.uarchAt (f i) _) p.ins p.touch)) :: _)
    rw [cut_of (Nat.le_refl _)]
    exact Thread.touch (p := ⟨p.ins, p.view, p.touch, hw'.timingCell dm, y.uarchAt j (hw'.timingCell dm), p.ticked⟩)
      (by show owe hw' y j dm t = _; rw [owe, h1]; rfl) h2 h
  | @spec t i pc n w ds sc evs dm h1 h2 h3 _ _ _ ih =>
    intro L j dm' hj
    refine Carried.cons (fun U => .spec c t.pc 0 (hw'.timingCell dm) (U (f i) (hw'.timingCell dm)) [] 0) L.lt
      (fun _ => .spec ..) (ih L.tail j dm' fun q hq => hj q (List.mem_cons_of_mem _ hq)) fun y g P h => ?_
    show Thread y code hw' c _ ((f i, .spec c t.pc 0 _ (cut (f i) y.uarchAt (f i) _) [] 0) :: _)
    rw [cut_of (Nat.le_refl _)]
    rw [ctlAt_none h1] at h ⊢
    exact Thread.spec dm rfl (P.domainAt (by rw [L.back P List.mem_cons_self]; exact h2)) rfl (Nat.zero_le _)
        (.inl .done) h
  | stop dm h1 h2 h3 h4 => exact fun L _ _ _ => stop_port fm L h1 h2 h3 h4
  | stopCrash dm h1 h2 h3 h4 h5 _ ih =>
    exact fun L _ _ _ => stopCrash_port fm L h1 h2 h3 h4 h5.1
      (ih (L.tail.sub ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))) 0 0
        fun _ _ => Nat.zero_le _)
  | answer _ ih =>
    intro L j dm hj
    exact Carried.cons (fun _ => .recv c _) L.lt (fun _ => .recv ..)
      (ih L.tail j dm fun q hq => hj q (List.mem_cons_of_mem _ hq)) fun y g P h => Thread.answer h
  | crash h1 _ ih =>
    intro L j dm hj
    refine Carried.cons (fun _ => .crash) L.lt (fun _ => .crash)
      (ih L.tail 0 0 fun _ _ => Nat.zero_le _) fun y g P h => ?_
    rw [ctlAt_none (restart_owed h1.1), moved_restart h1.1] at h
    exact Thread.crash (P.restarts h1.1) h
  | glitch => exact fun L => (L.simple _ List.mem_cons_self).elim
  | undSet => exact fun L => (L.simple _ List.mem_cons_self).elim
  | resetDev => exact fun L => (L.simple _ List.mem_cons_self).elim
  | crashWarm => exact fun L => (L.simple _ List.mem_cons_self).elim
  | glitchPc => exact fun L => (L.simple _ List.mem_cons_self).elim
  | stopResetDev =>
    exact fun L => (L.simple _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).elim
  | stopCrashWarm =>
    exact fun L => (L.simple _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).elim

end Gabbro.Core.Lang.M0a.Port
