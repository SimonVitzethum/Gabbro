module
public import Core.Trusted.Proofs.Platform.S.Looks
public import Core.Trusted.Proofs.Code.AskRuns

/-!
  A thread of S that waits at an input call the host never answers stands still on a fair infinite run
  (`waits_for_ever`), so an image that waits there realises only a program whose context may stand still for ever
  (`waiting_image_refused`): a program that asks a bounded number of times and goes on has no such image. The excuse is a
  run of A with the same exchanges and no more faults (`excuse_same_exchanges`), and an image asks no question the
  program does not ask (`unasked_look_refused`). The clause is satisfiable where the program waits itself
  (`stallsAsA_erfuellbar`).
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The step is one of the program or of its drains: the outside, the memory and the processor do nothing by
    themselves in it. -/
def SEv.quiet : SEv → Prop
  | .outside .. | .outsideRead .. | .fault .. => False
  | _ => True

/-- The state and the event at step `m` of the run `tr` that ends in `s` and in which nothing happens from then on. -/
def idleState (tr : STrace) (s : SState) (m : Nat) : SState := (tr[m]?).elim s Prod.fst
def idleEvent (tr : STrace) (m : Nat) : SEv := (tr[m]?).elim (.giveWin 0 0 0 0 false) Prod.snd

theorem idleState_zero {img : SImage} {os : Os} {hw : SHw} {s₀ s : SState} {tr : STrace}
    (h : SRun img os hw s₀ tr s) : idleState tr s 0 = s₀ := by
  cases h <;> rfl

theorem idle_steps {img : SImage} {os : Os} {hw : SHw} {s₀ s : SState} {tr : STrace}
    (h : SRun img os hw s₀ tr s) : ∀ m, SStep img.code os hw (idleState tr s m) (idleEvent tr m)
      (idleState tr s (m + 1)) := by
  induction h with
  | nil s => exact fun m => SStep.giveWin
  | cons hs hr ih =>
    intro m
    cases m with
    | zero =>
      have h1 := idleState_zero hr
      unfold idleState at h1
      show SStep _ _ _ _ _ (idleState (_ :: _) _ (0 + 1))
      unfold idleState
      rw [List.getElem?_cons_succ, h1]
      exact hs
    | succ m =>
      have h1 := ih m
      unfold idleState idleEvent at h1 ⊢
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact h1

theorem idle_after (tr : STrace) (s : SState) {m : Nat} (h : tr.length ≤ m) :
    idleState tr s m = s ∧ idleEvent tr m = .giveWin 0 0 0 0 false := by
  unfold idleState idleEvent
  rw [List.getElem?_eq_none h]
  exact ⟨rfl, rfl⟩

/-- Every event of the idling run is quiet when those of `tr` are. -/
theorem idle_quiet {tr : STrace} (hq : ∀ p ∈ tr, p.2.quiet) (m : Nat) : (idleEvent tr m).quiet := by
  unfold idleEvent
  cases h : tr[m]? with
  | none => trivial
  | some p => exact hq p (List.mem_of_getElem? h)

theorem prefixOf_getElem? {st : Nat → SState} {lb : Nat → SEv} {n i : Nat} {p : SState × SEv}
    (h : (prefixOf st lb n)[i]? = some p) : p = (st i, lb i) := by
  unfold prefixOf at h
  rw [List.getElem?_map] at h
  cases hr : (List.range n)[i]? with
  | none => rw [hr] at h; cases h
  | some j =>
    rw [hr] at h
    obtain ⟨hi, hj⟩ := List.getElem?_eq_some_iff.mp hr
    rw [List.getElem_range] at hj
    subst hj
    exact (Option.some.inj h).symm

theorem prefixOf_succ (st : Nat → SState) (lb : Nat → SEv) (n : Nat) :
    prefixOf st lb (n + 1) = prefixOf st lb n ++ [(st n, lb n)] := by
  unfold prefixOf
  rw [List.range_succ, List.map_append]
  rfl

/-- A thread that waits at a blocking call with nothing offered to it has no step. -/
theorem waiting_not_enabled {img : SImage} {os : Os} {hw : SHw} {s : SState} {k : Nat} {t : Thread}
    (ht : s.threads k = some t) (hb : t.blocked = true) (hc : img.code t.rip = some .syscall)
    (hbl : os.blocks (t.reg .rax) t.args = true) (hlk : os.looks (t.reg .rax) t.args = false)
    (ho : s.offer = []) (hs : s.stopping = []) : ¬ Enabled img os hw s k := by
  rintro ⟨e, s', h, he⟩
  have one : ∀ u, s.threads k = some u → u = t := fun u hu => Option.some.inj (hu.symm.trans ht)
  cases h <;> first | (cases he; done) | (injection he with he; subst he)
  case exec h1 _ h2 _ _ _ _ _ _ _ => cases one _ h1; rw [hb] at h2; cases h2
  case call h1 _ _ _ _ _ h2 _ _ _ _ _ => cases one _ h1; have := (h2 hbl).2; rw [ho] at this; cases this
  case flush h1 _ h2 _ _ _ => cases one _ h1; rw [hb] at h2; cases h2
  case trap h1 _ h2 _ _ _ => cases one _ h1; rw [hb] at h2; cases h2
  case wait h1 _ _ _ h2 _ => cases one _ h1; rw [hb] at h2; cases h2
  case splitTrap h1 _ h2 _ _ _ _ _ => cases one _ h1; rw [hb] at h2; cases h2
  case udTrap h1 _ h2 _ _ => cases one _ h1; rw [hb] at h2; cases h2
  case stopNow h1 _ _ => rw [hs] at h1; cases h1
  case memTrap h1 _ h2 _ _ _ _ => cases one _ h1; rw [hb] at h2; cases h2
  case miss h1 _ _ h2 _ => cases one _ h1; rw [hlk] at h2; cases h2

/-- A thread that does not exist has no step. -/
theorem absent_not_enabled {img : SImage} {os : Os} {hw : SHw} {s : SState} {k : Nat} (hn : s.threads k = none) :
    ¬ Enabled img os hw s k := by
  rintro ⟨e, s', h, he⟩
  cases h <;> first | (cases he; done) | (injection he with he; subst he)
  case exec h1 _ _ _ _ _ _ _ _ _ => rw [hn] at h1; cases h1
  case call h1 _ _ _ _ _ _ _ _ _ _ _ => rw [hn] at h1; cases h1
  case flush h1 _ _ _ _ _ => rw [hn] at h1; cases h1
  case trap h1 _ _ _ _ _ => rw [hn] at h1; cases h1
  case wait h1 _ _ _ _ _ => rw [hn] at h1; cases h1
  case splitTrap h1 _ _ _ _ _ _ _ => rw [hn] at h1; cases h1
  case udTrap h1 _ _ _ _ => rw [hn] at h1; cases h1
  case stopNow h1 _ _ _ _ => rw [hn] at h1; cases h1
  case memTrap h1 _ _ _ _ _ _ => rw [hn] at h1; cases h1
  case miss h1 _ _ _ _ => rw [hn] at h1; cases h1

/-- The waiting thread of a program that runs alone, its stores drained and its flushes completed: when the host never
    answers it, the run goes on for ever, fairly, and the thread stays where it is. -/
theorem waits_for_ever {img : SImage} {os : Os} {hw : SHw} {tr : STrace} {s : SState} {k : Nat} {t : Thread}
    (hr : SRun img os hw (SState.start os) tr s) (hq : ∀ p ∈ tr, p.2.quiet)
    (hal : ∀ j u, s.threads j = some u → j = k) (ht : s.threads k = some t) (hb : t.blocked = true)
    (hbuf : t.buf = []) (hc : img.code t.rip = some .syscall) (hbl : os.blocks (t.reg .rax) t.args = true)
    (hlk : os.looks (t.reg .rax) t.args = false) (ho : s.offer = []) (hs : s.stopping = [])
    (hf : ∀ m, (idleState tr s m).flushing = []) :
    InfRun img os hw (idleState tr s) (idleEvent tr) ∧ Fair img os hw (idleState tr s) (idleEvent tr) := by
  have hafter := fun m (h : tr.length ≤ m) => idle_after tr s h
  refine ⟨⟨idleState_zero hr, idle_steps hr, fun n => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro i s' party a v h
    have h1 : SEv.outside party a v = idleEvent tr i := congrArg Prod.snd (prefixOf_getElem? h)
    have h2 := idle_quiet hq i
    rw [← h1] at h2
    exact absurd h2 id
  · intro i s' party a h
    have h1 : SEv.outsideRead party a = idleEvent tr i := congrArg Prod.snd (prefixOf_getElem? h)
    have h2 := idle_quiet hq i
    rw [← h1] at h2
    exact absurd h2 id
  · intro j hj
    obtain ⟨m, hm, he⟩ := hj tr.length
    rw [(hafter m hm).1] at he
    exfalso
    have hjk : j = k := by
      by_contra hne
      refine absent_not_enabled ?_ he
      cases hx : s.threads j with
      | none => rfl
      | some u => exact absurd (hal j u hx) hne
    subst hjk
    exact waiting_not_enabled ht hb hc hbl hlk ho hs he
  · intro n j u hu hne
    refine ⟨n + tr.length, ⟨0, []⟩, Nat.le_add_right _ _, .inr (.inr (.inr fun t' ht' => ?_))⟩
    rw [(hafter (n + tr.length + 1) (Nat.le_succ_of_le (Nat.le_add_left _ _))).1] at ht'
    cases hal j t' ht'
    rw [ht] at ht'
    cases ht'
    exact hbuf
  · intro n j a hja
    rw [hf n] at hja
    cases hja

/-- Neither the exchanges nor the marks of a context change once nothing happens. -/
theorem exchangesAll_idle (img : SImage) (tr : STrace) (s : SState) (n : Nat) (h : tr.length ≤ n) :
    exchangesAll img (prefixOf (idleState tr s) (idleEvent tr) n) =
      exchangesAll img (prefixOf (idleState tr s) (idleEvent tr) tr.length) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [prefixOf_succ, (idle_after tr s hn).2, exchangesAll_snoc _ (.inr (.inr ⟨_, _, _, _, _, rfl⟩))]
    exact ih

end Gabbro.Core.S

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- A step in which the outside does nothing marks nothing. -/
theorem sMarksOf_snoc {img : S.SImage} (tr : S.STrace) {s : S.SState} {a b c d : Nat} {w : Bool} (e : Nat) :
    sMarksOf img (tr ++ [(s, .giveWin a b c d w)]) e = sMarksOf img tr e := by
  unfold sMarksOf
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  refine (congrArg₂ (· ++ ·) (S.filterMap_range_congr _ fun i hi => ?_) (show _ = [] from ?_)).trans
    (List.append_nil _)
  · unfold S.STrace.thread S.STrace.ctx S.STrace.threadAt S.STrace.op
    rw [List.getElem?_append_left hi]
  · simp only [List.filterMap_cons, List.filterMap_nil, S.STrace.thread, List.getElem?_concat_length,
      Option.bind_some]

theorem sShown_idle (img : S.SImage) (tr : S.STrace) (s : S.SState) (c n : Nat) (h : tr.length ≤ n) :
    sShown img (S.prefixOf (S.idleState tr s) (S.idleEvent tr) n) c =
      sShown img (S.prefixOf (S.idleState tr s) (S.idleEvent tr) tr.length) c := by
  unfold sShown
  rw [S.exchangesAll_idle img tr s n h]
  refine congrArg (·, _) ?_
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [S.prefixOf_succ, (S.idle_after tr s hn).2, sMarksOf_snoc]
    exact ih

/-- A trace with no fault stays within every envelope. -/
theorem inEnvelope_quiet {img : S.SImage} {st : Nat → S.SState} {lb : Nat → S.SEv} (h : ∀ m, (lb m).quiet) (n : Nat) :
    S.InEnvelope img (S.prefixOf st lb n) := by
  intro k pt _
  have h0 : S.faultsIn (S.prefixOf st lb n) = 0 := by
    unfold S.faultsIn
    rw [show (S.prefixOf st lb n).filterMap _ = [] from List.filterMap_eq_nil_iff.mpr fun p hp => ?_]
    · rfl
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hp
      have := h m
      revert this
      cases lb m <;> intro hq <;> first | rfl | exact absurd hq id
  rw [h0]
  exact Nat.zero_le _

/-- A thread of an image of `p` that runs alone and waits at an input call stands still when the host never answers. -/
theorem waiting_stands_still {M : CodeModel} {p : String} {os : S.Os} {hw : S.SHw} {tr : S.STrace} {s : S.SState}
    {k c : Nat} {t : S.Thread} (hos : S.OsOk (M.scontract p) os) (hhw : M.hwOkS p hw)
    (hr : S.SRun (M.simage p) os hw (S.SState.start os) tr s) (hq : ∀ q ∈ tr, q.2.quiet)
    (hal : ∀ j u, s.threads j = some u → j = k) (ht : s.threads k = some t) (hd : t.done = false)
    (hctx : (M.simage p).decl.ctxOf t.entry = some c) (hb : t.blocked = true) (hbuf : t.buf = [])
    (hc : (M.simage p).code t.rip = some .syscall) (hbl : os.blocks (t.reg .rax) t.args = true)
    (ho : s.offer = []) (hs : s.stopping = []) (hf : ∀ m, (S.idleState tr s m).flushing = []) :
    M.StandsStillS p os hw (S.idleState tr s) (S.idleEvent tr) k c tr.length := by
  have hlk : os.looks (t.reg .rax) t.args = false := by
    cases hx : os.looks (t.reg .rax) t.args with
    | false => rfl
    | true =>
      rw [S.look_never_blocks hos (((hos.looksAgree _ _).1).symm.trans hx)] at hbl
      cases hbl
  obtain ⟨h1, h2⟩ := S.waits_for_ever hr hq hal ht hb hbuf hc hbl hlk ho hs hf
  refine ⟨hos, hhw, h1, fun m => inEnvelope_quiet (S.idle_quiet hq) m, h2, fun m hm => ⟨⟨t, ?_, hd, ?_, hctx⟩, ?_⟩⟩
  · rw [(S.idle_after tr s hm).1]; exact ht
  · rw [(S.idle_after tr s hm).1, hs]; exact List.not_mem_nil
  · exact sShown_idle _ tr s c m hm

/-- The image of a program that goes on without an answer never waits for one: when in every infinite run of A, fair to
    every context but the devices, context `c` ends or shows something more after every step, no thread of `c` that runs
    alone waits at an input call. -/
theorem waiting_image_refused {M : CodeModel} {p : String} (hS : M.SRealises p) {os : S.Os} {hw : S.SHw} {tr : S.STrace}
    {s : S.SState} {k c : Nat} {t : S.Thread} (hos : S.OsOk (M.scontract p) os) (hhw : M.hwOkS p hw)
    (hr : S.SRun (M.simage p) os hw (S.SState.start os) tr s) (hq : ∀ q ∈ tr, q.2.quiet)
    (hal : ∀ j u, s.threads j = some u → j = k) (ht : s.threads k = some t) (hd : t.done = false)
    (hctx : (M.simage p).decl.ctxOf t.entry = some c) (hb : t.blocked = true) (hbuf : t.buf = [])
    (hc : (M.simage p).code t.rip = some .syscall) (hbl : os.blocks (t.reg .rax) t.args = true)
    (ho : s.offer = []) (hs : s.stopping = []) (hf : ∀ m, (S.idleState tr s m).flushing = [])
    (hA : ∀ h state label, M.rowsHold p h → IsInfRun (M.code p) (M.decl p) h (M.initOn p (S.SState.start os)) state label →
      (∀ d, (M.sdeclOf p).device d = false → (∀ i, ∃ j, i ≤ j ∧ Enabled (M.code p) (M.decl p) h (state j) d) →
        ∀ i, ∃ j, i ≤ j ∧ ActsAt label j d) →
      ∀ i, ∃ j, i ≤ j ∧ ((state j).ref.ended c = true ∨
        aShown ((List.range j).map label) c ≠ aShown ((List.range i).map label) c)) : False := by
  obtain ⟨h, state, label, n', hrow, -, -, -, -, -, -, hinf, hfair, -, hstay⟩ :=
    hS.2.2.2 _ _ _ _ _ _ _ (waiting_stands_still hos hhw hr hq hal ht hd hctx hb hbuf hc hbl ho hs hf)
  rw [S.idleState_zero hr] at hinf
  obtain ⟨j, hj, h1 | h1⟩ := hA h state label hrow hinf hfair n'
  · rw [(hstay j hj).2.1] at h1; cases h1
  · exact h1 ((hstay j hj).2.2.trans (hstay n' (Nat.le_refl _)).2.2.symm)

/-- An image that asks the outside a question the program never asks is refused, though the host answers no such look:
    where no run of A asks `q` in context `c`, no thread of `c` calls, looks or waits for `q`. -/
theorem unasked_look_refused {M : CodeModel} {p : String} (hS : M.SRealises p) {os : S.Os} {hw : S.SHw} {tr : S.STrace}
    {s : S.SState} {i c q : Nat} (hos : S.OsOk (M.scontract p) os) (hhw : M.hwOkS p hw)
    (hr : S.SRun (M.simage p) os hw (S.SState.start os) tr s) (hk : S.OutsideKeeps tr (M.simage p) hw hw.confined)
    (he : S.InEnvelope (M.simage p) tr) (hask : sAsks (M.simage p) tr i c q)
    (hA : ∀ h es u, M.rowsHold p h → ReachesBy (M.step p h) (M.initOn p (S.SState.start os)) es u →
      ∀ m, asksOpen (emitted CEv.emit (es.take m)) c q = 0) : False := by
  obtain ⟨-, h, es, u, hrow, -, -, -, -, -, -, -, hreach, hm⟩ := hS.1 os hw tr s hos hhw hr hk he
  obtain ⟨m, -, -, hlt⟩ := hm.2.2.2.2.2 i c q hask
  rw [hA h es u hrow hreach m] at hlt
  exact Nat.not_lt_zero _ hlt

/-- What a longer run emits begins with what the shorter one emits. -/
theorem emitted_range_prefix (label : Nat → Option CEv) {i j : Nat} (h : i ≤ j) :
    emitted CEv.emit ((List.range i).map label) <+: emitted CEv.emit ((List.range j).map label) := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    refine ih.trans ?_
    rw [List.range_succ, List.map_append]
    unfold emitted
    rw [List.flatMap_append]
    exact List.prefix_append _ _

/-- A run of A that receives or sends anything the run of S does not is no excuse for a thread that stands still. -/
theorem excuse_same_exchanges {M : CodeModel} {p : String} {hw : S.SHw} {st : Nat → S.SState} {lb : Nat → S.SEv}
    {c n : Nat} (h : M.MayStandStill p hw st lb c n) : ∃ label : Nat → Option CEv,
      (∀ i, ∃ m, (aExchangesAll (emitted CEv.emit ((List.range i).map label))).filter
        (fun e => !(M.sdeclOf p).device e.1) <+: S.exchangesAll (M.simage p) (S.prefixOf st lb m)) ∧
      ∀ i, ∃ m, ((emitted CEv.emit ((List.range i).map label)).filter
        (fun r => match r with | .fault .. => true | _ => false)).length ≤
          ((S.prefixOf st lb m).filter fun q => match q.2 with | .fault .. => true | _ => false).length := by
  obtain ⟨_, _, label, _, -, -, -, -, -, -, -, -, -, hm, -⟩ := h
  refine ⟨label, fun i => ?_, fun i => ?_⟩
  · obtain ⟨m, j, -, hj, h1⟩ := hm i
    exact ⟨m, h1.2.2.1 ▸ ((emitted_range_prefix label hj).filterMap _).filter _⟩
  · obtain ⟨m, j, -, hj, h1⟩ := hm i
    exact ⟨m, Nat.le_trans ((emitted_range_prefix label hj).filter _).length_le h1.1⟩

/-- Satisfiable: the program that asks once and looks for the answer again and again, and its image that waits for it.
    Where the host never answers, the thread of the image stands still, and so may the context on A. -/
theorem stallsAsA_erfuellbar : ∃ (M : CodeModel) (p : String) (os : S.Os) (hw : S.SHw) (st : Nat → S.SState)
    (lb : Nat → S.SEv) (k c n : Nat), M.accepts p = true ∧ M.StandsStillS p os hw st lb k c n ∧
      M.MayStandStill p hw st lb c n := by
  obtain ⟨h, hw, hkey, hf, hcf, hwf, hwcf, -, hhash, hmac, hkeyOf, hcr⟩ := waitModelOf_witness_hw askThenLook_cases
  have hk := hkey waitTextA (.inl rfl)
  have hg := S.osOk_genericOs.1
  let M := waitModelOf askThenLook
  have hos : S.OsOk (M.scontract waitTextA) S.genericOs :=
    ⟨hg.total, hg.answerWord, hg.inputsFree, hg.readsOnly, hg.stores, hg.spawns,
      hg.exits, hg.stops, hg.spawnAnswers, hg.spawnFails, hg.stopAnswer, hg.mapsFixed,
      fun x => rfl, hg.blindAnswers, hg.blindSpawns, hg.revokeAnswer, hg.keepsRegs, hg.keepsFlags,
      hg.mapsAgree, hg.fixedAgree, hg.blocksAgree, hg.disjointMaps,
      fun h => (Bool.false_ne_true (show (false = true) from h)).elim,
      fun h => (Bool.false_ne_true (show (false = true) from h)).elim,
      fun h => (Bool.false_ne_true (show (false = true) from h)).elim, hg.blindPayload,
      hg.faultAnswer, rfl, hg.fillFault, hg.looksAgree, hg.unmapsAgree, rfl, hg.awaitsAgree,
      fun h => (Bool.false_ne_true (show (false = true) from h)).elim⟩
  let s₀ := S.SState.start S.genericOs
  let t₀ := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags
  let s₁ : S.SState := { s₀ with threads := fun j => if j = 0 then some { t₀ with blocked := true } else s₀.threads j }
  have hrun : S.SRun (M.simage waitTextA) S.genericOs hw s₀ [(s₀, .wait 0)] s₁ :=
    .cons (S.SStep.wait (t := t₀) rfl rfl rfl rfl rfl List.not_mem_nil) (.nil _)
  have hstand : M.StandsStillS waitTextA S.genericOs hw (S.idleState [(s₀, .wait 0)] s₁)
      (S.idleEvent [(s₀, .wait 0)]) 0 0 1 := by
    refine waiting_stands_still (t := { t₀ with blocked := true }) hos hk.2 hrun ?_ ?_ rfl rfl rfl rfl rfl rfl rfl
      rfl rfl ?_
    · intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      trivial
    · intro j u hu
      by_contra hne
      have h1 : s₁.threads j = none := (if_neg hne).trans (if_neg hne)
      rw [h1] at hu
      cases hu
    · intro m
      cases m <;> rfl
  have hex : ∀ m, S.exchangesAll (M.simage waitTextA)
      (S.prefixOf (S.idleState [(s₀, .wait 0)] s₁) (S.idleEvent [(s₀, .wait 0)]) m) = [] := by
    have h1 : S.exchangesAll (M.simage waitTextA)
        (S.prefixOf (S.idleState [(s₀, .wait 0)] s₁) (S.idleEvent [(s₀, .wait 0)]) 1) = [] :=
      S.exchangesAll_snoc [] (.inr (.inl ⟨0, rfl⟩))
    intro m
    cases m with
    | zero => rfl
    | succ m => exact (S.exchangesAll_idle _ [(s₀, .wait 0)] s₁ (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).trans h1
  obtain ⟨e, u₁, hask, ⟨c₀, r₀, v₀, d₀, cell₀, w₀, rd₀, he₀⟩, hpos⟩ := ask_first h s₀
  obtain ⟨state₁, label₁, hinf₁, hfair₁, hlab₁⟩ := fairRun_exists (M.code waitTextA) (M.decl waitTextA) h u₁
  have hinf := infRun_cons hask hinf₁
  generalize hst : (fun n : Nat => (n.casesOn (M.initOn waitTextA s₀) state₁ : CSys)) = state at hinf
  generalize hlb : (fun n : Nat => (n.casesOn (some e) label₁ : Option CEv)) = label at hinf
  have hlab : ∀ n, label n = none ∨ (∃ c r v d cell w rd, label n = some (.act c r v d cell w rd)) ∨
      ∃ l, label n = some (.env (.drainDev l)) := by
    intro n
    rw [← hlb]
    cases n with
    | zero => exact .inr (.inl ⟨_, _, _, _, _, _, _, congrArg some he₀⟩)
    | succ n => exact hlab₁ n
  have hfair : ∀ d, (∀ i, ∃ j, i ≤ j ∧ Enabled (M.code waitTextA) (M.decl waitTextA) h (state j) d) →
      ∀ i, ∃ j, i ≤ j ∧ ActsAt label j d := by
    intro d hd i
    rw [← hst] at hd
    obtain ⟨j, hj, ha⟩ := hfair₁.2.1 d (by rw [Hw.fairTo, show (M.decl waitTextA).delivers d = false from rfl]; rfl)
        (fun i => by
      obtain ⟨j, hj, he⟩ := hd (i + 1)
      cases j with
      | zero => exact absurd hj (Nat.not_succ_le_zero i)
      | succ j => exact ⟨j, Nat.le_of_succ_le_succ hj, he⟩) i
    exact ⟨j + 1, Nat.le_succ_of_le hj, by rw [← hlb]; exact ha⟩
  have hcode : ∀ pc, (M.code waitTextA).instr pc = some (.take 0 0) ∨ (M.code waitTextA).instr pc = some (.ask 0) :=
    fun pc => by
      rw [waitModelOf_code (.inl rfl) pc]
      exact (askThenLook_cases pc).imp (congrArg some) (congrArg some)
  have hq := ask_run_quiet hcode hinf hlab
  have hs : ∀ i, aExchangesAll (emitted CEv.emit ((List.range i).map label)) = [] ∧
      ∀ c, aMarksOf (emitted CEv.emit ((List.range i).map label)) c = [] := fun i =>
    aShown_quiet fun e he => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp he
      exact ⟨(hq n).2.1, (hq n).2.2.1⟩
  have hopen : ∀ i, 1 ≤ i → 0 < asksOpen (emitted CEv.emit ((List.range i).map label)) 0 0 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      rw [← hlb]
      show 0 < asksOpen (CEv.emit (some e) ++ []) 0 0
      rw [List.append_nil]
      exact hpos
    | succ i _ ih =>
      rw [List.range_succ, List.map_append]
      unfold emitted
      rw [List.flatMap_append]
      show 0 < asksOpen (_ ++ (CEv.emit (label i) ++ [])) 0 0
      rw [List.append_nil]
      exact Nat.lt_of_lt_of_le ih ((hq i).2.2.2.2 _ 0 0)
  have hev : ∀ (m i : Nat) (s : S.SState) (e : S.SEv), (S.prefixOf (S.idleState [(s₀, .wait 0)] s₁)
      (S.idleEvent [(s₀, .wait 0)]) m)[i]? = some (s, e) →
      (s = s₀ ∧ e = .wait 0) ∨ e = .giveWin 0 0 0 0 false := by
    intro m i s e he
    have h1 := S.prefixOf_getElem? he
    cases i with
    | zero => exact .inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    | succ i => exact .inr (congrArg Prod.snd h1)
  have hop : ∀ m w, S.STrace.op (S.prefixOf (S.idleState [(s₀, .wait 0)] s₁) (S.idleEvent [(s₀, .wait 0)]) m)
      (M.simage waitTextA) w = none := by
    intro m w
    unfold S.STrace.op
    cases hx : (S.prefixOf (S.idleState [(s₀, .wait 0)] s₁) (S.idleEvent [(s₀, .wait 0)]) m)[w]? with
    | none => rfl
    | some x =>
      obtain ⟨x1, x2⟩ := x
      rcases hev _ w x1 x2 hx with ⟨-, h1⟩ | h1 <;> cases h1 <;> rfl
  have hmarks : ∀ m c, sMarksOf (M.simage waitTextA)
      (S.prefixOf (S.idleState [(s₀, .wait 0)] s₁) (S.idleEvent [(s₀, .wait 0)]) m) c = [] := by
    intro m c
    unfold sMarksOf
    refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
    split
    · rw [hop, Option.bind_none, ite_self]
    · rfl
  have hinput : ∀ q, (M.simage waitTextA).io.input (t₀.reg .rax) t₀.args = some q → q = 0 := fun q hq =>
    (Option.some.inj hq).symm
  refine ⟨M, waitTextA, S.genericOs, hw, _, _, 0, 0, 1, rfl, hstand, h, state, label, 0, hk.1, hhash, hmac,
    hkeyOf, hcr, hf.trans hwf.symm, hcf.trans hwcf.symm, hinf, fun d _ => hfair d, fun j => ?_, fun i _ => ?_⟩
  · refine ⟨j + 1, j + 1, Nat.le_succ j, Nat.le_succ j, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (emitted CEv.emit ((List.range (j + 1)).map label)).filter _ = [] from ?_]
      · exact Nat.zero_le _
      · refine List.filter_eq_nil_iff.mpr fun r hr => ?_
        obtain ⟨e', he', hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp he'
        exact List.filter_eq_nil_iff.mp (hq n).2.2.2.1 r hr
    · rw [show ((List.range (j + 1)).map label).filterMap _ = [] from ?_, eq_comm]
      · refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
        rcases hev _ i x.1 x.2 hi with ⟨-, h1⟩ | h1 <;> obtain ⟨x1, x2⟩ := x <;> cases h1 <;> rfl
      · refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
        rcases hlab n with h1 | ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, h1⟩ <;> rw [h1]
    · rw [hex, (hs _).1]
      rfl
    · intro c _ _
      rw [hmarks, (hs _).2]
    · intro c _ _
      have hst1 : S.idleState [(s₀, .wait 0)] s₁ (j + 1) = s₁ :=
        (S.idle_after [(s₀, .wait 0)] s₁ (Nat.succ_le_succ (Nat.zero_le j))).1
      rw [hst1]
      refine ⟨fun k t ht hc => ?_, fun hc hstart => ?_⟩
      · have hk0 : k = 0 := by
          by_contra hne
          have h1 : s₁.threads k = none := (if_neg hne).trans (if_neg hne)
          rw [h1] at ht
          cases ht
        subst hk0
        cases ht
        cases hc
        refine ⟨by rw [(hq _).1.1]; rfl, by rw [(hq _).1.2.1]; rfl, .inr ⟨fun w d' _ _ h1 => ?_, 0, rfl, ?_⟩⟩
        · rw [hop] at h1
          cases h1
        · rw [(hq _).1.2.2]
          rfl
      · rw [(hq _).1.1] at hstart
        have : ((M.initOn waitTextA s₀).ref.started c) = false := decide_eq_false hc
        rw [this] at hstart
        cases hstart
    · intro i c q hq'
      obtain ⟨s, e', k, t, hi, ht, hc, h1⟩ := hq'
      refine ⟨j + 1, ?_⟩
      have hseen : S.exchangesAll (M.simage waitTextA) ((S.prefixOf (S.idleState [(s₀, .wait 0)] s₁)
          (S.idleEvent [(s₀, .wait 0)]) (j + 1)).take i) = [] := by
        rw [show (S.prefixOf (S.idleState [(s₀, .wait 0)] s₁) (S.idleEvent [(s₀, .wait 0)]) (j + 1)).take i =
          S.prefixOf (S.idleState [(s₀, .wait 0)] s₁) (S.idleEvent [(s₀, .wait 0)]) (min i (j + 1)) from by
            unfold S.prefixOf
            rw [← List.map_take, List.take_range]]
        exact hex _
      have htake : ((List.range (j + 1)).map label).take (j + 1) = (List.range (j + 1)).map label :=
        List.take_of_length_le (by rw [List.length_map, List.length_range])
      rw [hseen, htake, (hs _).1]
      have hcq : c = 0 ∧ q = 0 := by
        rcases hev _ i s e' hi with ⟨h2, h3⟩ | h3
        · subst h2 h3
          rcases h1 with ⟨_, _, _, _, h1, _⟩ | ⟨h1 | h1 | h1, h2⟩
          · cases h1
          · cases h1
          · cases h1
            cases ht
            exact ⟨(Option.some.inj hc).symm, hinput q h2⟩
          · cases h1
        · subst h3
          rcases h1 with ⟨_, _, _, _, h1, _⟩ | ⟨h1 | h1 | h1, _⟩ <;> cases h1
      obtain ⟨rfl, rfl⟩ := hcq
      exact ⟨List.prefix_refl _, rfl, hopen _ (Nat.succ_le_succ (Nat.zero_le j))⟩
  · refine ⟨by rw [(hq i).1.1]; rfl, by rw [(hq i).1.2.1]; rfl, ?_⟩
    unfold aShown sShown
    rw [(hs i).1, (hs i).2, hex 1]
    rfl

end Gabbro.Core.Goal
