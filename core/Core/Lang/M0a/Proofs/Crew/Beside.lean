module

public import Core.Trusted.Proofs.AB.Agree.All
public import Core.Trusted.Proofs.AB.Several.Kept.All
public import Core.Trusted.Proofs.Goal.WaitsGroupNil
public import Core.Trusted.Proofs.Runs.Flow.SameChoiceB
public import Core.Lang.M0a.Proofs.A.Shadow.Follow
public import Core.Lang.M0a.Proofs.B.Alone
public import Core.Lang.M0a.Proofs.Crew.Under

/-
  The guarantees of B for every program in order, with all its contexts: each execution stands beside runs of A that
  keep them (`Ran.watch`, `Ran.guarantees`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl}

/-- They are plain accesses, locks, starts, handles passed on without an answer, and exchanges. -/
theorem TeamForm.threaded {i : Instr} (h : TeamForm i) : i.Threaded := by
  cases i with
  | load => exact ⟨h.1, h.2.2⟩
  | store => exact ⟨h.1, h.2.2.2, h.2.2.1⟩
  | send => exact h.2
  | _ => first | exact trivial | exact h | exact False.elim h

/-- A step of a program handles no secret and passes no memory of the program outside. -/
theorem Mild.low {outside : Ctx → Bool} {cs qs : List Nat} {s : State} {st : Step} (h0 : outside 0 = false)
    (h : Mild outside cs qs s st) : st.Low outside := by
  refine ⟨h.contrib, ?_⟩
  cases st with
  | access => exact h.2.2.2.2.2.1
  | alloc => exact h.2.2.2.2.1
  | grant c d =>
    intro hc
    rcases h.2.2.2 with ⟨h1, -⟩ | ⟨-, -, rfl, -⟩
    · cases h1.symm.trans hc
    · exact h0
  | share c d =>
    intro hc
    rcases h.2.2 with ⟨h1, -⟩ | ⟨-, h1, -⟩
    · cases h1.symm.trans hc
    · exact h1
  | _ => exact trivial

/-- The first start of a run of A is one of the program, whatever the loader leaves in the registers. -/
theorem Prog.Ok.first (hp : p.Ok) (hw : Hw) {c₀ : Ctx → Ctl} (hc : RestartCtlOk (elaborateText p.text) c₀) :
    Starts p hw (Root.first (domainsOfText p.text) c₀) := by
  have hb := Begins.init (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) hp.meek.main
  have hb : Begins (elaborateText p.text) (Decl.ofText p.text) hw (Root.first (domainsOfText p.text) c₀) :=
    ⟨hb.world, hb.ended, hb.bare, rfl, hc, hb.locks, hb.places⟩
  exact ⟨.begins hb (empty_tidy hp.meek.main _) (empty_dom _ _)
    (unlocked_empty (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl), hb, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- What the runs from the first start keep, the runs from every start keep, with the run that leads there. -/
theorem _root_.Gabbro.Core.Axiomatic.Rooted.keeps {code : Code} {decl : Decl} {dom : Ctx → Domain} {R : Root}
    {o : Ctx → Bool} (hR : Rooted code decl hw dom R) (hc : hw.dmaCoherent = true) (ho : o = decl.outside)
    (h : ∀ es v, ReachesBy (CStep code decl hw) (Root.first dom R.ctl) es v →
      RunGuarantees decl (State.empty dom none) (emitted CEv.emit es) hw ∧
        ReachKept { decl with outside := o } (State.empty dom none) (emitted CEv.emit es))
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (CStep code decl hw) R.sys es u) :
    RunOk decl hw dom none (R.run ++ emitted CEv.emit es) ∧
      ReachKept decl (State.empty dom none) (R.run ++ emitted CEv.emit es) := by
  subst ho
  obtain ⟨es₀, h1, -, h2⟩ := hR.by_
  have h3 := reachesBy_trans h1 hr
  have h4 : emitted CEv.emit (es₀ ++ es) = R.run ++ emitted CEv.emit es := by
    rw [h2, emitted, emitted, emitted, List.flatMap_append]
  obtain ⟨g1, g2⟩ := h _ _ h3
  have h5 := (reaches_origin h3 (fun _ h => absurd h List.not_mem_nil)
    (Ref.not_mem_restore_of_cryptoHygienic g1.cryptoHygienic)).2
  rw [h4] at g1 g2 h5
  exact ⟨⟨h5, g1, hc⟩, g2⟩

section ok

variable (hp : p.Ok) (hs : Selected p.text hw)
include hp hs

/-- What befalls an execution of a program: crashes and time, and outside parties that use, make and pass on cells. -/
theorem Ran.alone (R : Ran p hw t0 x) : x.Alone (Decl.ofText p.text).outside := fun i e he => by
  have K := hp.calm hs
  obtain ⟨_, _, X⟩ := id R.run
  obtain ⟨-, -, -, -, -, h6, h7, h8, -, h10, h11, h12, h13, h14, h15, h16, h17, -, h19, -, -, -, -, h24, h25, h26,
    -, h28, -⟩ := id X
  have no : ∀ {a : Prop} {b : Bool}, b = true → (b = false → a) := fun h h' => by rw [h] at h'; cases h'
  cases hh : e.ofHw with
  | true =>
    cases e with
    | crash => exact .inr (.inl rfl)
    | noise | writeBack | clockJump => exact .inl ⟨rfl, rfl⟩
    | crashWarm => exact no K.reset (h19 _ he).2
    | fault =>
      rcases h6 _ _ _ he with h | h
      · rw [K.faults] at h; cases h
      · exact no K.stable h
    | drainDev => exact no K.coherent (h25 _ _ he).1
    | drainDevTo => exact no K.coherent (h26 _ _ _ _ he).1
    | undRead => exact no K.undeclared (h7 _ _ _ he).1
    | undWrite => exact (h8 _ _ _ he).1.elim (no K.undeclared) fun h => no K.quiet h.1
    | undRegRead => exact no K.undeclared (h10 _ _ _ _ he).1
    | aliasPage => exact no K.resident (h11 _ _ _ _ he).1
    | copyOut => exact no K.resident (h12 _ _ _ he).1
    | physObs => exact no K.physical (h13 _ _ _ he).1
    | physObsCF => exact no K.physical (h14 _ _ _ _ he).1
    | restore => exact no K.restore (h15 _ he)
    | fork => exact no K.restore (h16 _ he)
    | hwFlip =>
      rcases h17 _ _ _ he with h | h
      · exact no K.stable h
      · exact no K.image h.2
    | _ => cases hh
  | false =>
    refine .inr (.inr ⟨rfl, ?_⟩)
    obtain ⟨evs, h1, -, h2⟩ := h28 e.ctx
    have hm := h1.1 i e he (.inl ⟨rfl, hh⟩)
    cases ho : (Decl.ofText p.text).outside e.ctx with
    | false =>
      refine ⟨fun hb => ?_, nofun⟩
      obtain ⟨evs, h3, h4, -⟩ := R.thread ho
      obtain ⟨h5, h6, h7⟩ := thread_even K.cpuFaults K.stable K.undeclared h4 _ (h3.1 i e he (.inl ⟨rfl, hh⟩))
      cases e with
      | glitch => exact h5 _ _ _ _ _ rfl
      | glitchPc => exact h6 _ _ _ _ _ _ rfl
      | undSet => exact h7 _ _ _ _ _ _ rfl
      | resetDev => exact no K.reset (h24 _ _ he)
      | crashWarm => cases hh
      | _ => exact hb
    | true =>
      have h3 := h2 ho _ hm
      dsimp only at h3
      rcases h3 with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -, h', -⟩ | h | h | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
        ⟨_, _, _, _, _, _, _, _, -, h, h', -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -, -, -, h'⟩ |
        ⟨_, _, h⟩ | ⟨_, h⟩
      · rw [h]; exact ⟨id, fun _ => trivial⟩
      · rw [h]; exact ⟨id, fun _ => trivial⟩
      · exact no K.coherent h'
      · rw [h] at hh; cases hh
      · rw [h] at hh; cases hh
      · rw [h]; exact ⟨id, fun _ => trivial⟩
      · exact no K.zeroes h'
      · rw [h]; exact ⟨id, fun _ => trivial⟩
      · rw [h]; exact ⟨id, fun _ => trivial⟩
      · rcases h' with ⟨h', -⟩ | ⟨h', -⟩
        · exact no K.signals h'
        · rw [K.device] at h'; cases h'
      · rw [h]; exact ⟨id, fun _ => trivial⟩
      · rw [h] at he
        exact no K.reset (h24 _ _ he)

/-- Every run of A of a program keeps the guarantees and handles no secret, from every start. -/
theorem Prog.Ok.keeps {R : Root} (hR : Rooted (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) R)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) R.sys es u) :
    RunOk (Decl.ofText p.text) hw (domainsOfText p.text) none (R.run ++ emitted CEv.emit es) ∧
      ReachKept (Decl.ofText p.text) (State.empty (domainsOfText p.text) none) (R.run ++ emitted CEv.emit es) ∧
        ∀ st ∈ emitted CEv.emit es, st.Low (Decl.ofText p.text).outside := by
  have h1 := hR.keeps (hp.calm hs).coherent (o := fun c => (Decl.ofText p.text).outside c || deviceCtx p.text c)
    (funext fun c => by rw [deviceCtx, hp.headed.devices]; exact Bool.or_false _) (fun es v h => by
      obtain ⟨-, g1, -, -, -, g2, -⟩ := (hp.first hw hR.start).guarantees hp hs h
      exact ⟨g1, g2⟩) hr
  refine ⟨h1.1, h1.2, fun st hst => ?_⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hst
  exact Mild.low hp.meek.main (((hp.rig hs).mildly (p.rig_dom ▸ hR) hr).steps k st hk)

/-- Every execution of a program, with the memory it started from, stands beside runs of A that keep the guarantees. -/
theorem Ran.watchFrom (R : Ran p hw t0 x) {img ua : Nat → Nat} (X : ExecutionOfFrom (elaborateText p.text) hw
    (Decl.ofText p.text).outside (Decl.ofText p.text).device (Decl.ofText p.text).clearance (domainsOfText p.text) t0
    img ua x) : Watch (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) t0 img ua x := by
  have K := hp.calm hs
  have hG := hp.rig hs
  have h1 := hG.safeOnA
  have h2 := hG.noRaceOnA
  rw [p.rig_dom] at h1 h2
  exact ⟨X, X.several R.dur (fun _ _ h => (Prog.heldForm h).team.threaded) (R.alone hp hs)
    (fun i c m he _ => ⟨(R.msgs i c m he).1.trans (hp.headed.label _).symm, (R.msgs i c m he).2, K.random _⟩)
    K.zeroes K.pool (fun _ _ => ⟨K.iommu, K.pages⟩) h1 h2, R.start, fun _ hR _ _ hr _ => hp.keeps hs hR hr⟩

theorem Ran.watch (R : Ran p hw t0 x) : ∃ img ua, Watch (elaborateText p.text) (Decl.ofText p.text) hw
    (domainsOfText p.text) t0 img ua x :=
  have ⟨img, ua, X⟩ := id R.run
  ⟨img, ua, R.watchFrom hp hs X⟩

/-- No context is started twice in one start. -/
theorem Ran.spawnsOnce (R : Ran p hw t0 x) : x.SpawnsOnce := by
  obtain ⟨_, _, W⟩ := R.watch hp hs
  exact (W.spawns (device := fun _ => false)).2.1

/-- Every program in order has an execution, the one in which nothing has happened yet; with it the premises `Watch`
    (`Ran.watch`), and for an accepted one `Solo` (`Ran.solo`) and `Dutiful` (`Ran.dutiful`), hold of an execution. -/
theorem Ran_erfuellbar :
    ∃ t0 x, Ran p hw t0 x ∧ ∀ i, x.event i = none := by
  have K := hp.calm hs
  have h := AB.aRunsAreBExecutions (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) none [] _
    (.refl _) (runGuarantees_nil _ _ _) K.coherent
  exact ⟨_, _, ⟨⟨_, _, h⟩, rfl, fun _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
    fun _ => .inr rfl⟩,
    fun _ => rfl⟩

theorem Watch_erfuellbar : ∃ t0 img ua x, Watch (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) t0
    img ua x := by
  obtain ⟨t0, x, R, -⟩ := Ran_erfuellbar hp hs
  obtain ⟨img, ua, W⟩ := R.watch hp hs
  exact ⟨t0, img, ua, x, W⟩

/-- Every guarantee of B in every execution of the text of a program in order, from any start. -/
theorem Ran.guarantees (R : Ran p hw t0 x) {M : CodeModel} {d : Decl} (hd : ∀ w, d.recover w = true) :
    M.BGuaranteesOf p.text d hw x := by
  obtain ⟨_, _, W⟩ := R.watch hp hs
  have hm := hp.meek
  exact Watch.guarantees (M := M) (p := p.text) W (fun _ hc => hp.confined hs hc)
    (fun _ _ _ h => (hp.rig hs).ranked h) hd hm.device (fun c => by rw [deviceCtx, hp.headed.devices]; rfl)
    hp.headed.durable hm.budget hm.hold hm.protocol

end ok

end Gabbro.Core.Lang.M0a
