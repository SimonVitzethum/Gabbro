module

public import Core.Trusted.Proofs.AB.Several.Beside.Serial
public import Core.Trusted.Proofs.AB.Run.Coupled

/-
  An execution of B of a program with several contexts and outside parties, memory safe, confined and race free on A,
  has a run of A in which every context does the same (`serialised`), and is itself race free (`raceFree_of_A`). It may
  start from any controls and crash; a run of A stands beside it from its last crash on (`ExecutionOfFrom.upTo`). The
  contexts may create, free and share cells and grant handles; an outside party reads and writes what it was given at
  any time, makes cells, passes handles on and flushes its translations. What the theorem asks of the execution holds
  of every run of A of such a program, read as events (`serialised_of_run`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {img ua : Nat → Nat}
  {t0 : Ctx → TCtl}

/-- The event happens to a context and is not its own doing: a fault of a register, a reset, a crash that keeps
    a part of the machine. -/
def Ev.Befalls : Ev → Prop
  | .glitch .. | .glitchPc .. | .undSet .. | .resetDev _ | .crashWarm => True
  | _ => False

/-- An access, a new cell, a handle passed on, a flush of translations or an answer: what outside parties do in the
    scope. -/
def Ev.Lends : Ev → Prop
  | .access .. | .alloc .. | .grant .. | .share .. | .flushDev .. | .recv .. => True
  | _ => False

/-- The machine may crash and spend time; else nothing befalls a context, and outside parties use, make and pass on
    cells, flush their translations and touch the timing cells. -/
def Execution.Alone (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ i e, x.event i = some e →
    (e.idle = true ∧ e.ofHw = true) ∨ e = .crash ∨ (e.ofHw = false ∧ ¬ e.Befalls ∧ (outside e.ctx = true → e.Lends))

/-- What an instruction of such a program does is plain. -/
theorem Emits.plain {dur : Instr → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr} {e : Ev} (hz : hw.zeroesFresh = true)
    (hi : ins.Threaded) (h : Emits x hw dur c n t ins e t') :
    e.Shared ∧ ∀ h ev a d, e = .access h ev a d → ev.order = .na := by
  cases h with
  | load =>
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨⟨.inl rfl, nofun, rfl, rfl, rfl⟩, fun _ _ _ _ h => by cases h; rfl⟩
  | store _ _ _ _ _ _ _ _ _ _ h6 h7 =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    cases h6
    cases (if_pos (rfl : (1 : Width).bytes _ = {})).mp h7
    exact ⟨⟨.inl rfl, nofun, rfl, rfl, rfl⟩, fun _ _ _ _ h => by cases h; rfl⟩
  | grant _ _ _ _ h6 =>
    cases hi
    exact ⟨h6, nofun⟩
  | send _ _ _ _ _ _ _ h6 =>
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨⟨rfl, h6⟩, nofun⟩
  | allocFresh _ _ _ _ _ _ _ _ _ _ _ h6 => rw [hz] at h6; cases h6
  | allocSFresh _ _ _ _ _ _ _ _ _ _ _ _ h6 => rw [hz] at h6; cases h6
  | allocPFresh _ _ _ _ _ _ _ _ _ h6 => rw [hz] at h6; cases h6
  | spawn | spawnFail | join | lock | lockWait | unlock | alloc | allocS | allocP | allocFail | allocSFail |
    allocPFail | free | share | ask | assert | mark | require => exact ⟨trivial, fun _ _ _ _ h => nomatch h⟩
  | _ => exact hi.elim

/-- What the contexts of such a program do is plain. -/
theorem ThreadSteps.plain {c : Ctx} {s : ThreadStage} {evs : List (Nat × Ev)} (hz : hw.zeroesFresh = true)
    (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (h : ThreadSteps x code hw c s evs) :
    (∀ p ∈ evs, ¬ p.2.Befalls) → ∀ p ∈ evs, p.2.Shared ∧ ∀ h ev a d, p.2 = .access h ev a d → ev.order = .na := by
  induction h with
  | done => exact fun _ _ h => by cases h
  | ran _ _ _ _ _ _ ih => exact ih
  | go s s' i e evs h1 _ ih =>
    intro h2 p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have h3 := h2 _ List.mem_cons_self
      cases h1 with
      | crashWarm | resetDev | glitch | glitchPc | undSet => exact (h3 trivial).elim
      | crash | answer | tick | touch | spec | stop | overTick | overTouch =>
          exact ⟨trivial, fun _ _ _ _ h => nomatch h⟩
      | emit t t' ins _ dm _ h4 h5 =>
        have hi := hc _ _ h4
        exact h5.plain hz hi
    · exact ih (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) p hp

/-- Where there is an outside party, a revoke flushes the translations it kept (row 21), and pages are not empty.
    Without the first a party that passes a handle on reaches the cell still, which is not memory safe on A either.
    An accepted text has both (`pages_of_text`). -/
def Pages (decl : Decl) (hw : Hw) : Prop :=
  ∀ c, decl.outside c = true → hw.iommuFlushOnRevoke = true ∧ hw.pageWords ≠ 0

/-- The assumptions of the serialisation, from an execution of B of the code. -/
theorem ExecutionOfFrom.several
    (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x)
    (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (ha : x.Alone decl.outside)
    (hm : x.Heeds decl) (hz : hw.zeroesFresh = true) (hpool : hw.pool = none) (hp : Pages decl hw)
    (hs : SafeOnA code decl hw dom) (hr : NoRaceOnA code decl hw dom) : Several code decl hw dom x := by
  obtain ⟨-, -, hwf, hdom, hrt, -, -, -, -, -, -, -, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, ht, hh⟩ := h
  -- what a context of the program does
  have inside : ∀ i e, x.event i = some e → e.ofHw = false → decl.outside e.ctx = false →
      e.Shared ∧ ∀ h ev a d, e = .access h ev a d → ev.order = .na := by
    intro i e he h1 h2
    obtain ⟨evs, h4, h5, -⟩ := ht e.ctx
    refine (h5 h2).1.steps.plain hz hc (fun p hp hb => ?_) (i, e) (h4.1 i e he (.inl ⟨rfl, h1⟩))
    rcases ha _ _ (h4.2.1 p hp).1 with ⟨h6, -⟩ | h6 | h6
    · generalize p.2 = e' at h6 hb
      cases e' <;> first | exact hb | cases h6
    · rw [h6] at hb; exact hb
    · exact h6.2.1 hb
  -- what an outside party does
  have beyond : ∀ i e, x.event i = some e → e.ofHw = false → decl.outside e.ctx = true →
      e.idle = false → Foreign x decl hw i e := by
    intro i e he h1 h2 hid
    have h3 : e.Lends := by
      rcases ha i e he with ⟨-, h⟩ | rfl | h
      · rw [h1] at h; cases h
      · cases h1
      · exact h.2.2 h2
    obtain ⟨evs, h4, -, h5⟩ := ht e.ctx
    rcases h5 h2 (i, e) (h4.1 i e he (.inl ⟨rfl, h1⟩)) with ⟨_, h⟩ | ⟨h, ev, h6, h7, h8, -, p1, p2, -, h9, -, h10⟩ |
      ⟨_, _, h, -⟩ | h | h | ⟨_, _, _, _, _, _, _, hkd, h6, -, -, h7⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨d, h, shp, h6, h7, h8, h9, -, h10⟩ | ⟨d, h, shp, h6, h7, h8, h9, -, h10⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · replace h : e = _ := h; rw [h] at hid; cases hid
    · replace h6 : e = _ := h6
      subst h6
      refine .inl ⟨h, ev, rfl, h7, h8, p1, p2, h9, fun h => ?_⟩
      obtain ⟨g1, g2, -, n, c', m, o, lb, k, pu, du, ly, shp, g3, g4, g5, -⟩ := h10 h
      refine ⟨g1, g2, n, c', m, o, lb, k, pu, du, ly, shp, g3.resolve_right ?_, g4, g5⟩
      rintro ⟨_, g6⟩
      rcases ha _ _ g6 with ⟨h, -⟩ | h | ⟨g7, -, g8⟩
      · cases h
      · cases h
      · cases g9 : decl.outside c' with
        | true => exact g8 g9
        | false => exact (inside _ _ g6 g7 g9).1
    · replace h : e = _ := h; rw [h] at h3; exact h3.elim
    · replace h : e = _ := h; rw [h] at h3; exact h3.elim
    · replace h : e = _ := h; rw [h] at h3; exact h3.elim
    · obtain ⟨g1, g2, g3, g4, g5, g6, -, g7⟩ := h7
      exact .inr (.inl ⟨_, _, _, _, _, _, _, _, h6, hkd, g1, g2, g3, g4, g5, g6, g7⟩)
    · replace h : e = _ := h; rw [h] at h3; exact h3.elim
    · exact .inr (.inr (.inl ⟨_, d, h, shp, .inl h6, h7, h8, h9, h10⟩))
    · exact .inr (.inr (.inl ⟨_, d, h, shp, .inr h6, h7, h8, h9, h10⟩))
    · replace h : e = _ := h; rw [h] at h3; exact h3.elim
    · exact .inr (.inr (.inr ⟨_, _, _, h⟩))
    · replace h : e = _ := h; rw [h] at h3; exact h3.elim
  refine ⟨hwf, hrt, hh, hd, hdom, hz, hpool, hp, fun i e he => ?_, fun i e he => (ha i e he).imp_right (·.imp_right
      (·.1)),
    hcr, fun i h ev a d he h1 => (inside _ _ he rfl h1).2 _ _ _ _ rfl, beyond, fun i e he h1 h2 h3 => ?_, hm, hc, hs,
        hr⟩
  · rcases ha i e he with ⟨h1, -⟩ | rfl | ⟨h1, -, -⟩
    · cases e <;> first | trivial | cases h1
    · trivial
    · cases h2 : decl.outside e.ctx with
      | true =>
        cases h3 : e.idle with
        | false => exact (beyond i e he h1 h2 h3).shared
        | true => cases e <;> first | trivial | cases h3
      | false => exact (inside i e he h1 h2).1
  · obtain ⟨evs, h4, h5, -⟩ := ht e.ctx
    have h6 : e ≠ .crash ∧ e ≠ .crashWarm := by constructor <;> rintro rfl <;> cases h1
    obtain ⟨s, c₀, d, h7, h8, h9⟩ := (h5 h3).2.1 h2 (i, e) (h4.1 i e he (.inl ⟨rfl, h1⟩)) h6
    exact ⟨s, c₀, d, hwf.hbForward _ _ h8, h7, h9⟩

/-- A run of A goes beside the execution, from its start or its last crash to its end; its first start is any one that
    matches that of the execution, and each context is on its way to the control `g` names for it. -/
theorem Several.besideTo (S : Several code decl hw dom x) {g : Ctx → Option (TCtl × Nat)}
    (ht : ∀ c, decl.outside c = false → ∃ evs, Until x c 0 (x.goal (g c)) evs ∧
      Walks x code hw c ((g c).map Prod.fst) (.run (t0 c)) evs)
    {c₀ : Ctx → Ctl} (hc₀ : ∀ c, (AdmissibleCtlOne code c (c₀ c) ∨ c₀ c = Ctl.init
      code c) ∧ CtlRel x.log c 0 (c₀ c) (t0 c) ∧ (t0 c).owed = none) {n : Nat} (hn : n ≤ x.size)
    (hm : ∀ c, n ≤ x.goal (g c)) :
    ∃ k R u run ix L, Standing code decl hw dom x g k n R u run ix L ∧ R.ctl = c₀ := by
  have hE : Even x 0 0 (State.empty dom none) := by rw [← S.dom0]; exact .start x
  refine S.beside (R₀ := ⟨c₀, Root.first dom c₀, []⟩) ⟨⟨.inl rfl, Nat.le_refl _, fun _ _ h =>
      absurd h (Nat.not_lt_zero _),
    .first fun c => (hc₀ c).1, .start _, .nil x _, fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), hE,
    .start _ x dom, .start x, .start decl hw x dom, fun _ _ => .empty rfl rfl, fun _ _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, fun _ _ => rfl, fun c hc _ => ?_⟩ _ hn hm
  obtain ⟨evs, h1, h2⟩ := ht c hc
  exact ⟨_, [], evs, h1, nofun, h2, ⟨rfl, (hc₀ c).2.1, fun p h => by
    rw [(hc₀ c).2.2] at h; cases h⟩, by
      show 0 + dueEvents (t0 c).owed ≤ 0
      rw [(hc₀ c).2.2]
      exact Nat.le_refl 0⟩

/-- A run of A goes beside the execution, from its start or its last crash to its end, and its first start is any one
    that matches that of the execution. -/
theorem ExecutionOfFrom.besideFrom
    (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x)
    (S : Several code decl hw dom x) {c₀ : Ctx → Ctl} (hc₀ : ∀ c, (AdmissibleCtlOne code c (c₀ c) ∨ c₀ c = Ctl.init
      code c) ∧ CtlRel x.log c 0 (c₀ c) (t0 c) ∧ (t0 c).owed = none) {n : Nat} (hn : n ≤ x.size) :
    ∃ k R u run ix L, Standing code decl hw dom x (fun _ => none) k n R u run ix L ∧ R.ctl = c₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h
  refine S.besideTo (fun c hc => ?_) hc₀ hn fun _ => hn
  obtain ⟨evs, h1, h2, -⟩ := ht c
  exact ⟨evs, (h1.left S.wf).until S.wf, (h2 hc).1.steps.walks⟩

/-- A run of A goes beside the execution, from its start or its last crash to its end. -/
theorem ExecutionOfFrom.beside
    (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x)
    (S : Several code decl hw dom x) (h0 : ∀ c, RestartTCtlOk code c (t0 c)) {n : Nat} (hn : n ≤ x.size) :
    ∃ k R u run ix L, Standing code decl hw dom x (fun _ => none) k n R u run ix L := by
  obtain ⟨c₀, hc₀⟩ := Classical.skolem.mp fun c => ctl_of_restart (h0 c) x.log 0
  obtain ⟨k, R, u, run, ix, L, H, -⟩ := h.besideFrom S hc₀ hn
  exact ⟨k, R, u, run, ix, L, H⟩

/-- A run of A goes beside the execution up to an event that is none of the hardware, from the last start before it. -/
theorem ExecutionOfFrom.upTo
    (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x)
    (S : Several code decl hw dom x) (h0 : ∀ c, RestartTCtlOk code c (t0 c)) {i : Nat} {e : Ev}
    (he : x.event i = some e) (hh : e.ofHw = false) :
    ∃ k R u run ix L, Standing code decl hw dom x (fun _ => none) k (i + 1) R u run ix L ∧ k ≤ i ∧
      ∀ a e', x.event a = some e' → e'.ofHw = false → a < k → x.CrashBetween a i := by
  obtain ⟨k, R, u, run, ix, L, H⟩ := h.beside S h0 (S.wf.lt_size he)
  have hk : k ≤ i := by
    refine Nat.le_of_lt_succ (Nat.lt_of_le_of_ne H.le fun h1 => ?_)
    rcases H.base with h2 | ⟨j, h2, h3⟩
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2
      cases he.symm.trans h3
      cases hh
  refine ⟨k, R, u, run, ix, L, H, hk, fun a e' h1 h2 h3 => ?_⟩
  rcases H.base.cut S.wf he hk h3 with h4 | ⟨e₂, h4, h5⟩
  · exact h4
  · cases h1.symm.trans h4
    rw [h2] at h5
    cases h5

/-- A run of A that goes beside the whole execution is, from its first start,
    one in which each context does the same. -/
theorem Standing.serial {k : Nat} {R : Root} {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} (hw' : x.WellFormed)
    {g : Ctx → Option (TCtl × Nat)}
    (H : Standing code decl hw dom x g k x.size R u run ix L) :
    ∃ es, ReachesBy (CStep code decl hw) (Root.first dom R.ctl) es u ∧ SameThreadsInside decl.outside x
      (Execution.ofList (readRun (State.empty dom none) [] (emitted CEv.emit es)) dom none) := by
  obtain ⟨es, h1, -, rfl⟩ := H.reached.by_
  obtain ⟨es₀, h2, -, h3⟩ := H.root.by_
  refine ⟨es₀ ++ es, reachesBy_trans h2 h1, .of (fun i e he => hw'.lt_size he) fun c hc => ?_⟩
  unfold emitted
  rw [List.flatMap_append]
  show threadOf c (readRun _ _ (emitted CEv.emit es₀ ++ emitted CEv.emit es)) = _
  rw [← h3, ← H.reached.reads]
  exact H.same c hc

/-- Every execution of B from the start of the text has a run of A from there in which each context does the same. -/
theorem ExecutionOfFrom.serialInit
    (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom (TCtl.init code) img ua x)
    (S : Several code decl hw dom x) : ∃ es u, ReachesBy (CStep code decl hw) (codeInit code dom) es u ∧
      SameThreadsInside decl.outside x
        (Execution.ofList (readRun (State.empty dom none) [] (emitted CEv.emit es)) dom none) := by
  obtain ⟨_, _, u, _, _, _, H, hR⟩ := h.besideFrom S (c₀ := Ctl.init code) (fun c => ⟨.inr rfl, ctlRel_init _ code c 0,
    rfl⟩) (Nat.le_refl _)
  obtain ⟨es, h1, h2⟩ := H.serial S.wf
  rw [hR] at h1
  exact ⟨es, u, h1, h2⟩

/-- Every execution of B of a program with several contexts, memory safe, confined and race free on A,
    from any start and
    with crashes, has a run of A in which each context does the same. -/
theorem serialised (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x)
    (h0 : ∀ c, RestartTCtlOk code c (t0 c))
    (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (ha : x.Alone decl.outside)
    (hm : x.Heeds decl) (hz : hw.zeroesFresh = true) (hpool : hw.pool = none) (hp : Pages decl hw)
    (hs : SafeOnA code decl hw dom) (hr : NoRaceOnA code decl hw
        dom) :
    ∃ c₀ es u, RestartCtlOk code c₀ ∧ ReachesBy (CStep code decl hw) (Root.first dom c₀) es u ∧
        SameThreadsInside decl.outside x
      (Execution.ofList (readRun (State.empty dom none) [] (emitted CEv.emit es)) dom none) := by
  have S := h.several hd hc ha hm hz hpool hp hs hr
  obtain ⟨k, R, u, run, ix, L, H⟩ := h.beside S h0 (Nat.le_refl _)
  obtain ⟨es, h1, h2⟩ := H.serial S.wf
  exact ⟨_, es, u, H.root.start, h1, h2⟩

/-- Race freedom on A of a memory safe and confined program is its race freedom on B. -/
theorem ExecutionOfFrom.raceFree
    (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x)
    (S : Several code decl hw dom x) (h0 : ∀ c, RestartTCtlOk code c (t0 c)) : RaceFree x := by
  obtain ⟨k, R, u, run, ix, L, H⟩ := h.beside S h0 (Nat.le_refl _)
  have hO := H.ordered
  have sharp : ∀ {i h ev a d}, x.event i = some (.access h ev a d) → ev.order.atomic = false →
      (Ev.access h ev a d).Sharp := fun h1 h2 => by
    rcases (S.plain _ _ h1).1 with h3 | h3
    · exact h3
    · rw [h3] at h2; cases h2
  refine ⟨fun i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne hl hk _ ha => ?_, ?_, ?_, ?_, ?_⟩
  · replace ha : e1.order.atomic = false ∨ e2.order.atomic = false := ha.imp_right fun h => h.resolve_right fun h =>
      h.1 ((S.plain _ _ hi).2.2.2.1.trans (S.plain _ _ hj).2.2.2.1.symm)
    rcases Nat.lt_trichotomy i j with h3 | rfl | h3
    · exact .inl (hO i j _ _ e2.loc (Nat.zero_le _) h3 (S.wf.lt_size hj) hi hj hl rfl (ha.imp (sharp hi) (sharp hj))
        (hk.imp (fun h => ⟨_, h, hl, rfl⟩) fun h => ⟨_, h, rfl, rfl⟩))
    · cases hi.symm.trans hj
      exact absurd rfl hne
    · exact .inr (hO j i _ _ e2.loc (Nat.zero_le _) h3 (S.wf.lt_size hi)
        hj hi rfl hl (ha.symm.imp (sharp hj) (sharp hi))
        (hk.symm.imp (fun h => ⟨_, h, rfl, rfl⟩) fun h => ⟨_, h, hl, rfl⟩))
  · exact fun _ _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim
  · exact fun _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim
  · exact fun _ _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim
  · exact fun _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim

/-- Race freedom on A of a memory safe and confined program is its race freedom on B. -/
theorem raceFree_of_A (h : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x)
    (h0 : ∀ c, RestartTCtlOk code c (t0 c))
    (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (ha : x.Alone decl.outside)
    (hm : x.Heeds decl) (hz : hw.zeroesFresh = true) (hpool : hw.pool = none) (hp : Pages decl hw)
    (hs : SafeOnA code decl hw dom) (hr : NoRaceOnA code decl hw
        dom) : RaceFree x :=
  h.raceFree (h.several hd hc ha hm hz hpool hp hs hr) h0

/-- The steps of an instruction of such a program are of its context and befall no one. -/
theorem _root_.Gabbro.Core.Ref.Exec.own {s : State} {c d : Nat} {l l' : Ctl} {tl : List (Ctx × Nat)} {ins : Instr}
    {st : Step} (hi : ins.Threaded) (h : Exec hw s c l d tl ins (some st) l') (s' : State) (evs : List Ev) :
    (readStep s' evs st).ctx = c ∧ (readStep s' evs st).ofHw = false ∧ ¬ (readStep s' evs st).Befalls := by
  cases h <;> first | exact hi.elim | exact ⟨rfl, rfl, id⟩

theorem readRun_all {P : Ev → Prop} : ∀ (rs : Run) (s : State) (evs : List Ev), (∀ e ∈ evs, P e) →
    (∀ st ∈ rs, ∀ s evs, P (readStep s evs st)) → ∀ e ∈ readRun s evs rs, P e
  | [], _, _, h, _ => h
  | r :: rs, s, evs, h, h1 => readRun_all rs (r.apply s) (evs ++ [readStep s evs r]) (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact h e he
      · rw [List.mem_singleton.mp he]; exact h1 r List.mem_cons_self s evs)
      fun st hst => h1 st (List.mem_cons_of_mem _ hst)

/-- The steps of instructions and of outside parties, from any state. -/
theorem acts_alone (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) {u u' : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u es u') : (∀ o ∈ es, CEv.Acts o) → ∀ st ∈ emitted CEv.emit es, ∀ s evs,
      (readStep s evs st).ofHw = false ∧ ¬ (readStep s evs st).Befalls ∧
        (decl.outside (readStep s evs st).ctx = true → (readStep s evs st).Lends) := by
  induction h with
  | refl => exact fun _ _ h => by cases h
  | cons e h1 _ ih =>
    intro h2 st hst s evs
    rcases List.mem_append.mp (show st ∈ CEv.emit e ++ emitted CEv.emit _ from hst) with h3 | h3
    swap
    · exact ih (fun o ho => h2 o (List.mem_cons_of_mem _ ho)) st h3 s evs
    cases h1 with
    | @act c _ r _ _ ho _ _ hi hx =>
      rcases List.mem_append.mp (show st ∈ r.toList ++ _ from h3) with h4 | h4
      · cases r with
        | none => cases h4
        | some r =>
          cases List.mem_singleton.mp h4
          obtain ⟨h5, h6⟩ := hx.own (hc _ _ hi) s evs
          exact ⟨h6.1, h6.2, fun h => by rw [h5, ho] at h; cases h⟩
      · rcases List.mem_cons.mp h4 with rfl | h4
        · exact ⟨rfl, id, fun h => by cases ho.symm.trans h⟩
        · cases List.mem_singleton.mp h4
          exact ⟨rfl, id, fun h => by cases ho.symm.trans h⟩
    | env =>
      have h4 := h2 _ List.mem_cons_self
      cases List.mem_singleton.mp h3
      cases st <;> first | exact ⟨rfl, id, fun _ => trivial⟩ | exact h4.elim
    | _ => exact (h2 _ List.mem_cons_self).elim

/-- The answers of a run of A are those `OutsideStep` lets come. -/
theorem acts_heed (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (hr : ∀ q, decl.random q = [])
    {u u' : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es u') : (∀ o ∈ es, CEv.Acts o) →
      ∀ st ∈ emitted CEv.emit es, ∀ s evs c m, readStep s evs st = .recv c m →
        m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64 ∧ decl.random m.qid = [] := by
  induction h with
  | refl => exact fun _ _ h => by cases h
  | cons e h1 _ ih =>
    intro h2 st hst s evs
    rcases List.mem_append.mp (show st ∈ CEv.emit e ++ emitted CEv.emit _ from hst) with h3 | h3
    swap
    · exact ih (fun o ho => h2 o (List.mem_cons_of_mem _ ho)) st h3 s evs
    cases h1 with
    | @act c _ r _ _ ho _ _ hi hx =>
      rcases List.mem_append.mp (show st ∈ r.toList ++ _ from h3) with h4 | h4
      · cases r with
        | none => cases h4
        | some r =>
          cases List.mem_singleton.mp h4
          have h5 := hc _ _ hi
          intro c' m h6
          cases hx <;> first | exact h5.elim | cases h6
      · rcases List.mem_cons.mp h4 with rfl | h4
        · exact nofun
        · cases List.mem_singleton.mp h4
          exact nofun
    | env h =>
      have h4 := h2 _ List.mem_cons_self
      cases List.mem_singleton.mp h3
      intro c m h6
      cases st <;> first | cases h6 | exact h4.elim
      exact ⟨h.2.1, h.2.2.1, hr _⟩
    | _ => exact (h2 _ List.mem_cons_self).elim

/-- Every run of A by the instructions of such a program and what outside parties do that keeps the guarantees is,
    read as events, an execution of B
    as `serialised` asks for it. -/
theorem serialised_of_run (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) {es : List (Option CEv)} {u : CSys}
    (h : ReachesBy (CStep code decl hw) (codeInit code dom none) es u) (ha : ∀ o ∈ es, CEv.Acts o)
    (hg : RunGuarantees decl (State.empty dom none) (emitted CEv.emit es) hw) (hcoh : hw.dmaCoherent = true)
    (hr : ∀ q, decl.random q = []) :
    let x := Execution.ofList (readRun (State.empty dom none) [] (emitted CEv.emit es)) dom none
    ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom (TCtl.init code) (fun _ => 0) (fun _ => 0) x ∧
      x.durRegion = none ∧ x.Alone decl.outside ∧ x.Heeds decl := by
  have hR : RunOk decl hw dom none (emitted CEv.emit es) :=
    ⟨(reaches_origin h (fun _ h => absurd h List.not_mem_nil) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2,
      hg, hcoh⟩
  refine ⟨readX_executionOf h (keeps_of_guarantees hg) hcoh (agree_confined hR) (agree_sharesConfined hR), rfl, fun i e he => .inr (.inr ?_),
    fun i c m he _ => readRun_all (P := fun e => ∀ c m, e = .recv c m → m.label = decl.qlabel m.qid ∧
      m.payload < 2 ^ 64 ∧ decl.random m.qid = []) _ _ _ (fun _ h => absurd h List.not_mem_nil)
      (acts_heed hc hr h ha) _ (List.mem_of_getElem? he) c m rfl⟩
  exact readRun_all (P := fun e => e.ofHw = false ∧ ¬ e.Befalls ∧ (decl.outside e.ctx = true → e.Lends)) _ _ _
    (fun _ h => absurd h List.not_mem_nil) (acts_alone hc h ha) e (List.mem_of_getElem? he)

end Gabbro.Core.Axiomatic
