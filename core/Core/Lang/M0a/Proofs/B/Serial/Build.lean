module

public import Core.Lang.M0a.Proofs.B.Serial.Mirrors
public import Core.Lang.M0a.Proofs.B.Flow.Kept

/-
  Every execution of B of an accepted text is mirrored by a run of A in which each context of the program does the same:
  A runs the instructions in the order of the events of the program, and the outside takes its steps between them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n m : Nat} {u u' : CSys} {L W W' : List Ev}

/-- The reading tick a context still owes for the instruction it ran without an event. -/
def owing (t : TCtl) : List Ev :=
  match t.owed with
  | some q => if q.ticked = false ∧ q.ins.readsArrival = true then [.tick 0 0 true] else []
  | none => []

theorem owing_none {t : TCtl} (h : t.owed = none) : owing t = [] := by unfold owing; rw [h]

/-- The next event of the program is a crash, or there is none. -/
def Over (evs : List (Nat × Ev)) : Prop := evs = [] ∨ ∃ i r, evs = (i, .crash) :: r

/-- Where the run of A stands against the stage of the program in B, before the events `evs`; `W` is what A did
    ahead. -/
inductive Beside (p : Prog) (u : CSys) (evs : List (Nat × Ev)) : ThreadStage → List Ev → Prop
  | rest (s : ThreadStage) : Over evs → Beside p u evs s []
  | run (t : TCtl) (D K : Reg → Prop) : u.ref.ended 0 = false → Open (elaborateText p.text) t D K →
      Abreast (u.ctl 0) t D K →
      (owing t ≠ [] → ∃ i e r, evs = (i, e) :: r ∧ e ≠ .crash ∧ ∀ m, e ≠ .recv 0 m) → Beside p u evs (.run t) (owing t)
  | over (cell d : Nat) (tk : Touch) : Beside p u evs (.over cell d tk) []

theorem Beside.congr {evs : List (Nat × Ev)} {s : ThreadStage} (h : Beside p u evs s W) (h1 : u'.ctl = u.ctl)
    (h2 : u'.ref.ended = u.ref.ended) : Beside p u' evs s W := by
  cases h with
  | rest _ h => exact .rest _ h
  | run t D K h3 h4 h5 h6 => exact .run t D K (by rw [h2]; exact h3) h4 (by rw [h1]; exact h5) h6
  | over => exact .over _ _ _

/-- An instruction that looks at the answers does it at its tick. -/
theorem silent_tick {f : Nat → Nat → Nat} {t v : TCtl} {ins : Instr} (h : Axiomatic.Silent x f 0 n t ins v)
    (hr : ins.readsArrival = true) : AtTick x 0 n := by
  cases h <;> first | assumption | cases hr

theorem emits_reads {dur : Instr → Nat} {t v : TCtl} {ins : Instr} {e : Ev}
    (h : Axiomatic.Emits x hw dur 0 n t ins e v) : ins.readsArrival = false := by
  cases h <;> rfl

theorem emits_crash {dur : Instr → Nat} {t v : TCtl} {ins : Instr} : ¬ Axiomatic.Emits x hw dur 0 n t ins .crash v := by
  intro h; cases h

section Text

variable (hp : p.Accepted) (hs : Selected p.text hw)
include hp hs

/-- An event of the program that A has no step for. -/
theorem Mirrors.calm (R : Ran p hw t0 x) (H : Mirrors p hw x n u L W) {e : Ev} (he : x.event n = some e)
    (hc : Ev.Calm e) (hr : ∀ m, e ≠ .recv 0 m) (hq : ∀ q, e ≠ .ask 0 q)
    (h : ∀ c, threadOf c W = threadOf c [e] ++ threadOf c W') : Mirrors p hw x (n + 1) u L W' :=
  H.skip he (H.meet.idle (idle_calm (R.solo hp hs) he hc hr hq)) fun c _ => h c

/-- An answer arrives in A as it does in B. -/
theorem Mirrors.recv (R : Ran p hw t0 x) (H : Mirrors p hw x n u L []) {m : Message}
    (he : x.event n = some (.recv 0 m)) :
    ∃ u' L', Mirrors p hw x (n + 1) u' L' [] ∧ u'.ctl = u.ctl ∧ u'.ref.ended = u.ref.ended := by
  obtain ⟨h1, h2⟩ := R.msgs _ _ _ he
  refine ⟨_, _, H.env he (r := .recv 0 ⟨m.qid, m.label, m.payload⟩) (ctl' := u.ctl)
    ⟨H.meet.started, h1.trans (hp.headed.label _).symm, h2, fun h => absurd (hp.headed.random _) h⟩
    ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
    (H.meet.recv (m := ⟨m.qid, m.label, m.payload⟩) he rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl) rfl
    fun _ _ => .inr rfl, rfl, rfl⟩
  exact H.meet.fresh

/-- A crash of B is one of A. -/
theorem Mirrors.crash (R : Ran p hw t0 x) (H : Mirrors p hw x n u L []) (he : x.event n = some .crash) :
    ∃ u' L', Mirrors p hw x (n + 1) u' L' [] ∧ u'.ctl = Ctl.init (elaborateText p.text) ∧
      u'.ref.ended = fun _ => false := by
  obtain ⟨_, _, X⟩ := R.run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X
  exact ⟨_, _, H.env he (r := .crash) (ctl' := Ctl.init (elaborateText p.text)) (h _ he)
    ⟨fun _ c => .inr rfl, fun h => absurd rfl h.1⟩ (H.meet.crash he) rfl fun _ _ => .inr rfl, rfl, rfl⟩

theorem Mirrors.start (R : Ran p hw t0 x) (hd : x.domain0 = domainsOfText p.text) :
    Mirrors p hw x 0 (codeInit (elaborateText p.text) (domainsOfText p.text) none) [] [] where
  run := ⟨[], .refl _, rfl, rfl⟩
  meet := hd ▸ Meet.empty x
  same _ _ := rfl

/-- The program runs an instruction without an event. -/
theorem Mirrors.ran (R : Ran p hw t0 x) (H : Mirrors p hw x n u L []) {t t' : TCtl} {e : Ev} {r : List (Nat × Ev)}
    {D K : Reg → Prop} (he : x.event n = some e) (hc : e.ctx = 0) (hh : e.ofHw = false) (h0 : u.ref.ended 0 = false)
    (O : Open (elaborateText p.text) t D K) (A : Abreast (u.ctl 0) t D K) (hn : e ≠ .crash)
    (h : ThreadRan x (elaborateText p.text) hw 0 n t t') :
    ∃ u' L' W', Mirrors p hw x n u' L' W' ∧ Beside p u' ((n, e) :: r) (.run t') W' := by
  obtain ⟨-, ins, v, dm, h1, h2, -, ht⟩ := h
  obtain ⟨o, ho, ho', rfl⟩ : ∃ o : Pending, o.ins = ins ∧ o.ticked = false ∧ t' = { v with owed := some o } :=
    ⟨_, rfl, rfl, ht⟩
  obtain ⟨l', h3, h4⟩ := exec_silent hp R.wf H.meet he hc hh O A h1 h2
  have O' := O.silent hp (fun i c m h => (R.msgs i c m h).1) h1 h2
  have h5 : ∀ c, threadOf c [.tick 0 0 ins.readsArrival] = threadOf c (owing { v with owed := some o }) := by
    intro c
    show _ = threadOf c (if o.ticked = false ∧ o.ins.readsArrival = true then _ else _)
    rw [ho, ho']
    cases hr : ins.readsArrival with
    | true => rw [if_pos ⟨rfl, rfl⟩]
    | false => rw [if_neg (fun h => by cases h.2)]; exact threadOf_nil (.inr rfl)
  obtain ⟨u', L', h6, h7, h8⟩ := H.act (m := n) (r := none)
    (W' := owing { v with owed := some o }) (hp.calm hs).main h0 (by rw [A.pc]; exact h1) (h3 _ _) H.meet fun c hc => by
      rw [threadOf_append, H.same c hc, List.append_nil, h5 c]
      rfl
  refine ⟨u', L', _, h6, .run { v with owed := some o } _ _ (by rw [h8]; exact h0) (O'.same rfl rfl rfl rfl rfl rfl)
    (by rw [h7]; exact h4.same rfl rfl rfl rfl) fun h => ⟨n, e, r, rfl, hn, fun m h9 => ?_⟩⟩
  subst h9
  refine silent_tick h2 ?_ m he
  cases hr : ins.readsArrival with
  | true => rfl
  | false =>
    refine absurd ?_ h
    show (if _ ∧ o.ins.readsArrival = true then _ else _) = _
    rw [ho, hr, if_neg fun h => by cases h.2]

/-- The program does something the events show. -/
theorem Mirrors.emit (R : Ran p hw t0 x) (H : Mirrors p hw x n u L []) {t v t' : TCtl} {e : Ev}
    {evs : List (Nat × Ev)} {D K : Reg → Prop} {ins : Instr} {dur : Instr → Nat} (he : x.event n = some e)
    (hc : e.ctx = 0) (hh : e.ofHw = false) (h0 : u.ref.ended 0 = false)
    (O : Open (elaborateText p.text) t D K) (A : Abreast (u.ctl 0) t D K)
    (h1 : (elaborateText p.text).instr t.pc = some ins)
    (h2 : Axiomatic.Emits x hw dur 0 n (t.atJoin (elaborateText p.text).joinAt) ins e v) {o : Pending}
    (ho : o.ins = ins) (ht : t' = { v with owed := some o }) :
    ∃ u' L', Mirrors p hw x (n + 1) u' L' [] ∧ Beside p u' evs (.run t') [] := by
  subst ht
  obtain ⟨hz, ⟨z, -, hd⟩, -⟩ := R.deeds hp hs he hc hh
  obtain ⟨-, -, ht⟩ := R.deeds hp hs he hc hh
  obtain ⟨r, l', h3, h4, h5, h6, h7⟩ := exec_emit hp hs R H.meet O A he h1 h2 hd hz
    (hw.dur ins (u.uarch (hw.timingCell (u.ref.dom 0))) (ctlView u.ref (u.ctl 0) ins)) (u.ref.clockTicks hw.isolated 0)
  have O' := (O.emit hp (R.solo hp hs) he h1 h2 hd (fun f hf => ht f (Nat.lt_succ_of_lt hf)) (R.flat hp hs n)).1
  have hr := emits_reads h2
  obtain ⟨u', L', h8, h9, h10⟩ := H.act (m := n + 1) (W' := []) (hp.calm hs).main h0 (by rw [A.pc]; exact h1) h3 h5
    fun c hc => by
      show threadOf c L ++ (threadOf c [readStep u.ref L r] ++ _) = _
      rw [hr, threadOf_nil (e := .tick 0 0 false) (.inr rfl), List.append_nil, List.append_nil, H.same c hc,
        threadOf_untimed (h7 L), List.append_nil, ← threadOf_append, x.eventsTo_succ he]
  have hw' : owing { v with owed := some o } = [] := by
    show (if _ ∧ o.ins.readsArrival = true then _ else _) = _
    rw [ho, hr, if_neg fun h => by cases h.2]
  refine ⟨u', L', h8, ?_⟩
  have := Beside.run (p := p) (u := u') (evs := evs) { v with owed := some o } _ _ (by rw [h10]; exact h6 ▸ h0)
    (O'.same rfl rfl rfl rfl rfl rfl) (by rw [h9]; exact h4.same rfl rfl rfl rfl) fun h => absurd hw' h
  rwa [hw'] at this

/-- The program stops. -/
theorem Mirrors.stop (R : Ran p hw t0 x) (H : Mirrors p hw x n u L []) {t : TCtl} {D K : Reg → Prop}
    (h0 : u.ref.ended 0 = false) (O : Open (elaborateText p.text) t D K) (A : Abreast (u.ctl 0) t D K)
    (he : x.event n = some (.endCtx 0 (t.atJoin (elaborateText p.text).joinAt).ctlLab))
    (h1 : (elaborateText p.text).instr t.pc = some .stop) : ∃ u' L', Mirrors p hw x (n + 1) u' L' [] := by
  rw [O.join.zero] at he
  have hM := H.meet.idle (idle_calm (R.solo hp hs) he trivial (fun _ h => by cases h) fun _ h => by cases h)
  have hz : ((u.ctl 0).atJoin (elaborateText p.text)).ctlLab = 0 := A.join.zero
  obtain ⟨u', L', h8, -⟩ := H.act (m := n + 1) (W' := []) (hp.calm hs).main h0 (by rw [A.pc]; exact h1) .stop
    (by
      rw [hz]
      exact hM.congr rfl rfl rfl rfl (Nat.or_zero _) rfl rfl rfl rfl rfl) fun c hc => by
        rw [hz]
        show threadOf c L ++ (threadOf c [.endCtx 0 0] ++ threadOf c [.tick 0 0 false]) = _
        rw [threadOf_nil (e := .tick 0 0 false) (.inr rfl), List.append_nil, List.append_nil, H.same c hc,
          List.append_nil, ← threadOf_append, x.eventsTo_succ he]
  exact ⟨u', L', h8⟩

end Text

end Gabbro.Core.Lang.M0a
