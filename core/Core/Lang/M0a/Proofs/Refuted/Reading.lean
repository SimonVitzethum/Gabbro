module

public import Core.Lang.M0a.Proofs.Refuted.Hardware
public import Core.Trusted.Proofs.AB.Run.Coupled

/-
  The form of a refutation of a leg of machine B by a text of one context: a run of machine A that keeps what the
  coupling with B needs, read event by event, is an execution of B; the leg is then refuted on a concrete event list.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- A lock taken in turn and given back by who holds it. -/
def turnAt (s : State) : Step → Prop
  | .lockAcquire c l _ => s.locks l = none ∧ s.ticket c l = some (s.serving l)
  | .lockWait c l => s.ticket c l = none
  | .lockRelease c l => ∃ r, s.locks l = some (c, r)
  | _ => True

/-- No outside party is started or forced out. -/
def insideAt (d : Decl) : Step → Prop
  | .spawn _ c' _ | .preempt _ c' _ => d.outside c' = false
  | _ => True

/-- What the coupling with B needs of a step in the state before it. -/
structure KeptAt (d : Decl) (s : State) (r : Step) : Prop where
  memory : memorySafeAt s r
  current : toctouFreeAt s r
  crypto : cryptoHygienicAt s r
  confined : confinementAt s r
  turn : turnAt s r
  faithful : faithfulAt s r
  inside : insideAt d r

/-- Every step of the run keeps it. -/
def KeepsAll (d : Decl) : State → Ref.Run → Prop
  | _, [] => True
  | s, r :: rs => KeptAt d s r ∧ KeepsAll d (r.apply s) rs

theorem KeepsAll.all {d : Decl} {P : State → Step → Prop} (h : ∀ s r, KeptAt d s r → P s r) :
    ∀ {s : State} {rs : Ref.Run}, KeepsAll d s rs → AllSteps s rs P
  | _, [], _ => fun k st hk => by cases hk
  | s, r :: rs, hk => fun k st hs => by
    cases k with
    | zero => cases hs; exact h _ _ hk.1
    | succ k => exact KeepsAll.all h hk.2 k st hs

theorem KeepsAll.keeps {d : Decl} {s : State} {rs : Ref.Run} (hk : KeepsAll d s rs) : RunKeeps d s rs h :=
  ⟨hk.all fun _ _ h => h.memory, hk.all fun _ _ h => h.current, hk.all fun _ _ h => h.crypto,
    hk.all fun _ _ h => h.confined, hk.all fun _ r h => (by cases r <;> exact h.turn),
    fun _ => hk.all fun _ _ h => h.faithful,
    hk.all fun _ r h => (by cases r <;> exact h.inside)⟩

/-- The step touches neither memory nor a lock, passes no handle, starts no context and cites no answer. -/
def mild : Step → Bool
  | .fence .. | .ask .. | .recv .. | .mark .. | .require .. | .clause .. | .clockRead .. | .switchDomain .. | .endCtx ..
  | .send _ _ _ _ none | .tick .. | .touch .. | .crash | .crashWarm => true
  | _ => false

theorem kept_mild {d : Decl} {s : State} {r : Step} (hm : mild r = true) : KeptAt d s r := by
  cases r with
  | send c m ch rel a => cases a with
    | none => exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    | some => cases hm
  | _ => first
    | exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    | cases hm

/-- A run of the text from the state `u` that keeps what the coupling needs. -/
structure TestRun (ds : List DeclLine) (ss : List Stmt) (h : Hw) (u : CSys) (es : List (Option CEv)) (v : CSys) :
    Prop where
  run : ReachesBy (stage.step (refText ds ss) h) u es v
  kept : KeepsAll (stage.decl (refText ds ss)) u.ref (emitted CEv.emit es)

theorem TestRun.done (u : CSys) : TestRun ds ss h u [] u := ⟨.refl _, trivial⟩

/-- An instruction before the rest of the run. -/
theorem Solo.goes (S : Solo ds ss) (hh : PlainHw h) {u v : CSys} {i : Instr} {r : Option Step} {l : Ctl}
    {es : List (Option CEv)}
    (h1 : u.ref.started 0 = true) (h2 : u.ref.ended 0 = false) (h3 : (u.ctl 0).ctl = [])
    (h4 : refInstr ds.length ss (u.ctl 0).pc = some i)
    (h5 : Exec h u.ref 0 (u.ctl 0) 1 (u.ref.clockTicks h.isolated 0) i r l)
    (h6 : ∀ s, r = some s → KeptAt (stage.decl (refText ds ss)) u.ref s)
    (h7 : TestRun ds ss h (u.did r l i.readsArrival) es v) :
    TestRun ds ss h u (some (didEv u r i.readsArrival) :: es) v :=
  ⟨.cons _ (S.act hh h1 h2 h3 h4 h5) h7.run, by
    cases r with
    | none => exact ⟨kept_mild rfl, kept_mild rfl, h7.kept⟩
    | some s => exact ⟨h6 s rfl, kept_mild rfl, kept_mild rfl, h7.kept⟩⟩

/-- An instruction whose step, if it has one, is a mild one. -/
theorem stepMild {d : Decl} {s : State} {r : Option Step} (hm : r.all mild = true) :
    ∀ t, r = some t → KeptAt d s t := by
  rintro t rfl
  exact kept_mild hm

/-- An instruction whose step keeps what the coupling needs. -/
theorem stepKept {d : Decl} {s : State} {t : Step} (hk : KeptAt d s t) : ∀ t', some t = some t' → KeptAt d s t' := by
  intro t' h
  cases h
  exact hk

/-- A step of the environment before the rest of the run. -/
theorem TestRun.env {u v : CSys} {r : Step} {ctl' : Ctx → Ctl} {es : List (Option CEv)}
    (h1 : OutsideStep (stage.decl (refText ds ss)) h h.confined h.faults h.crashes u.ref r)
    (h2 : ((r = .crash ∨ r = .crashWarm) → RestartCtlOk (stage.code (refText ds ss)) ctl') ∧
      (r ≠ .crash ∧ r ≠ .crashWarm → ctl' = afterOutside (stage.code (refText ds ss)) r u.ctl))
    (h3 : KeptAt (stage.decl (refText ds ss)) u.ref r)
    (h4 : TestRun ds ss h ⟨r.apply u.ref, ctl', u.uarch, u.timeline⟩ es v) :
    TestRun ds ss h u (some (.env r) :: es) v :=
  ⟨.cons _ (.env h1 h2) h4.run, h3, h4.kept⟩

/-- The execution a run of such a text reads as. -/
abbrev readOf (ds : List DeclLine) (es : List (Option CEv)) : Axiomatic.Execution :=
  readX (fun _ => 0) (durableIn ds) (fun _ => 0) (emitted CEv.emit es)

/-- An event of a kind that does not occur. -/
theorem noEv {es : List (Option CEv)} {p : Axiomatic.Ev → Bool}
    (hn : (readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)).any p = false) {k : Nat}
    {e : Axiomatic.Ev} (he : (readOf ds es).event k = some e) : p e = false :=
  Bool.eq_false_iff.mpr (List.any_eq_false.mp hn e (List.mem_of_getElem? he))

/-- A crash. -/
def isCrash : Axiomatic.Ev → Bool
  | .crash | .crashWarm => true
  | _ => false

theorem noCrash {es : List (Option CEv)}
    (hn : (readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)).any isCrash = false)
    {a b : Nat} :
    ¬ (readOf ds es).CrashBetween a b := by
  rintro ⟨k, hk | hk, _⟩
  · cases noEv hn hk
  · cases noEv hn hk

/-- A context enters another domain than the one it starts in, or is started. -/
def isMove : Axiomatic.Ev → Bool
  | .switchDomain .. | .spawn .. => true
  | _ => false

/-- Without such an event every context is in domain `0`. -/
theorem domainZero {es : List (Option CEv)}
    (hn : (readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)).any isMove = false) (c i : Nat) :
    (readOf ds es).DomainAt c i 0 :=
  .inr ⟨fun _ _ _ _ he => (by cases noEv hn he), .inr ⟨fun _ _ _ he => (by cases noEv hn he), rfl⟩⟩

/-- Every event behind position `w` of a kind that does not occur there. -/
theorem noEvAfter {es : List (Option CEv)} {p : Axiomatic.Ev → Bool} {w : Nat}
    (hn : ((readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)).drop (w + 1)).any p = false)
    {k : Nat} {e : Axiomatic.Ev} (hk : w < k) (he : (readOf ds es).event k = some e) : p e = false := by
  refine Bool.eq_false_iff.mpr (List.any_eq_false.mp hn e (List.mem_of_getElem? (i := k - (w + 1)) ?_))
  rw [List.getElem?_drop, Nat.add_sub_cancel' hk]
  exact he

/-- A handle is passed on. -/
def isPass : Axiomatic.Ev → Bool
  | .grant .. | .share .. => true
  | _ => false

/-- Leg `j` of machine B is broken by an execution of a text the checker refuses, on hardware without a fault. -/
def BrokenB (j : Nat) : Prop := ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
  h.cpuFaults = false ∧ h.noUndeclaredAccess = true ∧ h.noRestore = true ∧ h.imageIntact = true ∧
    ∃ x, stage.execsB p h x ∧ ¬ (stage.BList p h x).getD j True

theorem brokenB_pass {j : Nat} (ds : List DeclLine) (ss : List Stmt) (x y : Bool) (ht : testText ds ss = true)
    (h : Solo ds ss → ∃ es u, TestRun ds ss (refHw (refText ds ss) x y) (beginAt ds) es u ∧
      Axiomatic.Confined (readOf ds es) ∧ Axiomatic.SharesConfined (readOf ds es) ∧
      ¬ (stage.BList (refText ds ss) (refHw (refText ds ss) x y) (readOf ds es)).getD j True) : BrokenB j := by
  obtain ⟨h1, h2, h3, h4⟩ := testText_iff ht
  have S := solo_of h1 h2
  obtain ⟨es, u, h5, h6, h7, h8⟩ := h S
  have h9 := coupled_fit (hw := refHw (refText ds ss) x y) stage (p := refText ds ss) rfl (by rw [S.init]; exact h5.run)
    (by rw [S.start]; exact h5.kept.keeps) (by rw [S.dom, S.durable]; exact h6) (by rw [S.dom, S.durable]; exact h7)
  rw [S.dom, S.durable] at h9
  refine ⟨_, _, fun h => ?_, refText_well h1, refHw_rows h1 h3 x y, rfl, rfl, rfl, rfl, rfl, _, h9, h8⟩
  have h : accepts (refText ds ss) = true := h
  rw [h4] at h
  cases h

/-- The same for a run in which no handle is passed on. -/
theorem brokenB {j : Nat} (ds : List DeclLine) (ss : List Stmt) (x y : Bool) (ht : testText ds ss = true)
    (h : Solo ds ss → ∃ es u, TestRun ds ss (refHw (refText ds ss) x y) (beginAt ds) es u ∧
      (readRun (State.empty (fun _ => 0) (durableIn ds)) [] (emitted CEv.emit es)).any isPass = false ∧
      ¬ (stage.BList (refText ds ss) (refHw (refText ds ss) x y) (readOf ds es)).getD j True) : BrokenB j :=
  brokenB_pass ds ss x y ht fun S => by
    obtain ⟨es, u, h1, h2, h3⟩ := h S
    exact ⟨es, u, h1, fun _ _ _ _ _ _ he => (by cases noEv h2 he), fun _ _ _ _ _ he => (by cases noEv h2 he), h3⟩

end Gabbro.Core.Lang.M0a
