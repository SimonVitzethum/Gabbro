module

public import Core.Trusted.Proofs.Solo.Threads
public import Core.Trusted.Proofs.AB.Read.Facts
public import Core.Trusted.Proofs.Code.FairProgress
public import Core.Lang.M0a.Proofs.B.Serial.Act

/-
  A run of A that has done what an execution of B did before event `n` (`Mirrors`), and its steps: an event A has no
  step for (`Mirrors.skip`), a step of the outside (`Mirrors.env`), an instruction (`Mirrors.act`), and the events
  between two of the program (`Mirrors.idle`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n m : Nat} {u u' : CSys} {L W W' : List Ev}

/-- `u` is reached by a run of A from the start of the text, which reads as the events `L`. -/
def Reads (p : Prog) (hw : Hw) (u : CSys) (L : List Ev) : Prop :=
  ∃ es, ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw)
      (codeInit (elaborateText p.text) (domainsOfText p.text) none) es u ∧
    L = readRun (State.empty (domainsOfText p.text) none) [] (emitted CEv.emit es) ∧
    u.ref = (emitted CEv.emit es).foldl Step.apply (State.empty (domainsOfText p.text) none)

theorem Reads.step (h : Reads p hw u L) {e : Option CEv}
    (hs : CStep (elaborateText p.text) (Decl.ofText p.text) hw u e u')
    (hr : u'.ref = (CEv.emit e).foldl Step.apply u.ref) : Reads p hw u' (readRun u.ref L (CEv.emit e)) := by
  obtain ⟨es, h1, rfl, h3⟩ := h
  have h4 : emitted CEv.emit (es ++ [e]) = emitted CEv.emit es ++ CEv.emit e := by
    unfold emitted
    rw [List.flatMap_append, List.flatMap_singleton]
  refine ⟨es ++ [e], fairProgress_reachesBy_snoc h1 hs, ?_, ?_⟩
  · rw [h4, AB.readRun_append, h3]
    rfl
  · rw [h4, List.foldl_append, ← h3, hr]

/-- A run of A reads as `L` and stands where `x` stands before event `n`; `W` is what it did ahead of `x`. -/
structure Mirrors (p : Prog) (hw : Hw) (x : Execution) (n : Nat) (u : CSys) (L W : List Ev) : Prop where
  run : Reads p hw u L
  meet : Meet x n u.ref
  same : ∀ c, (Decl.ofText p.text).outside c = false → threadOf c L = threadOf c (x.eventsTo n ++ W)

/-- An event for which A takes no step. -/
theorem Mirrors.skip (H : Mirrors p hw x n u L W) {e : Ev} (he : x.event n = some e) (hM : Meet x (n + 1) u.ref)
    (h : ∀ c, (Decl.ofText p.text).outside c = false → threadOf c W = threadOf c [e] ++ threadOf c W') :
    Mirrors p hw x (n + 1) u L W' where
  run := H.run
  meet := hM
  same c hc := by
    rw [H.same c hc, x.eventsTo_succ he, threadOf_append, threadOf_append, threadOf_append, h c hc, List.append_assoc]

/-- The outside takes a step that reads as event `n`. -/
theorem Mirrors.env (H : Mirrors p hw x n u L W) {e : Ev} (he : x.event n = some e) {r : Step} {ctl' : Ctx → Ctl}
    (hs : OutsideStep (Decl.ofText p.text) hw hw.confined hw.faults hw.crashes u.ref r)
    (h1 : ((r = .crash ∨ r = .crashWarm) → RestartCtlOk (elaborateText p.text) ctl') ∧
      (r ≠ .crash ∧ r ≠ .crashWarm → ctl' = afterOutside (elaborateText p.text) r u.ctl))
    (hM : Meet x (n + 1) (r.apply u.ref)) (h2 : (readStep u.ref L r).untimed = e.untimed)
    (hW : ∀ c, (Decl.ofText p.text).outside c = false → threadOf c [e] = [] ∨ threadOf c W = []) :
    Mirrors p hw x (n + 1) ⟨r.apply u.ref, ctl', u.uarch, u.timeline⟩ (L ++ [readStep u.ref L r]) W where
  run := H.run.step (e := some (.env r)) (.env hs h1) rfl
  meet := hM
  same c hc := by
    rw [x.eventsTo_succ he, threadOf_append, threadOf_append, threadOf_append, H.same c hc, threadOf_append,
      threadOf_untimed h2, List.append_assoc, List.append_assoc]
    rcases hW c hc with h | h <;> rw [h, List.append_nil, List.nil_append]

/-- The program runs an instruction. -/
theorem Mirrors.act (hm : (Decl.ofText p.text).outside 0 = false) (H : Mirrors p hw x n u L W)
    (h0 : u.ref.ended 0 = false) {ins : Instr} {r : Option Step} {l' : Ctl}
    (hi : (elaborateText p.text).instr (u.ctl 0).pc = some ins)
    (hx : Exec hw u.ref 0 ((u.ctl 0).atJoin (elaborateText p.text)) (hw.dur ins (u.uarch (hw.timingCell (u.ref.dom 0)))
      (ctlView u.ref (u.ctl 0) ins)) (u.ref.clockTicks hw.isolated 0) ins r l') (hM : Meet x m (applyOpt u.ref r))
    (hs : ∀ c, (Decl.ofText p.text).outside c = false → threadOf c L ++ (threadOf c (r.toList.map (readStep u.ref L)) ++
      threadOf c [.tick 0 0 ins.readsArrival]) = threadOf c (x.eventsTo m ++ W')) :
    ∃ u' L', Mirrors p hw x m u' L' W' ∧ u'.ctl 0 = l' ∧ u'.ref.ended = (applyOpt u.ref r).ended := by
  have hf : ¬ CodeFinal (Decl.ofText p.text) u := fun h => by
    have := h 0 H.meet.started hm
    rw [h0] at this
    cases this
  have hst := CStep.act hf hm H.meet.started h0 hi hx
  have hr := H.run.step hst (by cases r <;> rfl)
  refine ⟨_, _, ⟨hr, hM.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun c hc => ?_⟩, ?_, rfl⟩
  swap
  · show upd u.ctl 0 l' 0 = l'
    unfold upd
    exact if_pos rfl
  rw [← hs c hc]
  have h1 : ∀ d, threadOf c [Ev.tick 0 d ins.readsArrival] = threadOf c [.tick 0 0 ins.readsArrival] :=
    fun d => threadOf_untimed rfl
  have h2 : ∀ a b, threadOf c [Ev.touch 0 a b] = [] := fun a b => threadOf_nil (.inl rfl)
  cases r with
  | none =>
    show threadOf c ((L ++ [Ev.tick 0 _ ins.readsArrival]) ++ [.touch 0 _ _]) = _
    rw [threadOf_append, threadOf_append, h1, h2, List.append_nil]
    rfl
  | some r =>
    show threadOf c (((L ++ [readStep u.ref L r]) ++ [Ev.tick 0 _ ins.readsArrival]) ++ [.touch 0 _ _]) = _
    rw [threadOf_append, threadOf_append, threadOf_append, h1, h2, List.append_nil, List.append_assoc]
    rfl

section Text

variable (hp : p.Accepted) (hs : Selected p.text hw)
include hp hs

/-- No context of the program shows what is not of the program. -/
theorem Ran.hidden (R : Ran p hw t0 x) {e : Ev} (he : x.event n = some e) (h : ¬ e.Of 0) {c : Ctx}
    (hc : (Decl.ofText p.text).outside c = false) : threadOf c [e] = [] := by
  refine threadOf_nil (.inl (Bool.eq_false_iff.mpr fun h1 => ?_))
  obtain ⟨-, rfl | rfl | ⟨h2, h3⟩⟩ := Ev.inThread_iff.mp h1
  · exact h (.inr (.inl rfl))
  · exact h (.inr (.inr rfl))
  · by_cases h4 : e.ctx = 0
    · exact h (.inl ⟨h4, h3⟩)
    · have := R.others hp hs he h3 h4
      rw [h2, hc] at this
      cases this

/-- What an execution says of an allocation of an outside party. -/
theorem Ran.granted (R : Ran p hw t0 x) {c b m g o lb pu d sh : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)}
    (he : x.event n = some (.alloc c b m g o lb k pu d ly sh)) (hc : c ≠ 0) :
    (Decl.ofText p.text).outside c = true ∧ g = ((x.cellsAt n b).elim 0 fun c => c.2.1 + 1) ∧ c < 2 ^ 64 := by
  have ho := R.others hp hs he rfl hc
  refine ⟨ho, ?_⟩
  obtain ⟨_, _, X⟩ := R.run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X
  obtain ⟨evs, h4, -, h5⟩ := h c
  rcases h5 ho _ (h4.1 n _ he (.inl ⟨rfl, rfl⟩)) with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | h | h |
    ⟨_, _, _, _, _, _, _, -, h, -, -, -, -, -, h6, -, -, h7⟩ | ⟨_, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  exact ⟨h6, h7⟩

/-- The outside goes on until event `m`: A takes the allocations of the parties and nothing else. -/
theorem Mirrors.idle (R : Ran p hw t0 x) (H : Mirrors p hw x n u L W) (hn : n ≤ m) (hm : m ≤ x.size)
    (h : ∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of 0) :
    ∃ u' L', Mirrors p hw x m u' L' W ∧ u'.ctl = u.ctl ∧ u'.ref.ended = u.ref.ended := by
  have S := R.solo hp hs
  induction m with
  | zero => cases Nat.le_zero.mp hn; exact ⟨u, L, H, rfl, rfl⟩
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hn with h1 | rfl
    · obtain ⟨u', L', H', h2, h3⟩ := ih (Nat.le_of_lt_succ h1) (Nat.le_of_succ_le hm) fun k e h4 h5 =>
        h k e h4 (Nat.lt_succ_of_lt h5)
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((R.wf.domain m).mpr hm)
      have ho := h m e (Nat.le_of_lt_succ h1) (Nat.lt_succ_self m) he
      have hid := fun c hc => R.hidden hp hs he ho (c := c) hc
      by_cases ha : ∃ c b m g o l k pu d ly sh, e = .alloc c b m g o l k pu d ly sh
      · obtain ⟨c, b, sz, g, o, lb, k, pu, d, ly, sh, rfl⟩ := ha
        have hc : c ≠ 0 := fun h => ho (.inl ⟨h, rfl⟩)
        obtain ⟨h4, h5, h6⟩ := R.granted hp hs he hc
        have hside : 0 < sz ∧ b % hw.pageWords = 0 ∧ sz % hw.pageWords = 0 ∧ b + sz ≤ 2 ^ 64 ∧ lb = 0 ∧
            (∃ K : Kind, (K = .data ∨ K = .device) ∧ toCellKind K false = k) ∧ d = 0 ∧ ly = rawLayout sz ∧ sh = 0 ∧ o =
                x.domain0 c := by
          rcases S.ev _ _ he with h7 | h7 | h7
          · cases h7; exact absurd rfl hc
          · cases h7 with
            | alloc _ _ _ _ _ _ _ h8 h9 h10 h11 hk =>
              refine ⟨h8, h9, h10, h11, rfl, ?_, rfl, rfl, rfl, rfl⟩
              rcases hk with rfl | rfl
              · exact ⟨.data, .inl rfl, rfl⟩
              · exact ⟨.device, .inr rfl, rfl⟩
          · cases h7
        obtain ⟨h7, h8, h9, h10, rfl, ⟨K, hK, rfl⟩, rfl, rfl, rfl, h13⟩ := hside
        obtain ⟨h11, h12⟩ := H'.meet.place hp hs R (.inl ⟨_, _, _, _, he⟩)
        have hcl := (hp.headed.clearance c).symm
        have hnone : ∀ b' n', u'.ref.durRegion = some (b', n') → b + sz ≤ b' ∨ b' + n' ≤ b := fun _ _ h => by
          rw [H'.meet.dur] at h; cases h
        refine ⟨_, _, H'.env he (r := .alloc c b sz 0 K pu 0 (rawLayout sz) false 0) (ctl' := u'.ctl)
          ⟨h4, rfl, rfl, hK, h7, rfl, hcl, hnone, h11, h12, rfl, h8, h9, h10, h6⟩
          ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩ (H'.meet.grown hp hs R he h5) ?_
          fun c hc => .inl (hid c hc), h2, h3⟩
        have h13 : o = u'.ref.dom c := h13.trans (by rw [H'.meet.dom])
        show Ev.alloc c b sz ((u'.ref.cells b).elim 0 fun c => c.gen + 1) (u'.ref.dom c) 0 _ pu 0 _ 0 =
          .alloc c b sz g o 0 _ pu 0 _ 0
        rw [H'.meet.gen b, ← h5, h13]
      · refine ⟨u', L', H'.skip he (H'.meet.beside S he ho fun c b m g o l k pu d ly sh h => ha
          ⟨c, b, m, g, o, l, k, pu, d, ly, sh, h⟩) fun c hc => ?_, h2, h3⟩
        rw [hid c hc, List.nil_append]
    · exact ⟨u, L, H, rfl, rfl⟩

end Text

end Gabbro.Core.Lang.M0a
