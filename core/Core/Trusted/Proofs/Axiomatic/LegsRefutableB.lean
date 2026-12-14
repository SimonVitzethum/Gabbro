module

public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Code.ProbRefutable
public import Core.Trusted.Proofs.Ideal.IdealSound

/-
  The legs that machine B states as machine A does are not degenerate: an instruction without an effect at
  an address mapped to a site of an effect breaks the faithfulness of effects in B, and a message that a
  linked program sends against the session of its link breaks the composition in B.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Code whose only instruction, at the entry of every context, sets a register: no effect. -/
def constCode : Code := { instr := fun pc => if pc = 0 then some (.const 0 0) else none, entry := fun _ => 0 }

/-- The execution without events. -/
def emptyExec : Execution := Execution.ofList [] fun _ => 0

theorem emptyExec_eventsOf (c : Ctx) : emptyExec.EventsOf c [] := by
  refine ⟨fun i e hi _ => ?_, (fun p hp => nomatch hp), List.Pairwise.nil⟩
  change ([] : List Ev)[i]? = some e at hi
  rw [List.getElem?_nil] at hi
  cases hi

/-- An instruction without an effect at an address mapped to a site of allocations breaks the faithfulness
    of effects in B. -/
theorem effectsFaithfulB_refutable :
    ¬ EffectsFaithfulB (fun x => x = emptyExec) constCode plainHw (fun _ => false) [[.alloc]] (fun _ => some 0)
      (fun _ => false) := by
  intro h
  have hv : Visits emptyExec constCode plainHw 0 (TCtl.init constCode 0) [] (TCtl.init constCode 0) [] :=
    .here (.done _)
  have h2 := (h.2.2 emptyExec rfl 0 [] _ [] (.const 0 0) rfl rfl (Or.inl rfl) (emptyExec_eventsOf 0) hv rfl rfl).2
  exact (h2 0 [.alloc] rfl rfl).2.1 _ (Silent.const 0 0)

/-- One link from program `0`, sending on channel `7` to context `0` of program `1` as question `4`, and
    back on channel `8` to context `0` of program `0` as question `3`. -/
def oneLink : Link := ⟨0, 1, 7, 0, 3, 8, 0, 4⟩

/-- Program `0` sends one message of question `1` on the link; program `1` receives it. -/
def linkedExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] fun _ => 0
  else Execution.ofList [.recv 0 ⟨4, 0, 0⟩] fun _ => 0

/-- The send of program `0` arrives as the first event of program `1`. -/
def linkedDlv (k i : Nat) : Option Nat := if k = 0 ∧ i = 0 then some 0 else none

/-- Declarations whose session on channel `7` allows only question `0` from its start. -/
def sessionDecl : Decl := { probDecl [] with session := fun ch => if ch = 7 then some (3, false, [(0, false, 0, 1)]) else none }

theorem linkedDlv_eq {k i j : Nat} (h : linkedDlv k i = some j) : k = 0 ∧ i = 0 ∧ j = 0 := by
  unfold linkedDlv at h
  split at h
  · rename_i hk
    cases h
    exact ⟨hk.1, hk.2, rfl⟩
  · cases h

/-- The receiving context of the linked execution has not ended: its only event is the arrival. -/
theorem linkedExecs_notEnded : (linkedExecs 1).NotEnded 0 := by
  intro i hi
  rcases hi with hi | ⟨_, _, hi⟩ <;>
    cases i with
    | zero =>
      have h0 : (linkedExecs 1).event 0 = some (.recv 0 ⟨4, 0, 0⟩) := rfl
      rw [h0] at hi
      cases hi
    | succ i =>
      have h1 : (linkedExecs 1).event (i + 1) = none := by
        show ([Ev.recv 0 ⟨4, 0, 0⟩] : List Ev)[i + 1]? = none
        rw [List.getElem?_cons_succ, List.getElem?_nil]
      rw [h1] at hi
      cases hi

theorem linked_sysExec : SysExecB (fun k x => x = linkedExecs k) (fun _ _ => 0) 2 [oneLink] linkedExecs linkedDlv := by
  refine ⟨fun k _ => rfl, fun k i j h => ?_, fun k i i' j j' h h' _ hi => ?_, fun k k' i i' j h h' _ => ?_,
    fun j idx c m hj he _ => ?_, fun k _ => k, fun k i j _ hij hj => ?_, fun k i j x h hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    exact ⟨Nat.zero_lt_two, 0, ⟨1, 0, 0⟩, 7, false, none, ⟨7, 1, 0, 4⟩, rfl, rfl,
      fun i' hi' => absurd hi' (Nat.not_lt_zero i'), rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    obtain ⟨_, rfl, rfl⟩ := linkedDlv_eq h'
    exact absurd hi (Nat.lt_irrefl 0)
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    obtain ⟨rfl, rfl, _⟩ := linkedDlv_eq h'
    exact ⟨rfl, rfl⟩
  · match j, idx, hj, he with
    | 0, i, _, he =>
      exfalso
      cases i with
      | zero => cases he
      | succ i =>
        change [Ev.send 0 ⟨1, 0, 0⟩ 7 false none][i + 1]? = _ at he
        rw [List.getElem?_cons_succ, List.getElem?_nil] at he
        cases he
    | 1, 0, _, _ => exact ⟨0, 0, rfl, rfl⟩
    | 1, i + 1, _, he =>
      exfalso
      change [Ev.recv 0 ⟨4, 0, 0⟩][i + 1]? = _ at he
      rw [List.getElem?_cons_succ, List.getElem?_nil] at he
      cases he
    | j + 2, _, hj, _ => omega
  · have hs : (linkedExecs k).size = 1 := by
      unfold linkedExecs
      split <;> rfl
    omega
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    have hw : sendWire [oneLink] linkedExecs 0 0 = some ⟨7, 1, 0, 4⟩ := rfl
    rw [hw] at hx
    cases hx
    exact Nat.zero_lt_one

/-- A message sent on a link against the session of the link breaks the composition in B. -/
theorem systemKeptB_refutable :
    ¬ SystemKeptB (fun k x => x = linkedExecs k) (fun _ => constCode) (fun _ => sessionDecl) (fun _ => plainHw) 2
      [oneLink] := by
  intro h
  have hw := ((h.1 linkedExecs linkedDlv linked_sysExec).1 oneLink (List.mem_singleton_self _) 3 [(0, false, 0, 1)]
    rfl).1
  have hf : walksSessionStarts [(0, false, 0, 1)] 0 (endViewSeg oneLink linkedExecs linkedDlv oneLink.a) = false := rfl
  rw [hf] at hw
  cases hw

/-- A private check of a clause by context `0`. -/
def privA : Ev := .clause 0 true

/-- A second private check of a clause by context `0`. -/
def privB : Ev := .clause 0 false

/-- A send of context `1`, which the outside sees. -/
def sendV : Ev := .send 1 ⟨0, 0, 0⟩ 0 false none

/-- Two executions: context `0` checks a clause, then context `1` sends, or context `0` checks another. -/
def twoExecs (x : Execution) : Prop :=
  x = Execution.ofList [privA, sendV] (fun _ => 0) ∨ x = Execution.ofList [privA, privB] (fun _ => 0)

/-- The machine of the two executions. -/
def twoImpl : IdealRun.Impl := implB twoExecs (fun _ => false) none

/-- The label of the event `e` after the events `evs`. -/
def twoLabel (evs : List Ev) (e : Ev) : Option (Ev × Bool) :=
  some (e.untimed, e.ofEnv (fun _ => false) || visibleAfter none evs e)

theorem two_step0 {l : Option twoImpl.Label} {u : twoImpl.State} (h : twoImpl.step [] l u) :
    u = [privA] ∧ l = twoLabel [] privA := by
  obtain ⟨e, x, hx, hs, rfl, rfl⟩ := h
  have h0 := hs 0 Nat.zero_lt_one
  rcases hx with rfl | rfl <;>
    (have he : privA.untimed = e.untimed := Option.some.inj h0
     cases e <;> simp only [privA, Ev.untimed, ↓reduceCtorEq] at he ⊢ <;> obtain ⟨rfl, rfl⟩ := he <;>
       exact ⟨rfl, rfl⟩)

theorem two_step1 {l : Option twoImpl.Label} {u : twoImpl.State} (h : twoImpl.step [privA] l u) :
    (u.map Ev.untimed = [privA.untimed, sendV.untimed] ∧ l = twoLabel [privA] sendV) ∨
      (u = [privA, privB] ∧ l = twoLabel [privA] privB) := by
  obtain ⟨e, x, hx, hs, rfl, rfl⟩ := h
  have h1 := hs 1 (by simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega)
  rcases hx with rfl | rfl
  · have he : sendV.untimed = e.untimed := Option.some.inj h1
    cases e <;> simp only [sendV, Ev.untimed, ↓reduceCtorEq] at he ⊢ <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he <;> exact Or.inl ⟨rfl, rfl⟩
  · have he : privB.untimed = e.untimed := Option.some.inj h1
    cases e <;> simp only [privB, Ev.untimed, ↓reduceCtorEq] at he ⊢ <;>
      obtain ⟨rfl, rfl⟩ := he <;> exact Or.inr ⟨rfl, rfl⟩

theorem two_step2 {evs : List Ev} {l : Option twoImpl.Label} {u : twoImpl.State} (hl : evs.length = 2)
    (h : twoImpl.step evs l u) : False := by
  obtain ⟨e, x, hx, hs, _, _⟩ := h
  have h2 := hs 2 (by rw [List.length_append, List.length_singleton, hl]; omega)
  have hget : (evs ++ [e])[2]? = some e := by
    rw [List.getElem?_append_right (l₁ := evs) (i := 2) (by omega), hl]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  rw [hget] at h2
  rcases hx with rfl | rfl <;> dsimp only [Execution.ofList] at h2 <;>
    simp only [Option.map_none, Option.map_some] at h2 <;> cases h2

/-- No step of the two executions forces a context out or ends every context. -/
theorem two_forces {evs : List Ev} {l : Option twoImpl.Label} {u : twoImpl.State} (h : twoImpl.step evs l u) :
    twoImpl.forces l = none ∧ twoImpl.endsAll l = false := by
  obtain ⟨e, x, hx, hs, _, rfl⟩ := h
  have hi := hs evs.length (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem?_concat_length] at hi
  have hcases : x.event evs.length = none ∨ ∃ w, x.event evs.length = some w := by
    cases h : x.event evs.length with
    | none => exact Or.inl rfl
    | some w => exact Or.inr ⟨w, rfl⟩
  rcases hcases with hxv | ⟨w, hxv⟩
  · rw [hxv] at hi
    simp only [Option.map_none, Option.map_some] at hi
    cases hi
  ·
      have hwu : w.untimed = e.untimed := by
        rw [hxv] at hi
        exact Option.some.inj hi
      rcases hx with rfl | rfl
      · have hmem : w ∈ [privA, sendV] := List.mem_of_getElem? hxv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> rw [← hwu] <;> exact ⟨rfl, rfl⟩
      · have hmem : w ∈ [privA, privB] := List.mem_of_getElem? hxv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> rw [← hwu] <;> exact ⟨rfl, rfl⟩

/-- No ideal run starts from `[privA, privB]`'s end with a visible label. -/
theorem two_irun2 {E : Nat → Prop} (hE : ∀ c, ¬ E c) {susp : List Nat} {evs : List Ev}
    {os : List (Option twoImpl.Label)} {t : twoImpl.State}
    (hl : evs.length = 2) (h : IdealRun.IRun twoImpl E susp evs os t) : os = [] := by
  rcases IdealRun.IRun.inv h with ⟨_, rfl, _⟩ | ⟨k, u, o, os', _, hs, _, _⟩ | ⟨c, ls, u, os', _, _, rest⟩
  · rfl
  · exfalso
    rcases IdealRun.IStep.inv hs with ⟨c, ls, _, _, hne, ⟨n, hp0, _⟩, _⟩ | ⟨l, _, _, hst, _⟩
    · rcases IdealRun.Path.inv hp0.path with ⟨rfl, _⟩ | ⟨l, u', ms, _, hst, _, _⟩
      · exact hne rfl
      · exact two_step2 hl hst
    · exact two_step2 hl hst
  · exact absurd (IdealRun.IRun.susp_nil hE (fun _ _ _ hst => two_forces hst) rest) (List.cons_ne_nil _ _)

/-- The ideal run of B is not degenerate: context `0` takes a private step after which it may step
    privately again, so its unit cannot stop for the visible step of context `1` that the run takes there. -/
theorem implB_refutable : ¬ IdealRun.RefinesIdeal twoImpl [] := by
  intro h
  have hp : IdealRun.Path twoImpl (fun _ _ => True) [] [twoLabel [] privA, twoLabel [privA] sendV]
      [privA, sendV] :=
    .cons ⟨privA, _, Or.inl rfl, fun i hi => by
        cases i with
        | zero => rfl
        | succ i =>
          change i + 1 < 1 at hi
          omega, rfl, rfl⟩ trivial
      (.cons ⟨sendV, _, Or.inl rfl, fun i _ => rfl, rfl, rfl⟩ trivial (.nil _))
  obtain ⟨t', obs, hr, heq, hh⟩ := h.2 _ _ hp
  have hlen : t'.length = 2 := by
    have h2 := List.Perm.length_eq heq.1
    rw [List.length_map] at h2
    have hmap : (t'.map Ev.untimed).length = t'.length := List.length_map Ev.untimed
    rw [← hmap, h2]; rfl
  have hE : ∀ c, ¬ (fun c => ¬ IdealRun.Done twoImpl c t') c := fun c hc =>
    hc fun l u hs _ => (two_step2 hlen hs).elim
  have hv := IdealRun.Hoist.visible hh
  have hfilt : List.filter twoImpl.visible
      (List.filter twoImpl.shown [twoLabel [] privA, twoLabel [privA] sendV]) = [twoLabel [privA] sendV] := rfl
  rw [hfilt] at hv
  rcases IdealRun.IRun.inv hr with ⟨_, rfl, _⟩ | ⟨k, u, o, os, rfl, hs, _, hr'⟩ | ⟨c, ls, u, os, _, _, rest⟩
  · cases hv
  · rcases IdealRun.IStep.inv hs with ⟨c, ls, _, rfl, hne, ⟨n, hp0, _⟩, hdone⟩ | ⟨l, _, rfl, hst, hact⟩
    · rcases IdealRun.Path.inv hp0.path with ⟨rfl, _⟩ | ⟨l, u1, ms, rfl, hst, hP, hp'⟩
      · exact hne rfl
      · obtain ⟨rfl, rfl⟩ := two_step0 hst
        have hc : c = 0 := by
          have := hP.elim (·.1) (fun h => h.2.elim (fun e => absurd e (by decide))
            (fun e => e.elim (fun e => by cases e) (fun e => e.elim (fun e => by cases e) (fun e => absurd e (by intro h; simp only [twoImpl, implB, twoLabel, privA, Ev.untimed, reduceCtorEq] at h)))))
          change some 0 = some c at this
          exact (Option.some.inj this).symm
        subst hc
        rcases IdealRun.Path.inv hp' with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, hst', hP', hp''⟩
        · have := hdone _ _ (⟨privB, _, Or.inr rfl, fun i _ => rfl, rfl, rfl⟩ :
            twoImpl.step [privA] (twoLabel [privA] privB) [privA, privB]) rfl
          change false = true at this
          cases this
        · rcases two_step1 hst' with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := hP'.elim (·.1) (fun h => h.2.elim (fun e => absurd e (by decide))
              (fun e => e.elim (fun e => by cases e) (fun e => e.elim (fun e => by cases e) (fun e => absurd e (by intro h; simp only [twoImpl, implB, twoLabel, sendV, Ev.untimed, reduceCtorEq] at h)))))
            change some 1 = some 0 at h1
            cases h1
          · rcases IdealRun.Path.inv hp'' with ⟨rfl, rfl⟩ | ⟨l3, u3, ms3, rfl, hst'', _, _⟩
            · have hos := two_irun2 hE rfl hr'
              subst hos
              have hf : List.filter twoImpl.visible
                  (List.filter twoImpl.shown [twoLabel [] privA, twoLabel [privA] privB] ++ []) = [] := rfl
              rw [hf] at hv
              cases hv
            · exact two_step2 rfl hst''
    · obtain ⟨rfl, rfl⟩ := two_step0 hst
      change some 0 = none at hact
      cases hact
  · exact absurd (IdealRun.IRun.susp_nil hE (fun _ _ _ hst => two_forces hst) rest) (List.cons_ne_nil _ _)

/-- Satisfiable: a context that has not ended since the last crash waits on a fed question at the end of
    the empty execution (`WaitsOnB` with its not-ended conjunct, as `WaitingB` has). -/
theorem waitsOnB_notEnded_erfuellbar : ∃ (w : Wiring) (code : Code) (hw : Hw) (k k' : Nat)
    (x : Execution) (c : Ctx), WaitsOnB w code hw k k' x c ∧ x.NotEnded c := by
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  have hne : emptyExec.NotEnded 0 := by
    intro i hi
    have h1 : emptyExec.event i = none := List.getElem?_nil
    rcases hi with hi | ⟨_, _, hi⟩ <;> rw [h1] at hi <;> cases hi
  refine ⟨[⟨0, 1, 0, 0, 0, 0, 0, 0⟩], { instr := fun _ => some (.take 0 0), entry := fun _ => 0 },
    plainHw, 1, 0, emptyExec, 0, ⟨[], TCtl.init _ 0, 0, 0, Or.inl rfl, hne, emptyExec_eventsOf 0,
    .here (.done _), rfl, rfl, ⟨⟨0, 1, 0, 0⟩, by rw [ho]; exact List.mem_cons_self, rfl, rfl, rfl⟩, ?_⟩, hne⟩
  intro j msg hj
  have h1 : emptyExec.event j = none := List.getElem?_nil
  rw [h1] at hj
  cases hj

/-- Satisfiable: a context whose only execution has one act and cannot extend in its execution set to a
    synchronising event or an owed touch has fewer than `n` acts and is counted by `StepsWithoutEndB`
    through its deadlock. -/
theorem stepsWithoutEndB_blocked_erfuellbar :
    ∃ (E : Execution → Prop) (dom0 : Ctx → Nat) (c : Ctx) (n : Nat) (h : List Execution),
      StepsWithoutEndB E (fun _ => false) dom0 c n h ∧
        ¬ ProgressEnabledB E (fun _ => false) (lastExec dom0 h) c ∧
        (lastExec dom0 h).actsOf c < n ∧ (lastExec dom0 h).event 0 = some (.ask c 7) := by
  have hblocked : ¬ ProgressEnabledB (fun x => x = Execution.ofList [.ask 0 7] (fun _ => 0))
      (fun _ => false) (Execution.ofList [.ask 0 7] (fun _ => 0)) 0 := by
    rintro ⟨y, rfl, -, -, hdisj⟩
    have hnone : ∀ i, 1 ≤ i → (Execution.ofList [.ask 0 7] (fun _ => 0)).event i = none := by
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        show ([Ev.ask 0 7] : List Ev)[i + 1]? = none
        rw [List.getElem?_cons_succ, List.getElem?_nil]
    rcases hdisj with ⟨i, hi, hadv⟩ | ⟨i, cell, w, -, hi, htev, -, -⟩
    · obtain ⟨e, he, -, -, -⟩ := hadv
      rw [hnone i hi] at he
      cases he
    · rw [hnone i hi] at htev
      cases htev
  have hne : ∀ i, (Execution.ofList [.ask 0 7] (fun _ => 0)).event i ≠ some (.endCtx 0) := by
    intro i hi
    cases i with
    | zero =>
      have h0 : (Execution.ofList [.ask 0 7] (fun _ => 0)).event 0 = some (.ask 0 7) := rfl
      rw [h0] at hi
      cases hi
    | succ i =>
      have h1 : (Execution.ofList [.ask 0 7] (fun _ => 0)).event (i + 1) = none := by
        show ([Ev.ask 0 7] : List Ev)[i + 1]? = none
        rw [List.getElem?_cons_succ, List.getElem?_nil]
      rw [h1] at hi
      cases hi
  have hacts : (Execution.ofList [.ask 0 7] (fun _ => 0)).actsOf 0 = 0 := by
    have hnot : ∀ i, ¬ ∃ d _rd, (Execution.ofList [.ask 0 7] (fun _ => 0)).event i =
        some (.tick 0 d _rd) := by
      intro i
      cases i with
      | zero =>
        rintro ⟨d, _rd, hd2⟩
        have he : (Execution.ofList [.ask 0 7] (fun _ => 0)).event 0 = some (.ask 0 7) := rfl
        rw [he] at hd2
        injection hd2 with hcontra
        cases hcontra
      | succ i =>
        rintro ⟨d, _rd, hd2⟩
        have he : (Execution.ofList [.ask 0 7] (fun _ => 0)).event (i + 1) = none := by
          show ([Ev.ask 0 7] : List Ev)[i + 1]? = none
          rw [List.getElem?_cons_succ, List.getElem?_nil]
        rw [he] at hd2
        cases hd2
    have hd : ∀ i, ¬ @Decidable.decide (∃ d _rd, (Execution.ofList [.ask 0 7] (fun _ => 0)).event i =
        some (.tick 0 d _rd)) (Classical.propDecidable _) = true :=
      fun i hdec => hnot i ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec)
    unfold Execution.actsOf
    rw [show (Execution.ofList [.ask 0 7] (fun _ => 0)).size = 1 from rfl, List.range_one,
      List.filter_cons_of_neg (p := fun i => @Decidable.decide (∃ d _rd,
        (Execution.ofList [.ask 0 7] (fun _ => 0)).event i = some (.tick 0 d _rd))
        (Classical.propDecidable _)) (a := 0) (hd 0)]
    rfl
  exact ⟨fun x => x = Execution.ofList [.ask 0 7] (fun _ => 0), fun _ => 0, 0, 3,
    [Execution.ofList [.ask 0 7] (fun _ => 0)],
    ⟨Or.inr (Or.inr hblocked), hne⟩, hblocked,
    by show (Execution.ofList [.ask 0 7] (fun _ => 0)).actsOf 0 < 3; rw [hacts]; omega, rfl⟩

/-- Satisfiable: the linked send arrives at its wire's context, which has not ended, in a system
    execution of B (arrival only at a not-ended destination). -/
theorem arrivalLiveB_erfuellbar :
    ∃ (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (n : Nat) (w : Wiring)
      (xs : Nat → Execution) (dlv : Nat → Nat → Option Nat),
      SysExecB E qlabel n w xs dlv ∧ (xs 1).NotEnded 0 ∧ dlv 0 0 = some 0 :=
  ⟨fun k x => x = linkedExecs k, fun _ _ => 0, 2, [oneLink], linkedExecs, linkedDlv,
    linked_sysExec, linkedExecs_notEnded, rfl⟩

/-- Satisfiable: an answer on a fed question at a context the wire does not name is no arrival in a
    system execution of B (authenticity is context-exact), while a wire to the answering program exists. -/
theorem sysExecB_dst_erfuellbar :
    ∃ (xs : Nat → Execution) (dlv : Nat → Nat → Option Nat),
      SysExecB (fun k x => x = xs k) (fun _ _ => 0) 2 [oneLink] xs dlv ∧
      (xs 1).event 0 = some (.recv 1 ⟨4, 0, 0⟩) ∧
      (∃ k' x, x ∈ Wiring.out [oneLink] k' ∧ x.prog = 1 ∧ x.qid = 4) := by
  have hout : ∀ kk (y : Wire), y ∈ Wiring.out [oneLink] kk →
      (kk = 0 ∧ y = ⟨7, 1, 0, 4⟩) ∨ (kk = 1 ∧ y = ⟨8, 0, 0, 3⟩) := by
    intro kk y hy
    by_cases hk0 : kk = 0
    · subst hk0
      have ho : Wiring.out [oneLink] 0 = [⟨7, 1, 0, 4⟩] := rfl
      rw [ho, List.mem_singleton] at hy
      exact Or.inl ⟨rfl, hy⟩
    · by_cases hk1 : kk = 1
      · subst hk1
        have ho : Wiring.out [oneLink] 1 = [⟨8, 0, 0, 3⟩] := rfl
        rw [ho, List.mem_singleton] at hy
        exact Or.inr ⟨rfl, hy⟩
      · have ho : Wiring.out [oneLink] kk = [] := by
          have h0 : (0 : Nat) ≠ kk := fun h => hk0 h.symm
          have h1 : (1 : Nat) ≠ kk := fun h => hk1 h.symm
          unfold Wiring.out oneLink
          simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
            List.append_nil]
        rw [ho] at hy
        cases hy
  refine ⟨fun k => if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
      else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0), fun _ _ => none,
    ⟨fun k _ => rfl, ?_, ?_, ?_, ?_, fun _ i => i, fun k i j _ hij _ => hij, ?_⟩, rfl,
    ⟨0, ⟨7, 1, 0, 4⟩, by
      have ho : Wiring.out [oneLink] 0 = [⟨7, 1, 0, 4⟩] := rfl
      rw [ho]; exact List.mem_cons_self, rfl, rfl⟩⟩
  · intro k i j h
    cases h
  · intro k i i' j j' h _ _ _
    cases h
  · intro k k' i i' j h _ _
    cases h
  · intro j idx c m _ he hwire
    obtain ⟨k', x, hx, hprog, hdst, -⟩ := hwire
    rcases hout k' x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have hc : c = 0 := hdst.symm
      subst hc
      have hj1 : j = 1 := hprog.symm
      subst hj1
      cases idx with
      | zero =>
        have h0 : (if (1 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
            else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
            some (.recv 1 ⟨4, 0, 0⟩) := rfl
        rw [h0] at he
        cases he
      | succ i =>
        have h1 : (if (1 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
            else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) = none := by
          show ([Ev.recv 1 ⟨4, 0, 0⟩] : List Ev)[i + 1]? = none
          rw [List.getElem?_cons_succ, List.getElem?_nil]
        rw [h1] at he
        cases he
    · cases idx with
      | zero =>
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : (if (0 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
              some (.send 0 ⟨1, 0, 0⟩ 7 false none) := rfl
          rw [h0] at he
          cases he
        · have hc : c = 0 := hdst.symm
          change (if j = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
              some (.recv c m) at he
          rw [if_neg hj0] at he
          have h1 : (Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
              some (.recv 1 ⟨4, 0, 0⟩) := rfl
          rw [h1] at he
          cases he
          exact absurd hc (by decide)
      | succ i =>
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : (if (0 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) = none := by
            show ([Ev.send 0 ⟨1, 0, 0⟩ 7 false none] : List Ev)[i + 1]? = none
            rw [List.getElem?_cons_succ, List.getElem?_nil]
          rw [h1] at he
          cases he
        · change (if j = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) =
              some (.recv c m) at he
          rw [if_neg hj0] at he
          have h1 : (Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) = none := by
            show ([Ev.recv 1 ⟨4, 0, 0⟩] : List Ev)[i + 1]? = none
            rw [List.getElem?_cons_succ, List.getElem?_nil]
          rw [h1] at he
          cases he
  · intro k i j x h _
    cases h

/-- Satisfiable: after crashes of both ends, the first arrival of a post-crash peer message begins a new
    segment of the end's view (`endViewSeg` marker), and the new segment walks its session from the start. -/
theorem systemKeptB_bothCrash_erfuellbar :
    ∃ (l : Link) (xs : Nat → Execution) (dlv : Nat → Nat → Option Nat),
      endViewSeg l xs dlv l.a = [none, some (true, 1)] ∧
      walksSessionStarts [(0, true, 1, 1)] 0 (endViewSeg l xs dlv l.a) = true ∧
      (∃ i, (xs l.a).event i = some .crash) ∧ (∃ i, (xs l.b).event i = some .crash) := by
  refine ⟨oneLink, fun k => if k = 0 then Execution.ofList [.crash, .recv 0 ⟨4, 0, 0⟩] (fun _ => 0)
      else Execution.ofList [.crash, .send 0 ⟨1, 0, 0⟩ 8 false none] (fun _ => 0),
    fun k i => if k = 1 ∧ i = 1 then some 1 else none, rfl, ?_, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  rw [show endViewSeg oneLink _ _ oneLink.a = [none, some (true, 1)] from rfl]; rfl

end Gabbro.Core.Axiomatic
