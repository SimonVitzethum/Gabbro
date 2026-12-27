module

public import Core.Trusted.Proofs.Goal.WaitsGroupA
public import Core.Trusted.Proofs.Code.FairRuns
public import Core.Trusted.Proofs.Memory.Sees

/-!
  Runs of A whose contexts only ask and look for answers: nothing is exchanged, marked, started or ended, and the
  program that asks one question first and then looks for ever has asked it from its first step on. An image asks no
  question the program does not ask (`unasked_look_refused`).
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- A run of A whose contexts only ask and look for answers and in which the outside does nothing but drain: no context
    starts, ends or changes its domain, nothing is exchanged or marked, no fault comes, and no question asked is
    forgotten. -/
theorem ask_run_quiet {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {state : Nat → CSys} {label : Nat → Option CEv}
    (hcode : ∀ pc, code.instr pc = some (.take 0 0) ∨ code.instr pc = some (.ask 0))
    (hinf : IsInfRun code decl hw u₀ state label)
    (hl : ∀ n, label n = none ∨ (∃ c r v d cell w rd, label n = some (.act c r v d cell w rd)) ∨
      ∃ l, label n = some (.env (.drainDev l))) (n : Nat) :
    ((state n).ref.started = u₀.ref.started ∧ (state n).ref.ended = u₀.ref.ended ∧
      (state n).ref.dom = u₀.ref.dom) ∧
      aExchangesAll (CEv.emit (label n)) = [] ∧ (∀ c, aMarksOf (CEv.emit (label n)) c = []) ∧
      (CEv.emit (label n)).filter (fun r => match r with | .fault .. => true | _ => false) = [] ∧
      ∀ xs c q, asksOpen xs c q ≤ asksOpen (xs ++ CEv.emit (label n)) c q := by
  have hstep : ∀ m, ((state (m + 1)).ref.started = (state m).ref.started ∧
      (state (m + 1)).ref.ended = (state m).ref.ended ∧ (state (m + 1)).ref.dom = (state m).ref.dom) ∧
      aExchangesAll (CEv.emit (label m)) = [] ∧ (∀ c, aMarksOf (CEv.emit (label m)) c = []) ∧
      (CEv.emit (label m)).filter (fun r => match r with | .fault .. => true | _ => false) = [] ∧
      ∀ xs c q, asksOpen xs c q ≤ asksOpen (xs ++ CEv.emit (label m)) c q := by
    intro m
    have hs := hinf.2 m
    have none_marks : ∀ (e : Step), aMarkList e = [] → ∀ c,
        (if e.ctx = c ∧ e.ofHw = false then aMarkList e else []) = [] := by
      intro e he c
      rw [he, ite_self]
    rcases hl m with h | ⟨c, r, v, d, cell, w, rd, h⟩ | ⟨l, h⟩
    · rw [h] at hs ⊢
      rcases hs with hs | ⟨-, hs⟩
      · cases hs
      · rw [hs]
        exact ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl, rfl, fun xs c q => Nat.le_of_eq (by
          rw [show CEv.emit none = [] from rfl, List.append_nil])⟩
    · rw [h] at hs ⊢
      rcases hs with hs | ⟨hs, -⟩
      · generalize state (m + 1) = u' at hs ⊢
        cases hs with
        | act _ _ _ _ hi he =>
          rcases hcode ((state m).ctl c).pc with hc | hc <;> rw [hc] at hi <;> cases hi <;> cases he
          · refine ⟨⟨rfl, rfl, rfl⟩, rfl, fun c' => ?_, rfl, fun xs c' q => ?_⟩
            · show List.flatMap _ [Step.tick _ _ _, Step.touch _ _ _] = []
              rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, none_marks _ rfl, none_marks _ rfl]
              rfl
            · unfold asksOpen
              rw [List.foldl_append]
              exact Nat.le_refl _
          · refine ⟨⟨rfl, rfl, rfl⟩, rfl, fun c' => ?_, rfl, fun xs c' q => ?_⟩
            · show List.flatMap _ [Step.ask _ _, Step.tick _ _ _, Step.touch _ _ _] = []
              rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, none_marks _ rfl,
                none_marks _ rfl, none_marks _ rfl]
              rfl
            · unfold asksOpen
              rw [List.foldl_append]
              show _ ≤ ite _ _ _
              split
              · exact Nat.le_succ _
              · exact Nat.le_refl _
      · cases hs
    · rw [h] at hs ⊢
      rcases hs with hs | ⟨hs, -⟩
      · generalize state (m + 1) = u' at hs ⊢
        cases hs with
        | env _ _ =>
          refine ⟨⟨rfl, rfl, rfl⟩, rfl, fun c' => ?_, rfl, fun xs c' q => ?_⟩
          · show List.flatMap _ [Step.drainDev l] = []
            rw [List.flatMap_cons, List.flatMap_nil, none_marks _ rfl]
            rfl
          · unfold asksOpen
            rw [List.foldl_append]
            exact Nat.le_refl _
      · cases hs
  refine ⟨?_, (hstep n).2⟩
  induction n with
  | zero => rw [hinf.1]; exact ⟨rfl, rfl, rfl⟩
  | succ n ih => exact ⟨(hstep n).1.1.trans ih.1, (hstep n).1.2.1.trans ih.2.1, (hstep n).1.2.2.trans ih.2.2⟩

/-- Such a run neither accesses nor erases memory. -/
theorem ask_run_unseen {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {state : Nat → CSys}
    {label : Nat → Option CEv} (hcode : ∀ pc, code.instr pc = some (.take 0 0) ∨ code.instr pc = some (.ask 0))
    (hinf : IsInfRun code decl hw u₀ state label)
    (hl : ∀ n, label n = none ∨ (∃ c r v d cell w rd, label n = some (.act c r v d cell w rd)) ∨
      ∃ l, label n = some (.env (.drainDev l))) (n : Nat) : ∀ x ∈ CEv.emit (label n), Unseen x := by
  have hs := hinf.2 n
  rcases hl n with h | ⟨c, r, v, d, cell, w, rd, h⟩ | ⟨l, h⟩
  · rw [h]; exact fun x hx => absurd hx List.not_mem_nil
  · rw [h] at hs ⊢
    rcases hs with hs | ⟨hs, -⟩
    · generalize state (n + 1) = u' at hs
      cases hs with
      | act _ _ _ _ hi he =>
        rcases hcode ((state n).ctl c).pc with hc | hc <;> rw [hc] at hi <;> cases hi <;> cases he
        · change ∀ x ∈ [Step.tick _ _ _, Step.touch _ _ _], Unseen x
          exact List.forall_mem_cons.mpr ⟨.tick, List.forall_mem_singleton.mpr .touch⟩
        · change ∀ x ∈ [Step.ask _ _, Step.tick _ _ _, Step.touch _ _ _], Unseen x
          exact List.forall_mem_cons.mpr ⟨.ask, List.forall_mem_cons.mpr ⟨.tick, List.forall_mem_singleton.mpr .touch⟩⟩
    · cases hs
  · rw [h]
    change ∀ x ∈ [Step.drainDev _], Unseen x
    exact List.forall_mem_singleton.mpr .drain

/-- An image that asks the outside a question the program never asks is refused, though the host answers no such look:
    where no run of A asks `q` in context `c`, no thread of `c` calls, looks or waits for `q`. -/
theorem unasked_look_refused {M : CodeModel} {p : String} (hS : M.SRealises p) {os : S.Os} {hw : S.SHw} {tr : S.STrace}
    {s : S.SState} {i c q : Nat} (hos : S.OsOk (M.scontract p) os) (hhw : M.hwOkS p hw)
    (hr : S.SRun (M.simage p) os hw (S.SState.start os) tr s) (hk : S.OutsideKeeps tr (M.simage p) hw hw.confined)
    (he : S.InEnvelope (M.simage p) tr) (hask : sAsks (M.simage p) tr i c q)
    (hA : ∀ h es u, M.rowsHold p h → ReachesBy (M.step p h) (M.initOn p (S.SState.start os)) es u →
      ∀ m, asksOpen (emitted CEv.emit (es.take m)) c q = 0) : False := by
  obtain ⟨-, h, es, u, hrow, -, -, -, -, -, -, -, hreach, hm⟩ := hS.1 os hw tr s hos hhw hr hk he
  obtain ⟨m, -, -, hlt⟩ := hm.2.2.2.2.2.1 i c q hask
  rw [hA h es u hrow hreach m] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Steps that show nothing show nothing together. -/
theorem aShown_quiet {es : List (Option CEv)} (h : ∀ e ∈ es, aExchangesAll (CEv.emit e) = [] ∧
    ∀ c, aMarksOf (CEv.emit e) c = []) :
    aExchangesAll (emitted CEv.emit es) = [] ∧ ∀ c, aMarksOf (emitted CEv.emit es) c = [] := by
  induction es with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h3, h4⟩ := h e List.mem_cons_self
    unfold emitted aExchangesAll at h1 ⊢
    unfold emitted at h2
    unfold aMarksOf at h2 ⊢
    unfold aExchangesAll at h3
    unfold aMarksOf at h4
    rw [List.flatMap_cons]
    refine ⟨by rw [List.filterMap_append, h3, h1]; rfl, fun c => by rw [List.flatMap_append, h4, h2]; rfl⟩

/-- A run with a first step before it. -/
theorem infRun_cons {code : Code} {decl : Decl} {hw : Hw} {u₀ u₁ : CSys} {e : CEv} {state : Nat → CSys}
    {label : Nat → Option CEv} (hs : CStep code decl hw u₀ (some e) u₁) (h : IsInfRun code decl hw u₁ state label) :
    IsInfRun code decl hw u₀ (fun n => n.casesOn u₀ state) (fun n => n.casesOn (some e) label) := by
  refine ⟨rfl, fun n => ?_⟩
  cases n with
  | zero =>
    refine .inl ?_
    show CStep code decl hw u₀ (some e) (state 0)
    rw [h.1]
    exact hs
  | succ n => exact h.2 n

/-- The code of the witness: it asks question `0` and then looks for the answer again and again. -/
def askThenLook (pc : Nat) : Instr := if pc = 0 then .ask 0 else .take 0 0

theorem askThenLook_cases (pc : Nat) : askThenLook pc = .take 0 0 ∨ askThenLook pc = .ask 0 := by
  unfold askThenLook
  split
  · exact .inr rfl
  · exact .inl rfl

theorem asked_once {q c a b d e : Nat} {f : Bool} (hq : q = 0) :
    0 < asksOpen [Step.ask 0 q, Step.tick c a f, Step.touch b d e] 0 0 := by
  subst hq
  exact Nat.zero_lt_one

/-- The first step of the witness: context `0` asks question `0`. -/
theorem ask_first (h : Hw) (s₀ : S.SState) : ∃ e u₁, CStep ((waitModelOf askThenLook).code waitTextA)
    ((waitModelOf askThenLook).decl waitTextA) h ((waitModelOf askThenLook).initOn waitTextA s₀) (some e) u₁ ∧
    (∃ c r v d cell w rd, e = .act c r v d cell w rd) ∧ 0 < asksOpen (CEv.emit (some e)) 0 0 := by
  refine ⟨_, _, CStep.act (c := 0) (i := .ask 0) ?_ rfl rfl rfl (waitModelOf_code (.inl rfl) 0) (.ask 0),
    ⟨_, _, _, _, _, _, _, rfl⟩, ?_⟩
  · intro hf
    exact Bool.false_ne_true (hf 0 rfl rfl)
  · exact asked_once rfl

end Gabbro.Core.Goal
