module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Effects, flows, answers and site reach over machine A for the F1 family (assignment
  K3-W1a): the only effect step is the send at the head address `K`, the one site of the
  text; its shadow label is the send label `Ls` on channel `Ch`, so flows are kept exactly
  when `Flows Ls Ch` (for `p_blind`, `Ls = 1` on channel `1`, and `Flows 1 1` holds);
  neither the send nor the jump depends on any answer, since every shadow
  along a trace is untainted; the site is reached by the one-step send trace from the start.
-/


/-- An acting step at index `k` of a trace at F1: the state before it keeps the invariant,
    every shadow before it is untainted, the context is `0`, and the step is the send at
    address `K` or the jump just past it. -/
theorem f1_trace_act_at {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u0 : CSys} (hu0 : F1Inv decl K u0) {tr : List (Option CEv × CSys)}
    (htr : Trace (CStep code decl h) u0 tr)
    {k c : Nat} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (hkact : (tr[k]?).map Prod.fst = some (some (.act c r vv d cell w rd))) :
    F1Inv decl K (preState u0 tr k) ∧
      (∀ c', ShadowInv (shadowOf code u0 tr k c')) ∧ c = 0 ∧
      ((((preState u0 tr k).ctl 0).pc = K ∧
          r = some (.send 0 ⟨0, Ls, 0⟩ Ch false none) ∧ vv = true ∧
          code.instr ((preState u0 tr k).ctl 0).pc =
            some (.send 0 0 Ls Ch false none)) ∨
        (((preState u0 tr k).ctl 0).pc = K + 1 ∧ r = none ∧ vv = false ∧
          code.instr ((preState u0 tr k).ctl 0).pc = some (.jump K))) := by
  have hklen : k < tr.length := by
    by_contra hlt
    have hnone : tr[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [hnone] at hkact
    simp only [Option.map_none] at hkact
    cases hkact
  obtain ⟨hpreInv, hshadow⟩ := f1_trace_preState_shadowInv hF hc hu0 htr k (Nat.le_of_lt hklen)
  obtain ⟨e, v, hk⟩ : ∃ e v, tr[k]? = some (e, v) := by
    cases hget : tr[k]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hget
      omega
    | some p =>
      exact ⟨p.1, p.2, rfl⟩
  obtain ⟨hstepk, -, -⟩ := f1_trace_step_at hF hc htr hu0 k e v hk
  have he : e = some (.act c r vv d cell w rd) := by
    rw [hk] at hkact
    simp only [Option.map_some] at hkact
    exact Option.some.inj hkact
  obtain ⟨hc0, hform⟩ := f1_act_form hF hc hpreInv hstepk he
  refine ⟨hpreInv, hshadow, hc0, ?_⟩
  rcases hform with ⟨hpc, hr, hvv⟩ | ⟨hpc, hr, hvv⟩
  · refine Or.inl ⟨hpc, hr, hvv, ?_⟩
    rw [hpc, hF.formula, if_pos rfl]
  · refine Or.inr ⟨hpc, hr, hvv, ?_⟩
    rw [hpc, hF.formula, if_neg (show ¬ (K + 1 = K) by omega), if_pos rfl]

/-- The line of an address of a two-line printed body: header addresses have no line, the
    two body addresses have their own lines, later addresses none. -/
theorem f1_lineOfAddr {ds : List DeclLine} {ss0 ss1 : Stmt}
    (hss : ∀ s ∈ [ss0, ss1], StmtTextOk s) (hne : ds.length + [ss0, ss1].length ≠ 0)
    (pc : Nat) :
    lineOfAddr (printTextOf ds [ss0, ss1]) pc =
      if pc < ds.length then none
      else if pc < ds.length + 2 then some pc else none := by
  by_cases h1 : pc < ds.length
  · rw [lineOfAddr_printTextOf_header hss hne h1, if_pos h1]
  · by_cases h2 : pc < ds.length + [ss0, ss1].length
    · have hi : pc - ds.length < [ss0, ss1].length := by
        simp only [List.length_cons, List.length_nil] at h2 ⊢
        omega
      have hlin := lineOfAddr_printTextOf_body hss hne hi
      rw [Nat.add_sub_cancel' (show ds.length ≤ pc by omega)] at hlin
      have h2' : pc < ds.length + 2 := by
        simp only [List.length_cons, List.length_nil] at h2
        omega
      rw [hlin, if_neg h1, if_pos h2']
    · have hnone : (placed (printTextOf ds [ss0, ss1]))[pc]? = none := by
        rw [placed_printTextOf hss hne]
        apply List.getElem?_eq_none_iff.mpr
        simp only [List.length_map, List.length_range, List.length_cons, List.length_nil] at h2 ⊢
        omega
      have h2' : ¬ pc < ds.length + 2 := by
        simp only [List.length_cons, List.length_nil] at h2
        omega
      simp only [lineOfAddr, hnone, Option.bind_none, if_neg h1, if_neg h2']

/-- The site index of the head line of a two-line printed body whose first line sends and
    whose second line is effect-free: the head address alone is at site `0`. -/
theorem f1_siteOfText {ds : List DeclLine} {ss0 ss1 : Stmt}
    (hss : ∀ s ∈ [ss0, ss1], StmtTextOk s) (hne : ds.length + [ss0, ss1].length ≠ 0)
    (hs0 : lineSites (joinWords (printStmt ss0)) = [[Effect.send]])
    (hs1 : lineSites (joinWords (printStmt ss1)) = []) :
    siteOfText (printTextOf ds [ss0, ss1]) ds.length = some 0 ∧
      ∀ pc s, siteOfText (printTextOf ds [ss0, ss1]) pc = some s →
        pc = ds.length ∧ s = 0 := by
  have hlines : progLinesOf (printTextOf ds [ss0, ss1]) =
      [joinWords (printStmt ss0), joinWords (printStmt ss1)] := by
    rw [progLinesOf_printTextOf hss hne]
    rfl
  have hlen : (splitCharsAll (· == '\n') (stripText 0 (printTextOf ds [ss0, ss1]).toList)).length -
        ([joinWords (printStmt ss0), joinWords (printStmt ss1)]).length = ds.length := by
    have hraw : splitCharsAll (· == '\n') (stripText 0 (printTextOf ds [ss0, ss1]).toList) =
        rawLines (printTextOf ds [ss0, ss1]) := rfl
    rw [hraw, rawLines_printTextOf hss hne]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hhead : siteOfText (printTextOf ds [ss0, ss1]) ds.length = some 0 := by
    simp only [siteOfText, hlines, hlen, lt_self_iff_false, ite_false, Nat.sub_self,
      List.getElem?_cons_zero, hs0, List.isEmpty_cons, Bool.not_false, Bool.false_eq_true,
      ite_true, List.take_zero, List.flatMap_nil, List.length_nil]
  refine ⟨hhead, ?_⟩
  intro pc s h
  by_cases hlt : pc < ds.length
  · simp only [siteOfText, hlines, hlen, hlt, ite_true] at h
    cases h
  · by_cases h0 : pc - ds.length = 0
    · have hpc : pc = ds.length := by omega
      subst hpc
      rw [hhead] at h
      simp only [Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
    · have hidx : pc - ds.length = 1 ∨ 2 ≤ pc - ds.length := by omega
      rcases hidx with h1 | h1
      · simp only [siteOfText, hlines, hlen, hlt, ite_false, h1, List.getElem?_cons_succ,
          List.getElem?_cons_zero, hs1, List.isEmpty_nil, ite_true] at h
        cases h
      · have hnone : ([joinWords (printStmt ss0), joinWords (printStmt ss1)] :
            List (List Char))[pc - ds.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            simp only [List.length_cons, List.length_nil]
            omega)
        simp only [siteOfText, hlines, hlen, hlt, ite_false, hnone] at h
        cases h

/-- The site of an address of a two-line printed body: the head address alone, at site `0`. -/
theorem f1_siteOfAddr {ds : List DeclLine} {ss0 ss1 : Stmt} {K : Nat}
    (hss : ∀ s ∈ [ss0, ss1], StmtTextOk s) (hne : ds.length + [ss0, ss1].length ≠ 0)
    (hK : ds.length = K)
    (hs0 : lineSites (joinWords (printStmt ss0)) = [[Effect.send]])
    (hs1 : lineSites (joinWords (printStmt ss1)) = []) :
    (∀ pc, siteOfAddr (printTextOf ds [ss0, ss1]) pc =
      if pc = K then some 0 else none) := by
  obtain ⟨hhead, huniq⟩ := f1_siteOfText hss hne hs0 hs1
  intro pc
  by_cases hpc : pc = K
  · rw [if_pos hpc]
    simp only [siteOfAddr, f1_lineOfAddr hss hne]
    rw [if_neg (show ¬ (pc < ds.length) by omega), if_pos (show pc < ds.length + 2 by omega),
      Option.bind_some, hpc, ← hK]
    exact hhead
  · rw [if_neg hpc]
    simp only [siteOfAddr]
    by_cases hlt : pc < ds.length
    · have hl := f1_lineOfAddr hss hne pc
      rw [if_pos hlt] at hl
      rw [hl]
      rfl
    · by_cases hlt2 : pc < ds.length + 2
      · have hl := f1_lineOfAddr hss hne pc
        rw [if_neg hlt, if_pos hlt2] at hl
        rw [hl, Option.bind_some]
        cases hst : siteOfText (printTextOf ds [ss0, ss1]) pc with
        | none => rfl
        | some s =>
          obtain ⟨hpeq, -⟩ := huniq pc s hst
          exact (hpc (by omega)).elim
      · have hl := f1_lineOfAddr hss hne pc
        rw [if_neg hlt, if_neg hlt2] at hl
        rw [hl]
        rfl

/-- Effects over A at F1 are faithful: the one site of the text is the send at address `K`,
    every address mapped to it is `K`, the send step has exactly the effect its site names,
    and the jump step has no effect and no site. -/
theorem f1_effectsA {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hu0 : F1Inv (M.decl p) K (M.init p))
    (hsite : ∀ pc, M.siteOf p pc = if pc = K then some 0 else none)
    (hsites : sitesOf p = [[Effect.send]])
    (hdev : ∀ c, deviceCtx p c = false)
    {h : Hw} (hc : h.cpuFaults = false) :
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p) (deviceCtx p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [hsites] at hs
    simp only [List.length_cons, List.length_nil] at hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨K, by rw [hsite, if_pos rfl]⟩
  · intro pc pc' s h1 h2
    have hpc : pc = K := by
      by_contra hne
      rw [hsite] at h1
      simp only [hne, ↓reduceIte] at h1
      cases h1
    have hpc' : pc' = K := by
      by_contra hne
      rw [hsite] at h2
      simp only [hne, ↓reduceIte] at h2
      cases h2
    rw [hpc, hpc']
  · intro tr htr k c r vv d cell w _rd hkact _
    obtain ⟨hpreInv, -, hc0, hform⟩ := f1_trace_act_at hF hc hu0 htr hkact
    subst hc0
    constructor
    · intro ef hef
      rcases hform with ⟨hpc, hr, -, -⟩ | ⟨-, hr, -, -⟩
      · subst hr
        simp only [Option.bind_some, Step.effect, Option.some.injEq] at hef
        subst hef
        refine ⟨0, [Effect.send], ?_, ?_, List.mem_singleton.mpr rfl⟩
        · rw [hsite, hpc, if_pos rfl]
        · rw [hsites]
          rfl
      · subst hr
        simp only [Option.bind_none] at hef
        cases hef
    · intro s es hsiteproof hsitesat
      have hs0 : s = 0 := by
        cases s with
        | zero => rfl
        | succ s' =>
          rw [hsites] at hsitesat
          simp only [List.getElem?_cons_succ, List.getElem?_nil] at hsitesat
          cases hsitesat
      subst hs0
      have hes : es = [Effect.send] := by
        rw [hsites] at hsitesat
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsitesat
        exact hsitesat.symm
      subst hes
      have hpc : ((preState (M.init p) tr k).ctl 0).pc = K := by
        by_contra hne
        rw [hsite] at hsiteproof
        simp only [hne, ↓reduceIte] at hsiteproof
        cases hsiteproof
      rcases hform with ⟨-, hr, -, -⟩ | ⟨hpcj, -, -, -⟩
      · subst hr
        exact ⟨Effect.send, by simp only [Option.bind_some, Step.effect],
          List.mem_singleton.mpr rfl⟩
      · rw [hpc] at hpcj
        exact False.elim ((show ¬ (K = K + 1) by omega) hpcj)

/-- Flows over A at F1: the jump step is no flow case, and the send of context `0` carries
    shadow label `Ls` within channel `Ch`, which flows exactly when `Flows Ls Ch`. -/
theorem f1_flowsA {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hu0 : F1Inv (M.decl p) K (M.init p)) (hFlow : Flows Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false) :
    FlowsKept (M.step p h) (M.code p) (M.decl p).level (M.init p) := by
  intro tr htr k c r vv d cell w _rd ins hkact hins
  obtain ⟨hpreInv, hshadow, hc0, hform⟩ := f1_trace_act_at hF hc hu0 htr hkact
  subst hc0
  rcases hform with ⟨hpc, -, -, hins'⟩ | ⟨hpc, -, -, hins'⟩
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hat := shadowInv_at (hshadow 0) ((preState (M.init p) tr k).ctl 0).pc
    have hlab0 : ((shadowOf (M.code p) (M.init p) tr k 0).at
        ((preState (M.init p) tr k).ctl 0).pc).lab 0 = 0 := hat.1 0
    have hctlLab0 : ((shadowOf (M.code p) (M.init p) tr k 0).at
        ((preState (M.init p) tr k).ctl 0).pc).ctlLab = 0 := by
      simp only [Shadow.ctlLab, hat.2.2.2.2, List.foldl_nil]
    have hrel : ((preState (M.init p) tr k).ctl 0).rel 0 = false :=
      (hpreInv.2.2.2 0 0).2.2.1
    show Flows (((shadowOf (M.code p) (M.init p) tr k 0).at
        ((preState (M.init p) tr k).ctl 0).pc).sendLab 0 0 Ls false
        (((preState (M.init p) tr k).ctl 0).rel 0)) Ch
    have hsendLs : ((shadowOf (M.code p) (M.init p) tr k 0).at
        ((preState (M.init p) tr k).ctl 0).pc).sendLab 0 0 Ls false
        (((preState (M.init p) tr k).ctl 0).rel 0) = Ls := by
      simp only [Shadow.sendLab, hlab0, hctlLab0, hrel, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ite_false, Nat.or_zero]
    rw [hsendLs]
    exact hFlow
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    exact True.intro

/-- Answers over A at F1 are current: neither the send nor the jump depends on any answer,
    since every shadow register and control answer list along a trace is empty. -/
theorem f1_answersA {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hu0 : F1Inv (M.decl p) K (M.init p))
    {h : Hw} (hc : h.cpuFaults = false) :
    AnswersCurrent (M.step p h) (M.code p) (M.init p) := by
  intro tr htr k c r vv d cell w _rd ins hkact hins m hm
  obtain ⟨hpreInv, hshadow, hc0, hform⟩ := f1_trace_act_at hF hc hu0 htr hkact
  subst hc0
  have hat := shadowInv_at (hshadow 0) ((preState (M.init p) tr k).ctl 0).pc
  rcases hform with ⟨hpc, -, -, hins'⟩ | ⟨hpc, -, -, hins'⟩
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hdeps : ((shadowOf (M.code p) (M.init p) tr k 0).at
        ((preState (M.init p) tr k).ctl 0).pc).deps (.send 0 0 Ls Ch false none)
        (fun r => (((preState (M.init p) tr k).ctl 0).msg r).toList) = [] := by
      simp only [Shadow.deps, Instr.effect, ↓reduceIte, Shadow.inAns, Shadow.ctlAns, hat.2.2.2.2,
        hat.2.2.1, hat.2.2.2.1, Instr.flow, Option.toList_none, List.append_nil, List.flatMap_nil,
        List.flatMap_cons, List.nil_append]
    rw [hdeps] at hm
    cases hm
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hdeps : ((shadowOf (M.code p) (M.init p) tr k 0).at
        ((preState (M.init p) tr k).ctl 0).pc).deps (.jump K)
        (fun r => (((preState (M.init p) tr k).ctl 0).msg r).toList) = [] := by
      simp only [Shadow.deps, Instr.effect, Bool.false_eq_true, ↓reduceIte, ite_false]
    rw [hdeps] at hm
    cases hm

/-- The one site of an F1 program over A is reached: the send step from the start state,
    under any fault-free hardware satisfying its rows. -/
theorem f1_siteReached {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hu0 : F1Inv (M.decl p) K (M.init p))
    (hsite : ∀ pc, M.siteOf p pc = if pc = K then some 0 else none)
    (hsites : sitesOf p = [[Effect.send]])
    (hdev : ∀ c, deviceCtx p c = false)
    (hwit : ∃ h, M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false) :
    ∀ s, s < (sitesOf p).length →
      ∃ h, M.rowsHold p h ∧
        SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s := by
  intro s hs
  have hlen : (sitesOf p).length = 1 := by
    rw [hsites]
    rfl
  have hs0 : s = 0 := by omega
  subst hs0
  obtain ⟨h, hrows, -, hc⟩ := hwit
  have hpcinit : ((M.init p).ctl 0).pc = K := by
    show (Ctl.init (M.code p) 0).pc = K
    simp only [Ctl.init, hF.entry]
  obtain ⟨d, cell, w, v, hstep, -, -⟩ := f1_send_step hF hc hu0 hpcinit
  refine ⟨h, hrows, [(some (.act 0 (some (.send 0 ⟨0, Ls, 0⟩ Ch false none)) true d cell w false), v)],
    0, 0, some (.send 0 ⟨0, Ls, 0⟩ Ch false none), true, d, cell, w, false,
    Trace.cons hstep (Trace.nil v), rfl, hdev 0, ?_⟩
  show M.siteOf p ((M.init p).ctl 0).pc = some 0
  rw [hsite, hpcinit, if_pos rfl]
/-!
  The start of an event in a list execution (assignment K3-W1a, determinism): every
  happens-before edge of a list execution goes forward, so the start of an event is the
  number of crashes before it.
-/

/-- An event is a crash. -/
def f1IsCrash : Ev → Bool
  | .crash => true
  | _ => false

/-- A non-crash event is not a crash. -/
theorem f1IsCrash_ne {e : Ev} (h : e ≠ .crash) : f1IsCrash e = false := by
  cases e <;> first | exact absurd rfl h | rfl

/-- An event is a crash, optionally. -/
def f1IsCrashOpt : Option Ev → Bool
  | some e => f1IsCrash e
  | none => false

/-- The number of crashes strictly before index `i` of an event list. -/
def f1CrashesBefore (evs : List Ev) (i : Nat) : Nat :=
  ((List.range i).filter (fun k => f1IsCrashOpt (evs[k]?))).length

/-- Every happens-before edge of a list execution goes forward in the index order. -/
theorem f1_hb_lt_ofList {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {a b : Nat} (h : Hb (Execution.ofList evs dom dur) a b) : a < b := by
  induction h with
  | po h => exact h.1
  | sw h =>
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ | hh |
      ⟨_, _, _, _, hij, -, -, -, -⟩ | ⟨_, _, _, _, hij⟩ | ⟨hij, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hij, -⟩ | ⟨_, _, _, _, _, _, _, _, hij, -⟩
    · exact hij
    · exact hh.1
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- The start of an event of a list execution is the number of crashes before it. -/
theorem f1_startOf_ofList {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {i : Nat} (hi : evs[i]? ≠ none) :
    (Execution.ofList evs dom dur).startOf i = f1CrashesBefore evs i := by
  classical
  have hsize : i < evs.length := by
    by_contra hle
    have hle2 : evs.length ≤ i := by omega
    exact hi (List.getElem?_eq_none_iff.mpr hle2)
  obtain ⟨ei, hei⟩ : ∃ e, evs[i]? = some e := by
    cases hgi : evs[i]? with
    | none => exact absurd hgi hi
    | some e => exact ⟨e, rfl⟩
  have hpred : ∀ k ∈ List.range evs.length,
      decide (evs[k]? = some .crash ∧
        Hb (Execution.ofList evs dom dur) k i) =
      decide (evs[k]? = some .crash ∧ k < i) := by
    intro k _
    by_cases hc : evs[k]? = some .crash
    · by_cases hki : k < i
      · have hb : Hb (Execution.ofList evs dom dur) k i := by
          apply Hb.sw
          exact Or.inr (Or.inl ⟨hki, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨hc, ei, hei⟩)))))))⟩)
        simp only [decide_eq_decide]
        exact ⟨fun _ => ⟨hc, hki⟩, fun _ => ⟨hc, hb⟩⟩
      · simp only [decide_eq_decide]
        exact ⟨fun h => (hki (f1_hb_lt_ofList h.2)).elim, fun h => (hki h.2).elim⟩
    · simp only [decide_eq_decide]
      exact ⟨fun h => absurd h.1 hc, fun h => absurd h.1 hc⟩
  have hsplit : (List.range evs.length).filter
        (fun k => decide (evs[k]? = some .crash ∧ k < i)) =
      (List.range i).filter (fun k => f1IsCrashOpt (evs[k]?)) := by
    have hlen : evs.length = i + (evs.length - i) := by omega
    conv_lhs => rw [hlen, List.range_add]
    rw [List.filter_append]
    have h1 : (List.range i).filter (fun k => decide (evs[k]? = some .crash ∧ k < i)) =
        (List.range i).filter (fun k => f1IsCrashOpt (evs[k]?)) := by
      apply List.filter_congr
      intro k hk
      simp only [List.mem_range] at hk
      cases hgi : evs[k]? with
      | none => simp only [hgi, f1IsCrashOpt, reduceCtorEq, false_and, decide_false]
      | some e =>
        cases e <;> simp only [hgi, f1IsCrashOpt, f1IsCrash, Option.some.injEq, reduceCtorEq,
          eq_self_iff_true, decide_true, decide_false, hk, and_true, true_and]
    rw [h1]
    have h2 : ((List.range (evs.length - i)).map (fun x => i + x)).filter
        (fun k => decide (evs[k]? = some .crash ∧ k < i)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk hktrue
      simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨j, -, rfl⟩ := hk
      simp only [decide_eq_true_eq] at hktrue
      exact absurd hktrue.2 (by omega)
    rw [h2, List.append_nil]
  show ((List.range evs.length).filter (fun k => decide (evs[k]? = some .crash ∧
      Hb (Execution.ofList evs dom dur) k i))).length = _
  rw [List.filter_congr hpred]
  exact congrArg List.length hsplit

/-- Filtering commutes with mapping. -/
theorem f1_filter_map_comm {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).filter p = (l.filter (fun a => p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hpa : p (f a) <;> simp only [hpa, List.map_cons, List.filter_cons, ↓reduceIte,
      Bool.false_eq_true, ite_false, ih, List.nil_append, List.cons_append]

/-- Crashes before an index in an appended list split at the join. -/
theorem f1CrashesBefore_append (pre l : List Ev) (j : Nat) :
    f1CrashesBefore (pre ++ l) (pre.length + j) =
      f1CrashesBefore pre pre.length + f1CrashesBefore l j := by
  unfold f1CrashesBefore
  rw [List.range_add, List.filter_append, List.length_append]
  have hmap : ((List.range j).map (fun x => pre.length + x)).filter
        (fun k => f1IsCrashOpt ((pre ++ l)[k]?)) =
      ((List.range j).filter (fun k => f1IsCrashOpt (l[k]?))).map
        (fun x => pre.length + x) := by
    rw [f1_filter_map_comm]
    congr 1
    apply List.filter_congr
    intro k _
    simp only [Function.comp_apply, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  rw [hmap, List.length_map]
  congr 1
  congr 1
  apply List.filter_congr
  intro k hk
  simp only [List.mem_range] at hk
  simp only [List.getElem?_append_left hk]

/-- Crashes before an index in a cons list. -/
theorem f1CrashesBefore_cons (e : Ev) (l : List Ev) (i : Nat) :
    f1CrashesBefore (e :: l) (i + 1) =
      (if f1IsCrash e then 1 else 0) + f1CrashesBefore l i := by
  have h := f1CrashesBefore_append [e] l i
  rw [show ([e] ++ l) = e :: l from rfl] at h
  simp only [List.length_singleton] at h
  rw [Nat.add_comm i 1]
  rw [h]
  congr 1
  cases hfc : f1IsCrash e <;>
    simp only [f1CrashesBefore, hfc, List.range_one, List.filter_cons, List.filter_nil,
      List.length_cons, List.length_nil, List.getElem?_cons_zero, f1IsCrashOpt, ↓reduceIte,
      Bool.false_eq_true, ite_true, ite_false]

end Gabbro.Core.Goal.M1.FamA
