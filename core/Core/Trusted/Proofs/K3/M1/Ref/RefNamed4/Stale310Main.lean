module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale310Thread

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  NV:310 over B: the stale execution `x310` of `r309stale` breaks
  `AnswersCurrentB` at its store: register `4` depends on the event index `5`
  of the first answer, while the last answer taken for question `7` is the
  second answer at index `10`.
-/

/-- One fault-planting step of the stale execution. -/
noncomputable def faultStep310 (sh : Shadow Nat) (j : Nat) : Shadow Nat :=
  if sh.faultsTo ≤ j then
    (match x310.event j with
     | some (.fault l _) => { sh with memAns := fun w => if w = l then [x310.size] else sh.memAns w, faultsTo := j + 1 }
     | _ => { sh with faultsTo := j + 1 })
  else sh

/-- Planting the memory faults of the stale execution touches neither answers,
    taken answers, open branches nor handle answers: there are no faults. -/
theorem applyFaults310_proj : ∀ (i : Nat) (sh : Shadow Nat),
    (Shadow.applyFaults x310 i sh).ans = sh.ans ∧
    (Shadow.applyFaults x310 i sh).taken = sh.taken ∧
    (Shadow.applyFaults x310 i sh).ctl = sh.ctl ∧
    (Shadow.applyFaults x310 i sh).capAns = sh.capAns := by
  have aux : ∀ (l : List Nat) (sh : Shadow Nat),
      (l.foldl faultStep310 sh).ans = sh.ans ∧
      (l.foldl faultStep310 sh).taken = sh.taken ∧
      (l.foldl faultStep310 sh).ctl = sh.ctl ∧
      (l.foldl faultStep310 sh).capAns = sh.capAns := by
    intro l
    induction l with
    | nil => intro sh; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons j l ih =>
      intro sh
      simp only [List.foldl_cons]
      unfold faultStep310
      split
      · split
        · exact ih _
        · exact ih _
      · exact ih _
  intro i sh
  exact aux (List.range i) sh

/-- The shadow after the constant. -/
noncomputable def shB1 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 0 0
    ((Shadow.applyFaults x310 0 Shadow.empty).step (tB0 (M := M)).pc (.const 3 7)
      ((M.code r309stale).joinAt (tB0 (M := M)).pc) (tB1 (M := M)).lab
      (fun m => (((tB0 (M := M)).msg m).map Prod.fst).toList) (tookB (tB0 (M := M)) (tB1 (M := M)) (.const 3 7))
      (Instr.memWords (.const 3 7) (fun r => ((tB0 (M := M)).cap r).base) (tB0 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.const 3 7) (tB0 (M := M)) (tB1 (M := M))

/-- The shadow after the ask. -/
noncomputable def shB2 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearForEv x310 2 0
    ((Shadow.applyFaults x310 2 (shB1 (M := M))).step (tB1 (M := M)).pc (.ask 3)
      ((M.code r309stale).joinAt (tB1 (M := M)).pc) (tB2 (M := M)).lab
      (fun m => (((tB1 (M := M)).msg m).map Prod.fst).toList) (tookB (tB1 (M := M)) (tB2 (M := M)) (.ask 3))
      (Instr.memWords (.ask 3) (fun r => ((tB1 (M := M)).cap r).base) (tB1 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.ask 0 7) (.ask 3) (tB1 (M := M)) (tB2 (M := M))

/-- The shadow after the first take. -/
noncomputable def shB3 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 6 0
    ((Shadow.applyFaults x310 6 (shB2 (M := M))).step (tB2 (M := M)).pc (.take 9 3)
      ((M.code r309stale).joinAt (tB2 (M := M)).pc) (tB3 (M := M)).lab
      (fun m => (((tB2 (M := M)).msg m).map Prod.fst).toList) (tookB (tB2 (M := M)) (tB3 (M := M)) (.take 9 3))
      (Instr.memWords (.take 9 3) (fun r => ((tB2 (M := M)).cap r).base) (tB2 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.take 9 3) (tB2 (M := M)) (tB3 (M := M))

/-- The shadow after the payload read. -/
noncomputable def shB4 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 8 0
    ((Shadow.applyFaults x310 8 (shB3 (M := M))).step (tB3 (M := M)).pc (.msgPayload 4 9)
      ((M.code r309stale).joinAt (tB3 (M := M)).pc) (tB4 (M := M)).lab
      (fun m => (((tB3 (M := M)).msg m).map Prod.fst).toList) (tookB (tB3 (M := M)) (tB4 (M := M)) (.msgPayload 4 9))
      (Instr.memWords (.msgPayload 4 9) (fun r => ((tB3 (M := M)).cap r).base) (tB3 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.msgPayload 4 9) (tB3 (M := M)) (tB4 (M := M))

/-- The shadow after the second take: register `4` depends on event `5`, and
    question `7` has taken event `10`. -/
noncomputable def shB5 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 11 0
    ((Shadow.applyFaults x310 11 (shB4 (M := M))).step (tB4 (M := M)).pc (.take 9 3)
      ((M.code r309stale).joinAt (tB4 (M := M)).pc) (tB5 (M := M)).lab
      (fun m => (((tB4 (M := M)).msg m).map Prod.fst).toList) (tookB (tB4 (M := M)) (tB5 (M := M)) (.take 9 3))
      (Instr.memWords (.take 9 3) (fun r => ((tB4 (M := M)).cap r).base) (tB4 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.take 9 3) (tB4 (M := M)) (tB5 (M := M))

/-- The shadow after the store. -/
noncomputable def shB6 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearForEv x310 13 0
    ((Shadow.applyFaults x310 13 (shB5 (M := M))).step (tB5 (M := M)).pc (.store 0 5 4 .rlx 0 8 none)
      ((M.code r309stale).joinAt (tB5 (M := M)).pc) (tB6 (M := M)).lab
      (fun m => (((tB5 (M := M)).msg m).map Prod.fst).toList)
      (tookB (tB5 (M := M)) (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none))
      (Instr.memWords (.store 0 5 4 .rlx 0 8 none) (fun r => ((tB5 (M := M)).cap r).base) (tB5 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1)
      (.store 0 5 4 .rlx 0 8 none) (tB5 (M := M)) (tB6 (M := M))

theorem tB2_reg3' {M : CodeModel} : (tB2 (M := M)).reg 3 = 7 := by rfl

/-- The shadow components after the constant. -/
theorem shB1_facts {M : CodeModel} :
    (shB1 (M := M)).ans 4 = [] ∧ (shB1 (M := M)).ans 5 = [] ∧
    (shB1 (M := M)).capAns 0 = [] ∧ (shB1 (M := M)).ctl = [] ∧
    (shB1 (M := M)).taken 7 = none := by
  obtain ⟨hfans, hftaken, hfctl, hfcap⟩ := applyFaults310_proj 0 Shadow.empty
  simp only [shB1, ShadowVisits.clearFor, Shadow.step, Shadow.inAns, Instr.flow, Shadow.at,
    Shadow.ctlAns, Instr.memWords, Instr.memAddr, Option.toList_none,
    tookB, hfans, hftaken, hfctl, hfcap,
    show (Shadow.empty : Shadow Nat).ans = fun _ => [] from rfl,
    show (Shadow.empty : Shadow Nat).taken = fun _ => none from rfl,
    show (Shadow.empty : Shadow Nat).ctl = [] from rfl,
    show (Shadow.empty : Shadow Nat).capAns = fun _ => [] from rfl,
    List.flatMap_nil, List.map_nil, List.append_nil,
    List.nil_append, List.filter_nil, List.foldl_nil, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, ↓reduceIte, show ¬ ((4 : Nat) = 3) by omega,
    show ¬ ((5 : Nat) = 3) by omega]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow components after the ask. -/
theorem shB2_facts {M : CodeModel} :
    (shB2 (M := M)).ans 4 = [] ∧ (shB2 (M := M)).ans 5 = [] ∧
    (shB2 (M := M)).capAns 0 = [] ∧ (shB2 (M := M)).ctl = [] ∧
    (shB2 (M := M)).taken 7 = none := by
  obtain ⟨hfans, hftaken, hfctl, hfcap⟩ := applyFaults310_proj 2 (shB1 (M := M))
  obtain ⟨h4, h5, hcap, hctl, htaken⟩ := shB1_facts (M := M)
  simp only [shB2, ShadowVisits.clearForEv, Shadow.step, Shadow.inAns, Instr.flow, Shadow.at,
    Shadow.ctlAns, Instr.memWords, Instr.memAddr, Option.toList_none, tookB, hfans,
    hftaken, hfctl, hfcap, h4, h5, hcap, hctl, htaken, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, ↓reduceIte]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow components after the first take. -/
theorem shB3_facts {M : CodeModel} :
    (shB3 (M := M)).ans 4 = [] ∧ (shB3 (M := M)).ans 5 = [] ∧
    (shB3 (M := M)).capAns 0 = [] ∧ (shB3 (M := M)).ctl = [] ∧
    (shB3 (M := M)).taken 7 = some 5 := by
  obtain ⟨hfans, hftaken, hfctl, hfcap⟩ := applyFaults310_proj 6 (shB2 (M := M))
  obtain ⟨h4, h5, hcap, hctl, htaken⟩ := shB2_facts (M := M)
  have hmsg : ((tB3 (M := M)).msg 9) = some (5, ⟨7, 0, 1⟩) := by rfl
  simp only [shB3, ShadowVisits.clearFor, Shadow.step, Shadow.inAns, Instr.flow, Shadow.at,
    Shadow.ctlAns, Instr.memWords, Instr.memAddr, Option.toList_none, tookB, hfans,
    hftaken, hfctl, hfcap, h4, h5, hcap, hctl, htaken, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, tB2_reg3',
    hmsg, Option.map_some, ↓reduceIte]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow components after the payload read. -/
theorem shB4_facts {M : CodeModel} :
    (shB4 (M := M)).ans 4 = [5] ∧ (shB4 (M := M)).ans 5 = [] ∧
    (shB4 (M := M)).capAns 0 = [] ∧ (shB4 (M := M)).ctl = [] ∧
    (shB4 (M := M)).taken 7 = some 5 := by
  obtain ⟨hfans, hftaken, hfctl, hfcap⟩ := applyFaults310_proj 8 (shB3 (M := M))
  obtain ⟨h4, h5, hcap, hctl, htaken⟩ := shB3_facts (M := M)
  have hmsg : ((tB3 (M := M)).msg 9) = some (5, ⟨7, 0, 1⟩) := by rfl
  simp only [shB4, ShadowVisits.clearFor, Shadow.step, Shadow.inAns, Instr.flow, Shadow.at,
    Shadow.ctlAns, Instr.memWords, Instr.memAddr, Option.toList_none, tookB, hfans,
    hftaken, hfctl, hfcap, h4, h5, hcap, hctl, htaken, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, hmsg, Option.map_some,
    Option.toList_some, ↓reduceIte,
    show ¬ ((5 : Nat) = 4) by omega]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow components after the second take. -/
theorem shB5_facts {M : CodeModel} :
    (shB5 (M := M)).ans 4 = [5] ∧ (shB5 (M := M)).ans 5 = [] ∧
    (shB5 (M := M)).capAns 0 = [] ∧ (shB5 (M := M)).ctl = [] ∧
    (shB5 (M := M)).taken 7 = some 10 := by
  obtain ⟨hfans, hftaken, hfctl, hfcap⟩ := applyFaults310_proj 11 (shB4 (M := M))
  obtain ⟨h4, h5, hcap, hctl, htaken⟩ := shB4_facts (M := M)
  have hmsg : ((tB5 (M := M)).msg 9) = some (10, ⟨7, 0, 2⟩) := by rfl
  have hreg : (tB4 (M := M)).reg 3 = 7 := by rfl
  simp only [shB5, ShadowVisits.clearFor, Shadow.step, Shadow.inAns, Instr.flow, Shadow.at,
    Shadow.ctlAns, Instr.memWords, Instr.memAddr, Option.toList_none, tookB, hfans,
    hftaken, hfctl, hfcap, h4, h5, hcap, hctl, htaken, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, hmsg, hreg,
    Option.map_some, ↓reduceIte]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow visits of context `0` along the stale execution over B, ending
    at the store with shadow `shB5`. -/
theorem shadowVisits310 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    ShadowVisits x310 (M.code r309stale) hw 0 (tB0 (M := M)) Shadow.empty pairs310
      (tB5 (M := M)) (shB5 (M := M))
      [(13, accessEv310), (14, tickEv310), (15, touchEv310)] := by
  have hinstr0 : (M.code r309stale).instr (tB0 (M := M)).pc = some (.const 3 7) := by
    rw [tB0_pc hE]
    simp only [r309stale_code hE, ↓reduceIte]
  have hinstr1 : (M.code r309stale).instr (tB1 (M := M)).pc = some (.ask 3) := by
    rw [tB1_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((2 : Nat) = 1) by omega]
  have hinstr2 : (M.code r309stale).instr (tB2 (M := M)).pc = some (.take 9 3) := by
    rw [tB2_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((3 : Nat) = 1) by omega,
      show ¬ ((3 : Nat) = 2) by omega]
  have hinstr3 : (M.code r309stale).instr (tB3 (M := M)).pc = some (.msgPayload 4 9) := by
    rw [tB3_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((4 : Nat) = 1) by omega,
      show ¬ ((4 : Nat) = 2) by omega, show ¬ ((4 : Nat) = 3) by omega]
  have hinstr4 : (M.code r309stale).instr (tB4 (M := M)).pc = some (.take 9 3) := by
    rw [tB4_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((5 : Nat) = 1) by omega,
      show ¬ ((5 : Nat) = 2) by omega, show ¬ ((5 : Nat) = 3) by omega,
      show ¬ ((5 : Nat) = 4) by omega]
  have hinstr5 : (M.code r309stale).instr (tB5 (M := M)).pc =
      some (.store 0 5 4 .rlx 0 8 none) := by
    rw [tB5_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((6 : Nat) = 1) by omega,
      show ¬ ((6 : Nat) = 2) by omega, show ¬ ((6 : Nat) = 3) by omega,
      show ¬ ((6 : Nat) = 4) by omega, show ¬ ((6 : Nat) = 5) by omega]
  have hdom : ∀ i, x310.DomainAt 0 i 0 := domainAt310
  have hemitsAsk : Emits x310 hw (fun ins' => hw.dur ins' 0
        (((tB1 (M := M)).atJoin (M.code r309stale).joinAt).view ins')) 0 2
      ((tB1 (M := M)).atJoin (M.code r309stale).joinAt)
      (.ask 3) askEv310 ((tB1 (M := M)).atJoin (M.code r309stale).joinAt).next := by
    have h0 := Emits.ask (x := x310) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0
        (((tB1 (M := M)).atJoin (M.code r309stale).joinAt).view ins'))
      (c := 0) (i := 2) (q := 3)
      (t := (tB1 (M := M)).atJoin (M.code r309stale).joinAt)
    rw [show (((tB1 (M := M)).atJoin (M.code r309stale).joinAt).reg 3) = 7 from rfl] at h0
    exact h0
  have hemitsStore : Emits x310 hw (fun ins' => hw.dur ins' 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view ins')) 0 13
      ((tB5 (M := M)).atJoin (M.code r309stale).joinAt)
      (.store 0 5 4 .rlx 0 8 none) accessEv310 (tB6 (M := M)) := by
    have h0 := Emits.store (x := x310) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view ins'))
      (c := 0) (i := 13) (k := 0) (off := 5) (v := 4) (order := .rlx) (ty := 0) (width := 8)
      (auth := none) (ai := none) (t := (tB5 (M := M)).atJoin (M.code r309stale).joinAt) rfl
    rw [show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).cap 0) = ⟨0, 0, false⟩ from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).addr 0 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).reg 4) = 1 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 4) = 0 from tB5_lab4,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).capLab 0) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab) = 0 from rfl,
      show (hw.dur (.store 0 5 4 .rlx 0 8 none) 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view (.store 0 5 4 .rlx 0 8 none))) = 1
        from hdur _ _ _] at h0
    simp only [joinLabel, Nat.or_zero] at h0
    exact h0
  have hsilentTake1 : Silent x310 hw.hash 0 6 ((tB2 (M := M)).atJoin (M.code r309stale).joinAt)
      (.take 9 3) (tB3 (M := M)) := by
    refine Silent.take 9 3 5 ⟨7, 0, 1⟩ rfl rfl ?_ ?_ ?_
    · exact Hb.po ⟨by omega, recvAEv310, tickTEv310, rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨k, hk, -, -⟩
      exact (no310_crash hk).elim
    · intro j' msg' hev _ hhb _
      rcases recv310_cases hev with ⟨rfl, rfl⟩ | ⟨hj10, -⟩
      · exact Or.inl rfl
      · rw [hj10] at hhb
        have hlt := x310_hb_lt hhb
        omega
  have hsilentTake2 : Silent x310 hw.hash 0 11 ((tB4 (M := M)).atJoin (M.code r309stale).joinAt)
      (.take 9 3) (tB5 (M := M)) := by
    refine Silent.take 9 3 10 ⟨7, 0, 2⟩ rfl rfl ?_ ?_ ?_
    · exact Hb.po ⟨by omega, recvBEv310, tickTEv310, rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨k, hk, -, -⟩
      exact (no310_crash hk).elim
    · intro j' msg' hev _ hhb _
      rcases recv310_cases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Hb.po ⟨by omega, recvAEv310, recvBEv310, rfl, rfl, rfl, rfl, rfl⟩)
      · exact Or.inl rfl
  have v15 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB6 (M := M) with owed := some ⟨.store 0 5 4 .rlx 0 8 none,
          (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none),
          (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none),
          hw.timingCell 0, 0, true⟩ } (shB6 (M := M)) [(15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 15 (hw.timingCell 0)) (.store 0 5 4 .rlx 0 8 none)
          ((tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @ShadowVisits.touch x310 (M.code r309stale) hw 0 { tB6 (M := M) with owed := some ⟨.store 0 5 4 .rlx 0 8 none, (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none), (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none), hw.timingCell 0, 0, true⟩ } (tB6 (M := M)) (shB6 (M := M)) (shB6 (M := M)) ⟨.store 0 5 4 .rlx 0 8 none, (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none), (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none), hw.timingCell 0, 0, true⟩ 15 [] [] rfl rfl (ShadowVisits.here (Thread.done _))
  have v14 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB6 (M := M) with owed := some ⟨.store 0 5 4 .rlx 0 8 none,
          (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none),
          (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none),
          hw.timingCell 0, 0, false⟩ } (shB6 (M := M))
      [(14, tickEv310), (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] := by
    have htickEq : tickEv310 = .tick 0 (hw.dur (.store 0 5 4 .rlx 0 8 none) 0
        ((tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none))) false := by
      simp only [tickEv310, hdur]
    nth_rewrite 1 [htickEq]
    exact @ShadowVisits.tick x310 (M.code r309stale) hw 0 { tB6 (M := M) with owed := some ⟨.store 0 5 4 .rlx 0 8 none, (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none), (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none), hw.timingCell 0, 0, false⟩ } (tB6 (M := M)) (shB6 (M := M)) (shB6 (M := M)) ⟨.store 0 5 4 .rlx 0 8 none, (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none), (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none), hw.timingCell 0, 0, false⟩ 14 [(15, touchEv310)] [] rfl rfl (by rw [tcell 0]; exact x310_uarch0 14 (by omega)) v15
  have v13 : ShadowVisits x310 (M.code r309stale) hw 0 (tB5 (M := M)) (shB5 (M := M))
      [(13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] :=
    ShadowVisits.emit 0 0 tB5_owed hinstr5 hemitsStore (hdom 13) v14
  have v12 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB5 (M := M) with owed := some ⟨.take 9 3,
          (tB4 (M := M)).view (.take 9 3),
          (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, true⟩ } (shB5 (M := M))
      [(12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 12 (hw.timingCell 0)) (.take 9 3)
          ((tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @ShadowVisits.touch x310 (M.code r309stale) hw 0 { tB5 (M := M) with owed := some ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ } (tB6 (M := M)) (shB5 (M := M)) (shB6 (M := M)) ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ 12 [(13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl v13
  have v11 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB5 (M := M) with owed := some ⟨.take 9 3,
          (tB4 (M := M)).view (.take 9 3),
          (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, false⟩ } (shB5 (M := M))
      [(11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310),
        (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show tickTEv310 = .tick 0
        (hw.dur (.take 9 3) 0 ((tB4 (M := M)).view (.take 9 3))) true from by
      simp only [tickTEv310, hdur]]
    exact @ShadowVisits.tick x310 (M.code r309stale) hw 0 { tB5 (M := M) with owed := some ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ } (tB6 (M := M)) (shB5 (M := M)) (shB6 (M := M)) ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ 11 [(12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl (by rw [tcell 0]; exact x310_uarch0 11 (by omega)) v12
  have v10s : ShadowVisits x310 (M.code r309stale) hw 0 (tB4 (M := M)) (shB4 (M := M))
      [(11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310),
        (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] :=
    ShadowVisits.silent 0 0 tB4_owed hinstr4 hsilentTake2 (hdom 11) v11
  have v10 : ShadowVisits x310 (M.code r309stale) hw 0 (tB4 (M := M)) (shB4 (M := M))
      [(10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] :=
    ShadowVisits.answer v10s
  have v9 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB4 (M := M) with owed := some ⟨.msgPayload 4 9,
          (tB3 (M := M)).view (.msgPayload 4 9),
          (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9),
          hw.timingCell 0, 0, true⟩ } (shB4 (M := M))
      [(9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310),
        (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 9 (hw.timingCell 0)) (.msgPayload 4 9)
          ((tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @ShadowVisits.touch x310 (M.code r309stale) hw 0 { tB4 (M := M) with owed := some ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, true⟩ } (tB6 (M := M)) (shB4 (M := M)) (shB6 (M := M)) ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, true⟩ 9 [(10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl v10
  have v8 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB4 (M := M) with owed := some ⟨.msgPayload 4 9,
          (tB3 (M := M)).view (.msgPayload 4 9),
          (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9),
          hw.timingCell 0, 0, false⟩ } (shB4 (M := M))
      [(8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show tickEv310 = .tick 0
        (hw.dur (.msgPayload 4 9) 0 ((tB3 (M := M)).view (.msgPayload 4 9))) false from by
      simp only [tickEv310, hdur]]
    exact @ShadowVisits.tick x310 (M.code r309stale) hw 0 { tB4 (M := M) with owed := some ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, false⟩ } (tB6 (M := M)) (shB4 (M := M)) (shB6 (M := M)) ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, false⟩ 8 [(9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl (by rw [tcell 0]; exact x310_uarch0 8 (by omega)) v9
  have v7s : ShadowVisits x310 (M.code r309stale) hw 0 (tB3 (M := M)) (shB3 (M := M))
      [(8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] :=
    ShadowVisits.silent 0 0 tB3_owed hinstr3 (Silent.msgPayload 4 9) (hdom 8) v8
  have v7 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB3 (M := M) with owed := some ⟨.take 9 3,
          (tB2 (M := M)).view (.take 9 3),
          (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, true⟩ } (shB3 (M := M))
      [(7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310),
        (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310),
        (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 7 (hw.timingCell 0)) (.take 9 3)
          ((tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @ShadowVisits.touch x310 (M.code r309stale) hw 0 { tB3 (M := M) with owed := some ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ } (tB6 (M := M)) (shB3 (M := M)) (shB6 (M := M)) ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ 7 [(8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl v7s
  have v6 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB3 (M := M) with owed := some ⟨.take 9 3,
          (tB2 (M := M)).view (.take 9 3),
          (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, false⟩ } (shB3 (M := M))
      [(6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310),
        (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show tickTEv310 = .tick 0
        (hw.dur (.take 9 3) 0 ((tB2 (M := M)).view (.take 9 3))) true from by
      simp only [tickTEv310, hdur]]
    exact @ShadowVisits.tick x310 (M.code r309stale) hw 0 { tB3 (M := M) with owed := some ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ } (tB6 (M := M)) (shB3 (M := M)) (shB6 (M := M)) ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ 6 [(7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl (by rw [tcell 0]; exact x310_uarch0 6 (by omega)) v7
  have v5s : ShadowVisits x310 (M.code r309stale) hw 0 (tB2 (M := M)) (shB2 (M := M))
      [(6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310),
        (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] :=
    ShadowVisits.silent 0 0 tB2_owed hinstr2 hsilentTake1 (hdom 6) v6
  have v5 : ShadowVisits x310 (M.code r309stale) hw 0 (tB2 (M := M)) (shB2 (M := M))
      [(5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310),
        (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310),
        (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] :=
    ShadowVisits.answer v5s
  have v4 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB2 (M := M) with owed := some ⟨.ask 3,
          (tB1 (M := M)).view (.ask 3),
          (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3),
          hw.timingCell 0, 0, true⟩ } (shB2 (M := M))
      [(4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310),
        (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 4 (hw.timingCell 0)) (.ask 3)
          ((tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @ShadowVisits.touch x310 (M.code r309stale) hw 0 { tB2 (M := M) with owed := some ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, true⟩ } (tB6 (M := M)) (shB2 (M := M)) (shB6 (M := M)) ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, true⟩ 4 [(5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl v5
  have v3 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB2 (M := M) with owed := some ⟨.ask 3,
          (tB1 (M := M)).view (.ask 3),
          (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3),
          hw.timingCell 0, 0, false⟩ } (shB2 (M := M))
      [(3, tickEv310), (4, touchEv310), (5, recvAEv310), (6, tickTEv310),
        (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310),
        (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310),
        (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show tickEv310 = .tick 0
        (hw.dur (.ask 3) 0 ((tB1 (M := M)).view (.ask 3))) false from by
      simp only [tickEv310, hdur]]
    exact @ShadowVisits.tick x310 (M.code r309stale) hw 0 { tB2 (M := M) with owed := some ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, false⟩ } (tB6 (M := M)) (shB2 (M := M)) (shB6 (M := M)) ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, false⟩ 3 [(4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl (by rw [tcell 0]; exact x310_uarch0 3 (by omega)) v4
  have v2 : ShadowVisits x310 (M.code r309stale) hw 0 (tB1 (M := M)) (shB1 (M := M))
      [(2, askEv310), (3, tickEv310), (4, touchEv310), (5, recvAEv310),
        (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310),
        (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) [] :=
    ShadowVisits.emit 0 0 tB1_owed hinstr1 hemitsAsk (hdom 2) v3
  have v1 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB1 (M := M) with owed := some ⟨.const 3 7,
          (tB0 (M := M)).view (.const 3 7),
          (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7),
          hw.timingCell 0, 0, true⟩ } (shB1 (M := M))
      [(1, touchEv310), (2, askEv310), (3, tickEv310), (4, touchEv310),
        (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310),
        (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310),
        (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 1 (hw.timingCell 0)) (.const 3 7)
          ((tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @ShadowVisits.touch x310 (M.code r309stale) hw 0 { tB1 (M := M) with owed := some ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, true⟩ } (tB6 (M := M)) (shB1 (M := M)) (shB6 (M := M)) ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, true⟩ 1 [(2, askEv310), (3, tickEv310), (4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl v2
  have v0 : ShadowVisits x310 (M.code r309stale) hw 0
      { tB1 (M := M) with owed := some ⟨.const 3 7,
          (tB0 (M := M)).view (.const 3 7),
          (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7),
          hw.timingCell 0, 0, false⟩ } (shB1 (M := M))
      [(0, tickEv310), (1, touchEv310), (2, askEv310), (3, tickEv310),
        (4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310),
        (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) [] := by
    nth_rewrite 1 [show tickEv310 = .tick 0
        (hw.dur (.const 3 7) 0 ((tB0 (M := M)).view (.const 3 7))) false from by
      simp only [tickEv310, hdur]]
    exact @ShadowVisits.tick x310 (M.code r309stale) hw 0 { tB1 (M := M) with owed := some ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, false⟩ } (tB6 (M := M)) (shB1 (M := M)) (shB6 (M := M)) ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, false⟩ 0 [(1, touchEv310), (2, askEv310), (3, tickEv310), (4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] [] rfl rfl (by rw [tcell 0]; exact x310_uarch0 0 (by omega)) v1
  show ShadowVisits x310 (M.code r309stale) hw 0 (tB0 (M := M)) Shadow.empty
      [(0, tickEv310), (1, touchEv310), (2, askEv310), (3, tickEv310), (4, touchEv310),
        (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310),
        (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] (tB6 (M := M)) (shB6 (M := M)) []
  refine ShadowVisits.silent 0 0 tB0_owed hinstr0 (Silent.const 3 7) (hdom 0) ?_
  show ShadowVisits x310 (M.code r309stale) hw 0
      { tB1 (M := M) with owed := some ⟨.const 3 7,
          (tB0 (M := M)).view (.const 3 7),
          (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7),
          hw.timingCell 0, 0, false⟩ } (shB1 (M := M))
      [(0, tickEv310), (1, touchEv310), (2, askEv310), (3, tickEv310),
        (4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310),
        (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)]
      (tB6 (M := M)) (shB6 (M := M)) []
  exact v0

/-- NV:310: a refused well-formed text breaking current answers over B. -/
theorem k3m1_nv310 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r309stale = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ¬ AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p).outside := by
  obtain ⟨h0, hplat, -, -, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hdur : ∀ ins w v, h0.dur ins w v = 1 := fun ins w v => by simp only [hdurEq]
  have htouch : ∀ w ins t, h0.touch w ins t = 0 := fun w ins t => by simp only [htouchEq]
  have htcell : ∀ d, h0.timingCell d = 0 := fun d => by simp only [htcellEq]
  have hrows : M.rowsHold r309stale h0 := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r309stale_rowsOf hE] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 List.mem_cons_self
    · rw [r309stale_os (M := M)]
      exact hblindH
  have hx310 : M.execsB r309stale h0 x310 := by
    refine ⟨⟨x310_wellFormed, ?_, runtime310,
      fun i l v hi => (no310_fault hi).elim,
      fun i hi => (no310_crash hi).elim,
      fun _ => mca310 (fun c => r309stale_outside c),
      fun i cell w hi => (no310_noise hi).elim,
      fun i l hi => (no310_writeBack hi).elim, ?_, rfl⟩,
      r309stale_durable_none.symm, ?_, ?_,
      fun i l v hi => (no310_fault hi).elim,
      fun i c b s g o l kk p du ly hi => (no310_alloc hi).elim⟩
    · funext c
      exact (r309stale_domains (M := M) c).symm
    · intro c
      by_cases hc : c = 0
      · subst hc
        refine ⟨pairs310, eventsOf310_zero, fun _ => ⟨?_, fun hne => (hne rfl).elim,
          fun j c₀ hs hj => (no310_preempt hj).elim,
          fun j c₀ hs hj => (no310_preempt hj).elim⟩,
          fun ht => absurd ht (by rw [r309stale_outside (M := M) 0]; exact Bool.false_ne_true)⟩
        exact thread310 hE hdur htouch htcell
      · refine ⟨[], eventsOf310_ne hc, fun _ => ⟨Thread.done _,
          fun _ p hp => absurd hp List.not_mem_nil,
          fun j c₀ hs hj => (no310_preempt hj).elim,
          fun j c₀ hs hj => (no310_preempt hj).elim⟩,
          fun ht => absurd ht (by rw [r309stale_outside (M := M) c]; exact Bool.false_ne_true)⟩
    · intro i c m hi
      have hlab : labelOfText r309stale 7 = 0 := r309stale_qlabel (M := M)
      have hc16 := evs310_cases hi
      rcases hc16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [askEv310, reduceCtorEq] at h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [recvAEv310, Ev.recv.injEq, Message.mk.injEq] at h
        obtain ⟨-, hqid, hlab2, hpay⟩ := h
        constructor
        · rw [← hlab2, ← hqid]; exact hlab.symm
        · rw [← hpay]; omega
      · simp only [tickTEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [recvBEv310, Ev.recv.injEq, Message.mk.injEq] at h
        obtain ⟨-, hqid, hlab2, hpay⟩ := h
        constructor
        · rw [← hlab2, ← hqid]; exact hlab.symm
        · rw [← hpay]; omega
      · simp only [tickTEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [accessEv310, reduceCtorEq] at h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
    · intro i hh e a d hi ho
      obtain ⟨-, -, -, -, hctx, -⟩ := access310_cases hi
      rw [hctx, r309stale_outside (M := M) 0] at ho
      cases ho
  refine ⟨r309stale, h0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r309stale_wellFormed, hrows, ?_⟩
  intro hcur
  have hinstr5 : (M.code r309stale).instr (tB5 (M := M)).pc =
      some (.store 0 5 4 .rlx 0 8 none) := by
    rw [tB5_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((6 : Nat) = 1) by omega,
      show ¬ ((6 : Nat) = 2) by omega, show ¬ ((6 : Nat) = 3) by omega,
      show ¬ ((6 : Nat) = 4) by omega, show ¬ ((6 : Nat) = 5) by omega]
  have hemitsStore : Emits x310 h0 (fun ins' => h0.dur ins' 0
        ((tB5 (M := M)).view ins')) 0 13
      (tB5 (M := M))
      (.store 0 5 4 .rlx 0 8 none) accessEv310 (tB6 (M := M)) := by
    have h0e := Emits.store (x := x310) (hw := h0)
      (dur := fun ins' => h0.dur ins' 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view ins'))
      (c := 0) (i := 13) (k := 0) (off := 5) (v := 4) (order := .rlx) (ty := 0) (width := 8)
      (auth := none) (ai := none) (t := (tB5 (M := M)).atJoin (M.code r309stale).joinAt) rfl
    rw [show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).cap 0) = ⟨0, 0, false⟩ from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).addr 0 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).reg 4) = 1 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 4) = 0 from tB5_lab4,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).capLab 0) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab) = 0 from rfl,
      show (h0.dur (.store 0 5 4 .rlx 0 8 none) 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view (.store 0 5 4 .rlx 0 8 none))) = 1
        from hdur _ _ _] at h0e
    simp only [joinLabel, Nat.or_zero] at h0e
    exact h0e
  have hdeps : (((shB5 (M := M)).at (tB5 (M := M)).pc).deps (.store 0 5 4 .rlx 0 8 none)
      (fun m => (((tB5 (M := M)).msg m).map Prod.fst).toList)) = [5] := by
    obtain ⟨h4, h5, hcap, hctl, -⟩ := shB5_facts (M := M)
    simp only [Shadow.deps, Instr.effect, Shadow.inAns, Instr.flow, Shadow.at,
      Shadow.ctlAns, h4, h5, hcap, hctl, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, if_true]
  have hres := hcur.1 x310 hx310 0 pairs310 (tB5 (M := M)) (shB5 (M := M)) 13
    accessEv310 [(14, tickEv310), (15, touchEv310)] (.store 0 5 4 .rlx 0 8 none) 0
    (tB6 (M := M)) (r309stale_outside (M := M) 0) eventsOf310_zero
    (shadowVisits310 hE hdur htouch htcell) tB5_owed hinstr5 hemitsStore 5
    (by rw [hdeps]; exact List.mem_cons_self)
  rcases hres with h | ⟨c', msg, hev, htaken⟩
  · have hsize : x310.size = 16 := rfl
    omega
  · rw [show x310.event 5 = some recvAEv310 from rfl] at hev
    simp only [recvAEv310, Ev.recv.injEq, Option.some.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨-, -, -, -, htaken10⟩ := shB5_facts (M := M)
    have htaken' : ((shB5 (M := M)).taken 7) = some 5 := htaken
    rw [htaken10] at htaken'
    cases htaken'

end Gabbro.Core.Goal.M1.RefNamed
