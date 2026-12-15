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

end Gabbro.Core.Goal.M1.RefNamed
