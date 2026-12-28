module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.Free
public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.OnB
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Trusted.Proofs.AB.Several.Goal
public import Core.Trusted.Proofs.AB.Several.Shared

/-!
  A refused text that keeps every guarantee of B from the start of the program and loses one from a free start
  (`open_freeB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB Twin

/-- **From the start of the program the refused text keeps on B what the accepted one keeps.** -/
theorem twin_guaranteesB {h : Hw} (hr : stage.rowsHold Prog.twin.text h) (H : Twin.Calm h) {x : Axiomatic.Execution}
    (hx : stage.execsB twinP h x) : stage.BGuarantees twinP h x := by
  obtain ⟨F, LP⟩ := lines_of twin_idlesP
  obtain ⟨G, LQ⟩ := lines_of twin_idlesQ
  obtain ⟨-, h2, h3, -, -, h4⟩ := twin_start
  have h5 : stage.execsB Prog.twin.text h x := by
    obtain ⟨h5, h6⟩ := hx
    rw [twin_decl, h2] at h5
    refine ⟨exec_alike H LP LQ h5, ?_⟩
    rw [twin_decl, h2, h3, show labelOfText twinP = labelOfText Prog.twin.text from funext h4] at h6
    exact h6
  have h6 := goal_B stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) _ h Prog.twin_ok.accepts hr H.cpu x h5
    fun k pt h => by rw [twin_healthy] at h; cases h
  unfold CodeModel.BGuarantees CodeModel.BGuaranteesOf at h6 ⊢
  rw [h3, twin_decl, show deviceCtx twinP = deviceCtx Prog.twin.text from funext twin_devices]
  exact h6

/-- Events that touch no memory and tell nobody anything. -/
def bareEv : Axiomatic.Ev → Bool
  | .tick .. | .touch .. | .clause .. => true
  | _ => false

/-- A run whose steps are bare, from a free start without durable memory, is an execution of B. -/
theorem bare_execution {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {ctl : Ctx → Ctl}
    {es : List (Option CEv)} {u : CSys} (hc : AdmissibleCtl code ctl) (hd : hw.dmaCoherent = true)
    (h1 : ReachesBy (CStep code decl hw) ⟨State.empty dom none, ctl, fun _ => 0, []⟩ es u)
    (h2 : KeepsAll decl (State.empty dom none) (emitted CEv.emit es)) (h3 : (emitted CEv.emit es).all bare = true) :
    ∃ x, Axiomatic.ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom (fun c => entryCtl (ctl c))
        (fun _ => 0) (fun _ => 0) x ∧ x.durRegion = none ∧ (∀ i e, x.event i = some e → bareEv e = true) ∧
      ∀ s, s ∈ emitted CEv.emit es → ∀ c b, s = .clause c b → ∃ i, x.event i = some (.clause c b) := by
  have h4 : ∀ i e, (readX dom none (fun _ => 0) (emitted CEv.emit es)).event i = some e → bareEv e = true :=
      fun i e he =>
    Axiomatic.readRun_all (P := fun e => bareEv e = true) _ _ _ (fun _ h => absurd h List.not_mem_nil)
        (fun st hs s evs => by
      have h5 := List.all_eq_true.mp h3 st hs
      cases st <;> first | rfl | cases h5) e (List.mem_of_getElem? he)
  refine ⟨_, readX_executionOfFrom (fun c r => ((hc c).2.1 r).2.2.2.2.2.2.1) (fun c => .inl (entryCtl_ok (hc c)))
    (fun c => entryCtl_rel (hc c) _ 0) h1 h2.keeps hd (fun _ _ _ _ _ _ h => by cases h4 _ _ h)
    (fun _ _ _ _ _ h => by cases h4 _ _ h), rfl, h4, fun s hs c b h => ?_⟩
  subst h
  exact List.mem_iff_getElem?.mp (Axiomatic.readRun_mem (fun _ _ => rfl) _ _ _ (.inl hs))

/-- **Guarantees from the start of the program are not those from every start, on B.** -/
theorem open_freeB : ∃ p h t0 img ua0, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ h.crashes = false ∧ Axiomatic.AdmissibleTCtl (stage.code p) t0 ∧
    (∀ x, stage.execsB p h x → stage.BGuarantees p h x) ∧
    ∃ x, stage.execsBFrom p h t0 img ua0 x ∧ ¬ stage.BGuaranteesOf p ((stage.decl p).recoverFrom img) h x := by
  obtain ⟨h, h1, h2, H, h3, h4⟩ := twin_hw
  obtain ⟨es, u, a1, a2, a3, a4⟩ := twin_fails H
  have hs : stage.start twinP = State.empty (stage.initDom twinP) none := by
    unfold CodeModel.start
    rw [twin_undeviced.2.1]
  rw [hs] at a1 a2
  have ht : Axiomatic.AdmissibleTCtl (stage.code twinP) fun c => entryCtl (twinCtl (stage.code twinP) c) := fun c =>
    entryCtl_ok (twinCtl_ok _ c)
  obtain ⟨x, b1, b2, b3, b4⟩ := bare_execution (twinCtl_ok _) h4 a1 a2 a3
  obtain ⟨i, b5⟩ := b4 _ a4 _ _ rfl
  refine ⟨twinP, h, _, _, _, twin_pin.no, twin_pin.well, h1, h3, H.cpu, H.crashes, ht,
    fun x hx => twin_guaranteesB h2 H hx, x, ⟨b1, b2.trans twin_undeviced.2.1.symm, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun h6 => Bool.noConfusion (h6.2.2.2.1 i _ _ b5)⟩
  · exact fun _ _ _ h => by cases b3 _ _ h
  · exact fun _ _ _ _ h => by cases b3 _ _ h
  · exact fun _ _ _ _ _ h => by cases b3 _ _ h
  · exact fun _ _ _ h => by cases b3 _ _ h
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases b3 _ _ h
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases b3 _ _ h
  · exact fun _ _ _ _ _ _ h => by cases b3 _ _ h
  · exact fun _ _ _ _ _ h => by cases b3 _ _ h

end Gabbro.Core.Lang.M0a
