module

public import Core.Trusted.Proofs.K3.M1.RefAB3.ListsB1
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- The events of context `0` in the spawn execution are its three events. -/
theorem eventsOfSpawn6_zero :
    xSpawn6.EventsOf 0 [(0, spawnEv6), (1, tickEvN), (2, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSpawn6[a]? = some ea →
      evsSpawn6[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSpawn6 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    have hc := evsSpawn6_cases hi
    rcases hc with rfl | rfl | rfl <;> interval_cases i <;>
      first
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | (rw [show xSpawn6.event 0 = some spawnEv6 from rfl] at hi; cases hi)
        | (rw [show xSpawn6.event 1 = some tickEvN from rfl] at hi; cases hi)
        | (rw [show xSpawn6.event 2 = some touchEvN from rfl] at hi; cases hi)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- A positive context has no events in a list whose events all lie in
    context `0` and none of which is a crash. -/
theorem eventsOf_empty_of_ctx0 {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} (hc : c ≠ 0)
    (hctx0 : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e.ctx = 0)
    (hnoCrash : ∀ (i : Nat), evs[i]? ≠ some (.crash : Ev)) :
    (Execution.ofList evs dom dur).EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  rcases hdisj with ⟨hctx, -⟩ | hcr
  · exact absurd (hctx.symm.trans (hctx0 i e hi)) hc
  · exact (hnoCrash i (hcr ▸ hi)).elim

/-- The thread of context `0` for the spawn of `r6`: the spawn, its tick and
    its touch. -/
theorem threadSpawn6 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xSpawn6 (M.code r6) hw 0 (TCtl.init (M.code r6) 0)
      [(0, spawnEv6), (1, tickEvN), (2, touchEvN)] := by
  have hcode : M.code r6 = elaborateText r6 :=
    code_eq_elaborate hE (devices_printNil r6_textOk r6_ne)
  have hpc : (TCtl.init (M.code r6) 0).pc = 0 := by
    show (M.code r6).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r6_textOk r6_ne 0 (by rfl)
  have hinstr : (M.code r6).instr (TCtl.init (M.code r6) 0).pc = some (.spawn 0 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r6_textOk r6_ne (i := 0)
      (s := .spawn (.num 0) 0) (by simp only [r6S, List.getElem?_cons_zero])
    simpa only [r6, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hemits : Emits xSpawn6 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt)
      (.spawn 0 0) spawnEv6
      (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next) :=
    Emits.spawn 0 0
  have hrest : Thread xSpawn6 (M.code r6) hw 0
      { ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next with
        owed := some ⟨.spawn 0 0,
          (TCtl.init (M.code r6) 0).view (.spawn 0 0),
          (TCtl.init (M.code r6) 0).touchOf
            (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
            (.spawn 0 0), hw.timingCell 0, 0, false⟩ }
      [(1, tickEvN), (2, touchEvN)] := by
    have hu : xSpawn6.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xSpawn6 (M.code r6) hw 0
        { ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next with
          owed := some ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, true⟩ }
        [(2, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xSpawn6.uarchAt 2 (hw.timingCell 0)) (.spawn 0 0)
            ((TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xSpawn6 (M.code r6) hw 0 _ ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, true⟩
        2 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.spawn 0 0) 0
        ((TCtl.init (M.code r6) 0).view (.spawn 0 0))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xSpawn6 (M.code r6) hw 0 _ ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, false⟩
        1 [(2, touchEvN)] rfl rfl hu htick
  exact Thread.emit 0 0 rfl hinstr hemits domainAtSpawn6_zero hrest

end Gabbro.Core.Goal.M1.RefAB3
