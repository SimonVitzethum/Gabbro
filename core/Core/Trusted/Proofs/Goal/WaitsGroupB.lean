module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremMain
public import Core.Trusted.Proofs.Goal.WaitsGroupNil
public import Core.Trusted.Proofs.Platform.Hardware
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.Goal.WaitsGroupA

/-!
  The premise bundles of the three group-extension conjuncts (`WaitsGroupWitnessA/B/S` in
  `Goal.LegsS`) hold jointly: two accepted, bidirectionally linked programs whose contexts both
  stand at a `take` of the fed question and wait on each other. On A the system waits with no
  step; in B both executions are empty (read off the empty A run, which keeps every guarantee);
  on S both traces are empty and the first thread stands at a `syscall` (the generic input
  call) of the fed channel. The hardware `h` and `hw` are the ones of `rowsHold_erfuellbar`
  and `hwOkS_erfuellbar` (rows 3 and 7, page 4096), for the two session texts below.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Satisfiable: a waiting group in B — the empty executions of the two programs (ExecutionOf by
    the reading of the empty A run), crash-free, both contexts waiting at the fed `take`. -/
theorem waitsGroupWitnessB_erfuellbar : ∃ M : CodeModel, M.WaitsGroupWitnessB := by
  obtain ⟨h, _, hkey, hfaults, hcpufaults, -, -, hcoh, -⟩ := waitModel_witness_hw
  have hexecB : ∀ k, k < 2 → waitModel.execsB ([waitTextA, waitTextB].getD k "")
      h (Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))) := by
    intro k hk
    have hempty : ∀ i, (Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))).event i = none :=
      fun i => List.getElem?_nil
    have hconf : Confined (Execution.ofList []
        (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))) := by
      intro i c d hh a shp hi
      rw [hempty i] at hi
      cases hi
    have hsh : SharesConfined (Execution.ofList []
        (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))) := by
      intro i c d hh shp hi
      rw [hempty i] at hi
      cases hi
    refine ⟨?_, rfl, fun i c m hi => (ofList_nil_event_false hi).elim,
      fun _ i c m hi _ => (ofList_nil_event_false hi).elim,
      fun i hh e a d hi => (ofList_nil_event_false hi).elim,
      fun i l v hi => (ofList_nil_event_false hi).elim,
      fun i c base size gen owner label kind purpose dur ly shp hi =>
        (ofList_nil_event_false hi).elim,
      fun i c base size gen owner label kind purpose dur ly shp content hi =>
        (ofList_nil_event_false hi).elim,
      fun i c d h' a shp hi => (ofList_nil_event_false hi).elim,
      fun i c d h' shp hi => (ofList_nil_event_false hi).elim⟩
    exact AB.readX_executionOf (dR := durableOfText ([waitTextA, waitTextB].getD k ""))
      (dom := waitModel.initDom ([waitTextA, waitTextB].getD k ""))
      (code := waitModel.code ([waitTextA, waitTextB].getD k ""))
      (decl := waitModel.decl ([waitTextA, waitTextB].getD k "")) (hw := h)
      (u := waitModel.init ([waitTextA, waitTextB].getD k "")) (ReachesBy.refl _)
      (AB.keeps_of_guarantees (runGuarantees_nil _ _ _)) hcoh hconf hsh
  refine ⟨waitModel, [waitTextA, waitTextB], fun _ => h, [⟨0, 1, 0, 0, 0, 0, 0, 0⟩],
    fun k => Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
      (durableOfText ([waitTextA, waitTextB].getD k "")), fun _ _ _ => false, [(0, 0), (1, 0)],
    ?_, ⟨fun k => k, fun l hl => ?_⟩, ?_, ?_, ?_, waitsGroup_dual, ?_, ?_, ?_, ?_⟩
  · intro hh
    cases hh
  · rw [List.mem_singleton] at hl
    subst hl
    show (0 : Nat) < 1
    omega
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact (hkey waitTextA (Or.inl rfl)).1
    · exact (hkey waitTextB (Or.inr rfl)).1
  · intro k _
    exact ⟨hfaults, hcpufaults⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun k i => i, ?_, ?_⟩
    · intro k hk
      exact hexecB k hk
    · intro k i j hj
      exact (Bool.false_ne_true hj).elim
    · intro k i i' j' hj
      exact (Bool.false_ne_true hj).elim
    · intro k k' i i' j j' hj
      exact (Bool.false_ne_true hj).elim
    · intro j idx c m _ hj
      exact (ofList_nil_event_false hj).elim
    · intro k i j _ _ hj
      have hj0 : j < 0 := hj
      omega
    · intro k i j x hj _
      exact (Bool.false_ne_true hj).elim
  · intro k i _
    have hn : (Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))).event i = none :=
      List.getElem?_nil
    constructor <;> intro hkcr <;> rw [hn] at hkcr <;> cases hkcr
  · intro hh
    cases hh
  · intro p hp
    have hempty : ∀ i, (Execution.ofList []
        (waitModel.initDom ([waitTextA, waitTextB].getD p.1 ""))
        (durableOfText ([waitTextA, waitTextB].getD p.1 ""))).event i = none :=
      fun i => List.getElem?_nil
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, (1, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      · show (0 : Nat) < 2
        omega
      refine ⟨[], TCtl.init _ 0, TCtl.init _ 0, 0, 0, Or.inl rfl, ?_, ⟨?_, ?_, ?_⟩,
        Or.inr rfl, Visits.here (Thread.done _), rfl, rfl, ?_,
        Or.inr fun j msg hj => (ofList_nil_event_false hj).elim⟩
      · intro i _ hi
        rcases hi with hh | ⟨c₀, hs, shp, hh⟩ <;> rw [hempty i] at hh <;> cases hh
      · intro i e hi _
        rw [hempty i] at hi
        cases hi
      · intro q hq
        cases hq
      · exact List.Pairwise.nil
      · refine ⟨⟨0, 0, 0, 0⟩, by
          show (⟨0, 0, 0, 0⟩ : Wire) ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1
          have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
          rw [ho]
          exact List.mem_singleton_self _, rfl, rfl, rfl⟩
    · refine ⟨?_, (0, 0), by
        show (0, 0) ∈ [(0, 0), (1, 0)]
        exact List.mem_cons_self, ?_⟩
      · show (1 : Nat) < 2
        omega
      refine ⟨[], TCtl.init _ 0, TCtl.init _ 0, 0, 0, Or.inl rfl, ?_, ⟨?_, ?_, ?_⟩,
        Or.inr rfl, Visits.here (Thread.done _), rfl, rfl, ?_,
        Or.inr fun j msg hj => (ofList_nil_event_false hj).elim⟩
      · intro i _ hi
        rcases hi with hh | ⟨c₀, hs, shp, hh⟩ <;> rw [hempty i] at hh <;> cases hh
      · intro i e hi _
        rw [hempty i] at hi
        cases hi
      · intro q hq
        cases hq
      · exact List.Pairwise.nil
      · refine ⟨⟨0, 1, 0, 0⟩, by
          show (⟨0, 1, 0, 0⟩ : Wire) ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0
          have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
          rw [ho]
          exact List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- Satisfiable: a waiting group on S — accepted linked programs (dual links, caller below),
    empty crash-free system traces, both first threads at the blocking input call of the fed
    channel with every peer send (none) delivered. -/
theorem waitsGroupWitnessS_erfuellbar : ∃ M : CodeModel, M.WaitsGroupWitnessS := by
  obtain ⟨h, hw, hkey, -, -, hwfaults, hwcpufaults, -⟩ := waitModel_witness_hw
  have hos : ∀ p, p = waitTextA ∨ p = waitTextB →
      S.OsOk (waitModel.scontract p) S.genericOs := by
    intro p hp
    have hg := S.osOk_genericOs.1
    rcases hp with rfl | rfl <;>
      exact ⟨hg.total, hg.answerWord, hg.inputsFree, hg.readsOnly, hg.stores, hg.spawns,
        hg.exits, hg.stops, hg.spawnAnswers, hg.spawnFails, hg.stopAnswer, hg.mapsFixed,
        fun x => rfl, hg.blindAnswers, hg.blindSpawns, hg.revokeAnswer, hg.keepsRegs, hg.keepsFlags,
        hg.mapsAgree, hg.fixedAgree, hg.blocksAgree, hg.disjointMaps,
        fun h => (Bool.false_ne_true (show (false = true) from h)).elim,
        fun h => (Bool.false_ne_true (show (false = true) from h)).elim,
        fun h => (Bool.false_ne_true (show (false = true) from h)).elim, hg.blindPayload,
        hg.faultAnswer, rfl, hg.fillFault, hg.looksAgree, hg.unmapsAgree, rfl, hg.awaitsAgree,
        fun h => (Bool.false_ne_true (show (false = true) from h)).elim⟩
  have hcode : ∀ p a, (waitModel.simage p).code a =
      (if a = 0 then some S.SInstr.syscall else none) := by
    intro p a
    cases a with
    | zero => rfl
    | succ a => rfl
  have hwaits : ∀ k k' : Nat, (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) →
      S.WaitsOnS (fun k => waitModel.simage ([waitTextA, waitTextB].getD k ""))
        (fun _ => S.genericOs) (fun _ => hw) [⟨0, 0, 1, 0, 0, 0⟩] (fun _ => []) (fun _ _ => none)
        k k' 0 := by
    intro k k' hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags, 0,
        ⟨S.SState.start S.genericOs, S.SRun.nil _, rfl⟩, rfl, ?_, ?_, ?_⟩
      · show (waitModel.simage waitTextA).code 0 = some S.SInstr.syscall
        rw [hcode]
        rfl
      · show ((waitModel.simage waitTextA).io.input 0 [0, 0, 0, 0, 0, 0]) = some 0
        rfl
      · refine ⟨⟨0, 0, 1, 0, 0, 0⟩, List.mem_singleton_self _, ⟨0, 0, 1, 0⟩, by
          show (⟨0, 0, 1, 0⟩ : Nat × Nat × Nat × Nat) ∈
            [(0, 0, 1, 0), (1, 0, 0, 0)]
          exact List.mem_cons_self, rfl, rfl, rfl, fun i v hs =>
          absurd hs (waitsGroup_noSendsOn _ i 0 v)⟩
    · refine ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags, 0,
        ⟨S.SState.start S.genericOs, S.SRun.nil _, rfl⟩, rfl, ?_, ?_, ?_⟩
      · show (waitModel.simage waitTextB).code 0 = some S.SInstr.syscall
        rw [hcode]
        rfl
      · show ((waitModel.simage waitTextB).io.input 0 [0, 0, 0, 0, 0, 0]) = some 0
        rfl
      · refine ⟨⟨0, 0, 1, 0, 0, 0⟩, List.mem_singleton_self _, ⟨1, 0, 0, 0⟩, by
          show (⟨1, 0, 0, 0⟩ : Nat × Nat × Nat × Nat) ∈
            [(0, 0, 1, 0), (1, 0, 0, 0)]
          exact List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, rfl, rfl,
          fun i v hs => absurd hs (waitsGroup_noSendsOn _ i 0 v)⟩
  refine ⟨waitModel, [waitTextA, waitTextB], fun _ => S.genericOs, fun _ => hw,
    [⟨0, 0, 1, 0, 0, 0⟩], fun _ => [], fun _ _ => none, [(0, 0), (1, 0)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨(hkey waitTextA (Or.inl rfl)).2, hos waitTextA (Or.inl rfl)⟩
    · exact ⟨(hkey waitTextB (Or.inr rfl)).2, hos waitTextB (Or.inr rfl)⟩
  · intro k _
    exact ⟨hwfaults, hwcpufaults⟩
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    exact ⟨0, 0, false, [(0, false, 0, 1)], rfl, rfl, rfl, rfl⟩
  · refine ⟨fun k _ => ⟨⟨S.SState.start S.genericOs, S.SRun.nil _⟩, ?_, ?_⟩,
      fun k _ => ⟨rfl, fun i => rfl⟩, fun l _ e _ => ?_,
      ⟨fun k i => i, fun k i j _ _ hj => (Nat.not_lt_zero j hj).elim, ?_⟩⟩
    · intro i s party a v hi
      simp only [List.getElem?_nil] at hi
      cases hi
    · intro i s party a hi
      simp only [List.getElem?_nil] at hi
      cases hi
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j v hj
        cases hj
      · intro i i' j' v v' _ hs _
        exact absurd hs (waitsGroup_noSendsOn _ i _ v)
      · intro j v hrec
        exact absurd hrec (waitsGroup_noRecvsOn _ j _ v)
      · intro l' _ e' _ _ _ _ i i' j hj
        cases hj
    · intro l _ e _ i j v hj _
      cases hj
  · intro k i s
    constructor <;> intro hi <;> simp only [List.getElem?_nil] at hi <;> cases hi
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨?_, 0, 0, [(0, false, 0, 1)], rfl, rfl⟩
    show (0 : Nat) < 1
    omega
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, ?_, (1, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _),
        hwaits 0 1 (Or.inl ⟨rfl, rfl⟩)⟩
      · show (0 : Nat) < 2
        omega
      · rintro ⟨s, hs, hmem⟩
        cases hs
        cases hmem
    · refine ⟨?_, ?_, (0, 0), by
        show (0, 0) ∈ [(0, 0), (1, 0)]
        exact List.mem_cons_self, hwaits 1 0 (Or.inr ⟨rfl, rfl⟩)⟩
      · show (1 : Nat) < 2
        omega
      · rintro ⟨s, hs, hmem⟩
        cases hs
        cases hmem

end Gabbro.Core.Goal
