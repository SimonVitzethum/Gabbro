module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Heads
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The first `sRunList` refuters (NV:232, indices `0`, `1`, `3`, `4`): a load outside
  every region, an allocation of size zero, and two lock acquisitions. Each refuter
  carries its own switch tag on the empty header and its own gadget template; the
  run is one or two execution steps from the start.
-/

/-- NV:232 index `0` (`MemSafe`): a load at address `0` with no allocation at all. -/
theorem ref232_0 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10000 10000]) = false)
    (hforms : M.srules.forms (rText [.switch 10000 10000]) = [rText [.switch 10000 10000]])
    (hT : M.srules.template (rText [.switch 10000 10000]) = [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10000 10000]) ∧
      WellFormedText (rText [.switch 10000 10000]) ∧
      M.hwOkS (rText [.switch 10000 10000]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10000 10000])) os ∧ S.Runs (M.simage (rText [.switch 10000 10000])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10000 10000])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10000 10000])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10000 10000])) hw s).getD 0 True := by
  obtain ⟨hw, hhw, hbuf0, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10000 10000])).code 0 = some (.load .rax ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10000 10000])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have haddr : t0.addr ⟨.rbx, 0⟩ = 0 := by
    simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
  have hstep := step_load (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1 thread_start_facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t0.set .rax (S.read64 (t0.view (S.SState.start S.genericOs).mem)
          (t0.addr ⟨.rbx, 0⟩))).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil, List.length_cons]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s1 := execSucc (S.SState.start S.genericOs) 0
    ((t0.set .rax (S.read64 (t0.view (S.SState.start S.genericOs).mem)
      (t0.addr ⟨.rbx, 0⟩))).next) (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10000 10000])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10000 10000])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1, by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10000) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.MemSafe [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10000 10000])) at hget
  obtain ⟨_, _, _, _, _, hacc0, _, _, _, _⟩ := hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have haccess : S.STrace.access [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10000 10000])) 0 = some ⟨0, 0, false, 0, false, false⟩ := by
    simp only [S.STrace.access, htr0, ht0, hcode0, hann0, haddr, S.isAtomicMark, Bool.false_and,
      Option.bind_some]
  obtain ⟨c, base, size, label, haloc, -, -, -⟩ := hacc0 0 ⟨0, 0, false, 0, false, false⟩ haccess
  obtain ⟨k, p, ly, hop⟩ := haloc
  have hopall : ∀ c, S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10000 10000])) c ≠ some (.alloc base size label k p ly) := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      rw [op_eq_none_of_ann_none htr0 hann0] at hc
      cases hc
    · have hnone : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][c]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [List.length_cons, List.length_nil]
          omega)
      have hopn : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)]
          (M.simage (rText [.switch 10000 10000])) c = none := by
        simp only [S.STrace.op, hnone]
      rw [hopn] at hc
      cases hc
  exact absurd hop (hopall c)

/-- NV:232 index `1` (`Disjoint`): an allocation of size `0`. -/
theorem ref232_1 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10001 10001]) = false)
    (hforms : M.srules.forms (rText [.switch 10001 10001]) = [rText [.switch 10001 10001]])
    (hT : M.srules.template (rText [.switch 10001 10001]) =
      [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10001 10001]) ∧
      WellFormedText (rText [.switch 10001 10001]) ∧
      M.hwOkS (rText [.switch 10001 10001]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10001 10001])) os ∧ S.Runs (M.simage (rText [.switch 10001 10001])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10001 10001])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10001 10001])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10001 10001])) hw s).getD 1 True := by
  obtain ⟨hw, hhw, hbuf0, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10001 10001])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10001 10001])).ann 0 = some (.alloc .rbx .rcx 0 0 0) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hstep := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1 thread_start_facts.2.2.1 hcode0
    (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil, List.length_cons]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10001 10001])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10001 10001])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1, by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10001) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.Disjoint [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10001 10001])) at hget
  obtain ⟨hd1, -, -⟩ := hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10001 10001])) 0 =
      some (.alloc 0 0 0 0 0 []) := by
    have h := op_exec htr0 ht0 hann0
    rw [h]
    simp only [S.SOp.read, hreg0, S.layoutBytes]
    simp only [Nat.zero_div, List.range_zero, List.map_nil]
  exact absurd (hd1 0 0 0 0 ⟨0, 0, [], hop0⟩).1 (by omega)

/-- NV:232 index `3` (`LockDiscipline`): lock `0` taken at ranks `1` then `0`. -/
theorem ref232_3 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10003 10003]) = false)
    (hforms : M.srules.forms (rText [.switch 10003 10003]) = [rText [.switch 10003 10003]])
    (hT : M.srules.template (rText [.switch 10003 10003]) =
      [(S.SInstr.movRI .rax 0, some (.acquire 0 1)), (S.SInstr.movRI .rax 0, some (.acquire 0 0))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10003 10003]) ∧
      WellFormedText (rText [.switch 10003 10003]) ∧
      M.hwOkS (rText [.switch 10003 10003]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10003 10003])) os ∧ S.Runs (M.simage (rText [.switch 10003 10003])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10003 10003])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10003 10003])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10003 10003])) hw s).getD 3 True := by
  obtain ⟨hw, hhw, hbuf0, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10003 10003])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.switch 10003 10003])).code 1 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10003 10003])).ann 0 = some (.acquire 0 1) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.switch 10003 10003])).ann 1 = some (.acquire 0 0) := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1 thread_start_facts.2.2.1 hcode0
    (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil, List.length_cons]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t1 : S.Thread := (t0.set .rax 0).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl⟩
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t1.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil, List.length_cons]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s2 := execSucc s1 0 ((t1.set .rax 0).next) s1.mem with hs2def
  have hrun : S.SRun (M.simage (rText [.switch 10003 10003])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.switch 10003 10003])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)], s2,
    by rw [hacc]; exact Bool.false_ne_true, (wellFormed_rText_switch (n := 10003) (by omega)),
    hhw, osOk_switch, ⟨⟨s2, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.LockDiscipline [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
    (M.simage (rText [.switch 10003 10003])) at hget
  obtain ⟨-, -, h3⟩ := hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)][1]? =
      some (s1, .exec 0 1) := rfl
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.switch 10003 10003])) 0 = some (.acquire 0 1) := by
    rw [op_exec htr0 ht0 hann0]
    rfl
  have hop1 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.switch 10003 10003])) 1 = some (.acquire 0 0) := by
    rw [op_exec htr1 ht1 (show (M.simage (rText [.switch 10003 10003])).ann t1.rip = some (.acquire 0 0) from hann1)]
    rfl
  exact absurd (h3 0 1 0 1 0 hop0 hop1) (show ¬ ((1 : Nat) = 0) by omega)

/-- NV:232 index `4` (`LockExclusive`): lock `0` taken twice with no release. -/
theorem ref232_4 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10004 10004]) = false)
    (hforms : M.srules.forms (rText [.switch 10004 10004]) = [rText [.switch 10004 10004]])
    (hT : M.srules.template (rText [.switch 10004 10004]) =
      [(S.SInstr.movRI .rax 0, some (.acquire 0 0)), (S.SInstr.movRI .rax 0, some (.acquire 0 0))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10004 10004]) ∧
      WellFormedText (rText [.switch 10004 10004]) ∧
      M.hwOkS (rText [.switch 10004 10004]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10004 10004])) os ∧ S.Runs (M.simage (rText [.switch 10004 10004])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10004 10004])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10004 10004])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10004 10004])) hw s).getD 4 True := by
  obtain ⟨hw, hhw, hbuf0, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10004 10004])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.switch 10004 10004])).code 1 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10004 10004])).ann 0 = some (.acquire 0 0) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.switch 10004 10004])).ann 1 = some (.acquire 0 0) := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1 thread_start_facts.2.2.1 hcode0
    (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil, List.length_cons]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t1 : S.Thread := (t0.set .rax 0).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl⟩
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t1.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil, List.length_cons]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s2 := execSucc s1 0 ((t1.set .rax 0).next) s1.mem with hs2def
  have hrun : S.SRun (M.simage (rText [.switch 10004 10004])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.switch 10004 10004])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)], s2,
    by rw [hacc]; exact Bool.false_ne_true, (wellFormed_rText_switch (n := 10004) (by omega)),
    hhw, osOk_switch, ⟨⟨s2, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.LockExclusive [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
    (M.simage (rText [.switch 10004 10004])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)][1]? =
      some (s1, .exec 0 1) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)] 0 =
      some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hthread1 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)] 1 =
      some 0 := by
    simp only [S.STrace.thread, htr1, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.switch 10004 10004])) 0 = some (.acquire 0 0) := by
    rw [op_exec htr0 ht0 hann0]
    rfl
  have hop1 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.switch 10004 10004])) 1 = some (.acquire 0 0) := by
    rw [op_exec htr1 ht1 (show (M.simage (rText [.switch 10004 10004])).ann t1.rip = some (.acquire 0 0) from hann1)]
    rfl
  rcases hget 0 1 0 0 0 0 0 (by omega) hthread0 hop0 hthread1 hop1 with
    ⟨t, -, -, hshb1, hshb2⟩ | hcrash
  · have h1 := shb_lt hshb1
    have h2 := shb_lt hshb2
    omega
  · obtain ⟨k, _, hk1, hk2, -⟩ := hcrash
    omega

end Gabbro.Core.Goal.M1.RefS
