module

public import Core.Trusted.Proofs.K3.M1.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuters (NV:235), first group: an unclassified system call
  (index `11`), a fault-detection mark in a fault-free run (index `12`), a
  Lawful failure of the S implementation at the empty step (index `10`), and
  an expected-steps bound a looping thread violates (index `3`). Each refuter
  text carries its own gadget template.
-/

/-- NV:235 index `11` (`EffectsFaithful`): a system call of number `9`, which
the generic contract classifies in no way at all. -/
theorem ref235_11 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText []) = false)
    (hforms : M.srules.forms (rText []) = [rText []])
    (hT : M.srules.template (rText []) =
      [(S.SInstr.movRI .rax 9, none), (S.SInstr.syscall, none)]) :
    ∃ os hw, ¬ M.accepts (rText []) ∧ WellFormedText (rText []) ∧
      M.hwOkS (rText []) hw ∧ S.OsOk (M.scontract (rText [])) os ∧
      ¬ (sImageList (M.simage (rText [])) os hw).getD 11 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_nil hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [])).code 0 = some (.movRI .rax 9) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [])).code 1 = some .syscall := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 9).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega)
  set t1 : S.Thread := (t0.set .rax 9).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧
      t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hrax1 : t1.reg .rax = 9 := rfl
  have hstep1 := step_call (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 (by
    rw [ht1facts.1]
    exact hcode1)
    (by
      intro h
      rw [hrax1] at h
      change (none : Option Nat) = some 0 at h
      cases h)
    (by
      intro h
      rw [hrax1] at h
      change false = true at h
      cases h)
    (fun n hn => by
      have hb : t1.buf = [] := rfl
      rw [hb]
      show (0 : Nat) ≤ n + 1
      omega)
    (by
      intro h
      rw [hrax1] at h
      change false = true at h
      cases h)
    pow64_pair.1
    (fun p hp => absurd hp List.not_mem_nil)
    (by
      rw [hrax1]
      exact generic_answer_other (n := 9) (by omega) (by omega) (by omega) (by omega)
        (by omega))
  set s2 := S.callState S.genericOs hw s1 0 t1 0 [] with hs2def
  have hrun : S.SRun (M.simage (rText [])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0),
        (s1, .call 0 (t1.reg .rax) t1.args 0 [])] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, S.SEv.exec 0 0),
        (s1, .call 0 (t1.reg .rax) t1.args 0 [])]
      (M.simage (rText [])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  have hruns : S.Runs (M.simage (rText [])) S.genericOs hw
      [(S.SState.start S.genericOs, S.SEv.exec 0 0),
        (s1, .call 0 (t1.reg .rax) t1.args 0 [])] :=
    ⟨⟨s2, hrun⟩, hkeep⟩
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, wellFormed_rText_nil,
    hhw, osOk_nil, ?_⟩
  intro hget
  change S.EffectsFaithful (M.simage (rText [])) S.genericOs hw at hget
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0),
      (s1, .call 0 (t1.reg .rax) t1.args 0 [])][1]? =
      some (s1, .call 0 (t1.reg .rax) t1.args 0 []) := rfl
  have hres := hget _ hruns 1 s1 0 (t1.reg .rax) t1.args 0 [] htr1
  have hio : (M.simage (rText [])).io = S.genericContract.io := by
    show (M.scontract (rText [])).io = S.genericContract.io
    simp only [CodeModel.scontract, rText_osOfText print_nil no_os_nil, S.osCatalogue,
      Option.getD_some]
  rw [hrax1] at hres
  rw [hio] at hres
  rcases hres with h | h | h | h | h | h | h | h
  · change ((if (9 : Nat) = 1 then
        some (t1.args.getD 0 0, t1.args.getD 1 0, t1.args.getD 2 0) else none).isSome) = true
      at h
    rw [if_neg (show ¬ ((9 : Nat) = 1) by omega)] at h
    cases h
  · change ((if (9 : Nat) = 0 then some (t1.args.getD 0 0) else none).isSome) = true at h
    rw [if_neg (show ¬ ((9 : Nat) = 0) by omega)] at h
    cases h
  · change (9 : Nat) = 2 ∨ (9 : Nat) = 5 at h
    omega
  · change ((if (9 : Nat) = 6 then
        some (t1.args.getD 0 0, t1.args.getD 1 0, t1.args.getD 2 0,
          t1.args.getD 3 0 != 0) else none).isSome) = true at h
    rw [if_neg (show ¬ ((9 : Nat) = 6) by omega)] at h
    cases h
  · change ((if (9 : Nat) = 7 then some (t1.args.getD 0 0, t1.args.getD 1 0) else
        none).isSome) = true at h
    rw [if_neg (show ¬ ((9 : Nat) = 7) by omega)] at h
    cases h
  · change decide ((9 : Nat) = 3) = true at h
    simp only [show ¬ ((9 : Nat) = 3) by omega, decide_false] at h
    cases h
  · change decide ((9 : Nat) = 4) = true at h
    simp only [show ¬ ((9 : Nat) = 4) by omega, decide_false] at h
    cases h
  · change decide ((9 : Nat) = 8) = true at h
    simp only [show ¬ ((9 : Nat) = 8) by omega, decide_false] at h
    cases h

end Gabbro.Core.Goal.M1.RefS
