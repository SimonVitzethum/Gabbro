module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Heads
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuters over a spawn call (NV:232, indices `22`, `23`): a second start
  of context `0`, and a thread started at an address no context owns.
-/

/-- NV:232 index `22` (`OncePerStart`): the spawn call starts context `0` itself. -/
theorem ref232_22 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10022 10022]) = false)
    (hforms : M.srules.forms (rText [.switch 10022 10022]) = [rText [.switch 10022 10022]])
    (hT : M.srules.template (rText [.switch 10022 10022]) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10022 10022]) ∧
      WellFormedText (rText [.switch 10022 10022]) ∧
      M.hwOkS (rText [.switch 10022 10022]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10022 10022])) os ∧ S.Runs (M.simage (rText [.switch 10022 10022])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10022 10022])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10022 10022])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10022 10022])) hw s).getD 22 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10022 10022])).code 0 = some (.movRI .rdi 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.switch 10022 10022])).code 1 = some (.movRI .rsi 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.switch 10022 10022])).code 2 = some (.movRI .rax 3) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.switch 10022 10022])).code 3 = some .syscall := by
    rw [(image_code_of hforms hT 3).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rdi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rdi 0).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧ t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t1.set .rsi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t1.set .rsi 0).next with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2facts : t2.rip = 2 ∧ t2.done = false ∧ t2.blocked = false ∧ t2.buf = [] ∧ t2.entry = 0 :=
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2⟩
  have hstep2 := step_movRI (os := S.genericOs) (hw := hw) ht2 ht2facts.2.1 ht2facts.2.2.1 (by
    rw [ht2facts.1]
    exact hcode2) (by omega)
    (fun n hn => by
      have hb : ((t2.set .rax 3).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t3 : S.Thread := (t2.set .rax 3).next with ht3def
  set s3 := execSucc s2 0 t3 s2.mem with hs3def
  have ht3 : s3.threads 0 = some t3 := by
    rw [hs3def, execSucc_threads]
    simp only [↓reduceIte]
  have ht3facts : t3.rip = 3 ∧ t3.done = false ∧ t3.blocked = false ∧ t3.buf = [] ∧ t3.entry = 0 :=
    ⟨rfl, ht2facts.2.1, ht2facts.2.2.1, rfl, ht2facts.2.2.2.2⟩
  have hrax3 : t3.reg .rax = 3 := rfl
  have hargs3 : t3.args = [0, 0, 0, 0, 0, 0] := rfl
  have hthreads1none : s3.threads 1 = none := by
    simp only [hs3def, hs2def, hs1def, execSucc_threads, start_thread,
      show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
  have hspawnSome : S.genericOs.spawn (t3.reg .rax) t3.args = some (0, 0) := by
    rw [hrax3, hargs3]
    rfl
  have hstopS : s3.stopped S.genericOs 0 t3 = none := rfl
  have hrngS : S.genericOs.maps (t3.reg .rax) t3.args 1 = none := by
    rw [hrax3, hargs3]
    rfl
  have hlt1 : ∀ j' < 1, (s3.threads j').isSome := by
    intro j' hj'
    have hj0 : j' = 0 := by omega
    subst hj0
    simp only [ht3, Option.isSome_some]
  have hstep3 := step_call (os := S.genericOs) (hw := hw) ht3 ht3facts.2.1 (by
    rw [ht3facts.1]
    exact hcode3) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    (by
      intro h
      rw [hrax3] at h
      change (none : Option Nat) = some 0 at h
      cases h)
    (fun _ => ⟨rfl, fun j hj1 hjlt => by
      have hj0 : j ≠ 0 := fun hj0 => by
        subst hj0
        rw [ht3] at hj1
        cases hj1
      have hjle : j ≤ 1 := by
        by_contra hc
        push_neg at hc
        have h1 := hjlt 1 (by omega)
        rw [hthreads1none] at h1
        cases h1
      have h2le : (2 : Nat) ^ 1 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := pow_succ 2 63
      exact ⟨by omega, by omega⟩⟩)
    (fun n hn => by
      have hb : t3.buf = [] := rfl
      rw [hb]
      show (0 : Nat) ≤ n + 1
      omega)
    (by
      intro h
      rw [hrax3] at h
      cases h)
    pow64_pair.2
    (fun p hp => absurd hp List.not_mem_nil)
    (by
      rw [hrax3]
      exact generic_answer_spawn pow64_pair.2) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s4 := S.callState S.genericOs hw s3 0 t3 1 [] with hs4def
  have hspawnthread : ∃ t, s4.threads 1 = some t ∧ t.entry = 0 := by
    rw [hs4def]
    simp only [S.callState, hstopS, hspawnSome, Option.map_none, ↓reduceIte]
    rw [if_pos (⟨by simp only [hthreads1none, Option.isNone_none], hlt1⟩ :
      (s3.threads 1).isNone ∧ ∀ j', j' < 1 → (s3.threads j').isSome = true)]
    exact ⟨_, rfl, rfl⟩
  have hstep4 : S.SStep (M.simage (rText [.switch 10022 10022])).code S.genericOs hw s4 (.evict 0) _ :=
    S.SStep.evict
  have hrun : S.SRun (M.simage (rText [.switch 10022 10022])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)] _ :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2
      (S.SRun.cons hstep3 (S.SRun.cons hstep4 (S.SRun.nil _)))))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)]
      (M.simage (rText [.switch 10022 10022])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)], _,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10022) (by omega)), hhw, osOk_switch, ⟨⟨_, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.OncePerStart [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)]
    (M.simage (rText [.switch 10022 10022])) at hget
  obtain ⟨-, -, honce⟩ := hget
  have htr3 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)][3]? =
      some (s3, .call 0 (t3.reg .rax) t3.args 1 []) := rfl
  have htr4 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)][4]? =
      some (s4, .evict 0) := rfl
  obtain ⟨tspawn, htspawn, hentry0⟩ := hspawnthread
  have hstarts : S.STrace.starts [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)] 3 1 :=
    ⟨s3, 0, 3, t3.args, 1, [], htr3, by simp only [hthreads1none, Option.isNone_none],
      by simp only [htr4, htspawn, Option.bind_some, Option.isSome_some]⟩
  have hprint1 : ∀ d ∈ ([DeclLine.switch 10022 10022] : List DeclLine),
      DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact declPrintable_switch 10022
  have hentry1 : ∀ d ∈ ([DeclLine.switch 10022 10022] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hctxOf0 : (M.simage (rText [.switch 10022 10022])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of (rText_entries hprint1 hentry1)]
    simp only [↓reduceIte]
  have hctx4 : S.STrace.ctx [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)]
      (M.simage (rText [.switch 10022 10022])) 4 1 = some 0 := by
    simp only [S.STrace.ctx, S.STrace.threadAt, htr4, htspawn, Option.bind_some, hentry0, hctxOf0]
  exact (honce 3 1 hstarts) (by rw [hctx4, hctxOf0])

theorem ref232_23 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10023 10023]) = false)
    (hforms : M.srules.forms (rText [.switch 10023 10023]) = [rText [.switch 10023 10023]])
    (hT : M.srules.template (rText [.switch 10023 10023]) =
      [(S.SInstr.movRI .rdi 999, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10023 10023]) ∧
      WellFormedText (rText [.switch 10023 10023]) ∧
      M.hwOkS (rText [.switch 10023 10023]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10023 10023])) os ∧ S.Runs (M.simage (rText [.switch 10023 10023])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10023 10023])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10023 10023])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10023 10023])) hw s).getD 23 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10023 10023])).code 0 = some (.movRI .rdi 999) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.switch 10023 10023])).code 1 = some (.movRI .rsi 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.switch 10023 10023])).code 2 = some (.movRI .rax 3) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.switch 10023 10023])).code 3 = some .syscall := by
    rw [(image_code_of hforms hT 3).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rdi 999).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rdi 999).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧ t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t1.set .rsi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t1.set .rsi 0).next with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2facts : t2.rip = 2 ∧ t2.done = false ∧ t2.blocked = false ∧ t2.buf = [] ∧ t2.entry = 0 :=
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2⟩
  have hstep2 := step_movRI (os := S.genericOs) (hw := hw) ht2 ht2facts.2.1 ht2facts.2.2.1 (by
    rw [ht2facts.1]
    exact hcode2) (by omega)
    (fun n hn => by
      have hb : ((t2.set .rax 3).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t3 : S.Thread := (t2.set .rax 3).next with ht3def
  set s3 := execSucc s2 0 t3 s2.mem with hs3def
  have ht3 : s3.threads 0 = some t3 := by
    rw [hs3def, execSucc_threads]
    simp only [↓reduceIte]
  have ht3facts : t3.rip = 3 ∧ t3.done = false ∧ t3.blocked = false ∧ t3.buf = [] ∧ t3.entry = 0 :=
    ⟨rfl, ht2facts.2.1, ht2facts.2.2.1, rfl, ht2facts.2.2.2.2⟩
  have hrax3 : t3.reg .rax = 3 := rfl
  have hargs3 : t3.args = [999, 0, 0, 0, 0, 0] := rfl
  have hthreads1none : s3.threads 1 = none := by
    simp only [hs3def, hs2def, hs1def, execSucc_threads, start_thread,
      show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
  have hspawnSome : S.genericOs.spawn (t3.reg .rax) t3.args = some (999, 0) := by
    rw [hrax3, hargs3]
    rfl
  have hstopS : s3.stopped S.genericOs 0 t3 = none := rfl
  have hrngS : S.genericOs.maps (t3.reg .rax) t3.args 1 = none := by
    rw [hrax3, hargs3]
    rfl
  have hlt1 : ∀ j' < 1, (s3.threads j').isSome := by
    intro j' hj'
    have hj0 : j' = 0 := by omega
    subst hj0
    simp only [ht3, Option.isSome_some]
  have hstep3 := step_call (os := S.genericOs) (hw := hw) ht3 ht3facts.2.1 (by
    rw [ht3facts.1]
    exact hcode3) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    (by
      intro h
      rw [hrax3] at h
      change (none : Option Nat) = some 0 at h
      cases h)
    (fun _ => ⟨rfl, fun j hj1 hjlt => by
      have hj0 : j ≠ 0 := fun hj0 => by
        subst hj0
        rw [ht3] at hj1
        cases hj1
      have hjle : j ≤ 1 := by
        by_contra hc
        push_neg at hc
        have h1 := hjlt 1 (by omega)
        rw [hthreads1none] at h1
        cases h1
      have h2le : (2 : Nat) ^ 1 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := pow_succ 2 63
      exact ⟨by omega, by omega⟩⟩)
    (fun n hn => by
      have hb : t3.buf = [] := rfl
      rw [hb]
      show (0 : Nat) ≤ n + 1
      omega)
    (by
      intro h
      rw [hrax3] at h
      cases h)
    pow64_pair.2
    (fun p hp => absurd hp List.not_mem_nil)
    (by
      rw [hrax3]
      exact generic_answer_spawn pow64_pair.2) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s4 := S.callState S.genericOs hw s3 0 t3 1 [] with hs4def
  have hspawnthread : ∃ t, s4.threads 1 = some t ∧ t.entry = 999 := by
    rw [hs4def]
    simp only [S.callState, hstopS, hspawnSome, Option.map_none, ↓reduceIte]
    rw [if_pos (⟨by simp only [hthreads1none, Option.isNone_none], hlt1⟩ :
      (s3.threads 1).isNone ∧ ∀ j', j' < 1 → (s3.threads j').isSome = true)]
    exact ⟨_, rfl, rfl⟩
  have hstep4 : S.SStep (M.simage (rText [.switch 10023 10023])).code S.genericOs hw s4 (.evict 0) _ :=
    S.SStep.evict
  have hrun : S.SRun (M.simage (rText [.switch 10023 10023])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)] _ :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2
      (S.SRun.cons hstep3 (S.SRun.cons hstep4 (S.SRun.nil _)))))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)]
      (M.simage (rText [.switch 10023 10023])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)], _,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10023) (by omega)), hhw, osOk_switch, ⟨⟨_, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.CtxKnown [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)]
    (M.simage (rText [.switch 10023 10023])) at hget
  have htr4 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .call 0 (t3.reg .rax) t3.args 1 []), (s4, .evict 0)][4]? =
      some (s4, .evict 0) := rfl
  obtain ⟨tspawn, htspawn, hentry999⟩ := hspawnthread
  have hthreadAt4 : S.STrace.threadAt [(S.SState.start S.genericOs, S.SEv.exec 0 0),
      (s1, .exec 0 1), (s2, .exec 0 2), (s3, .call 0 (t3.reg .rax) t3.args 1 []),
      (s4, .evict 0)] 4 1 = some tspawn := by
    simp only [S.STrace.threadAt, htr4, Option.bind_some]
    exact htspawn
  obtain ⟨c, hctxc⟩ := hget 4 1 tspawn hthreadAt4
  rw [hentry999] at hctxc
  have hprint1 : ∀ d ∈ ([DeclLine.switch 10023 10023] : List DeclLine),
      DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact declPrintable_switch 10023
  have hentry1 : ∀ d ∈ ([DeclLine.switch 10023 10023] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hctxOf999 : (M.simage (rText [.switch 10023 10023])).decl.ctxOf 999 = none := by
    rw [image_ctxOf_of (rText_entries hprint1 hentry1)]
    simp only [show ¬ ((999 : Nat) = 0) by omega, ↓reduceIte]
  rw [hctxOf999] at hctxc
  cases hctxc

end Gabbro.Core.Goal.M1.RefS
