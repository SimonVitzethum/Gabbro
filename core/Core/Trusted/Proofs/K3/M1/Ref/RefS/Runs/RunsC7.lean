module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over an exit call (NV:232, index `6`): a region still held when
  its thread exits.
-/

/-- NV:232 index `6` (`NoLeak`): an allocated region never ended before the exit call. -/
theorem ref232_6 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10006 10006]) = false)
    (hforms : M.srules.forms (rText [.switch 10006 10006]) = [rText [.switch 10006 10006]])
    (hT : M.srules.template (rText [.switch 10006 10006]) =
      [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10006 10006]) ∧
      WellFormedText (rText [.switch 10006 10006]) ∧
      M.hwOkS (rText [.switch 10006 10006]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10006 10006])) os ∧ S.Runs (M.simage (rText [.switch 10006 10006])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10006 10006])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10006 10006])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10006 10006])) hw s).getD 6 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10006 10006])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.switch 10006 10006])).code 1 = some (.movRI .rax 4) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.switch 10006 10006])).code 2 = some .syscall := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10006 10006])).ann 0 = some (.alloc .rbx .rcx 0 0 0) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.switch 10006 10006])).ann 1 = none := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  have hann2 : (M.simage (rText [.switch 10006 10006])).ann 2 = none := by
    rw [(image_code_of hforms hT 2).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t1 : S.Thread := (t0.set .rax 0).next with ht1def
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
      have hb : ((t1.set .rax 4).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t2 : S.Thread := (t1.set .rax 4).next with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2facts : t2.rip = 2 ∧ t2.done = false ∧ t2.blocked = false ∧ t2.buf = [] ∧ t2.entry = 0 :=
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2⟩
  have hrax2 : t2.reg .rax = 4 := rfl
  have hargs2 : t2.args = [0, 0, 0, 0, 0, 0] := rfl
  have hstopS : s2.stopped S.genericOs 0 t2 = none := rfl
  have hrngS : S.genericOs.maps (t2.reg .rax) t2.args 0 = none := by
    rw [hrax2, hargs2]
    rfl
  have hspawnS : S.genericOs.spawn (t2.reg .rax) t2.args = none := by
    rw [hrax2, hargs2]
    rfl
  have hexits : S.genericOs.exits (t2.reg .rax) = true := by
    rw [hrax2]
    rfl
  have hstep2 := step_call (os := S.genericOs) (hw := hw) ht2 ht2facts.2.1 (by
    rw [ht2facts.1]
    exact hcode2)
    (by
      intro h
      rw [hrax2] at h
      change (none : Option Nat) = some 0 at h
      cases h)
    (by
      intro h
      rw [hrax2] at h
      change false = true at h
      cases h)
    (fun n hn => by
      have hb : t2.buf = [] := rfl
      rw [hb]
      show (0 : Nat) ≤ n + 1
      omega)
    (by
      intro h
      rw [hrax2] at h
      cases h)
    pow64_pair.1
    (fun p hp => absurd hp List.not_mem_nil)
    (by
      rw [hrax2]
      exact generic_answer_other (by omega) (by omega) (by omega) (by omega) (by omega))
    (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s3 := S.callState S.genericOs hw s2 0 t2 0 [] with hs3def
  have hrun : S.SRun (M.simage (rText [.switch 10006 10006])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
        (s2, .call 0 (t2.reg .rax) t2.args 0 [])] s3 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.nil _)))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
        (s2, .call 0 (t2.reg .rax) t2.args 0 [])]
      (M.simage (rText [.switch 10006 10006])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])], s3,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10006) (by omega)), hhw, osOk_switch, ⟨⟨s3, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.NoLeak [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) s3 at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])][1]? =
      some (s1, .exec 0 1) := rfl
  have htr2 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])][2]? =
      some (s2, .call 0 (t2.reg .rax) t2.args 0 []) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] 0 = some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hthread2 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] 2 = some 0 := by
    simp only [S.STrace.thread, htr2, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) 0 =
      some (.alloc 0 0 0 0 0 (S.layoutBytes 0)) := by
    rw [op_exec htr0 ht0 hann0]
    simp only [S.SOp.read, hreg0]
  have hop1none : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) 1 = none :=
    op_eq_none_of_ann_none htr1 hann1
  have hop2none : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) 2 = none := by
    simp only [S.STrace.op, htr2, ht2, show (M.simage (rText [.switch 10006 10006])).ann t2.rip = none from by
      rw [ht2facts.1]
      exact hann2, Option.bind_some, Option.map_none]
  have haloc : S.Allocates [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) 0 0 0 0 :=
    ⟨0, 0, S.layoutBytes 0, hop0⟩
  have hNoCrash02 : ¬ S.CrashBetween [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] 0 2 := by
    rintro ⟨k, s, hk1, hk2, hk⟩
    have hkk : k = 1 := by omega
    subst hkk
    rw [htr1] at hk
    cases hk
  have hNoLoses : ∀ l, S.SHb [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) 0 l →
      S.SHb [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
        (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) l 2 →
      ¬ S.LosesAt [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
        (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) 0 0 l := by
    intro l h1 h2 hloses
    have hl : l = 1 := by
      have hlt1 := shb_lt h1
      have hlt2 := shb_lt h2
      omega
    subst hl
    rcases hloses with ⟨-, to2, w2, hop1⟩ | hends | ⟨-, -, -, hop3, -, -⟩ | hoprev |
      hendsThread | hstops | ⟨d, -, hop6⟩
    · rw [hop1none] at hop1
      cases hop1
    · rcases hends with ⟨r, hr⟩ | hr <;> rw [hop1none] at hr <;> cases hr
    · rw [hop1none] at hop3
      cases hop3
    · rw [hop1none] at hoprev
      cases hoprev
    · rcases hendsThread with ⟨s, k2, n, args, r, ps, hi, -, -⟩ | ⟨s, k2, hi, -, -⟩ |
        ⟨s, k2, hi, -, -⟩
      · rw [htr1] at hi
        cases hi
      · rw [htr1] at hi
        cases hi
      · rw [htr1] at hi
        cases hi
    · obtain ⟨s, k2, n, args, r, ps, t2', hi, -, -, -, -, -⟩ := hstops
      rw [htr1] at hi
      cases hi
    · rw [hop1none] at hop6
      cases hop6
  have hHolds : S.HoldsAt [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) 0 0 2 :=
    S.HoldsWith.given (S.SHb.po (by omega) hthread0 hthread2 hNoCrash02) hNoCrash02
      (Or.inl ⟨0, 0, haloc, hthread0, rfl⟩) (fun h => by cases h) hNoLoses
  have hendsEnd : S.STrace.endsEnd [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] s3 2 0 :=
    Or.inl ⟨0, t2.reg .rax, t2.args, 0, [], s2, htr2, by
      simp only [ht2, Option.map_some, ht2facts.2.1], rfl, by
      simp only [hs3def, S.callState, hstopS, hrngS, hspawnS, ↓reduceIte, Option.map_some,
        hexits]⟩
  obtain ⟨c, s, l, f, -, -, -, hendsf, -⟩ :=
    hget 2 0 0 (Or.inr hendsEnd) (Or.inl hthread2) hHolds
  have hopall : ∀ f x, S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) f = some x →
      x = .alloc 0 0 0 0 0 (S.layoutBytes 0) := by
    intro f x hx
    by_cases hf0 : f = 0
    · subst hf0
      rw [hop0] at hx
      cases hx
      rfl
    · by_cases hf1 : f = 1
      · subst hf1
        rw [hop1none] at hx
        cases hx
      · by_cases hf2 : f = 2
        · subst hf2
          rw [hop2none] at hx
          cases hx
        · have hnone : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
              (s2, .call 0 (t2.reg .rax) t2.args 0 [])][f]? = none :=
            List.getElem?_eq_none_iff.mpr (by
              simp only [List.length_cons, List.length_nil]
              omega)
          have hopn : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
              (s2, .call 0 (t2.reg .rax) t2.args 0 [])] (M.simage (rText [.switch 10006 10006])) f = none := by
            simp only [S.STrace.op, hnone]
          rw [hopn] at hx
          cases hx
  rcases hendsf with ⟨r, hr⟩ | hr
  · have hbad := hopall f _ hr
    cases hbad
  · have hbad := hopall f _ hr
    cases hbad

end Gabbro.Core.Goal.M1.RefS
