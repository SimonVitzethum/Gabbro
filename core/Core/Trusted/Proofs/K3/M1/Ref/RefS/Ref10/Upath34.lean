module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesR

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Counted paths from address `3` for the `RefinesIdealS` refuter (NV:235,
  index `10`).
-/

/-- A counted path of context `0` from address `3` or `4` only exchanges,
    jumps, speculates and evicts: the ending thread keeps the `rdx` and `rcx`
    values, and its visible labels are exchanges at `3` and evictions. -/
theorem upath10_34 {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hcode3 : img.code 3 = some (.xchg ⟨.rbx, 0⟩ .rax))
    (hcode4 : img.code 4 = some (.jmp 4))
    (hcrash : hw.crashes = false) (hfault : hw.faults = false) (hcpu : hw.cpuFaults = false)
    (hsamp : hw.sampling = false) (hspecf : hw.specFollowsCode = true)
    (hspd : hw.splitDetect = false)
    {s : (S.implS img os hw).State} {ls : List (Option (S.implS img os hw).Label)}
    {t : (S.implS img os hw).State} {n : Nat}
    (h : IdealRun.UnitPath (S.implS img os hw) 0
      (fun s l => (S.implS img os hw).actor s l = some 0 ∧
          (S.implS img os hw).error l = false ∨
        (S.implS img os hw).actor s l = none ∧
          ((S.implS img os hw).error l = true ∨ (S.implS img os hw).probe l = some 0 ∨
            (S.implS img os hw).peek l = true ∨ (S.implS img os hw).midCan s l 0 = true))
      s ls t n) :
    ∀ (hs : Weak10 s) (hrip : ∃ t0, s.threads 0 = some t0 ∧ 3 ≤ t0.rip),
    Weak10 t ∧ (∀ ts tt, s.threads 0 = some ts → t.threads 0 = some tt →
        ts.rip ≤ tt.rip ∧ tt.reg .rdx = ts.reg .rdx ∧ tt.reg .rcx = ts.reg .rcx) ∧
      (∀ l ∈ ls, (S.implS img os hw).visible l = true →
        (∃ ws, l = some (S.SEv.exec 0 3, ws)) ∨ (∃ w ws, l = some (S.SEv.evict w, ws))) := by
  induction h with
  | nil s =>
      intro hs _
      refine ⟨hs, fun ts tt h1 h2 => ?_, fun l hl => by cases hl⟩
      obtain rfl : tt = ts := Option.some.inj (h2.symm.trans h1)
      exact ⟨Nat.le_refl _, rfl, rfl⟩
  | cons hstep hP hrest ih =>
      rename_i s u tend l ls1 nn
      intro hs hrip
      obtain ⟨t0, hthreads, hbuf, hdone0, hblocked0, hentry, hrip4, hflushing, hstopping⟩ := hs
      obtain ⟨ts, hts, hts3⟩ := hrip
      have ht0 : s.threads 0 = some t0 := by
        have hh := hthreads 0
        simp only [↓reduceIte] at hh
        exact hh
      obtain rfl : t0 = ts := Option.some.inj (ht0.symm.trans hts)
      have hphasek : ∀ {k : Nat} {tt : S.Thread}, s.threads k = some tt → k = 0 ∧ tt = t0 := by
        intro k tt hk
        by_cases hk0 : k = 0
        · subst hk0
          exact ⟨rfl, Option.some.inj (hk.symm.trans ht0)⟩
        · rw [hthreads k, if_neg hk0] at hk
          cases hk
      obtain ⟨e, rfl, hss⟩ := hstep
      have hax : (S.implS img os hw).actor s (some (e, S.touchedWords img os s e)) =
          e.thread := actor_thread10
      rcases hP with ⟨hactor, -⟩ | ⟨hactor, h2comp⟩
      · have hthread : e.thread = some 0 := hax.symm.trans hactor
        cases hss with
        | exec hk _ _ hcode _ hexec _ _ _ =>
            simp only [S.SEv.thread, Option.some.injEq] at hthread
            subst hthread
            obtain rfl : t0 = _ := Option.some.inj (ht0.symm.trans hk)
            rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr
            · rw [hrr, hcode3] at hcode
              cases hcode
              cases hexec with
              | xchg hbufempty =>
                  obtain ⟨hweak_t, hrel_t, hvis_t⟩ := ih
                    ⟨(t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next,
                      fun j => by
                        show (if j = 0 then
                            some ((t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next)
                          else s.threads j) =
                          if j = 0 then
                            some ((t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next)
                          else none
                        by_cases hj : j = 0
                        · subst hj
                          rw [if_pos rfl, if_pos rfl]
                        · rw [if_neg hj, if_neg hj, hthreads j, if_neg hj],
                      hbuf, hdone0, hblocked0, hentry, by show t0.rip + 1 ≤ 4; omega,
                      hflushing, hstopping⟩
                    ⟨(t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next,
                      by
                        show (if (0 : Nat) = 0 then
                            some ((t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next)
                          else s.threads 0) =
                          some ((t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next)
                        exact if_pos rfl,
                      by show 3 ≤ t0.rip + 1; omega⟩
                  refine ⟨hweak_t, fun ts1 tt1 h1 h2 => ?_, fun l1 hl1 hvis1 => ?_⟩
                  · obtain rfl : t0 = ts1 := Option.some.inj (ht0.symm.trans h1)
                    obtain ⟨hmono2, hrdx2, hrcx2⟩ := hrel_t _ tt1
                      (by
                        show (if (0 : Nat) = 0 then
                            some ((t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next)
                          else s.threads 0) =
                          some ((t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).next)
                        exact if_pos rfl) h2
                    refine ⟨le_trans (by show t0.rip ≤ t0.rip + 1; omega) hmono2, ?_, ?_⟩
                    · rw [hrdx2]
                      show (t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).reg .rdx =
                        t0.reg .rdx
                      exact set_reg_ne (show (S.GReg.rdx) ≠ .rax by intro hh; cases hh) _
                    · rw [hrcx2]
                      show (t0.set .rax (S.read64 s.mem (t0.addr ⟨.rbx, 0⟩))).reg .rcx =
                        t0.reg .rcx
                      exact set_reg_ne (show (S.GReg.rcx) ≠ .rax by intro hh; cases hh) _
                  · rcases List.mem_cons.mp hl1 with rfl | hl1
                    · exact Or.inl ⟨_, by rw [hrr]⟩
                    · exact hvis_t l1 hl1 hvis1
            · rw [hrr, hcode4] at hcode
              cases hcode
              cases hexec with
              | jmp =>
                  obtain ⟨hweak_t, hrel_t, hvis_t⟩ := ih
                    ⟨{ t0 with rip := 4 },
                      fun j => by
                        show (if j = 0 then some { t0 with rip := 4 } else s.threads j) =
                          if j = 0 then some { t0 with rip := 4 } else none
                        by_cases hj : j = 0
                        · subst hj
                          rw [if_pos rfl, if_pos rfl]
                        · rw [if_neg hj, if_neg hj, hthreads j, if_neg hj],
                      hbuf, hdone0, hblocked0, hentry, Nat.le_refl 4, hflushing,
                      hstopping⟩
                    ⟨{ t0 with rip := 4 },
                      by
                        show (if (0 : Nat) = 0 then some { t0 with rip := 4 } else s.threads 0) =
                          some { t0 with rip := 4 }
                        exact if_pos rfl,
                      by show 3 ≤ 4; omega⟩
                  refine ⟨hweak_t, fun ts1 tt1 h1 h2 => ?_, fun l1 hl1 hvis1 => ?_⟩
                  · obtain rfl : t0 = ts1 := Option.some.inj (ht0.symm.trans h1)
                    obtain ⟨hmono2, hrdx2, hrcx2⟩ := hrel_t _ tt1
                      (by
                        show (if (0 : Nat) = 0 then some { t0 with rip := 4 } else s.threads 0) =
                          some { t0 with rip := 4 }
                        exact if_pos rfl) h2
                    refine ⟨le_trans (by omega) hmono2, ?_, ?_⟩
                    · rw [hrdx2]
                    · rw [hrcx2]
                  · rcases List.mem_cons.mp hl1 with rfl | hl1
                    · rw [hrr] at hvis1
                      simp only [S.implS, S.SEv.visibleB, hcode4, reduceCtorEq] at hvis1
                    · exact hvis_t l1 hl1 hvis1
        | call hk _ hcode _ _ _ _ _ _ _ =>
            simp only [S.SEv.thread, Option.some.injEq] at hthread
            subst hthread
            obtain rfl : t0 = _ := Option.some.inj (ht0.symm.trans hk)
            rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr <;>
              (first | rw [hrr, hcode3] at hcode | rw [hrr, hcode4] at hcode) <;>
                (have hh := Option.some.inj hcode; cases hh)
        | flush hk _ _ hcode _ =>
            simp only [S.SEv.thread, Option.some.injEq] at hthread
            subst hthread
            obtain rfl : t0 = _ := Option.some.inj (ht0.symm.trans hk)
            rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr <;>
              (first | rw [hrr, hcode3] at hcode | rw [hrr, hcode4] at hcode) <;>
                (have hh := Option.some.inj hcode; cases hh)
        | trap hk _ _ hcode _ =>
            simp only [S.SEv.thread, Option.some.injEq] at hthread
            subst hthread
            obtain rfl : t0 = _ := Option.some.inj (ht0.symm.trans hk)
            rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr <;>
              (first | rw [hrr, hcode3] at hcode | rw [hrr, hcode4] at hcode) <;>
                (have hh := Option.some.inj hcode; cases hh)
        | wait hk _ hcode _ _ =>
            simp only [S.SEv.thread, Option.some.injEq] at hthread
            subst hthread
            obtain rfl : t0 = _ := Option.some.inj (ht0.symm.trans hk)
            rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr <;>
              (first | rw [hrr, hcode3] at hcode | rw [hrr, hcode4] at hcode) <;>
                (have hh := Option.some.inj hcode; cases hh)
        | splitTrap _ _ _ _ hsd _ _ =>
            rw [hsd] at hspd
            cases hspd
        | udTrap hk _ _ hcode =>
            simp only [S.SEv.thread, Option.some.injEq] at hthread
            subst hthread
            obtain rfl : t0 = _ := Option.some.inj (ht0.symm.trans hk)
            rcases hcode with hnocode | ⟨i, hcodei, hencbad⟩
            · rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr <;>
                (first | rw [hrr, hcode3] at hnocode | rw [hrr, hcode4] at hnocode) <;>
                cases hnocode
            · rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr
              · rw [hrr, hcode3] at hcodei
                cases hcodei
                have henc : (S.SInstr.xchg ⟨.rbx, 0⟩ .rax).encodable = true := by
                  simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq]
                  exact Or.inl (by omega)
                rw [henc] at hencbad
                cases hencbad
              · rw [hrr, hcode4] at hcodei
                cases hcodei
                have henc : (S.SInstr.jmp 4).encodable = true := rfl
                rw [henc] at hencbad
                cases hencbad
        | drain _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | evict =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | crash _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | fault _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | glitch _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | spec _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | outside _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | outsideRead =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | sampled _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | flushDone _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | outsideOffer _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | stopNow _ _ hstopin _ =>
            rw [hstopping] at hstopin
            exact absurd hstopin List.not_mem_nil
      · have hthread : e.thread = none := hax.symm.trans hactor
        cases hss with
        | exec _ _ _ _ _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | call _ _ _ _ _ _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | flush _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | trap _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | wait _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | splitTrap _ _ _ _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | udTrap _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread
        | drain hk hbufd =>
            obtain ⟨rfl, rfl⟩ := hphasek hk
            rw [hbuf] at hbufd
            cases hbufd
        | spec _ _ _ _ =>
            obtain ⟨hweak_t, hrel_t, hvis_t⟩ := ih
              ⟨t0, hthreads, hbuf, hdone0, hblocked0, hentry, hrip4, hflushing, hstopping⟩
              ⟨t0, ht0, hts3⟩
            refine ⟨hweak_t, fun ts1 tt1 h1 h2 => ?_, fun l1 hl1 hvis1 => ?_⟩
            · obtain rfl : t0 = ts1 := Option.some.inj (ht0.symm.trans h1)
              obtain ⟨hmono2, hrdx2, hrcx2⟩ := hrel_t _ tt1 ht0 h2
              exact ⟨hmono2, hrdx2, hrcx2⟩
            · rcases List.mem_cons.mp hl1 with rfl | hl1
              · simp only [S.implS, S.SEv.visibleB, reduceCtorEq] at hvis1
              · exact hvis_t l1 hl1 hvis1
        | evict =>
            obtain ⟨hweak_t, hrel_t, hvis_t⟩ := ih
              ⟨t0, hthreads, hbuf, hdone0, hblocked0, hentry, hrip4, hflushing, hstopping⟩
              ⟨t0, ht0, hts3⟩
            refine ⟨hweak_t, fun ts1 tt1 h1 h2 => ?_, fun l1 hl1 hvis1 => ?_⟩
            · obtain rfl : t0 = ts1 := Option.some.inj (ht0.symm.trans h1)
              obtain ⟨hmono2, hrdx2, hrcx2⟩ := hrel_t _ tt1 ht0 h2
              exact ⟨hmono2, hrdx2, hrcx2⟩
            · rcases List.mem_cons.mp hl1 with rfl | hl1
              · exact Or.inr ⟨_, _, rfl⟩
              · exact hvis_t l1 hl1 hvis1
        | crash hcr =>
            rw [hcr] at hcrash
            cases hcrash
        | fault hf _ =>
            rw [hf] at hfault
            cases hfault
        | glitch hg _ _ _ _ =>
            rw [hg] at hcpu
            cases hcpu
        | sampled h1 _ _ _ =>
            rw [hsamp, hspecf] at h1
            rcases h1 with hh | hh
            · cases hh
            · cases hh.1
        | outside _ =>
            rcases h2comp with herr | hprobe | hpeek | hmid
            · simp only [S.implS, reduceCtorEq] at herr
            · simp only [S.implS, reduceCtorEq] at hprobe
            · simp only [S.implS, reduceCtorEq] at hpeek
            · simp only [S.implS, S.midSCan, reduceCtorEq] at hmid
        | outsideRead =>
            rcases h2comp with herr | hprobe | hpeek | hmid
            · simp only [S.implS, reduceCtorEq] at herr
            · simp only [S.implS, reduceCtorEq] at hprobe
            · simp only [S.implS, reduceCtorEq] at hpeek
            · simp only [S.implS, S.midSCan, reduceCtorEq] at hmid
        | flushDone hmem =>
            rw [hflushing] at hmem
            cases hmem
        | outsideOffer hk _ hcode _ _ =>
            obtain ⟨rfl, hteq⟩ := hphasek hk
            rw [hteq] at hcode
            rcases (show t0.rip = 3 ∨ t0.rip = 4 by omega) with hrr | hrr <;>
              (first | rw [hrr, hcode3] at hcode | rw [hrr, hcode4] at hcode) <;>
                (have hh := Option.some.inj hcode; cases hh)
        | stopNow _ _ _ _ =>
            simp only [S.SEv.thread] at hthread
            cases hthread

end Gabbro.Core.Goal.M1.RefS

