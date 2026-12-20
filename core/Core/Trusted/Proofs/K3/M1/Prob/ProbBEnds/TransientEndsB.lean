module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.DoneCaseEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Transfer of transient runs of `p_ends` between two executions agreeing on a
  prefix (assignment K3-W8, continuation r4): only the ask and the send emit and
  the take reads the execution (its newest received answer, transferred through
  the happens-before agreement and the absence of crashes on the prefix); every
  other choice needs an instruction `p_ends` does not contain, or is silent with
  no execution condition.
-/

/-- The transfer of a transient run of `p_ends` from an execution to one agreeing
    with it on the prefix below `bound`, with the same happens-before there and no
    crash below the bound in the first. -/
theorem transientB_transfer_ends {x z : Execution} {code : Code}
    (hInstr : ∀ pc i, code.instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)))
    {hw : Hw} {c i bound : Nat}
    (hi : i < bound)
    (hEvEq : ∀ j, j < bound → z.event j = x.event j)
    (hHb : ∀ {a b : Nat}, a < bound → b < bound → (Hb x a b ↔ Hb z a b))
    (hNoCrash : ∀ j, j < bound → x.event j ≠ some .crash)
    (hWFx : x.WellFormed) (hWFz : z.WellFormed) :
    ∀ {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w1 ds : Nat}
      {sc : List TChoice},
      TransientB x code hw c i done fw n t w w1 ds sc →
      TransientB z code hw c i done fw n t w w1 ds sc := by
  intro done fw n t w w1 ds sc h1
  induction h1 with
  | @done done fw t w =>
    exact TransientB.done
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc ins hinstr
    · rw [rins] at hsil
      cases hsil
    · subst rins
      cases hsil with
      | @take m q j msg hEv hqid hHb1 hCrash hMax =>
        have hjlt : j < bound := lt_trans (hWFx.hbForward _ _ hHb1) hi
        refine TransientB.silent lab hinstr htrans hpass ?_ ih
        refine Silent.take 1 0 j msg ?_ hqid ((hHb hjlt hi).mp hHb1) ?_ ?_
        · rw [hEvEq j hjlt]
          exact hEv
        · rintro ⟨k, hkcr, -, hki⟩
          have hklt : k < bound := lt_trans (hWFz.hbForward _ _ hki) hi
          exact hNoCrash k hklt (by rw [← hEvEq k hklt]; exact hkcr)
        · intro j' msg' hj'Ev hj'qid hj'Hb _
          have hjlt' : j' < bound := lt_trans (hWFz.hbForward _ _ hj'Hb) hi
          have hxEv : x.event j' = some (.recv c msg') := by
            rw [← hEvEq j' hjlt']
            exact hj'Ev
          have hxHb : Hb x j' i := (hHb hjlt' hi).mpr hj'Hb
          have hxCrash : ¬ x.CrashBetween j' i := by
            rintro ⟨k, hkcr, -, hki⟩
            exact hNoCrash k (lt_trans (hWFx.hbForward _ _ hki) hi) hkcr
          rcases hMax j' msg' hxEv hj'qid hxHb hxCrash with rfl | hHb2
          · exact Or.inl rfl
          · exact Or.inr ((hHb hjlt' hjlt).mp hHb2)
      | @takeNone m q hMaxNone =>
        refine TransientB.silent lab hinstr htrans hpass ?_ ih
        refine Silent.takeNone 1 0 ?_
        intro j msg hEvZ hqid hHbZ
        have hjlt : j < bound := lt_trans (hWFz.hbForward _ _ hHbZ) hi
        have hxEv : x.event j = some (.recv c msg) := by
          rw [← hEvEq j hjlt]
          exact hEvZ
        have hxHb : Hb x j i := (hHb hjlt hi).mpr hHbZ
        obtain ⟨k, hkcr, hjk, hki⟩ := hMaxNone j msg hxEv hqid hxHb
        have hklt : k < bound := lt_trans (hWFx.hbForward _ _ hki) hi
        refine ⟨k, ?_, (hHb hjlt hklt).mp hjk, (hHb hklt hi).mp hki⟩
        rw [hEvEq k hklt]
        exact hkcr
    · subst rins
      cases hsil
      exact TransientB.silent lab hinstr htrans hpass (Silent.msgPayload 2 1) ih
    · subst rins
      cases hsil with
      | branchTaken _ _ hr =>
        exact TransientB.silent lab hinstr htrans hpass (Silent.branchTaken 2 11 hr) ih
      | branchNext _ _ hr =>
        exact TransientB.silent lab hinstr htrans hpass (Silent.branchNext 2 11 hr) ih
    · rw [rins] at hsil
      cases hsil
    · subst rins
      cases hsil with
      | @take m q j msg hEv hqid hHb1 hCrash hMax =>
        have hjlt : j < bound := lt_trans (hWFx.hbForward _ _ hHb1) hi
        refine TransientB.silent lab hinstr htrans hpass ?_ ih
        refine Silent.take 1 0 j msg ?_ hqid ((hHb hjlt hi).mp hHb1) ?_ ?_
        · rw [hEvEq j hjlt]
          exact hEv
        · rintro ⟨k, hkcr, -, hki⟩
          have hklt : k < bound := lt_trans (hWFz.hbForward _ _ hki) hi
          exact hNoCrash k hklt (by rw [← hEvEq k hklt]; exact hkcr)
        · intro j' msg' hj'Ev hj'qid hj'Hb _
          have hjlt' : j' < bound := lt_trans (hWFz.hbForward _ _ hj'Hb) hi
          have hxEv : x.event j' = some (.recv c msg') := by
            rw [← hEvEq j' hjlt']
            exact hj'Ev
          have hxHb : Hb x j' i := (hHb hjlt' hi).mpr hj'Hb
          have hxCrash : ¬ x.CrashBetween j' i := by
            rintro ⟨k, hkcr, -, hki⟩
            exact hNoCrash k (lt_trans (hWFx.hbForward _ _ hki) hi) hkcr
          rcases hMax j' msg' hxEv hj'qid hxHb hxCrash with rfl | hHb2
          · exact Or.inl rfl
          · exact Or.inr ((hHb hjlt' hjlt).mp hHb2)
      | @takeNone m q hMaxNone =>
        refine TransientB.silent lab hinstr htrans hpass ?_ ih
        refine Silent.takeNone 1 0 ?_
        intro j msg hEvZ hqid hHbZ
        have hjlt : j < bound := lt_trans (hWFz.hbForward _ _ hHbZ) hi
        have hxEv : x.event j = some (.recv c msg) := by
          rw [← hEvEq j hjlt]
          exact hEvZ
        have hxHb : Hb x j i := (hHb hjlt hi).mpr hHbZ
        obtain ⟨k, hkcr, hjk, hki⟩ := hMaxNone j msg hxEv hqid hxHb
        have hklt : k < bound := lt_trans (hWFx.hbForward _ _ hki) hi
        refine ⟨k, ?_, (hHb hjlt hklt).mp hjk, (hHb hklt hi).mp hki⟩
        rw [hEvEq k hklt]
        exact hkcr
    · rw [rins] at hsil
      cases hsil
    · subst rins
      cases hsil
      exact TransientB.silent lab hinstr htrans hpass (Silent.jump (pEndsD.length + 5)) ih
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass hne hem hrf hrfv htail ih =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc ins hinstr
    · subst rins
      cases hem with
      | ask _ =>
        refine TransientB.emit lab hinstr htrans hpass hne (Emits.ask 0) ?_ ?_ ih
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · subst rins
      cases hem with
      | @send q p label channel released auth ai hAuth =>
        have hai : ai = none := hAuth
        subst hai
        refine TransientB.emit lab hinstr htrans hpass hne (Emits.send 0 0 0 0 false none none rfl) ?_ ?_ ih
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
    · rw [rins] at hem
      cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr htrans hpass hclock htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.clock cr) hinstr <;>
      simp only [reduceCtorEq] at rins
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr
      hcond hbypass hread htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.load r k off order ty width) hinstr <;>
      simp only [reduceCtorEq] at rins
  | @halt done fw n t w w' ds sc hinstr htail ih =>
    exact TransientB.halt hinstr ih
  | @redirect done fw n t w w' ds sc pc' hredir htail ih =>
    exact TransientB.redirect pc' hredir ih
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr hfw haddr
      htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.load r k off order ty width) hinstr <;>
      simp only [reduceCtorEq] at rins
  | @pass done fw n t w w' ds ins sc hinstr hpassins htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc ins hinstr
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.alloc k size label kind purpose layout exec) hinstr <;>
      simp only [reduceCtorEq] at rins
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr
      htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.allocS k st size label kind purpose layout exec) hinstr <;>
      simp only [reduceCtorEq] at rins
  | @allocP done fw n t w w' ds k st pages label purpose sc base hinstr
      htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.allocP k st pages label purpose) hinstr <;>
      simp only [reduceCtorEq] at rins
  | @squash done fw t w ch sc hfit =>
    refine TransientB.squash ?_
    intro hFz
    apply hfit
    cases ch with
    | step =>
      obtain ⟨ins, hins, htr, hps⟩ := hFz
      exact ⟨ins, hins, htr, hps⟩
    | stale idx =>
      obtain ⟨r, k, off, order, ty, width, c', l', j, f, hins, -, -⟩ := hFz
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
        ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.load r k off order ty width) hins <;>
        simp only [reduceCtorEq] at rins
    | redirect pc' =>
      intro hf
      rcases hFz hf with ⟨r, tg, hins, hpc'⟩ | ⟨tg, hins, hpc'⟩
      · exact Or.inl ⟨r, tg, hins, hpc'⟩
      · exact Or.inr ⟨tg, hins, hpc'⟩
    | forward idx =>
      obtain ⟨r, k, off, order, ty, width, a', v, hins, -, -⟩ := hFz
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
        ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.load r k off order ty width) hins <;>
        simp only [reduceCtorEq] at rins
    | pass =>
      obtain ⟨ins, hins, hps⟩ := hFz
      exact ⟨ins, hins, hps⟩
    | alloc base =>
      rcases hFz with ⟨k, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hins⟩ | ⟨k, st, pages, label, purpose, hins⟩
      · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
          ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.alloc k size label kind purpose layout exec) hins <;>
          simp only [reduceCtorEq] at rins
      · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
          ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.allocS k st size label kind purpose layout exec) hins <;>
          simp only [reduceCtorEq] at rins
      · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
          ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.allocP k st pages label purpose) hins <;>
          simp only [reduceCtorEq] at rins
    | current a =>
      obtain ⟨r, k, off, order, ty, width, hins⟩ := hFz.1
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
        ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.load r k off order ty width) hins <;>
        simp only [reduceCtorEq] at rins
  | @current done fw n t w w' ds r k off order ty width v lb a sc hinstr hcond hread htail =>
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) := hInstr t.pc (.load r k off order ty width) hinstr <;>
      simp only [reduceCtorEq] at rins

end Gabbro.Core.Goal.M1.ProbB
