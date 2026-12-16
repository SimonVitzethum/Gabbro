module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBProg.CtlEq

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Transient runs transport across `CtlRelT` (assignment K3-W8, continuation r5):
  by induction on the transient derivation, every step of a transient run of a
  control is a step of a run of any `CtlRelT`-related control, silent steps by
  `silent_ctlRelT`, emitting steps by the program hypothesis (only the ask and
  the send of the probabilistic programs emit, and their events read only the
  fields `CtlRelT` agrees on), and the remaining instructions of the programs
  are neither clocks, loads, allocations nor passable ones.
-/

/-- A transient run transports across `CtlRelT`. -/
theorem transientB_ctlRelT {x : Execution} {code : Code} {hw : Hw} {c i : Nat}
    (hnotpick : ∀ {pc ins}, code.instr pc = some ins → ∀ k j, ins ≠ .pick k j)
    (hclock : ∀ pc r, code.instr pc ≠ some (.clock r))
    (hload : ∀ pc r k off o ty w, code.instr pc ≠ some (.load r k off o ty w))
    (halloc : ∀ pc k s l kd p la ex, code.instr pc ≠ some (.alloc k s l kd p la ex))
    (hallocS : ∀ pc k st s l kd p la ex, code.instr pc ≠ some (.allocS k st s l kd p la ex))
    (hallocP : ∀ pc k st pg l p, code.instr pc ≠ some (.allocP k st pg l p))
    (hpass : ∀ {pc ins}, code.instr pc = some ins → ins.passable = false)
    (hemitConvT : ∀ {s s0 t' ins e w}, CtlRelT s0 s →
        Emits x hw (fun ins' => hw.dur ins' w (s.view ins')) c i s ins e t' →
        code.instr s.pc = some ins →
        ∃ s'', Emits x hw (fun ins' => hw.dur ins' w (s0.view ins')) c i s0 ins e s'' ∧
          CtlRelT s'' t') :
    ∀ {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat}
      {sc : List TChoice},
      TransientB x code hw c i done fw n t w w' ds sc →
      ∀ {t0 : TCtl}, CtlRelT t0 t →
        TransientB x code hw c i done fw n t0 w w' ds sc := by
  intro done fw n t w w' ds sc htr
  induction htr with
  | @done done fw t w =>
    intro t0 _
    exact TransientB.done
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpassable hsil _ ih =>
    intro t0 hRel
    have hpcEq : t0.pc = t.pc := hRel.1.1
    have htrans0 : ins.transient hw.specBarrier hw.specFollowsCode = true := htrans
    obtain ⟨t'', hsil0, hRelSucc⟩ := silent_ctlRelT hRel (hnotpick hinstr) hsil
    have hRelLab : CtlRelT { t'' with lab := lab } { t' with lab := lab } :=
      ⟨hRelSucc.1, rfl, hRelSucc.2.2.1, hRelSucc.2.2.2⟩
    have hih := ih hRelLab
    have hviewEq : t0.view ins = t.view ins := view_eq_of_ctlEqCore hRel.1 ins
    have htouchEq : t0.touchOf t'' ins = t.touchOf t' ins :=
      touchOf_eq_of_ctlEqCore hRel.1 hRelSucc.1 ins
    rw [← hviewEq] at hih ⊢
    rw [← htouchEq] at hih
    exact TransientB.silent lab (by rw [hpcEq]; exact hinstr) htrans0 hpassable hsil0 hih
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpassable hnoclock hem hrf hvis _ ih =>
    intro t0 hRel
    have hpcEq : t0.pc = t.pc := hRel.1.1
    obtain ⟨t'', hem0, hRelSucc⟩ := hemitConvT hRel hem hinstr
    have hRelLab : CtlRelT { t'' with lab := lab } { t' with lab := lab } :=
      ⟨hRelSucc.1, rfl, hRelSucc.2.2.1, hRelSucc.2.2.2⟩
    have hih := ih hRelLab
    have hviewEq : t0.view ins = t.view ins := view_eq_of_ctlEqCore hRel.1 ins
    have htouchEq : t0.touchOf t'' ins = t.touchOf t' ins :=
      touchOf_eq_of_ctlEqCore hRel.1 hRelSucc.1 ins
    rw [← hviewEq] at hih ⊢
    rw [← htouchEq] at hih
    exact TransientB.emit lab (by rw [hpcEq]; exact hinstr) htrans hpassable hnoclock hem0 hrf hvis hih
  | @clock done fw n t w w' ds cr v sc lab hinstr _ _ _ _ ih =>
    intro t0 _
    exact (hclock t.pc cr hinstr).elim
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr _ _ _ _ ih =>
    intro t0 _
    exact (hload t.pc r k off order ty width hinstr).elim
  | @halt done fw n t w w' ds sc hinstr _ ih =>
    intro t0 hRel
    have hpcEq : t0.pc = t.pc := hRel.1.1
    have hih := ih hRel
    have hviewEq : t0.view .stop = t.view .stop := view_eq_of_ctlEqCore hRel.1 .stop
    have htouchEq : t0.touchOf t0 .stop = t.touchOf t .stop :=
      touchOf_eq_of_ctlEqCore hRel.1 hRel.1 .stop
    rw [← hviewEq] at hih ⊢
    rw [← htouchEq] at hih
    exact TransientB.halt (by rw [hpcEq]; exact hinstr) hih
  | @redirect done fw n t w w' ds sc pc' hpre _ ih =>
    intro t0 hRel
    have hpcEq : t0.pc = t.pc := hRel.1.1
    have hRelRedir : CtlRelT { t0 with pc := pc' } { t with pc := pc' } :=
      ⟨⟨rfl, hRel.1.2.1, hRel.1.2.2.1, hRel.1.2.2.2.1, hRel.1.2.2.2.2.1,
        hRel.1.2.2.2.2.2.1, hRel.1.2.2.2.2.2.2⟩, hRel.2.1, hRel.2.2.1, hRel.2.2.2⟩
    have hpre0 : hw.specFollowsCode = true →
        (∃ r tg, code.instr t0.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t0.pc + 1)) ∨
        ∃ tg, code.instr t0.pc = some (.jump tg) ∧ pc' = t0.pc + 1 := by
      intro hf
      rcases hpre hf with ⟨r, tg, h1, h2⟩ | ⟨tg, h1, h2⟩
      · exact Or.inl ⟨r, tg, by rw [hpcEq]; exact h1, by rw [hpcEq]; exact h2⟩
      · exact Or.inr ⟨tg, by rw [hpcEq]; exact h1, by rw [hpcEq]; exact h2⟩
    exact TransientB.redirect pc' hpre0 (ih hRelRedir)
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr _ _ _ ih =>
    intro t0 _
    exact (hload t.pc r k off order ty width hinstr).elim
  | @pass done fw n t w w' ds sc ins hinstr hpassable _ ih =>
    intro t0 _
    rw [hpass hinstr] at hpassable
    cases hpassable
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr _ ih =>
    intro t0 _
    exact (halloc t.pc k size label kind purpose layout exec hinstr).elim
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr _ ih =>
    intro t0 _
    exact (hallocS t.pc k st size label kind purpose layout exec hinstr).elim
  | @allocP done fw n t w w' ds k st pages label purpose sc base hinstr _ ih =>
    intro t0 _
    exact (hallocP t.pc k st pages label purpose hinstr).elim
  | @squash done fw t w ch sc hnf =>
    intro t0 hRel
    exact TransientB.squash (fun hf => hnf ((fitsB_ctlEqCore hRel.1).mp hf))
  | @current done fw n t w w' ds r k off order ty width v lb a sc hinstr _ _ _ ih =>
    intro t0 _
    exact (hload t.pc r k off order ty width hinstr).elim

end Gabbro.Core.Goal.M1.ProbB
