module

public import Core.Trusted.Proofs.K3.PG.FormsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Transfer of transient runs at `p0` between two executions (assignment K3-PG): the only
  instructions a transient run at `p0` can execute are the send and the jump, whose steps do
  not read the execution, so a transient run of one execution, from a control related to
  another by address, registers that a step preserves, labels, release flags, open branches
  and owed instruction, is a transient run of the other with the same script, duration sum and
  final timing state. Every other choice needs an instruction `p0` does not contain.
-/

/-- The transient-run transfer at `p0`. -/
theorem transientB_transfer_pg {x z : Execution} {hw : Hw} {c i : Nat}
    {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} :
    ∀ {n : Nat} {t : TCtl} {w w1 ds : Nat} {sc : List TChoice},
      TransientB x (M0.code p0) hw c i done fw n t w w1 ds sc →
      ∀ {t2 : TCtl}, t2.pc = t.pc → (∀ r, t2.reg r = t.reg r) →
        (∀ r, t2.lab r = t.lab r) → (∀ r, t2.rel r = t.rel r) → t2.ctl = t.ctl →
        t2.owed = t.owed →
        TransientB z (M0.code p0) hw c i done fw n t2 w w1 ds sc := by
  intro n t w w1 ds sc h1
  induction h1 with
  | @done done fw t w =>
    intro t2 _ _ _ _ _ _
    exact TransientB.done
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
    intro t2 hpc hreg hlab hrel hctl howed
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hinstr
    · rw [rins] at hsil
      cases hsil
    · subst rins
      cases hsil with
      | jump k =>
        have hview : t2.view (.jump 3) = t.view (.jump 3) := by
          have h1 : t2.view (.jump 3) = ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (.jump 3) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        rw [← hview]
        have htouch : t2.touchOf {t2 with pc := 3} (.jump 3) =
            t.touchOf {t with pc := 3} (.jump 3) := by
          show (⟨t2.pc, 3, 0, t2.reg, t2.reg, [], 0⟩ : Touch) =
            ⟨t.pc, 3, 0, t.reg, t.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg]
        refine TransientB.silent lab (by rw [hpc]; exact hinstr) htrans hpass
          (Silent.jump 3) ?_
        rw [hview, htouch]
        refine ih rfl (fun r => by show t2.reg r = t.reg r; exact hreg r) (fun r => rfl)
          (fun r => by show t2.rel r = t.rel r; exact hrel r) ?_ howed
        exact hctl
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass hne hem hrf hrfv htail ih =>
    intro t2 hpc hreg hlab hrel hctl howed
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hinstr
    · subst rins
      cases hem with
      | send q0 p0 lb ch rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        have hem2 := Emits.send (x := z) (hw := hw)
          (dur := fun ins' => hw.dur ins' w (t2.view ins')) (c := c) (i := i)
          (t := t2) 0 0 0 0 false none none rfl
        have hview : t2.view (.send 0 0 0 0 false none) =
            t.view (.send 0 0 0 0 false none) := by
          have h1 : t2.view (.send 0 0 0 0 false none) = ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (.send 0 0 0 0 false none) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        rw [← hview]
        have htouch : t2.touchOf t2.next (.send 0 0 0 0 false none) =
            t.touchOf t.next (.send 0 0 0 0 false none) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg]
        refine TransientB.emit lab (by rw [hpc]; exact hinstr) htrans hpass hne hem2 ?_ ?_ ?_
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
        rw [hview, htouch]
        refine ih ?_ (fun r => by show t2.reg r = t.reg r; exact hreg r)
          (fun r => rfl)
          (fun r => by show t2.rel r = t.rel r; exact hrel r) ?_ howed
        · show t2.pc + 1 = t.pc + 1
          rw [hpc]
        · exact hctl
    · rw [rins] at hem
      cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr htrans hpass hclock htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) := p0_code_instr_cases t.pc (.clock cr) hinstr <;>
      cases hcontra
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr
      hcond hbypass hread htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
      p0_code_instr_cases t.pc (.load r k off order ty width) hinstr <;> simp only [reduceCtorEq] at hcontra
  | @halt done fw n t w w' ds sc hinstr htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) := p0_code_instr_cases t.pc .stop hinstr <;>
      cases hcontra
  | @redirect done fw n t w w' ds sc pc' hredir htail ih =>
    intro t2 hpc hreg hlab hrel hctl howed
    refine TransientB.redirect pc' (by rw [hpc]; exact hredir) ?_
    exact ih rfl hreg hlab hrel hctl howed
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr hfw haddr
      htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
      p0_code_instr_cases t.pc (.load r k off order ty width) hinstr <;> simp only [reduceCtorEq] at hcontra
  | @pass done fw n t w w' ds ins sc hinstr hpassins htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc ins hinstr
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
    · rw [rins] at hpassins
      exact absurd hpassins (by decide)
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
      p0_code_instr_cases t.pc (.alloc k size label kind purpose layout exec) hinstr <;>
      cases hcontra
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr
      htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
      p0_code_instr_cases t.pc (.allocS k st size label kind purpose layout exec) hinstr <;>
      cases hcontra
  | @allocP done fw n t w w' ds k st pages label purpose sc base hinstr
      htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
      p0_code_instr_cases t.pc (.allocP k st pages label purpose) hinstr <;>
      cases hcontra
  | @squash done fw t w ch sc hfit =>
    intro t2 hpc _ _ _ _ _
    refine TransientB.squash ?_
    intro hFz
    apply hfit
    cases ch with
    | step =>
      obtain ⟨ins, hins, htr, hps⟩ := hFz
      rw [hpc] at hins
      exact ⟨ins, hins, htr, hps⟩
    | stale idx =>
      obtain ⟨r, k, off, order, ty, width, c', l', j, f, hins, -, -⟩ := hFz
      obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
        p0_code_instr_cases t2.pc (.load r k off order ty width) hins <;> simp only [reduceCtorEq] at hcontra
    | redirect pc' =>
      intro hf
      rcases hFz hf with ⟨r, tg, hins, hpc'⟩ | ⟨tg, hins, hpc'⟩
      · rw [hpc] at hins hpc'
        exact Or.inl ⟨r, tg, hins, hpc'⟩
      · rw [hpc] at hins hpc'
        exact Or.inr ⟨tg, hins, hpc'⟩
    | forward idx =>
      obtain ⟨r, k, off, order, ty, width, a', v, hins, -, -⟩ := hFz
      obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
        p0_code_instr_cases t2.pc (.load r k off order ty width) hins <;> simp only [reduceCtorEq] at hcontra
    | pass =>
      obtain ⟨ins, hins, hps⟩ := hFz
      rw [hpc] at hins
      exact ⟨ins, hins, hps⟩
    | alloc base =>
      rcases hFz with ⟨k, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hins⟩ | ⟨k, st, pages, label, purpose, hins⟩
      · obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
          p0_code_instr_cases t2.pc (.alloc k size label kind purpose layout exec) hins <;>
          simp only [reduceCtorEq] at hcontra
      · obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
          p0_code_instr_cases t2.pc (.allocS k st size label kind purpose layout exec) hins <;>
          simp only [reduceCtorEq] at hcontra
      · obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
          p0_code_instr_cases t2.pc (.allocP k st pages label purpose) hins <;>
          simp only [reduceCtorEq] at hcontra
    | current a =>
      obtain ⟨r, k, off, order, ty, width, hins⟩ := hFz.1
      obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
        p0_code_instr_cases t2.pc (.load r k off order ty width) hins <;> simp only [reduceCtorEq] at hcontra
  | @current done fw n t w w' ds r k off order ty width v lb a sc hinstr hcond hread htail =>
    intro t2 _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) :=
      p0_code_instr_cases t.pc (.load r k off order ty width) hinstr <;> simp only [reduceCtorEq] at hcontra

end Gabbro.Core.Goal
