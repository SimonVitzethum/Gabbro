module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Ends

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the reachable-state invariant of `p_ends` on S (assignment K3-W9) for
  a call step and for a wait step, from the generic step classification.
-/

/-- A call step from a state satisfying the invariant of `t` keeps it at the called thread. -/
theorem endsInv_step_call {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    {t t' : S.Thread} {e : S.SEv} {r : Nat} (he : e = .call 0 (t.reg .rax) t.args r [])
    (hcodei : (M.simage p_ends).code t.rip = some .syscall) (hrip' : t'.rip = t.rip + 1)
    (hdone' : t'.done = decide (t.reg .rax = 4)) (hblocked' : t'.blocked = false)
    (hrax' : t'.reg .rax = S.word r)
    (hregq : ∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → t'.reg q = S.word (t.reg q))
    (hflags' : t'.flags = t.flags) (hrlt : r < 2 ^ 64) (hbuf' : t'.buf = [])
    (hentry' : t'.entry = t.entry ∨ e = .crash) (hrip16 : t.rip ≤ 16)
    (hentry : t.entry = 0) (hblocked : t.blocked = true → t.rip = 2)
    (hdone : t.done = true → t.rip = 9) (hrdi : 1 ≤ t.rip → t.reg .rdi = 0)
    (hrax2 : t.rip = 2 → t.reg .rax = 0) (hrax8 : t.rip = 8 → t.reg .rax = 4)
    (hrax15 : t.rip = 15 → t.reg .rax = 1) (hrbx : 5 ≤ t.rip → t.reg .rbx = 1)
    (hloop : 9 ≤ t.rip → t.done = false → t.reg .r12 = 1)
    (hdonef_of : ∀ {c : Nat}, t.rip ≠ 9 → t.done = false) :
    t'.entry = 0 ∧ t'.buf = [] ∧ t'.rip ≤ 16 ∧
    (t'.blocked = true → t'.rip = 2) ∧ (t'.done = true → t'.rip = 9) ∧
    (1 ≤ t'.rip → t'.reg .rdi = 0) ∧ (t'.rip = 2 → t'.reg .rax = 0) ∧
    (t'.rip = 8 → t'.reg .rax = 4) ∧ (t'.rip = 15 → t'.reg .rax = 1) ∧
    (4 ≤ t'.rip → t'.rip ≤ 7 → t'.reg .r12 = t'.reg .rax) ∧
    (3 ≤ t'.rip → t'.rip ≤ 7 → t'.reg .rax < 2 ^ 64) ∧
    (5 ≤ t'.rip → t'.reg .rbx = 1) ∧
    (t'.rip = 6 → t'.flags = S.cmpFlags (t'.reg .rax) (t'.reg .rbx)) ∧
    (9 ≤ t'.rip → t'.done = false → t'.reg .r12 = 1) := by
  · rcases hentry' with hentry'' | hcrash
    · have hrip27 : t.rip = 2 ∨ t.rip = 8 ∨ t.rip = 15 := by
        have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
            t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
            t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
            t.rip = 16 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rw [ends_code_table hf ht, h] at hcodei <;>
          simp only [↓reduceIte, Option.some.injEq] at hcodei
        all_goals first
          | exact Or.inl h
          | exact Or.inr (Or.inl h)
          | exact Or.inr (Or.inr h)
          | cases hcodei
      rcases hrip27 with h | h | h
      · refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hentry'']
          exact hentry
        · rw [hrip', h]
          omega
        · intro hb
          rw [hblocked'] at hb
          cases hb
        · intro hd
          rw [hdone'] at hd
          rw [hrax2 h] at hd
          cases hd
        · intro _
          rw [hregq .rdi (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrdi (by omega)]
          exact word_zero
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr _
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ _
          rw [hrax']
          have hword : S.word r = r := Nat.mod_eq_of_lt hrlt
          rw [hword]
          exact hrlt
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr _
          exfalso
          rw [hrip', h] at hr
          omega
      · refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hentry'']
          exact hentry
        · rw [hrip', h]
          omega
        · intro hb
          rw [hblocked'] at hb
          cases hb
        · intro _
          rw [hrip', h]
        · intro _
          rw [hregq .rdi (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrdi (by omega)]
          exact word_zero
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _
          rw [hregq .rbx (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrbx (by omega)]
          exact word_one
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ hd'
          exfalso
          have hdt : t'.done = true := by
            rw [hdone', hrax8 h]
            rfl
          rw [hdt] at hd'
          cases hd'
      · refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hentry'']
          exact hentry
        · rw [hrip', h]
        · intro hb
          rw [hblocked'] at hb
          cases hb
        · intro hd
          rw [hdone'] at hd
          rw [hrax15 h] at hd
          cases hd
        · intro _
          rw [hregq .rdi (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrdi (by omega)]
          exact word_zero
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _
          rw [hregq .rbx (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrbx (by omega)]
          exact word_one
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ _
          rw [hregq .r12 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
            hloop (by omega) (hdonef_of (c := 9) (by omega))]
          exact word_one
    · rw [hcrash] at he
      cases he

/-- A wait step from a state satisfying the invariant of `t` keeps it at the waiting thread. -/
theorem endsInv_step_wait {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    {t t' : S.Thread} {e : S.SEv} (he : e = .wait 0)
    (hcodei : (M.simage p_ends).code t.rip = some .syscall) (hrax0step : t.reg .rax = 0)
    (hblocked' : t'.blocked = true) (hrip' : t'.rip = t.rip) (hreg' : t'.reg = t.reg)
    (hflags' : t'.flags = t.flags) (hdone' : t'.done = t.done) (hbuf' : t'.buf = [])
    (hentry' : t'.entry = t.entry ∨ e = .crash) (hrip16 : t.rip ≤ 16) (hentry : t.entry = 0)
    (hdone : t.done = true → t.rip = 9) (hrdi : 1 ≤ t.rip → t.reg .rdi = 0)
    (hrax8 : t.rip = 8 → t.reg .rax = 4) (hrax15 : t.rip = 15 → t.reg .rax = 1) :
    t'.entry = 0 ∧ t'.buf = [] ∧ t'.rip ≤ 16 ∧
    (t'.blocked = true → t'.rip = 2) ∧ (t'.done = true → t'.rip = 9) ∧
    (1 ≤ t'.rip → t'.reg .rdi = 0) ∧ (t'.rip = 2 → t'.reg .rax = 0) ∧
    (t'.rip = 8 → t'.reg .rax = 4) ∧ (t'.rip = 15 → t'.reg .rax = 1) ∧
    (4 ≤ t'.rip → t'.rip ≤ 7 → t'.reg .r12 = t'.reg .rax) ∧
    (3 ≤ t'.rip → t'.rip ≤ 7 → t'.reg .rax < 2 ^ 64) ∧
    (5 ≤ t'.rip → t'.reg .rbx = 1) ∧
    (t'.rip = 6 → t'.flags = S.cmpFlags (t'.reg .rax) (t'.reg .rbx)) ∧
    (9 ≤ t'.rip → t'.done = false → t'.reg .r12 = 1) := by
  · rcases hentry' with hentry'' | hcrash
    · have hrip27 : t.rip = 2 ∨ t.rip = 8 ∨ t.rip = 15 := by
        have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
            t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
            t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
            t.rip = 16 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rw [ends_code_table hf ht, h] at hcodei <;>
          simp only [↓reduceIte, Option.some.injEq] at hcodei
        all_goals first
          | exact Or.inl h
          | exact Or.inr (Or.inl h)
          | exact Or.inr (Or.inr h)
          | cases hcodei
      have hrip2 : t.rip = 2 := by
        rcases hrip27 with h | h | h
        · exact h
        · exfalso
          have h4 := hrax8 h
          omega
        · exfalso
          have h1 := hrax15 h
          omega
      refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hentry'']
        exact hentry
      · rw [hrip', hrip2]
        omega
      · intro _
        rw [hrip']
        exact hrip2
      · intro hd
        exfalso
        rw [hdone'] at hd
        have h9 := hdone hd
        omega
      · intro _
        rw [hreg']
        exact hrdi (by omega)
      · intro _
        rw [hreg']
        exact hrax0step
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr _
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr _
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr _
        exfalso
        rw [hrip', hrip2] at hr
        omega
    · rw [hcrash] at he
      cases he
end Gabbro.Core.Goal.M1
