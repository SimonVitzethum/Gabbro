module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Events

/-
  Executions that differ in payloads above an observer alone: happens-before, the cells and the updates are the same.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Two executions that differ in the payload of answers above `ℓ` and of what is sent on channels above `ℓ` alone. -/
structure Execution.Beside (chan : Nat → Nat) (ℓ : Nat) (x y : Execution) : Prop where
  event : BesideAt chan ℓ x.event y.event
  same : y = { x with event := y.event }

namespace Execution.Beside

variable {chan : Nat → Nat} {ℓ : Nat} {x y : Execution} (h : x.Beside chan ℓ y)
include h

theorem symm : y.Beside chan ℓ x := ⟨h.event.symm, by rw [h.same]⟩

theorem size : y.size = x.size := by rw [h.same]
theorem po : y.po = x.po := by rw [h.same]
theorem handoff : y.handoff = x.handoff := by rw [h.same]
theorem domain0 : y.domain0 = x.domain0 := by rw [h.same]
theorem durRegion : y.durRegion = x.durRegion := by rw [h.same]
theorem ua0 : y.ua0 = x.ua0 := by rw [h.same]
theorem seedVal : y.seedVal = x.seedVal := by rw [h.same]; rfl

theorem throughDevice (i j : Nat) : y.ThroughDevice i j ↔ x.ThroughDevice i j := by
  unfold Execution.ThroughDevice Execution.Ahead Execution.Behind
  simp only [h.event.all, h.event.deviceAt, h.po]

theorem ctxE (j c : Nat) : (∃ e, y.event j = some e ∧ e.ctx = c ∧ e.ofHw = false) ↔
    ∃ e, x.event j = some e ∧ e.ctx = c ∧ e.ofHw = false := h.event.ctx_ j fun a b => a = c ∧ b = false

theorem isSome (j : Nat) : (∃ e, y.event j = some e) ↔ ∃ e, x.event j = some e := by
  have h1 := h.event.ctx_ j fun _ _ => True
  simp only [and_true] at h1
  exact h1

theorem sw (i j : Nat) : Sw y i j ↔ Sw x i j := by
  unfold Sw
  rw [h.handoff]
  refine or_congr ?_ (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
  · simp only [h.event.all, h.event.deviceAt]
  · simp only [h.event.all, exists_and_left, h.ctxE]
  · simp only [h.event.all]
  · refine and_congr Iff.rfl (or_congr ?_ ?_)
    · have key : ∀ c', (∃ e, y.event i = some e ∧
        ((e.ctx = c' ∧ e.ofHw = false) ∨ (∃ c₁ h a shp, e = .grant c₁ c' h a shp) ∨
          ∃ c₁ h shp, e = .share c₁ c' h shp)) ↔ ∃ e, x.event i = some e ∧ ((e.ctx = c' ∧ e.ofHw = false) ∨
          (∃ c₁ h a shp, e = .grant c₁ c' h a shp) ∨ ∃ c₁ h shp, e = .share c₁ c' h shp) := by
        refine fun c' => h.event.some_ (fun e e' he hp => ?_) i
        rcases Ev.of_hide he with rfl | ⟨_, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩
        · exact hp
        · refine hp.imp_right fun hp => ?_
          rcases hp with ⟨_, _, _, _, hp⟩ | ⟨_, _, _, hp⟩ <;> cases hp
        · refine hp.imp_right fun hp => ?_
          rcases hp with ⟨_, _, _, _, hp⟩ | ⟨_, _, _, hp⟩ <;> cases hp
      constructor
      · rintro ⟨c, c', hs, e, shp, h1, h2, h3⟩
        obtain ⟨e', h4, h5⟩ := (key c').mp ⟨e, h2, h3⟩
        exact ⟨c, c', hs, e', shp, (h.event.at_ rfl).mp h1, h4, h5⟩
      · rintro ⟨c, c', hs, e, shp, h1, h2, h3⟩
        obtain ⟨e', h4, h5⟩ := (key c').mpr ⟨e, h2, h3⟩
        exact ⟨c, c', hs, e', shp, (h.event.at_ rfl).mpr h1, h4, h5⟩
    · simp only [h.event.all]
  · simp only [h.event.all, h.event.newestDevWriteAt, h.event.pendingDevWriteAt, h.throughDevice, ne_eq]

theorem hb (i j : Nat) : Hb y i j ↔ Hb x i j := by
  constructor <;> intro h1
  · induction h1 with
    | po h2 => exact .po (h.po ▸ h2)
    | sw h2 => exact .sw ((h.sw _ _).mp h2)
    | trans _ _ h2 h3 => exact .trans h2 h3
  · induction h1 with
    | po h2 => exact .po (h.po ▸ h2)
    | sw h2 => exact .sw ((h.sw _ _).mpr h2)
    | trans _ _ h2 h3 => exact .trans h2 h3

theorem takenOver (c j : Nat) : y.TakenOver c j ↔ x.TakenOver c j := by
  unfold Execution.TakenOver
  simp only [h.event.all, ne_eq]

theorem created (a b s g o l : Nat) (k : CellKind) (p : Nat) : y.Created a b s g o l k p ↔ x.Created a b s g
    o l k p := by
  unfold Execution.Created
  simp only [h.event.all]

theorem revokedBefore (b g f : Nat) : y.RevokedBefore b g f ↔ x.RevokedBefore b g f := by
  unfold Execution.RevokedBefore
  simp only [h.event.all]

theorem ends (f b g : Nat) : y.Ends f b g ↔ x.Ends f b g := by
  unfold Execution.Ends
  simp only [h.event.all, h.revokedBefore]

theorem endedBefore (b g i : Nat) : y.EndedBefore b g i ↔ x.EndedBefore b g i := by
  unfold Execution.EndedBefore
  simp only [h.ends]

theorem losesSelf (c : Ctx) (hd : Handle) (l : Nat) : y.LosesSelf c hd l ↔ x.LosesSelf c hd l := by
  unfold Execution.LosesSelf
  simp only [h.event.all]

theorem writesAt (i l : Nat) : y.WritesAt i l ↔ x.WritesAt i l := by
  unfold Execution.WritesAt
  simp only [h.event.all, h.event.newestDevWriteAt, h.event.pendingDevWriteAt]

theorem crashBetween (a b : Nat) : y.CrashBetween a b ↔ x.CrashBetween a b := by
  unfold Execution.CrashBetween
  simp only [h.event.all, h.hb]

theorem liveAt (i b g : Nat) : y.LiveAt i b g ↔ x.LiveAt i b g := by
  unfold Execution.LiveAt
  simp only [h.created, h.crashBetween, h.ends, h.hb]

theorem loses (c : Ctx) (hd : Handle) (l : Nat) : y.Loses c hd l ↔ x.Loses c hd l := by
  unfold Execution.Loses
  simp only [h.event.all]

theorem gives (c : Ctx) (hd : Handle) (s : Nat) : y.Gives c hd s ↔ x.Gives c hd s := by
  unfold Execution.Gives
  simp only [h.event.all]

theorem holds (c : Ctx) (hd : Handle) (i : Nat) : y.Holds c hd i ↔ x.Holds c hd i := by
  unfold Execution.Holds
  simp only [h.hb, h.gives, h.loses]

theorem staleBefore (hw : Hw) (c : Ctx) (hd : Handle) (i : Nat) : y.StaleBefore hw c hd i ↔ x.StaleBefore
    hw c hd i := by
  unfold Execution.StaleBefore
  simp only [h.event.all, h.ends, h.losesSelf, h.holds, ne_eq]

theorem startDomainAt (c : Ctx) (i d : Nat) : y.StartDomainAt c i d ↔ x.StartDomainAt c i d := by
  unfold Execution.StartDomainAt
  simp only [h.event.all, h.hb, h.domain0]

theorem domainAt (c : Ctx) (i d : Nat) : y.DomainAt c i d ↔ x.DomainAt c i d := by
  unfold Execution.DomainAt
  simp only [h.event.all, h.po, h.crashBetween, h.startDomainAt, ne_eq]

theorem covers (hd : Handle) (l : Nat) : y.Covers hd l ↔ x.Covers hd l := by
  unfold Execution.Covers
  simp only [h.created]

theorem keepsAt (u : Nat) : y.KeepsAt u ↔ x.KeepsAt u := by
  unfold Execution.KeepsAt
  simp only [h.event.all, h.durRegion, ne_eq]

theorem zeroes (u l : Nat) : y.Zeroes u l ↔ x.Zeroes u l := by
  unfold Execution.Zeroes
  simp only [h.event.all, h.keepsAt, h.covers]

theorem freshAt (u l : Nat) : y.FreshAt u l ↔ x.FreshAt u l := by
  unfold Execution.FreshAt
  simp only [h.event.all, h.keepsAt]

theorem resetsAt (u l : Nat) : y.ResetsAt u l ↔ x.ResetsAt u l := by
  unfold Execution.ResetsAt
  simp only [h.event.all, ne_eq]

theorem faults (u l v : Nat) : y.Faults u l v ↔ x.Faults u l v := by
  unfold Execution.Faults
  simp only [h.event.all]

theorem updates (u l : Nat) : y.Updates u l ↔ x.Updates u l := by
  unfold Execution.Updates
  simp only [h.writesAt, h.zeroes, h.freshAt, h.resetsAt, h.faults]

end Execution.Beside

end Gabbro.Core.Axiomatic
