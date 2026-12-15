module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj6

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  The finished-thread appendage at `p_spawnjoin` context `0`, owing nothing
  (assignment K3-W6 r5): to the next send, by address.
-/

/-- Appending to a finished thread of context `0` at `p_spawnjoin` that owes
    nothing, to its next send. -/
theorem sj_done_append_none_true {C : Code} (hF : SjInstrTableF C) {hw : Hw}
    {L : List Ev} {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0)
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat}
    (hL : ∀ e ∈ L, SjBEventForm qlab e) {t : TCtl} (ht : SjBInv0 t)
    (hown : t.owed = none)
    (hpcs : t.pc = 1 ∨ t.pc = 2 ∨ t.pc = 3 ∨ t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨
      t.pc = 7 ∨ t.pc = 9 ∨ t.pc = 10) :
    ∃ (tail : List Ev),
      (∀ e ∈ tail, SjTailForm e) ∧
      (∃ (k : Nat) (e : Ev), tail[k]? = some e ∧
        e = .send 0 ⟨1, 0, 1⟩ 0 false none) ∧ (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) dom0 dur) C hw 0 t
        (idxList L.length tail) := by
  have ht' : SjBInv0 t := ht
  have hsend : ∀ {u : TCtl}, SjBInv0 u → u.owed = none →
      (u.pc = 2 ∨ u.pc = 4 ∨ u.pc = 6 ∨ u.pc = 9) →
      ∃ (tail : List Ev),
        (∀ e ∈ tail, SjTailForm e) ∧
        (∃ (k : Nat) (e : Ev), tail[k]? = some e ∧
          e = .send 0 ⟨1, 0, 1⟩ 0 false none) ∧ (∀ e ∈ tail, e ≠ .crash) ∧
        Thread (Execution.ofList (L ++ tail) dom0 dur) C hw 0 u
          (idxList L.length tail) := by
    intro u hu hu0 hupc
    obtain ⟨tickEv, touchEv, hth, htick, htouch⟩ :=
      sj0_thread_append_send hF hdom0 hL hu hupc hu0
    refine ⟨[.send 0 ⟨1, 0, 1⟩ 0 false none, tickEv, touchEv], ?_,
      ⟨0, _, rfl, rfl⟩, ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · intro e he hcr
      subst hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [htick, htouch] at he
      simp only [reduceCtorEq, or_false] at he
  rcases hpcs with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- const: tick, touch, send.
    obtain ⟨tickEv, touchEv, tick2, touch2, hth, htick, htouch, htick2, htouch2⟩ :=
      sj0_thread_append_const hF hdom0 hL ht' hown hpc
    refine ⟨[tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2], ?_, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
      · exact Or.inl rfl
      · rw [htick2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact ⟨2, _, rfl, rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [htick, htouch, htick2, htouch2] at he
      simp only [reduceCtorEq, or_false] at he
  · obtain ⟨tail, hforms, hsync, hnoc, hth⟩ :=
      hsend ht' hown (Or.inl hpc)
    exact ⟨tail, hforms, hsync, hnoc, hth⟩
  · -- spawn: spawn, tick, touch, send.
    obtain ⟨tickEv, touchEv, tick2, touch2, hth, htick, htouch, htick2, htouch2⟩ :=
      sj0_thread_append_spawn hF hdom0 hL ht' hown hpc
    refine ⟨[.spawn 0 1 0, tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none,
      tick2, touch2], ?_, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
      · exact Or.inl rfl
      · rw [htick2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact ⟨3, _, rfl, rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [htick, htouch, htick2, htouch2] at he
      simp only [reduceCtorEq, or_false] at he
  · obtain ⟨tail, hforms, hsync, hnoc, hth⟩ :=
      hsend ht' hown (Or.inr (Or.inl hpc))
    exact ⟨tail, hforms, hsync, hnoc, hth⟩
  · -- join: join, tick, touch, send.
    obtain ⟨tickEv, touchEv, tick2, touch2, hth, htick, htouch, htick2, htouch2⟩ :=
      sj0_thread_append_join hF hdom0 hL ht' hown hpc
    refine ⟨[.join 0 1, tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none,
      tick2, touch2], ?_, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
      · exact Or.inl rfl
      · rw [htick2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact ⟨3, _, rfl, rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [htick, htouch, htick2, htouch2] at he
      simp only [reduceCtorEq, or_false] at he
  · obtain ⟨tail, hforms, hsync, hnoc, hth⟩ :=
      hsend ht' hown (Or.inr (Or.inr (Or.inl hpc)))
    exact ⟨tail, hforms, hsync, hnoc, hth⟩
  · -- jump: tick, touch, send.
    obtain ⟨tickEv, touchEv, tick2, touch2, hth, htick, htouch, htick2, htouch2⟩ :=
      sj0_thread_append_jump hF hdom0 hL ht' hown (Or.inl hpc)
    refine ⟨[tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2], ?_, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
      · exact Or.inl rfl
      · rw [htick2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact ⟨2, _, rfl, rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [htick, htouch, htick2, htouch2] at he
      simp only [reduceCtorEq, or_false] at he
  · obtain ⟨tail, hforms, hsync, hnoc, hth⟩ :=
      hsend ht' hown (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
    exact ⟨tail, hforms, hsync, hnoc, hth⟩
  · obtain ⟨tail, hforms, hsync, hnoc, hth⟩ :=
      hsend ht' hown (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
    exact ⟨tail, hforms, hsync, hnoc, hth⟩
  · obtain ⟨tickEv, touchEv, tick2, touch2, hth, htick, htouch, htick2, htouch2⟩ :=
      sj0_thread_append_jump hF hdom0 hL ht' hown (Or.inr hpc)
    refine ⟨[tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2], ?_, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
      · exact Or.inl rfl
      · rw [htick2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact ⟨2, _, rfl, rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [htick, htouch, htick2, htouch2] at he
      simp only [reduceCtorEq, or_false] at he

  end Gabbro.Core.Goal.M1.Spawn5
