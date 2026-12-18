module
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB28
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB30
import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The runtime and execution facts of `k3m1_nv230_j33` (`ListsB29`): the crash
  state `xCrashB11` is a runtime state in which the `rB11` execution runs.
-/

/-- The crash state of `rB11` satisfies the runtime conditions. -/
theorem k3m1_nv230_j33_runtime : Runtime xCrashB11 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro a b s g o l kd p hc
        obtain ⟨c, du, ly, _, ha⟩ := hc
        have h2 := pow64_ge_512
        obtain ⟨-, hs, hb⟩ := crashB11_allocEv ha; omega
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 hc2 hne _ _
        obtain ⟨c, du, ly, _, ha1⟩ := hc1; obtain ⟨c', du', ly', _, ha2⟩ := hc2
        obtain ⟨ha1i, hs1, -⟩ := crashB11_allocEv ha1; obtain ⟨ha2i, hs2, -⟩ := crashB11_allocEv ha2
        rcases ha1i with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases ha2i with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd rfl hne
        · refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
          exact ⟨12, rfl,
            ofList_wellFormed_any.crashIn 12 2 rfl (by omega),
            ofList_wellFormed_any.crashOut 12 15 rfl ⟨allocEvB11, rfl⟩ (by omega)⟩
        · refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
          exact ⟨12, rfl,
            ofList_wellFormed_any.crashIn 12 2 rfl (by omega),
            ofList_wellFormed_any.crashOut 12 15 rfl ⟨allocEvB11, rfl⟩ (by omega)⟩
        · exact absurd rfl hne
    · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne ha hb
      obtain ⟨ha1, -, -⟩ := crashB11_allocEv ha; obtain ⟨ha2, -, -⟩ := crashB11_allocEv hb
      rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ha2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact absurd rfl hne
      · omega
      · omega
      · exact absurd rfl hne
    · intro j hh e a d w hj
      exact (crashB11_no_access hj).elim
    · intro j hh e a d w hj
      exact (crashB11_no_access hj).elim
    · intro i j c c' l r r' hi; exact (crashB11_no_lockAcquire hi).elim
    · intro j hh e a d hj
      exact (crashB11_no_access hj).elim
    · intro k i hk hi1 hik
      have hk10 : k = 12 := by
        have hc := evsCrashB11_cases hk
        rcases hc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ <;>
          first
            | rfl
            | simp only [tickEvN, touchEvN, allocEv16, allocEvB11, spawnEvB11, freeEvB11,
                tickEvB11, touchEvB11, reduceCtorEq] at hcase
      subst hk10
      by_cases hlt : i < 12
      · exact Or.inl (ofList_wellFormed_any.crashIn 12 i rfl hlt)
      · have hgt : 12 < i := by omega
        have hi24 : i < evsCrashB11.length := hi1
        refine Or.inr (ofList_wellFormed_any.crashOut 12 i rfl
          ⟨evsCrashB11[i]'hi24, ?_⟩ hgt)
        rw [ofList_event]; exact List.getElem?_eq_getElem hi24
    · intro i j c c' l hi; exact (crashB11_no_lockWait hi).elim
    · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1; exact (crashB11_no_lockWait hw1).elim
    · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
        fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
        fun i j _ _ hb => ofList_wellFormed_any.hbForward i j hb, ?_⟩
      · intro i j _ _ hij
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact Or.inl h
        · exact absurd h hij
        · exact Or.inr h
      · intro j hh e a d w v hj
        exact (crashB11_no_access hj).elim
    · intro j c c' hj; exact (crashB11_no_join hj).elim
    · intro a c l r ha; exact (crashB11_no_lockAcquire ha).elim
    · intro w₁ w₂ c l hw1; exact (crashB11_no_lockWait hw1).elim

/-- The `rB11` execution over the crash hardware state, from its thread,
    outside, domain, durable and runtime facts. -/
theorem k3m1_nv230_j33_execs {M : CodeModel} {h' : Hw} (hmcaE : h'.mca = false) (hcrashes : h'.crashes = true)
    (hdoms : ∀ c, M.initDom rB11 c = 0) (hdurable : durableOfText rB11 = none)
    (houtall : ∀ c, (M.decl rB11).outside c = false)
    (hruntime : Runtime xCrashB11)
    (hthread0 : Thread xCrashB11 (M.code rB11) h' 0 (TCtl.init (M.code rB11) 0)
      ((idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN,
          touchEvN, spawnEvB11, tickEvN, touchEvN]) ++ [(12, Ev.crash)] ++
        (idxFrom 13 [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN,
          touchEvN, spawnEvB11, tickEvN, touchEvN])))
    (hthread1 : Thread xCrashB11 (M.code rB11) h' 1 (TCtl.init (M.code rB11) 1)
      ([(12, Ev.crash)] ++ (idxFrom 25 [freeEvB11, tickEvB11, touchEvB11])))
    : M.execsB rB11 h' xCrashB11 := by
    refine ⟨⟨?_, ?_, hruntime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact ofList_wellFormed_any
    · funext c
      show (0 : Nat) = M.initDom rB11 c
      exact (hdoms c).symm
    · intro i l v hi
      exact (crashB11_no_fault hi).elim
    · intro i _
      exact hcrashes
    · intro hm
      rw [show h'.mca = false from hmcaE] at hm; cases hm
    · intro i cell w hi
      exact (crashB11_no_noise hi).elim
    · intro i l hi
      have hce : False := by
        have hc := evsCrashB11_cases hi
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [freeEvB11, tickEvB11, touchEvB11, allocEv16, allocEvB11, spawnEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      exact hce.elim
    · intro i l hi
      have hce : False := by
        have hc := evsCrashB11_cases hi
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [freeEvB11, tickEvB11, touchEvB11, allocEv16, allocEvB11, spawnEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      exact hce.elim
    · intro i hh e hi
      have hce : False := by
        have hc := evsCrashB11_cases hi
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [freeEvB11, tickEvB11, touchEvB11, allocEv16, allocEvB11, spawnEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      exact hce.elim
    · intro c
      by_cases hc0 : c = 0
      · subst hc0
        refine ⟨(idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN,
            touchEvN, tickEvN, touchEvN, spawnEvB11, tickEvN, touchEvN]) ++ [(12, Ev.crash)] ++
          (idxFrom 13 [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN]), heventsCrash0, ?_, ?_⟩
        · intro _
          refine ⟨hthread0, ?_, ?_, ?_⟩
          · intro hcontra
            exact (hcontra rfl).elim
          · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
          · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
        · intro hout
          rw [houtall 0] at hout; cases hout
      · by_cases hc1 : c = 1
        · subst hc1
          refine ⟨[(12, Ev.crash)] ++ (idxFrom 25 [freeEvB11, tickEvB11, touchEvB11]),
            heventsCrash1, ?_, ?_⟩
          · intro _
            refine ⟨hthread1, ?_, ?_, ?_⟩
            · intro _ p hp hpne
              rcases List.mem_append.mp hp with hp | hp
              · have hpeq : p = (12, Ev.crash) := List.mem_singleton.mp hp
                subst hpeq; exact (hpne rfl).elim
              · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
                have hjlen : j < 3 := (List.getElem_of_getElem? hj).1
                have hevm : e ∈ [freeEvB11, tickEvB11, touchEvB11] :=
                  List.mem_of_getElem? hj
                have hevq : evsCrashB11[25 + j]? = some e := by
                  have hbound : 25 ≤ 25 + j := by omega
                  show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN,
                      touchEvN, tickEvN, touchEvN, spawnEvB11, tickEvN, touchEvN] ++ [Ev.crash] ++
                    [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
                      spawnEvB11, tickEvN, touchEvN] ++
                    [freeEvB11, tickEvB11, touchEvB11])[25 + j]? = some e
                  rw [List.getElem?_append_right hbound]
                  simpa only [List.length_append, List.length_cons, List.length_nil,
                    Nat.add_sub_cancel_left] using hj
                refine ⟨22, 0, 0, rfl, ?_, ?_⟩
                · refine Hb.sw (Or.inr (Or.inr (Or.inl
                    ⟨0, 1, 0, e, by omega, rfl, hevq, ?_, ?_⟩)))
                  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                      or_false] at hevm
                    rcases hevm with rfl | rfl | rfl <;> rfl
                  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                      or_false] at hevm
                    rcases hevm with rfl | rfl | rfl <;> rfl
                · rintro ⟨k, hk, h1, -⟩
                  have hk10 : k = 12 := by
                    have hc := evsCrashB11_cases hk
                    rcases hc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
                      first
                        | rfl
                        | simp only [tickEvN, touchEvN, allocEv16, allocEvB11, spawnEvB11,
                            freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hcase
                  subst hk10; exact absurd (ofList_wellFormed_any.hbForward 22 12 h1) (by omega)
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
          · intro hout
            rw [houtall 1] at hout; cases hout
        · refine ⟨[(12, Ev.crash)], heventsCrashOther hc0 hc1, ?_, ?_⟩
          · intro _
            refine ⟨Thread.crash (Thread.done _), ?_, ?_, ?_⟩
            · intro _ p hp hpne
              have hpeq : p = (12, Ev.crash) := List.mem_singleton.mp hp
              subst hpeq; exact (hpne rfl).elim
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
          · intro hout
            rw [houtall c] at hout; cases hout
    · show (none : Option (Nat × Nat)) = durableOfText rB11
      exact hdurable.symm
    · intro i c m hi; exact (crashB11_no_recv hi).elim
    · intro i hh e a d hi _; exact (crashB11_no_access hi).elim
    · intro i l v hi; exact (crashB11_no_fault hi).elim
    · intro i c base size gen owner label kind purpose du ly shp hi hout
      have hc0 : c = 0 := by
        have hc := evsCrashB11_cases hi
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [allocEv16, Ev.alloc.injEq] at hcase
          obtain ⟨rfl, -⟩ := hcase; rfl
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [spawnEvB11, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [allocEvB11, Ev.alloc.injEq] at hcase
          obtain ⟨rfl, -⟩ := hcase; rfl
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [spawnEvB11, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [freeEvB11, reduceCtorEq] at hcase
        · simp only [tickEvB11, reduceCtorEq] at hcase
        · simp only [touchEvB11, reduceCtorEq] at hcase
      subst hc0; rw [houtall 0] at hout; cases hout
end Gabbro.Core.Goal.M1.RefAB3
