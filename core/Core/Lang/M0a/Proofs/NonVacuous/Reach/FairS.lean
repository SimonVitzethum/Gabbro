module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Served
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Fit
public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Base
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Rest
public import Core.Trusted.Proofs.Platform.S.Stalls

/-
  Every image has a fair run (`fair_runS`): its threads, its write buffers and its cache are served, and where none of
  them can do anything a line leaves the cache. So an accepted text has one (`open_fairS`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- What a fair scheduler of S owes: a step of a thread, the write of its oldest store, the end of a flush. -/
abbrev DutyS : Type := Nat ⊕ Nat ⊕ Nat × Nat

def DutyS.num : DutyS → Nat
  | .inl k => Nat.pair 0 k
  | .inr (.inl k) => Nat.pair 1 k
  | .inr (.inr (k, a)) => Nat.pair 2 (Nat.pair k a)

theorem DutyS.num_inj : ∀ o o' : DutyS, o.num = o'.num → o = o'
  | .inl _, .inl _, h => by cases (Nat.pair_eq_pair.mp h).2; rfl
  | .inr (.inl _), .inr (.inl _), h => by cases (Nat.pair_eq_pair.mp h).2; rfl
  | .inr (.inr (_, _)), .inr (.inr (_, _)), h => by
    have h1 := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    cases h1.1; cases h1.2; rfl
  | .inl _, .inr (.inl _), h | .inl _, .inr (.inr (_, _)), h | .inr (.inl _), .inl _, h
  | .inr (.inl _), .inr (.inr (_, _)), h | .inr (.inr (_, _)), .inl _, h
  | .inr (.inr (_, _)), .inr (.inl _), h => by cases (Nat.pair_eq_pair.mp h).1

/-- The event does the duty. -/
def ServesS (e : S.SEv) : DutyS → Prop
  | .inl k => e.thread = some k
  | .inr (.inl k) => ∃ p, e = .drain k p
  | .inr (.inr (k, a)) => e = .flushDone k a

/-- The events of a fair scheduler: a duty, or a line that leaves the cache. -/
def dutyEv : S.SEv → Bool
  | .exec .. | .call .. | .flush .. | .trap .. | .wait .. | .stopNow .. | .miss .. => true
  | .drain .. | .flushDone .. | .evict .. => true
  | _ => false

theorem ServesS.duty {e : S.SEv} : ∀ {o : DutyS}, ServesS e o → dutyEv e = true
  | .inl _, h => by cases e <;> first | rfl | (cases h; done)
  | .inr (.inl _), h => by obtain ⟨p, rfl⟩ := h; rfl
  | .inr (.inr (_, _)), h => by cases h; rfl

theorem duty_inner {e : S.SEv} (h : dutyEv e = true) : innerEv e = true := by
  cases e <;> first | rfl | (cases h; done)

/-- Such an event is no fault and no crash. -/
theorem duty_plain {e : S.SEv} (h : dutyEv e = true) : (∀ a v, e ≠ .fault a v) ∧ (∀ k r v, e ≠ .glitch k r v) ∧
    (∀ k r v npc fl, e ≠ .glitchPc k r v npc fl) ∧ e ≠ .crash ∧ e ≠ .crashWarm := by
  refine ⟨fun _ _ h1 => ?_, fun _ _ _ h1 => ?_, fun _ _ _ _ _ h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩ <;>
    (rw [h1] at h; cases h)

/-- A flush that is under way stays so until it ends. -/
theorem flush_stays {code : Nat → Option S.SInstr} {os : S.Os} {hw : S.SHw} {s s' : S.SState} {e : S.SEv} {k a : Nat}
    (h : S.SStep code os hw s e s') (hp : dutyEv e = true) (hm : (k, a) ∈ s.flushing) (hn : e ≠ .flushDone k a) :
    (k, a) ∈ s'.flushing := by
  cases h <;> first
    | exact hm
    | exact List.mem_append_left _ hm
    | exact (List.mem_erase_of_ne fun h => hn (by cases h; rfl)).mpr hm
    | (cases hp; done)

/-- **Every image has a fair run without a step of the outside, a fault or a crash.** -/
theorem fair_runS (img : S.SImage) (os : S.Os) (hw : S.SHw) :
    ∃ st lb, S.InfRun img os hw st lb ∧ S.Fair img os hw st lb ∧ ∀ n, dutyEv (lb n) = true := by
  obtain ⟨st, lb, h1, h2, h3, h4⟩ := Served.fair_exists (num := DutyS.num) (step := S.SStep img.code os hw)
    (serves := ServesS)
    (quiet := fun e => e = .evict 0) DutyS.num_inj (fun s => ⟨.evict 0, _, .evict, rfl⟩) (S.SState.start os)
  have h5 : ∀ n, dutyEv (lb n) = true := fun n => (h3 n).elim (fun h => by rw [h]; rfl) fun ⟨_, h⟩ => h.duty
  refine ⟨st, lb, ⟨h1, h2, fun n => inner_keeps (List.all_eq_true.mpr fun q hq => ?_)⟩, ⟨fun k hk n => ?_,
    fun n k t ht hb => ?_, fun n k a hm => ?_⟩, h5⟩
  · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hq
    exact duty_inner (h5 m)
  · obtain ⟨m, h6, h7⟩ := h4 (.inl k) (fun n => by
      obtain ⟨m, h6, e, s', h7, h8⟩ := hk n
      exact ⟨m, h6, e, s', h7, h8⟩) n
    exact ⟨m, h6, .inl h7⟩
  · refine Classical.byContradiction fun hn => ?_
    have full : ∀ m, n ≤ m → ∃ t, (st m).threads k = some t ∧ t.buf ≠ [] := by
      intro m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      cases j with
      | zero => exact ⟨t, ht, hb⟩
      | succ j =>
        refine Classical.byContradiction fun h => hn ⟨n + j, ⟨0, []⟩, Nat.le_add_right _ _,
          .inr (.inr (.inr fun t' h6 => ?_))⟩
        exact Classical.byContradiction fun h7 => h ⟨t', h6, h7⟩
    obtain ⟨m, h6, p, h7⟩ := h4 (.inr (.inl k)) (fun n' => by
      obtain ⟨t', h6, h7⟩ := full (max n n') (Nat.le_max_left _ _)
      obtain ⟨p, rest, h8⟩ := List.exists_cons_of_ne_nil h7
      exact ⟨_, Nat.le_max_right _ _, _, _, .drain h6 h8, p, rfl⟩) n
    exact hn ⟨m, p, h6, .inl h7⟩
  · refine Classical.byContradiction fun hn => ?_
    have on : ∀ j, (k, a) ∈ (st (n + j)).flushing := by
      intro j
      induction j with
      | zero => exact hm
      | succ j ih => exact flush_stays (h2 (n + j)) (h5 _) ih fun h => hn ⟨_, Nat.le_add_right _ _, .inl h⟩
    obtain ⟨m, h6, h7⟩ := h4 (.inr (.inr (k, a))) (fun n' =>
      ⟨n + n', Nat.le_add_left _ _, _, _, .flushDone (on n'), rfl⟩) n
    exact hn ⟨m, h6, .inl h7⟩

/-- **A fair run on S of an accepted text.** -/
theorem open_fairS : ∃ p os hw st lb n k t, stage.accepts p ∧ stage.hwOkS p hw ∧ hw.faults = false ∧
    hw.cpuFaults = false ∧ S.OsOk (stage.scontract p) os ∧ os.fairSched = true ∧ 0 < os.fairBound ∧
    19 ∈ stage.rowsOfS p ∧ S.InfRun (stage.simage p) os hw st lb ∧ S.Fair (stage.simage p) os hw st lb ∧
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v) ∧
      (∀ k r v npc fl, lb m ≠ .glitchPc k r v npc fl) ∧ lb m ≠ .crash ∧ lb m ≠ .crashWarm) ∧
    (st n).threads k = some t ∧ t.done = false := by
  have ha := Prog.asker_ok.toOk.accepts
  obtain ⟨st, lb, h1, h2, h3⟩ := fair_runS (stage.simage Prog.asker.text) (textHost Prog.asker.text)
    (openHw Prog.asker.text)
  refine ⟨_, _, _, st, lb, 0, 0, S.Thread.start (textHost Prog.asker.text).startRegs
    (textHost Prog.asker.text).startFlags, ha, open_ok ha, rfl, rfl, host_ok stage _, rfl, Nat.one_pos,
    goal_always stage (fun _ => rfl) _ ha 19 (.tail _ (.tail _ (.head _))), h1, h2,
    ⟨0, fun m _ => duty_plain (h3 m)⟩, ?_, rfl⟩
  rw [h1.1]
  rfl

end Gabbro.Core.Lang.M0a
