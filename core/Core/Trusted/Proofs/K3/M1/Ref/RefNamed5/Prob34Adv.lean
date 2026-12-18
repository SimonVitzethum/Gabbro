module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34Thread2
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The adversaries against the probabilistic guarantees over B for the shared
  privacy/guessing body (NV:292 kinds `3` and `4`): every prefix execution is
  an execution of B, and the adversary extending the reached execution by the
  next event of the shared run (with the private answer of payload `forced`,
  or the drawn payload read back from the reached execution) is valid, once
  per ask and blind.
-/

/-- The event list read off an execution: its events below its size. -/
def evListOf (x : Execution) : List Ev :=
  (List.range x.size).map (fun i => (x.event i).getD (ev34val 0 i))

theorem evListOf_x34 (v n : Nat) : evListOf (x34 v n) = evs34 v n := by
  apply List.ext_getElem
  · simp only [evListOf, evs34, List.length_map, List.length_range, x34_size]
  · intro i hi _
    have hin : i < n := by
      simpa only [evListOf, List.length_map, List.length_range, x34_size] using hi
    simp only [evListOf, evs34, List.getElem_map, List.getElem_range, x34_event_lt hin,
      Option.getD_some]

theorem evListOf_length (x : Execution) : (evListOf x).length = x.size := by
  simp only [evListOf, List.length_map, List.length_range]

/-- Every prefix execution is a B execution of a text with the shared body. -/
theorem execsB34_of {M : CodeModel} {h : Hw} {t : String} {b v : Nat}
    (hask : (M.code t).instr b = some (.ask 0))
    (htake : (M.code t).instr (b + 1) = some (.take 1 0))
    (hmp : (M.code t).instr (b + 2) = some (.msgPayload 2 1))
    (hsend : (M.code t).instr (b + 3) = some (.send 0 2 0 0 false none))
    (hjump : (M.code t).instr (b + 4) = some (.jump (b + 3)))
    (hentry : (M.code t).entry 0 = b)
    (hout : ∀ c, (M.decl t).outside c = false)
    (hdom : ∀ c, M.initDom t c = 0)
    (hdurable : durableOfText t = none)
    (hqlab : ∀ q, (M.decl t).qlabel q = if q = 0 then 1 else 0)
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) (hv : v < 2 ^ 64) (N : Nat) :
    M.execsB t h (x34 v N) := by
  refine ⟨⟨x34_wellFormed v N, ?_, runtime34 v N,
    fun i l val hi => (no34_fault hi).elim,
    fun i hi => (no34_crash hi).elim,
    fun _ => mca34 hout,
    fun i cell w hi => (no34_noise hi).elim,
    fun i l hi => (no34_writeBack hi).elim,
    fun i l hi => (no34_drainDev hi).elim,
    fun i hh e hi => (no34_devWrite hi).elim, ?_, rfl⟩,
    ?_, ?_, fun i hh e a d hi _ => (no34_access hi).elim,
    fun i l val hi => (no34_fault hi).elim,
    fun i c bs sz g o l kk p du ly shp hi => (no34_alloc hi).elim⟩
  · funext c
    exact (hdom c).symm
  · intro c
    by_cases hc : c = 0
    · subst hc
      refine ⟨pairs34 v N, eventsOf34_zero v N, fun _ => ⟨?_, fun hne => (hne rfl).elim,
        fun j c₀ hs hj => (no34_preempt hj).elim,
        fun j c₀ hs hj => (no34_preempt hj).elim⟩,
        fun ho => by rw [hout 0] at ho; cases ho⟩
      exact thread34 hdur htouch htc hask htake hmp hsend hjump hentry hv
    · refine ⟨[], eventsOf34_ne hc, fun _ => ⟨Thread.done _,
        fun _ p hp => absurd hp List.not_mem_nil,
        fun j c₀ hs hj => (no34_preempt hj).elim,
        fun j c₀ hs hj => (no34_preempt hj).elim⟩,
        fun ho => by rw [hout c] at ho; cases ho⟩
  · rw [hdurable]
    rfl
  · intro i c m hi
    obtain ⟨-, he⟩ := x34_event_cases hi
    have hc : c = 0 := by
      show (Ev.recv c m).ctx = 0
      rw [he]
      exact (ev34val_ctx v i).1
    subst hc
    obtain ⟨-, rfl⟩ := recv34_cases hi
    refine ⟨?_, hv⟩
    show (1 : Nat) = (M.decl t).qlabel 0
    simp only [hqlab 0, ↓reduceIte]

/-- From index `4` on, the first answer of a prefix execution is its payload. -/
theorem firstAnswer_x34 {v n : Nat} (hn : 4 ≤ n) :
    (x34 v n).firstAnswer 0 = some v := by
  have h3 : 3 < n := Nat.lt_of_lt_of_le (by decide) hn
  simp only [Execution.firstAnswer, x34_size]
  rw [List.findSome?_eq_some_iff]
  refine ⟨[0, 1, 2], 3, (List.range (n - 4)).map (· + 4), ?_, ?_, ?_⟩
  · show List.range n = [0, 1, 2] ++ 3 :: (List.range (n - 4)).map (· + 4)
    have e : n = 4 + (n - 4) := (Nat.add_sub_cancel' hn).symm
    rw [e, List.range_add]
    simp only [List.range_succ, List.range_zero, List.cons_append, List.nil_append,
      Nat.add_sub_cancel_left]
    rw [show (fun x => 4 + x) = (fun x => x + 4) from funext fun x => Nat.add_comm 4 x]
  · rw [x34_event_lt h3]
    simp only [show ev34val v 3 = recvEv34 v from rfl, recvEv34, ↓reduceIte]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [x34_event_lt (Nat.lt_of_lt_of_le (by decide) hn)]
      simp only [show ev34val v 0 = askEv34 from rfl, askEv34]
    · rw [x34_event_lt (Nat.lt_of_lt_of_le (by decide) hn)]
      simp only [show ev34val v 1 = tickEv34 from rfl, tickEv34]
    · rw [x34_event_lt (Nat.lt_of_lt_of_le (by decide) hn)]
      simp only [show ev34val v 2 = touchEv34 from rfl, touchEv34]

/-- Outside the answer and send positions the event does not depend on the
    anomaly payload parameter. -/
theorem ev34val_indep {k : Nat} (hk3 : k ≠ 3)
    (hks : ¬ (8 ≤ k ∧ (k - 8) % 5 = 0)) (v : Nat) :
    ev34val 0 k = ev34val v k := by
  by_cases hk0 : k = 0
  · subst hk0; rfl
  · by_cases hk1 : k = 1
    · subst hk1; rfl
    · by_cases hk2 : k = 2
      · subst hk2; rfl
      · by_cases hk3' : k = 3
        · subst hk3'; exact absurd rfl hk3
        · by_cases hk4 : k = 4
          · subst hk4; rfl
          · by_cases hk5 : k = 5
            · subst hk5; rfl
            · by_cases hk6 : k = 6
              · subst hk6; rfl
              · by_cases hk7 : k = 7
                · subst hk7; rfl
                · have h8 : 8 ≤ k := by omega
                  rw [ev34val_ge8 (v := 0) h8, ev34val_ge8 (v := v) h8]
                  by_cases hm0 : (k - 8) % 5 = 0
                  · exfalso
                    exact hks ⟨h8, hm0⟩
                  · by_cases hm1 : (k - 8) % 5 = 1
                    · simp only [hm1]
                    · by_cases hm2 : (k - 8) % 5 = 2
                      · simp only [hm2]
                      · by_cases hm3 : (k - 8) % 5 = 3
                        · simp only [hm3]
                        · have hm4 : (k - 8) % 5 = 4 := by
                            have hlt : (k - 8) % 5 < 5 :=
                              Nat.mod_lt _ (Nat.zero_lt_succ 4)
                            cases h : (k - 8) % 5 with
                            | zero => exact absurd h hm0
                            | succ n =>
                              cases n with
                              | zero => exact absurd h hm1
                              | succ n =>
                                cases n with
                                | zero => exact absurd h hm2
                                | succ n =>
                                  cases n with
                                  | zero => exact absurd h hm3
                                  | succ n =>
                                    cases n with
                                    | zero => rfl
                                    | succ n =>
                                      rw [h] at hlt
                                      exact absurd hlt
                                        (Nat.not_lt_of_le (Nat.le_add_left 5 n))
                          simp only [hm4]

/-- The next event the adversary adds after the execution `x` at size `n`:
    the private answer with the forced payload when nothing was answered yet,
    the send of the answer that arrived, else the shared run's event. -/
def advStep34 (x : Execution) (n forced : Nat) : Ev :=
  if n = 3 then .recv 0 ⟨0, 1, if x.answersTo 0 = 0 then forced else 0⟩
  else if 8 ≤ n ∧ (n - 8) % 5 = 0 then
    .send 0 ⟨0, 1, (x.firstAnswer 0).getD 0⟩ 0 false none
  else ev34val 0 n

/-- The adversary extending the reached execution by its next shared event. -/
def adv34 (forced : Nat) (dom0 : Ctx → Nat) (h : List Execution) : Execution :=
  Execution.ofList (evListOf (lastExec dom0 h) ++
    [advStep34 (lastExec dom0 h) (lastExec dom0 h).size forced])
    dom0 (lastExec dom0 h).durRegion

theorem adv34_size (forced : Nat) (dom0 : Ctx → Nat) (h : List Execution) :
    (adv34 forced dom0 h).size = (lastExec dom0 h).size + 1 := by
  simp only [adv34, ofList_size, List.length_append, evListOf_length,
    List.length_singleton]

theorem newEvent_adv34 (forced : Nat) (dom0 : Ctx → Nat) (h : List Execution) :
    newEvent dom0 h (adv34 forced dom0 h) =
      some (advStep34 (lastExec dom0 h) (lastExec dom0 h).size forced) := by
  have hlt : (lastExec dom0 h).size < (adv34 forced dom0 h).size := by
    rw [adv34_size]
    exact Nat.lt_succ_self _
  rw [newEvent, if_pos hlt]
  rw [adv34_size]
  show (adv34 forced dom0 h).event ((lastExec dom0 h).size + 1 - 1) = _
  simp only [Nat.add_sub_cancel]
  show (evListOf (lastExec dom0 h) ++
    [advStep34 (lastExec dom0 h) (lastExec dom0 h).size forced])[(lastExec dom0 h).size]? =
    some (advStep34 (lastExec dom0 h) (lastExec dom0 h).size forced)
  rw [← evListOf_length, List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem?_singleton]
  split
  · rfl
  · rename_i hneg
    exact (hneg True.intro).elim

theorem advStep34_x34 {v k forced : Nat} (hv : forced = v) :
    advStep34 (x34 v k) k forced = ev34val v k := by
  rw [hv]
  unfold advStep34
  by_cases hk3 : k = 3
  · subst hk3
    have hans : (x34 v 3).answersTo 0 = 0 := rfl
    simp only [hans, ↓reduceIte, show ev34val v 3 = recvEv34 v from rfl, recvEv34]
  · by_cases hks : 8 ≤ k ∧ (k - 8) % 5 = 0
    · simp only [hk3, hks, ↓reduceIte, firstAnswer_x34 (Nat.le_trans (by decide) hks.1)]
      rw [show ev34val v k = sendEv34 v from by
        simp only [ev34val_ge8 hks.1, hks.2]]
      rfl
    · simp only [hk3, hks, ↓reduceIte]
      exact ev34val_indep hk3 hks v

end Gabbro.Core.Goal.M1.RefNamed
