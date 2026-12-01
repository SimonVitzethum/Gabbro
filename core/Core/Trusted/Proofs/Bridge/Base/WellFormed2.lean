module

public import Core.Trusted.Proofs.Bridge.Base.WellFormed

/-
  The invariant `WInv` survives every admitted step, so the reading of an admitted reference run is a
  well-formed execution of B.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep)

theorem event_eq_spawn {rd : Reader} {r : Step} {c c' d : Nat} (h : rd.event r = Ev.spawn c c' d) :
    r = .spawn c c' d := by
  cases r with
  | spawn a b e =>
      simp only [Reader.event, Ev.spawn.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem event_eq_endCtx {rd : Reader} {r : Step} {c : Nat} (h : rd.event r = Ev.endCtx c) :
    r = .endCtx c := by
  cases r with
  | endCtx a =>
      simp only [Reader.event, Ev.endCtx.injEq] at h
      subst h
      rfl
  | _ => cases h

theorem event_eq_ask {rd : Reader} {r : Step} {c q : Nat} (h : rd.event r = Ev.ask c q) : r = .ask c q := by
  cases r with
  | ask a b =>
      simp only [Reader.event, Ev.ask.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem event_eq_recv {rd : Reader} {r : Step} {c : Nat} {m : Message} (h : rd.event r = Ev.recv c m) :
    ∃ m0, r = .recv c m0 ∧ m = toMessage m0 := by
  cases r with
  | recv a m0 =>
      simp only [Reader.event, Ev.recv.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m0, rfl, rfl⟩
  | _ => cases h

theorem event_eq_join {rd : Reader} {r : Step} {c c' : Nat} (h : rd.event r = Ev.join c c') :
    r = .join c c' := by
  cases r with
  | join a b =>
      simp only [Reader.event, Ev.join.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem asked_apply_cases {s : State} {r : Step} {q : Nat} (h : q ∈ (Step.apply s r).asked) :
    q ∈ s.asked ∨ ∃ c, r = .ask c q := by
  cases r with
  | ask c q0 =>
      rcases List.mem_append.mp h with h1 | h1
      · exact Or.inl h1
      · rw [List.mem_singleton] at h1
        subst h1
        exact Or.inr ⟨c, rfl⟩
  | _ => exact Or.inl h

theorem accesses_next {rd : Reader} {n : Nat} {r : Step} {x : Nat} (h : x ∈ (rd.next n r).accesses) :
    x ∈ rd.accesses ∨ x = n := by
  cases r with
  | access c via ev a dur =>
      rcases List.mem_append.mp h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_singleton.mp h1)
  | _ => exact Or.inl h

theorem len_append_one {L : List Ev} {e : Ev} : (L ++ [e]).length = L.length + 1 := by
  simp only [List.length_append, List.length_cons, List.length_nil]

/-- An admitted step keeps the invariant behind forward synchronisation. -/
theorem wInv_step {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {P : List Ev} {rd : Reader} {k : Book} {r : Step}
    {d : Nat} {budget : Domain → Option Nat} (hw : WInv d0 m0 P rd k)
    (hg : stepGuarantees d budget rd.state r) (hadm : admitted k rd.state r = true) :
    WInv d0 m0 (P ++ [rd.event r]) (rd.next P.length r) (k.update r) := by
  have hstep := adm_step hadm
  have hacc : ∀ c via ev a dur, r = .access c via ev a dur → ev.ctx = c := by
    intro c via ev a dur hr
    subst hr
    simp only [admittedStep, Bool.and_eq_true] at hstep
    exact Gabbro.Core.Model.holds_of_decide hstep.2
  have hask : askProvenanceAt rd.state r := hg.2.2.2.2.2.2.2.2.1
  have rfNew : ∀ h e a dd i, rd.event r = .access h e a dd → e.rf = some i → i < P.length := by
    intro h e a dd i heq hrf
    obtain ⟨c, via, ev, ab, rfl, hre⟩ := event_access heq
    rw [hre] at hrf
    obtain ⟨kk, _, hk⟩ := Option.bind_eq_some_iff.mp hrf
    exact hw.accBelow i (List.mem_of_getElem? hk)
  have hlast : (P ++ [rd.event r])[P.length]? = some (rd.event r) := get_append_len
  have noSelf : ¬ Sw (Execution.ofList (P ++ [rd.event r]) d0 m0) P.length P.length := by
    intro hsw
    rcases hsw with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, _, _, _, hrf⟩ | ⟨hlt, _⟩ |
        ⟨c, c', dd, ev, hi, hj, hc⟩ | ⟨c, c', hi, hj⟩ | ⟨c, c', mm, q, hi, hj, _⟩
    · have hj2 := Option.some.inj (hlast.symm.trans hj)
      exact Nat.lt_irrefl _ (rfNew h2 e2 a2 d2 _ hj2 hrf)
    · exact Nat.lt_irrefl _ hlt
    · have hi2 := Option.some.inj (hlast.symm.trans hi)
      have hj2 := Option.some.inj (hlast.symm.trans hj)
      have hr := event_eq_spawn hi2
      subst hr
      have hnot := Gabbro.Core.Model.holds_of_decide (by
        simp only [admittedStep, Bool.and_eq_true] at hstep
        exact hstep.2)
      have hin : c ∈ k.started := (adm_actor hadm (by intro h; cases h)).1
      rw [← hj2] at hc
      have hc' : c = c' := hc
      exact hnot (hc' ▸ hin)
    · have hi2 := hlast.symm.trans hi
      have hj2 := hlast.symm.trans hj
      rw [hi2] at hj2
      cases hj2
    · have hi2 := hlast.symm.trans hi
      have hj2 := hlast.symm.trans hj
      rw [hi2] at hj2
      cases hj2
  have noOut : ∀ j, j < P.length → ¬ Sw (Execution.ofList (P ++ [rd.event r]) d0 m0) P.length j := by
    intro j hjl hsw
    have gj : (P ++ [rd.event r])[j]? = P[j]? := get_append_lt hjl
    rcases hsw with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, _, _, _, hrf⟩ | ⟨hlt, _⟩ |
        ⟨c, c', dd, ev, hi, hj, hc⟩ | ⟨c, c', hi, hj⟩ | ⟨c, c', mm, q, hi, hj, hq⟩
    · exact Nat.lt_asymm hjl (hw.rfBelow j h2 e2 a2 d2 _ (gj.symm.trans hj) hrf)
    · exact Nat.lt_asymm hjl hlt
    · have hi2 := Option.some.inj (hlast.symm.trans hi)
      have hr := event_eq_spawn hi2
      subst hr
      have hnot := Gabbro.Core.Model.holds_of_decide (by
        simp only [admittedStep, Bool.and_eq_true] at hstep
        exact hstep.2)
      rcases hw.ctxStarted j ev (gj.symm.trans hj) with hcr | hst
      · subst hcr
        exact hnot (hc ▸ hw.zeroStarted)
      · exact hnot (hc ▸ hst)
    · have hi2 := Option.some.inj (hlast.symm.trans hi)
      have hr := event_eq_endCtx hi2
      subst hr
      have hend := hw.joinEnded j c c' (gj.symm.trans hj)
      have hnot := (adm_actor hadm (by intro h; cases h)).2
      rw [show (Step.endCtx c').ctx = c' from rfl, hend] at hnot
      cases hnot
    · have hi2 := Option.some.inj (hlast.symm.trans hi)
      have hr := event_eq_ask hi2
      subst hr
      have hin := hw.recvAsked j c' mm (gj.symm.trans hj)
      rw [hq] at hin
      exact hask hin
  refine ⟨?_, ?_, started_update hw.zeroStarted, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h e a dd i hj hrf
    rcases get_append_cases hj with ⟨_, hj'⟩ | ⟨rfl, heq⟩
    · exact hw.rfBelow j h e a dd i hj' hrf
    · exact rfNew h e a dd i heq.symm hrf
  · intro j ev hj
    rcases get_append_cases hj with ⟨_, hj'⟩ | ⟨rfl, heq⟩
    · rcases hw.ctxStarted j ev hj' with h | h
      · exact Or.inl h
      · exact Or.inr (started_update h)
    · subst heq
      by_cases hc : r = .crash
      · subst hc
        exact Or.inl rfl
      · right
        rw [event_ctx hacc]
        exact started_update (adm_actor hadm hc).1
  · intro q hq
    rcases asked_apply_cases hq with hold | ⟨c, rfl⟩
    · obtain ⟨a, c, ha, hev⟩ := hw.askedEvent q hold
      refine ⟨a, c, ?_, ?_⟩
      · rw [len_append_one]
        exact Nat.lt_succ_of_lt ha
      · rw [get_append_lt ha]
        exact hev
    · refine ⟨P.length, c, ?_, hlast⟩
      rw [len_append_one]
      exact Nat.lt_succ_self _
  · intro j c m hj
    rcases get_append_cases hj with ⟨_, hj'⟩ | ⟨rfl, heq⟩
    · exact asked_apply (hw.recvAsked j c m hj')
    · obtain ⟨m0, rfl, rfl⟩ := event_eq_recv heq.symm
      exact asked_apply (s := rd.state) (r := .recv c m0) hask
  · intro j c c' hj
    rcases get_append_cases hj with ⟨_, hj'⟩ | ⟨rfl, heq⟩
    · exact ended_apply (hw.joinEnded j c c' hj')
    · have hr := event_eq_join heq.symm
      subst hr
      exact ended_apply hstep
  · intro x hx
    rw [len_append_one]
    rcases accesses_next hx with h | h
    · exact Nat.lt_succ_of_lt (hw.accBelow x h)
    · rw [h]
      exact Nat.lt_succ_self _
  · intro i j hsw
    obtain ⟨hi, hj⟩ := sw_events hsw
    rw [len_append_one] at hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjl | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
      · exact hw.swf i j (sw_restrict hsw hil hjl)
      · exact absurd hsw (noOut j hjl)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
      · exact hil
      · exact absurd hsw noSelf

end Gabbro.Core.Bridge
