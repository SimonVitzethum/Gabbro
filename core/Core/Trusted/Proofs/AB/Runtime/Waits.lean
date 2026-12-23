module

public import Core.Trusted.Proofs.AB.Runtime.Join
public import Core.Trusted.Proofs.AB.Runtime.Tickets
public import Core.Trusted.Proofs.AB.Runtime.Reads

/-
  The waits for a lock in the reading of a run of A: before every acquisition the context waited for the
  lock since its last acquisition and the last crash, and between two waits of one context for one lock
  lies an acquisition or a crash. A context draws a ticket by waiting, an acquisition or a crash returns it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem readStep_lockAcquire_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {l : Lock} {rank : Nat}
    (hr : readStep s evs r = .lockAcquire c l rank) : r = .lockAcquire c l rank := by
  cases r with
  | lockAcquire => cases hr; rfl
  | _ => cases hr

theorem readStep_lockWait_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {l : Lock}
    (hr : readStep s evs r = .lockWait c l) : r = .lockWait c l := by
  cases r with
  | lockWait => cases hr; rfl
  | _ => cases hr

/-- A context holding a ticket for a lock waited for it since its last acquisition and the last crash. -/
theorem ticket_some_origin (dom : Ctx → Domain) (run : Run) (c : Ctx) (l : Lock)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ t, ((State.empty dom dR).after (run.take n)).ticket c l = some t →
      ∃ w, w < n ∧ run[w]? = some (.lockWait c l) ∧ ∀ k, w < k → k < n →
        run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm ∧ ∀ r, run[k]? ≠ some (.lockAcquire c l r) := by
  intro n
  induction n with
  | zero =>
    intro _ t h
    cases h
  | succ n ih =>
    intro hn t h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    have hget : run[n]? = some run[n] := List.getElem?_eq_getElem hnl
    rcases apply_ticket ((State.empty dom dR).after (run.take n)) run[n] (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) c l with h1 | ⟨hw, _⟩ | ⟨rank, ha, hnone⟩ | hcr
    · rw [h1] at h
      obtain ⟨w, hw, hrw, hbet⟩ := ih (by omega) t h
      refine ⟨w, by omega, hrw, fun k hk1 hk2 => ?_⟩
      by_cases hkn : k = n
      · subst hkn
        refine ⟨fun hc => ?_, fun hc => ?_, fun r hr => ?_⟩
        · rw [hget] at hc
          have hc' := Option.some.inj hc
          rw [← h1, hc'] at h
          cases h
        · rw [hget] at hc
          have hc' := Option.some.inj hc
          rw [← h1, hc'] at h
          cases h
        · rw [hget] at hr
          have hr' := Option.some.inj hr
          rw [hr'] at h1
          rw [← h1] at h
          have hz : (Step.apply ((State.empty dom dR).after (run.take k)) (Step.lockAcquire c l r)).ticket c l = none :=
            ticket_upd_hit _ c l none
          rw [hz] at h
          cases h
      · exact hbet k hk1 (by omega)
    · exact ⟨n, by omega, by rw [hget, hw], fun k hk1 hk2 => absurd hk2 (by omega)⟩
    · rw [hnone] at h
      cases h
    · rcases hcr with hcr | hcr <;> rw [hcr] at h <;> cases h

/-- A context without a ticket for a lock acquired it or saw a crash after every earlier wait for it. -/
theorem ticket_none_between (dom : Ctx → Domain) (run : Run) (c : Ctx) (l : Lock)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).ticket c l = none →
      ∀ w, w < n → run[w]? = some (.lockWait c l) → ∃ k, w < k ∧ k < n ∧
        (run[k]? = some .crash ∨ run[k]? = some .crashWarm ∨ ∃ r, run[k]? = some (.lockAcquire c l r)) := by
  intro n
  induction n with
  | zero =>
    intro _ _ w hw
    omega
  | succ n ih =>
    intro hn h w hw hrw
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    have hget : run[n]? = some run[n] := List.getElem?_eq_getElem hnl
    by_cases hwn : w = n
    · subst hwn
      rw [hget] at hrw
      have hr := Option.some.inj hrw
      rw [hr] at h
      have hz : (Step.apply ((State.empty dom dR).after (run.take w)) (Step.lockWait c l)).ticket c l =
          some (((State.empty dom dR).after (run.take w)).nextTicket l) := ticket_upd_hit _ c l _
      rw [hz] at h
      cases h
    · rcases apply_ticket ((State.empty dom dR).after (run.take n)) run[n] (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) c l with h1 | ⟨hwt, h2⟩ | ⟨rank, ha, _⟩ | hcr
      · rw [h1] at h
        obtain ⟨k, hk1, hk2, hk⟩ := ih (by omega) h w (by omega) hrw
        exact ⟨k, hk1, by omega, hk⟩
      · rw [h2] at h
        cases h
      · exact ⟨n, by omega, by omega, Or.inr (Or.inr ⟨rank, by rw [hget, ha]⟩)⟩
      · rcases hcr with hcr | hcr
        · exact ⟨n, by omega, by omega, Or.inl (by rw [hget, hcr])⟩
        · exact ⟨n, by omega, by omega, Or.inr (Or.inl (by rw [hget, hcr]))⟩

/-- Every acquisition in the reading follows a wait of its context for the lock, with no crash and no other
    acquisition of the lock by the context between them. -/
theorem reading_waitBeforeAcquire {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j) :
    ∀ a c l r, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event a = some (.lockAcquire c l r) →
      ∃ w, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event w = some (.lockWait c l) ∧
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w a ∧
        ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween w a ∧
        ∀ k r', (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event k = some (.lockAcquire c l r') →
          Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w k →
          ¬ Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) k a := by
  intro a c l r ha
  obtain ⟨hal, hep⟩ := reading_at (ha : (readRun (State.empty dom dR) [] run)[a]? = _)
  have hra := readStep_lockAcquire_inv hep.symm
  have ho := allSteps_at horig hal
  rw [hra] at ho
  have ht : ((State.empty dom dR).after (run.take a)).ticket c l =
      some (((State.empty dom dR).after (run.take a)).serving l) := by
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · exact hp
    · exact (ho : False).elim
    · cases hTk
  obtain ⟨w, hwa, hrw, hbet⟩ := ticket_some_origin dom run c l hres a (Nat.le_of_lt hal) _ ht
  have hew := reading_at_step (s₀ := State.empty dom dR) hrw
  have hea : (readRun (State.empty dom dR) [] run)[a]? = some (Ev.lockAcquire c l r) := ha
  refine ⟨w, hew, Hb.po ⟨hwa, _, _, hew, hea, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨k, hk, hwk, hka⟩
    have h1 := hfwd w k hwk
    have h2 := hfwd k a hka
    rcases hk with hk | hk
    · obtain ⟨hkl, hek⟩ := reading_at (hk : (readRun (State.empty dom dR) [] run)[k]? = _)
      have hrk := readStep_crash_inv hek.symm
      exact (hbet k h1 h2).1 (by rw [List.getElem?_eq_getElem hkl, hrk])
    · obtain ⟨hkl, hek⟩ := reading_at (hk : (readRun (State.empty dom dR) [] run)[k]? = _)
      have hrk := readStep_crashWarm_inv hek.symm
      exact (hbet k h1 h2).2.1 (by rw [List.getElem?_eq_getElem hkl, hrk])
  · intro k r' hk hwk hka
    have h1 := hfwd w k hwk
    have h2 := hfwd k a hka
    obtain ⟨hkl, hek⟩ := reading_at (hk : (readRun (State.empty dom dR) [] run)[k]? = _)
    have hrk := readStep_lockAcquire_inv hek.symm
    exact (hbet k h1 h2).2.2 r' (by rw [List.getElem?_eq_getElem hkl, hrk])

/-- Between two waits of a context for a lock in the reading lies an acquisition of it or a crash. -/
theorem reading_waitOnce {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j) :
    ∀ w₁ w₂ c l, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event w₁ = some (.lockWait c l) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event w₂ = some (.lockWait c l) →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w₁ w₂ →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween w₁ w₂ ∨
        ∃ a r, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event a = some (.lockAcquire c l r) ∧
          Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w₁ a ∧
          Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) a w₂ := by
  intro w₁ w₂ c l h1 h2 hb
  have hlt := hfwd w₁ w₂ hb
  obtain ⟨hl1, he1⟩ := reading_at (h1 : (readRun (State.empty dom dR) [] run)[w₁]? = _)
  obtain ⟨hl2, he2⟩ := reading_at (h2 : (readRun (State.empty dom dR) [] run)[w₂]? = _)
  have hr1 := readStep_lockWait_inv he1.symm
  have hr2 := readStep_lockWait_inv he2.symm
  have ho := allSteps_at horig hl2
  rw [hr2] at ho
  have ht : ((State.empty dom dR).after (run.take w₂)).ticket c l = none := by
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · exact hp
    · exact (ho : False).elim
    · cases hTk
  obtain ⟨k, hk1, hk2, hk⟩ := ticket_none_between dom run c l hres w₂ (Nat.le_of_lt hl2) ht w₁ hlt
    (by rw [List.getElem?_eq_getElem hl1, hr1])
  have hek : ∀ r', run[k]? = some r' →
      (readRun (State.empty dom dR) [] run)[k]? = some (readStep ((State.empty dom dR).after (run.take k))
        (readRun (State.empty dom dR) [] (run.take k)) r') := fun r' hr' => reading_at_step hr'
  rcases hk with hc | hc | ⟨r, ha⟩
  · have hec := hek _ hc
    left
    exact ⟨k, Or.inl hec, hb_to_crash hk1 (Option.isSome_iff_exists.mpr ⟨_, h1⟩) hec,
      hb_from_crash hk2 hec (Option.isSome_iff_exists.mpr ⟨_, h2⟩)⟩
  · have hec := hek _ hc
    left
    exact ⟨k, Or.inr hec, hb_to_crashWarm hk1 (Option.isSome_iff_exists.mpr ⟨_, h1⟩) hec,
      hb_from_crashWarm hk2 hec (Option.isSome_iff_exists.mpr ⟨_, h2⟩)⟩
  · have hea := hek _ ha
    right
    exact ⟨k, r, hea, Hb.po ⟨hk1, _, _, h1, hea, rfl, rfl, rfl⟩, Hb.po ⟨hk2, _, _, hea, h2, rfl, rfl, rfl⟩⟩

end Gabbro.Core.AB
