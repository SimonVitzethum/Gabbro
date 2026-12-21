module

public import Core.Trusted.Proofs.AB.Inv.Snoc

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem drainedAt_snoc {evs : List Ev} {e : Ev} {u : Nat} (hu : u < evs.length) (l : Loc) :
    drainedAt (evs ++ [e]) l u = drainedAt evs l u := by
  unfold drainedAt
  rw [get_snoc_lt hu]
  have hce : ∀ (h' : Handle) (e' : Event) (w k : Nat), w < evs.length → k < evs.length →
      consumesEntryAt (evs ++ [e]) h' e' w k = consumesEntryAt evs h' e' w k := by
    intro h' e' w k hw hk
    have hagree : ∀ j, j < evs.length → (fun t => (evs ++ [e])[t]?) j = (fun t => evs[t]?) j :=
      fun j hj => get_snoc_lt hj
    unfold consumesEntryAt identAlive
    rw [identState_congr (fun j hj => hagree j (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk))]
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    cases x with
    | drainDev l' =>
      have hany : ∀ (x : Nat) (h' : Handle) (e' : Event) (w : Nat), w < evs.length →
          ((List.range u).any fun k => decide (x < k) && consumesEntryAt (evs ++ [e]) h' e' w k) =
            ((List.range u).any fun k => decide (x < k) && consumesEntryAt evs h' e' w k) := by
        intro x h' e' w hw'
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro htrue
          obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp htrue
          rw [List.mem_range] at hk
          apply List.any_eq_true.mpr
          refine ⟨k, List.mem_range.mpr hk, ?_⟩
          have hk2 := hkt
          rw [Bool.and_eq_true] at hk2
          rw [hce h' e' w k hw' (hk.trans hu)] at hk2
          rw [Bool.and_eq_true]
          exact ⟨hk2.1, hk2.2⟩
        · intro htrue
          obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp htrue
          rw [List.mem_range] at hk
          apply List.any_eq_true.mpr
          refine ⟨k, List.mem_range.mpr hk, ?_⟩
          have hk2 := hkt
          rw [Bool.and_eq_true] at hk2
          rw [← hce h' e' w k hw' (hk.trans hu)] at hk2
          rw [Bool.and_eq_true]
          exact ⟨hk2.1, hk2.2⟩
      dsimp only
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨w, hw, h⟩
        refine ⟨w, hw, ?_⟩
        rw [get_snoc_lt (hw.trans hu)] at h
        cases hev : evs[w]? with
        | none => rw [hev] at h; exact h
        | some x =>
          rw [hev] at h
          cases x with
          | devWrite hh ee =>
            dsimp only at h ⊢
            simp only [Bool.and_eq_true] at h ⊢
            obtain ⟨⟨hw1, h1⟩, h2⟩ := h
            refine ⟨⟨hw1, ?_⟩, ?_⟩
            · simp only [List.all_eq_true, List.mem_range] at h1 ⊢
              intro x hx
              have h2 := h1 x hx
              rw [get_snoc_lt (hx.trans hu)] at h2
              by_cases hnone : evs[x]? = none
              · rw [hnone] at h2 ⊢
              · obtain ⟨y, hy⟩ : ∃ y, evs[x]? = some y := by
                  cases hxy : evs[x]? with
                  | none => exact absurd hxy hnone
                  | some y => exact ⟨y, rfl⟩
                by_cases hdev : ∃ h2' e2', y = .devWrite h2' e2'
                · obtain ⟨h2', e2', rfl⟩ := hdev
                  rw [hy] at h2 ⊢
                  dsimp only at h2 ⊢
                  rw [hany x h2' e2' x (hx.trans hu)] at h2
                  exact h2
                · rw [hy] at h2 ⊢
                  cases y with
                  | devWrite h2' e2' =>
                    dsimp only at h2 ⊢
                    rw [hany x h2' e2' x (hx.trans hu)] at h2
                    exact h2
                  | _ => exact h2
            · simp only [List.all_eq_true, List.mem_range] at h2 ⊢
              intro k hk
              have h3 := h2 k hk
              unfold consumesEntryAt identAlive at h3
              rw [identState_congr (fun j hj => get_snoc_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) (hk.trans hu)))] at h3
              exact h3
          | _ => exact h
      · rintro ⟨w, hw, h⟩
        refine ⟨w, hw, ?_⟩
        rw [get_snoc_lt (hw.trans hu)]
        cases hev : evs[w]? with
        | none => rw [hev] at h; exact h
        | some x =>
          rw [hev] at h
          cases x with
          | devWrite hh ee =>
            dsimp only at h ⊢
            simp only [Bool.and_eq_true] at h ⊢
            obtain ⟨⟨hw1, h1⟩, h2⟩ := h
            refine ⟨⟨hw1, ?_⟩, ?_⟩
            · simp only [List.all_eq_true, List.mem_range] at h1 ⊢
              intro x hx
              rw [get_snoc_lt (hx.trans hu)]
              have h2 := h1 x hx
              by_cases hnone : evs[x]? = none
              · rw [hnone] at h2 ⊢
              · obtain ⟨y, hy⟩ : ∃ y, evs[x]? = some y := by
                  cases hxy : evs[x]? with
                  | none => exact absurd hxy hnone
                  | some y => exact ⟨y, rfl⟩
                by_cases hdev : ∃ h2' e2', y = .devWrite h2' e2'
                · obtain ⟨h2', e2', rfl⟩ := hdev
                  rw [hy] at h2 ⊢
                  dsimp only at h2 ⊢
                  rw [hany x h2' e2' x (hx.trans hu)]
                  exact h2
                · rw [hy] at h2 ⊢
                  cases y with
                  | devWrite h2' e2' =>
                    dsimp only at h2 ⊢
                    rw [hany x h2' e2' x (hx.trans hu)]
                    exact h2
                  | _ => exact h2
            · simp only [List.all_eq_true, List.mem_range] at h2 ⊢
              intro k hk
              have h4 := h2 k hk
              unfold consumesEntryAt identAlive at h4 ⊢
              rw [identState_congr (fun j hj => get_snoc_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) (hk.trans hu)))]
              exact h4
          | _ => exact h
    | drainDevTo hh ee vv =>
      dsimp only
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨w, hw, h⟩
        refine ⟨w, hw, ?_⟩
        rw [get_snoc_lt (hw.trans hu)] at h
        cases hev : evs[w]? with
        | none => rw [hev] at h; exact h
        | some x =>
          rw [hev] at h
          cases x with
          | devWrite hh2 ee2 =>
            dsimp only at h ⊢
            simp only [Bool.and_eq_true] at h ⊢
            obtain ⟨⟨h1, h2⟩, h3⟩ := h
            refine ⟨⟨h1, h2⟩, ?_⟩
            simp only [List.all_eq_true, List.mem_range] at h3 ⊢
            intro k hk
            have h4 := h3 k hk
            rw [hce hh ee w k (hw.trans hu) (hk.trans hu)] at h4
            exact h4
          | _ => exact h
      · rintro ⟨w, hw, h⟩
        refine ⟨w, hw, ?_⟩
        rw [get_snoc_lt (hw.trans hu)]
        cases hev : evs[w]? with
        | none => rw [hev] at h; exact h
        | some x =>
          rw [hev] at h
          cases x with
          | devWrite hh2 ee2 =>
            dsimp only at h ⊢
            simp only [Bool.and_eq_true] at h ⊢
            obtain ⟨⟨h1, h2⟩, h3⟩ := h
            refine ⟨⟨h1, h2⟩, ?_⟩
            simp only [List.all_eq_true, List.mem_range] at h3 ⊢
            intro k hk
            have h4 : !(decide (w < k) && consumesEntryAt evs hh ee w k) = true := h3 k hk
            rw [← hce hh ee w k (hw.trans hu) (hk.trans hu)] at h4
            exact h4
          | _ => exact h
    | _ => rfl
theorem effIn_snoc {dur : Option (Nat × Nat)} {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat}
    (hu : u < evs.length) (l : Loc) : effIn dur (evs ++ [e]) l u = effIn dur evs l u := by
  unfold effIn
  rw [updatesIn_snoc hcov hu, drainedAt_snoc hu, keepsIn_snoc hu]
theorem effIn_last (dur : Option (Nat × Nat)) (evs : List Ev) (e : Ev) (l : Loc) :
    effIn dur (evs ++ [e]) l evs.length =
      ((updatesIn (evs ++ [e]) l evs.length || drainedAt (evs ++ [e]) l evs.length) &&
        !keepsIn dur (evs ++ [e]) evs.length) := by
  unfold effIn
  rfl
/-- An earlier update survives after a new event that is no crash exactly as before. -/
theorem survivesIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) (hc : isCrash (some e) = false)
    {u : Nat} (hu : u < evs.length) (l : Loc) : survivesIn (evs ++ [e]) l u = survivesIn evs l u := by
  apply Bool.eq_iff_iff.mpr
  rw [survivesIn_iff, survivesIn_iff, setsIn_snoc hcov hu, length_snoc]
  apply or_congr Iff.rfl
  constructor
  · intro h k hk huk hck
    rw [← isCrash_snoc (e := e) hk] at hck
    obtain ⟨p, hpk, hup, hps⟩ := h k (by omega) huk hck
    exact ⟨p, hpk, hup, by rw [← persistsIn_snoc (e := e) hcov (by omega)]; exact hps⟩
  · intro h k hk huk hck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [isCrash_snoc hk] at hck
      obtain ⟨p, hpk, hup, hps⟩ := h k hk huk hck
      exact ⟨p, hpk, hup, by rw [persistsIn_snoc hcov (by omega)]; exact hps⟩
    · subst hk
      rw [get_snoc_eq, hc] at hck
      cases hck
/-- An earlier update is made durable after a new event that persists no word it updates exactly as before. -/
theorem persistedIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hp' : persistsIn (evs ++ [e]) l (some e) = false)
    {u : Nat} (hu : u < evs.length) : persistedIn (evs ++ [e]) l u = persistedIn evs l u := by
  apply Bool.eq_iff_iff.mpr
  rw [persistedIn_iff, persistedIn_iff, setsIn_snoc hcov hu, length_snoc]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p, hp1, hup, hps, hno⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp1 with hp1 | hp1
    · refine ⟨p, hp1, hup, by rw [← persistsIn_snoc (e := e) hcov hp1]; exact hps, fun k h1 h2 => ?_⟩
      rw [← isCrash_snoc (e := e) (by omega)]
      exact hno k h1 h2
    · subst hp1
      rw [get_snoc_eq, hp'] at hps
      cases hps
  · rintro ⟨p, hp1, hup, hps, hno⟩
    refine ⟨p, by omega, hup, by rw [persistsIn_snoc hcov hp1]; exact hps, fun k h1 h2 => ?_⟩
    rw [isCrash_snoc (by omega)]
    exact hno k h1 h2

end Gabbro.Core.AB
