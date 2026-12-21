module

public import Core.Trusted.Proofs.AB.Inv.Last

/-
  Appending an event to the events read so far keeps what the earlier events say about the words they update
  or make durable, provided every erasure and persist among them names a cell whose allocation is among them
  (`CovInv`): the extent of that cell is then fixed. Whether an earlier update survives changes only by a new
  crash, and whether it is made durable only by a new persist of its word.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Every erasure and persist among the events names a cell whose allocation is among them. -/
def CovInv (evs : List Ev) : Prop :=
  ∀ (u : Nat) (c : Ctx) (h : Handle), (evs[u]? = some (Ev.erase c h) ∨ evs[u]? = some (Ev.persist c h)) →
    (cellSizeIn evs h).isSome = true

theorem get_snoc_lt {evs : List Ev} {e : Ev} {u : Nat} (h : u < evs.length) : (evs ++ [e])[u]? = evs[u]? :=
  List.getElem?_append_left h

theorem get_snoc_eq (evs : List Ev) (e : Ev) : (evs ++ [e])[evs.length]? = some e := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem length_snoc (evs : List Ev) (e : Ev) : (evs ++ [e]).length = evs.length + 1 := by
  rw [List.length_append, List.length_singleton]

theorem cellSizeIn_snoc {evs : List Ev} {e : Ev} {h : Handle} {n : Nat} (hs : cellSizeIn evs h = some n) :
    cellSizeIn (evs ++ [e]) h = some n := by
  unfold cellSizeIn at hs ⊢
  rw [List.findSome?_append, hs]
  rfl

theorem coversIn_snoc {evs : List Ev} {e : Ev} {h : Handle} (hs : (cellSizeIn evs h).isSome = true) (l : Loc) :
    coversIn (evs ++ [e]) h l = coversIn evs h l := by
  cases hc : cellSizeIn evs h with
  | none => rw [hc] at hs; cases hs
  | some n =>
    unfold coversIn
    rw [cellSizeIn_snoc hc, hc]

theorem lastCreationAt_snoc {evs : List Ev} {e : Ev} {b : Nat} : ∀ {u : Nat}, u ≤ evs.length →
    lastCreationAt (evs ++ [e]) b u = lastCreationAt evs b u := by
  intro u
  induction u with
  | zero => intro _; rfl
  | succ u ih =>
    intro hu
    have hlt : u < evs.length := Nat.lt_of_succ_le hu
    simp only [lastCreationAt, get_snoc_lt hlt]
    rw [ih (Nat.le_of_lt hlt)]

theorem zeroesIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    zeroesIn (evs ++ [e]) l u = zeroesIn evs l u := by
  unfold zeroesIn resetZeroes
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    cases x with
    | erase c h => exact coversIn_snoc (hcov u c h (Or.inl he)) l
    | resetDev d =>
      simp only [lastCreationAt_snoc (Nat.le_of_lt hu)]
    | _ => rfl

theorem setsIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    setsIn (evs ++ [e]) l u = setsIn evs l u := by
  unfold setsIn faultsIn undWritesIn
  rw [zeroesIn_snoc hcov hu, get_snoc_lt hu]

theorem updatesIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    updatesIn (evs ++ [e]) l u = updatesIn evs l u := by
  unfold updatesIn
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => exact setsIn_snoc hcov hu l
  | some x =>
    cases x with
    | access => rfl
    | devWrite => rfl
    | undWrite l' v => rfl
    | _ => exact setsIn_snoc hcov hu l

theorem persistsIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    persistsIn (evs ++ [e]) l (evs ++ [e])[u]? = persistsIn evs l evs[u]? := by
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    cases x with
    | persist c h => exact coversIn_snoc (hcov u c h (Or.inr he)) l
    | _ => rfl

theorem isCrash_snoc {evs : List Ev} {e : Ev} {u : Nat} (hu : u < evs.length) :
    isCrash (evs ++ [e])[u]? = isCrash evs[u]? := by
  rw [get_snoc_lt hu]

theorem lastKeyAt_snoc {evs : List Ev} {e : Ev} {b u : Nat} (hu : u ≤ evs.length) :
    lastKeyAt (evs ++ [e]) b u = lastKeyAt evs b u := by
  have hf : lastWhere u (fun a => allocAt b (evs ++ [e])[a]?) = lastWhere u (fun a => allocAt b evs[a]?) :=
    lastWhere_congr fun v hv => by rw [get_snoc_lt (by omega)]
  show (lastWhere u (fun a => allocAt b (evs ++ [e])[a]?)).bind (fun a => allocKey (evs ++ [e])[a]?) =
    (lastWhere u (fun a => allocAt b evs[a]?)).bind (fun a => allocKey evs[a]?)
  rw [hf]
  cases h : lastWhere u (fun a => allocAt b evs[a]?) with
  | none => rfl
  | some a =>
    show allocKey (evs ++ [e])[a]? = allocKey evs[a]?
    rw [get_snoc_lt (by have := (lastWhere_some h).1; omega)]

theorem keepsIn_snoc {dur : Option (Nat × Nat)} {evs : List Ev} {e : Ev} {u : Nat} (hu : u < evs.length) :
    keepsIn dur (evs ++ [e]) u = keepsIn dur evs u := by
  rcases dur with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b (evs ++ [e])[u]? && decide (allocExtent (evs ++ [e])[u]? = some n) &&
        keyFlowsInto (lastKeyAt (evs ++ [e]) b u) (allocKey (evs ++ [e])[u]?)) =
      (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?))
    rw [get_snoc_lt hu, lastKeyAt_snoc (Nat.le_of_lt hu)]

theorem drainedAt_snoc {evs : List Ev} {e : Ev} {u : Nat} (hu : u < evs.length) (l : Loc) :
    drainedAt (evs ++ [e]) l u = drainedAt evs l u := by
  unfold drainedAt
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    cases x with
    | drainDev l' =>
      have hce : ∀ (h' : Handle) (e' : Event) (k : Nat), k < evs.length →
          consumesEntryAt (evs ++ [e]) h' e' k = consumesEntryAt evs h' e' k := by
        intro h' e' k hk
        unfold consumesEntryAt
        rw [get_snoc_lt hk]
      have hany : ∀ (x : Nat) (h' : Handle) (e' : Event),
          ((List.range u).any fun k => decide (x < k) && consumesEntryAt (evs ++ [e]) h' e' k) =
            ((List.range u).any fun k => decide (x < k) && consumesEntryAt evs h' e' k) := by
        intro x h' e'
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro htrue
          obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp htrue
          rw [List.mem_range] at hk
          apply List.any_eq_true.mpr
          refine ⟨k, List.mem_range.mpr hk, ?_⟩
          have hk2 := hkt
          rw [Bool.and_eq_true] at hk2
          rw [hce h' e' k (hk.trans hu)] at hk2
          rw [Bool.and_eq_true]
          exact ⟨hk2.1, hk2.2⟩
        · intro htrue
          obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp htrue
          rw [List.mem_range] at hk
          apply List.any_eq_true.mpr
          refine ⟨k, List.mem_range.mpr hk, ?_⟩
          have hk2 := hkt
          rw [Bool.and_eq_true] at hk2
          rw [← hce h' e' k (hk.trans hu)] at hk2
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
                  rw [hany x h2' e2'] at h2
                  exact h2
                · rw [hy] at h2 ⊢
                  cases y with
                  | devWrite h2' e2' =>
                    dsimp only at h2 ⊢
                    rw [hany x h2' e2'] at h2
                    exact h2
                  | _ => exact h2
            · simp only [List.all_eq_true, List.mem_range] at h2 ⊢
              intro k hk
              have h3 := h2 k hk
              unfold consumesEntryAt at h3 ⊢
              rw [get_snoc_lt (hk.trans hu)] at h3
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
                  rw [hany x h2' e2']
                  exact h2
                · rw [hy] at h2 ⊢
                  cases y with
                  | devWrite h2' e2' =>
                    dsimp only at h2 ⊢
                    rw [hany x h2' e2']
                    exact h2
                  | _ => exact h2
            · simp only [List.all_eq_true, List.mem_range] at h2 ⊢
              intro k hk
              unfold consumesEntryAt at h2 ⊢
              rw [get_snoc_lt (hk.trans hu)]
              exact h2 k hk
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
            unfold consumesEntryAt at h4 ⊢
            rw [get_snoc_lt (hk.trans hu)] at h4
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
            unfold consumesEntryAt at h3 ⊢
            rw [get_snoc_lt (hk.trans hu)]
            exact h3 k hk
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
