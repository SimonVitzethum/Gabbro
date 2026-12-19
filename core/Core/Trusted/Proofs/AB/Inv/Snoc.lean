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

theorem zeroesIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    zeroesIn (evs ++ [e]) l (evs ++ [e])[u]? = zeroesIn evs l evs[u]? := by
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    cases x with
    | erase c h => exact coversIn_snoc (hcov u c h (Or.inl he)) l
    | _ => rfl

theorem setsIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    setsIn (evs ++ [e]) l (evs ++ [e])[u]? = setsIn evs l evs[u]? := by
  unfold setsIn
  rw [zeroesIn_snoc hcov hu, get_snoc_lt hu]

theorem updatesIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    updatesIn (evs ++ [e]) l (evs ++ [e])[u]? = updatesIn evs l evs[u]? := by
  have hz := setsIn_snoc (e := e) hcov hu l
  rw [get_snoc_lt hu] at hz ⊢
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    rw [he] at hz
    cases x with
    | access => rfl
    | _ => exact hz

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
      dsimp only
      congr 1
      have hpoint : ∀ w, w < u →
          (match (evs ++ [e])[w]? with
           | some (.devWrite _ ee) => ee.kind.writes && decide (ee.loc = l) &&
               ((List.range u).all fun w' => match (evs ++ [e])[w']? with
                 | some (.devWrite _ ee') =>
                     !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = l))
                 | _ => true) &&
               ((List.range u).all fun k => !(decide (w < k) && consumesAt (evs ++ [e]) l k))
           | _ => false) =
          (match evs[w]? with
           | some (.devWrite _ ee) => ee.kind.writes && decide (ee.loc = l) &&
               ((List.range u).all fun w' => match evs[w']? with
                 | some (.devWrite _ ee') =>
                     !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = l))
                 | _ => true) &&
               ((List.range u).all fun k => !(decide (w < k) && consumesAt evs l k))
           | _ => false) := by
        intro w hw
        rw [get_snoc_lt (hw.trans hu)]
        cases hev : evs[w]? with
        | none => rfl
        | some x =>
          cases x with
          | devWrite hh ee =>
            dsimp only
            refine congrArg₂ _ ?_ ?_
            · refine congrArg₂ _ rfl ?_
              apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true, List.mem_range]
              constructor
              · intro h w' hw'
                have h2 := h w' hw'
                rw [get_snoc_lt (hw'.trans hu)] at h2
                exact h2
              · intro h w' hw'
                rw [get_snoc_lt (hw'.trans hu)]
                exact h w' hw'
            · apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true, List.mem_range]
              constructor
              · intro h k hk
                have h2 := h k hk
                unfold consumesAt at h2 ⊢
                rw [get_snoc_lt (hk.trans hu)] at h2
                exact h2
              · intro h k hk
                have h2 := h k hk
                unfold consumesAt at h2 ⊢
                rw [get_snoc_lt (hk.trans hu)]
                exact h2
          | _ => rfl
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨w, hw, h⟩
        exact ⟨w, hw, Eq.mpr (congrArg (fun b => b = true) (hpoint w hw)) h⟩
      · rintro ⟨w, hw, h⟩
        exact ⟨w, hw, Eq.mpr (congrArg (fun b => b = true) (hpoint w hw).symm) h⟩
    | _ => rfl

theorem effIn_snoc {dur : Option (Nat × Nat)} {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat}
    (hu : u < evs.length) (l : Loc) : effIn dur (evs ++ [e]) l u = effIn dur evs l u := by
  unfold effIn
  rw [updatesIn_snoc hcov hu, drainedAt_snoc hu, keepsIn_snoc hu]

theorem effIn_last (dur : Option (Nat × Nat)) (evs : List Ev) (e : Ev) (l : Loc) :
    effIn dur (evs ++ [e]) l evs.length =
      ((updatesIn (evs ++ [e]) l (some e) || drainedAt (evs ++ [e]) l evs.length) &&
        !keepsIn dur (evs ++ [e]) evs.length) := by
  unfold effIn
  rw [get_snoc_eq]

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
