module

public import Core.Trusted.Proofs.Bridge.Control.Domain3

/-
  Crash consistency in index form. Every write read so far is either still listed as unpersisted in
  `Ref`, or a later persist covers its address with the handle of a created cell. A crash is admitted
  only while context `0` is the only context ever started, so every event before a crash is of
  context `0` and program order carries the write to the persist and the persist to the crash.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- Index `w` of `P` writes address `l`. -/
def WAt (P : List Ev) (w l : Nat) : Prop :=
  ∃ h e a d, P[w]? = some (Ev.access h e a d) ∧ e.kind.writes = true ∧ e.loc = l

/-- The persist at index `p` comes after `w` and covers address `l` with the handle of a created cell. -/
def PersistAt (P : List Ev) (w l p : Nat) : Prop :=
  w < p ∧ ∃ c h, P[p]? = some (Ev.persist c h) ∧
    ∃ (n size owner label : Nat) (kind : CellKind) (purpose c' dur : Nat),
      P[n]? = some (Ev.alloc c' h.base size h.gen owner label kind purpose dur) ∧ h.base ≤ l ∧ l < h.base + size

/-- Writes are unpersisted or persisted; before a crash every write is persisted and every event is of
    context `0`. -/
structure CrInv (P : List Ev) (rd : Reader) : Prop where
  open_ : ∀ w l : Nat, WAt P w l → l ∈ rd.state.unpersisted ∨ ∃ p, p < P.length ∧ PersistAt P w l p
  crash : ∀ i : Nat, P[i]? = some Ev.crash → ∀ w l, WAt P w l → w < i → ∃ p, p < i ∧ PersistAt P w l p
  zero : ∀ i : Nat, P[i]? = some Ev.crash → ∀ j (ev : Ev), j < i → P[j]? = some ev → ev.ctx = 0

theorem wAt_append {P : List Ev} {e : Ev} {w l : Nat} (h : WAt P w l) : WAt (P ++ [e]) w l := by
  obtain ⟨hh, ee, a, d, hw, h1, h2⟩ := h
  exact ⟨hh, ee, a, d, get_append_of_some hw, h1, h2⟩

theorem wAt_of_append {P : List Ev} {e : Ev} {w l : Nat} (hw : w < P.length) (h : WAt (P ++ [e]) w l) :
    WAt P w l := by
  obtain ⟨hh, ee, a, d, hwe, h1, h2⟩ := h
  rw [get_append_lt hw] at hwe
  exact ⟨hh, ee, a, d, hwe, h1, h2⟩

theorem persistAt_append {P : List Ev} {e : Ev} {w l p : Nat} (h : PersistAt P w l p) :
    PersistAt (P ++ [e]) w l p := by
  obtain ⟨hwp, c, h, hp, n, size, owner, label, kind, purpose, c', dur, hn, h1, h2⟩ := h
  exact ⟨hwp, c, h, get_append_of_some hp, n, size, owner, label, kind, purpose, c', dur, get_append_of_some hn,
    h1, h2⟩

/-- An address stays unpersisted unless a persist covers it. -/
theorem unp_step (s : State) (r : Step) (l : Loc) (hl : l ∈ s.unpersisted) :
    l ∈ (Step.apply s r).unpersisted ∨ ∃ c via, r = .persist c via ∧ via.loc ≤ l ∧
      l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) := by
  cases r with
  | access c via ev ab dur =>
      left
      show l ∈ (if ev.kind.writes then ev.loc :: s.unpersisted else s.unpersisted)
      split
      · exact List.mem_cons_of_mem _ hl
      · exact hl
  | persist c via =>
      by_cases hin : via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size)
      · exact Or.inr ⟨c, via, rfl, hin.1, hin.2⟩
      · left
        show l ∈ s.unpersisted.filter _
        rw [List.mem_filter]
        exact ⟨hl, by simp only [hin, decide_false, Bool.not_false]⟩
  | _ => exact Or.inl hl

/-- A write lists its address as unpersisted. -/
theorem unp_write (s : State) (c : Ctx) (via : Cap) (ev : Ref.Event) (ab : Option Msg) (dur : Nat)
    (hw : ev.kind.writes = true) : ev.loc ∈ (Step.apply s (.access c via ev ab dur)).unpersisted := by
  show ev.loc ∈ (if ev.kind.writes then ev.loc :: s.unpersisted else s.unpersisted)
  rw [if_pos hw]
  exact List.mem_cons_self

theorem event_eq_persist {rd : Reader} {r : Step} {c : Nat} {h : Handle} (heq : rd.event r = Ev.persist c h) :
    ∃ via, r = .persist c via ∧ h = toHandle via := by
  cases r with
  | persist a via =>
      simp only [Reader.event, Ev.persist.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨via, rfl, rfl⟩
  | _ => cases heq

theorem event_eq_crash {rd : Reader} {r : Step} (heq : rd.event r = Ev.crash) : r = .crash := by
  cases r with
  | crash => rfl
  | _ => cases heq

theorem adm_crash {k : Book} {s : State} (h : admitted k s .crash = true) : k.started = [0] := by
  simp only [admitted, Bool.and_eq_true] at h
  exact holds_of_decide h.1

end Gabbro.Core.Bridge
