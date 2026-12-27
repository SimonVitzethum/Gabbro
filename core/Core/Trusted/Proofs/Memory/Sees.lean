module

public import Core.Trusted.Runs.OnS

/-
  Runs in which no party sees memory: on A a run without an access and an erasure (`unseen_sees`), on S a trace in which
  no party takes a step (`sees_nothing`).
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The step neither accesses nor erases memory. -/
def Unseen (x : Step) : Prop := (∀ c via ev a d, x ≠ .access c via ev a d) ∧ ∀ c via, x ≠ .erase c via

theorem Unseen.tick {c : Ctx} {d : Nat} {rd : Bool} : Unseen (.tick c d rd) := ⟨nofun, nofun⟩

theorem Unseen.touch {c : Ctx} {cell w : Nat} : Unseen (.touch c cell w) := ⟨nofun, nofun⟩

theorem Unseen.ask {c : Ctx} {q : Nat} : Unseen (.ask c q) := ⟨nofun, nofun⟩

theorem Unseen.drain {l : Loc} : Unseen (.drainDev l) := ⟨nofun, nofun⟩

/-- A run without an access and an erasure shows no party any memory. -/
theorem unseen_sees {r : Run} (h : ∀ x ∈ r, Unseen x) (init : State) (c : Ctx) : aPartySees init r c = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun i _ => ?_
  beta_reduce
  cases hi : r[i]? with
  | none => rfl
  | some x =>
    obtain ⟨h1, h2⟩ := h x (List.mem_of_getElem? hi)
    cases x with
    | access c' via ev a d => exact absurd rfl (h1 _ _ _ _ _)
    | erase c' via => exact absurd rfl (h2 _ _)
    | _ => rfl

/-- A party that takes no step on S sees no memory there. -/
theorem sees_nothing {img : S.SImage} {tr : S.STrace} (h : ∀ q ∈ tr, (∀ c a v, q.2 ≠ .outside c a v) ∧
    ∀ c a, q.2 ≠ .outsideRead c a) (c : Nat) : sPartySees img tr c = [] :=
  List.filterMap_eq_nil_iff.mpr fun i _ => by
    beta_reduce
    cases hi : tr[i]? with
    | none => rfl
    | some q =>
      obtain ⟨h1, h2⟩ := h q (List.mem_of_getElem? hi)
      obtain ⟨s, e⟩ := q
      cases e <;> first | rfl | exact absurd rfl (h1 _ _ _) | exact absurd rfl (h2 _ _)

end Gabbro.Core.Goal
