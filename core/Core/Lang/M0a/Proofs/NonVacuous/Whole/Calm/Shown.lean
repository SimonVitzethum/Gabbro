module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Story

/-
  What an observer sees on a channel comes from a call that sends it, and every call that sends shows on its channel.
  So a run whose story sends only zeros and answers shows no answer the story did not hear.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section shown

variable {img : S.SImage} {hw : S.SHw} {ℓ : Nat} {tr : S.STrace} {ch q v time : Nat} {b : List Nat}

/-- The observation is of a channel. -/
def isOut : S.SObs → Bool
  | .out .. => true
  | _ => false

theorem micro_out (n : Nat) (l : List (Nat × Nat × Nat)) : ∀ o ∈ l.map (S.SObs.ofMicro n), isOut o = false := by
  intro o ho
  obtain ⟨⟨c, x, y⟩, -, rfl⟩ := List.mem_map.mp ho
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

/-- What a channel shows that is not zero is what a call sent on it. -/
theorem out_call (h : S.SObs.out ch q v b time ∈ S.observations img hw ℓ tr) (hv : v ≠ 0) :
    ∃ s k n args r ps, (s, S.SEv.call k n args r ps) ∈ tr ∧ img.io.output n args = some (ch, q, v) := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
  have none' : ∀ {o : S.SObs}, o ∈ ([] : List S.SObs) → isOut o = false := fun h => nomatch h
  have one : ∀ {o o' : S.SObs}, isOut o' = false → o ∈ [o'] → isOut o = false := fun h1 h => by
    rw [List.mem_singleton.mp h]
    exact h1
  have mapped : ∀ {α : Type} {f : α → S.SObs} {l : List α} {o}, (∀ x, isOut (f x) = false) → o ∈ l.map f →
    isOut o = false := fun h1 h => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      exact h1 x
  have el : ∀ {o : S.SObs} {x : Option S.Thread} {f : S.Thread → List S.SObs},
      (∀ t o, o ∈ f t → isOut o = false) → o ∈ x.elim [] f → isOut o = false := fun {_ x _} h1 h => by
    cases x with
    | none => cases h
    | some t => exact h1 t _ h
  have cut : ∀ {l : List S.SObs}, (∀ o ∈ l, isOut o = false) → S.SObs.out ch q v b time ∉ l :=
    fun h1 h => nomatch h1 _ h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  rotate_left
  · refine absurd h (cut fun o h => ?_)
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · split at h
        · exact one rfl h
        · exact none' h
    · exact one rfl h
    · exact one rfl h
    · exact none' h
  rcases List.mem_append.mp h with h | h
  rotate_left
  · refine absurd h (cut fun o h => ?_)
    split at h
    · split at h
      · exact micro_out _ _ o h
      · exact none' h
    · exact one rfl h
    · exact el (fun _ _ h => one rfl h) h
    · exact el (fun _ _ h => one rfl h) h
    · exact micro_out _ _ o h
    · exact one rfl h
    · exact one rfl h
    · exact one rfl h
    · split at h
      · exact one rfl h
      · exact none' h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h <;>
            · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
              exact mapped (fun _ => rfl) h
          · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
            exact mapped (fun _ => rfl) h
        · exact mapped (fun _ => rfl) h
    · exact none' h
  rcases List.mem_append.mp h with h | h
  rotate_left
  · refine absurd h (cut fun o h => ?_)
    split at h
    · split at h
      · exact one rfl h
      · exact none' h
    · exact none' h
  rcases List.mem_append.mp h with h | h
  rotate_left
  · refine absurd h (cut fun o h => ?_)
    split at h
    · split at h
      · split at h
        · rcases List.mem_cons.mp h with rfl | h
          · rfl
          · exact mapped (fun _ => rfl) h
        · exact none' h
      · exact none' h
    · exact none' h
  rcases List.mem_append.mp h with h | h
  rotate_left
  · refine absurd h (cut fun o h => ?_)
    split at h
    · obtain ⟨x, -, h⟩ := List.mem_filterMap.mp h
      split at h <;> cases h
      rfl
    · exact none' h
  rcases List.mem_append.mp h with h | h
  rotate_left
  · refine absurd h (cut fun o h => ?_)
    split at h
    · split at h
      · exact one rfl h
      · exact none' h
    · exact none' h
  split at h
  · rename_i s k n args r ps hi
    refine ⟨s, k, n, args, r, ps, List.mem_of_getElem? hi, ?_⟩
    split at h
    · rename_i c q' v' _ ho
      split at h
      · split at h
        · cases List.mem_singleton.mp h
          exact absurd rfl hv
        · cases List.mem_singleton.mp h
          exact ho
      · cases h
    · cases List.mem_singleton.mp h
    · cases h
  · obtain ⟨_, h1, h⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
    cases h
  · split at h
    · split at h
      · split at h
        · cases List.mem_singleton.mp h
        · cases h
      · cases h
    · split at h
      · split at h
        · cases List.mem_singleton.mp h
        · cases h
      · cases h
    · cases h
  · cases h

/-- What a call sends on a channel within the level shows. -/
theorem out_seen {i k n r : Nat} {s : S.SState} {args : List Nat} {ps : List S.Pending}
    (h : tr[i]? = some (s, .call k n args r ps)) (ho : img.io.output n args = some (ch, q, v))
    (hc : img.decl.channelLevel ch &&& ℓ = img.decl.channelLevel ch) (hr : tr.op img i ≠ some .released) :
    ∃ b n, S.SObs.out ch q v b n ∈ S.observations img hw ℓ tr := by
  refine ⟨S.sentBytes img s k n args,
    ((List.range i).filter fun m => (tr[m]?.bind (·.2.thread)).isSome || (tr.thread m).isSome).length, ?_⟩
  unfold S.observations
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, ?_⟩
  dsimp only
  iterate 6 refine List.mem_append_left _ ?_
  rw [h]
  dsimp only
  rw [ho]
  dsimp only
  rw [if_pos hc, if_neg fun h => hr h.1]
  exact List.mem_singleton.mpr rfl

theorem out_observed (h : S.SObs.out ch q v b time ∈ S.observations img hw ℓ tr) :
    S.SObs.out ch q v b time ∈ S.observe img hw ℓ tr :=
  List.mem_filter.mpr ⟨h, by rw [Bool.and_false]; rfl⟩

/-- What two runs show alike, with their times or without, they show alike on a channel. -/
theorem out_alike {tr' : S.STrace} {timed : Bool}
    (ho : if timed then S.observe img hw ℓ tr' = S.observe img hw ℓ tr
      else ((S.observations img hw ℓ tr').filter (! ·.micro)).map S.SObs.untimed =
        ((S.observations img hw ℓ tr).filter (! ·.micro)).map S.SObs.untimed)
    (h : S.SObs.out ch q v b time ∈ S.observations img hw ℓ tr) :
    ∃ n, S.SObs.out ch q v b n ∈ S.observations img hw ℓ tr' := by
  cases timed with
  | true => exact ⟨_, (List.mem_filter.mp ((if_pos rfl ▸ ho) ▸ out_observed h)).1⟩
  | false =>
    have h1 : S.SObs.out ch q v b 0 ∈ ((S.observations img hw ℓ tr').filter (! ·.micro)).map S.SObs.untimed := by
      rw [show _ = _ from ho]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
    obtain ⟨o, h2, h3⟩ := List.mem_map.mp h1
    have h2 := (List.mem_filter.mp h2).1
    cases o <;> cases h3
    exact ⟨_, h2⟩

end shown

end Gabbro.Core.Lang.M0a
