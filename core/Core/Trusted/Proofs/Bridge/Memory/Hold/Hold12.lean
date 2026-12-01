module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold11

/-
  `HoldInv` across an allocation at a fresh base: the new cell is live and has never ended, and the new
  handle is given by the allocation event.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

theorem holdInv_alloc {P : List Ev} {rd : Reader} {k : Book} {d0 : Nat} {budget : Domain → Option Nat}
    {c base size label purpose dur : Nat} {kind : Kind} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hb : BookInv budget rd.state k)
    (hg : stepGuarantees d0 budget rd.state (.alloc c base size label kind purpose dur))
    (hadm : admitted k rd.state (.alloc c base size label kind purpose dur) = true) :
    HoldInv (P ++ [rd.event (.alloc c base size label kind purpose dur)])
      (rd.next P.length (.alloc c base size label kind purpose dur)) := by
  set g0 : Nat := (rd.state.cells base).elim 0 (fun cell => cell.gen + 1) with hg0
  have hfresh : rd.state.cells base = none := by
    cases hcb : rd.state.cells base with
    | none => rfl
    | some cell =>
        exact absurd (hb.cells base (by rw [hcb]; exact Option.some_ne_none _)) (adm_alloc hadm).1
  have hP : (P ++ [rd.event (.alloc c base size label kind purpose dur)])[P.length]? =
      some (Ev.alloc c base size g0 (rd.state.dom c) label (toKind kind) purpose dur) := get_append_len
  have hlen : P.length < (P ++ [rd.event (.alloc c base size label kind purpose dur)]).length := by
    rw [len_append_one]
    exact Nat.lt_succ_self _
  have hheld : ∀ x cap, cap ∈ (rd.next P.length (.alloc c base size label kind purpose dur)).state.held x ↔
      cap ∈ rd.state.held x ∨ (x = c ∧ cap = ⟨base, g0, true, 0⟩) := by
    intro x cap
    show cap ∈ upd rd.state.held c (⟨base, g0, true, 0⟩ :: rd.state.held c) x ↔ _
    unfold upd
    by_cases hx : x = c
    · subst hx
      rw [if_pos rfl]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with h1 | h1
        · exact Or.inr ⟨rfl, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨_, rfl⟩)
        · exact List.Mem.tail _ h1
        · exact List.Mem.head _
    · rw [if_neg hx]
      constructor
      · exact Or.inl
      · rintro (h1 | ⟨h1, _⟩)
        · exact h1
        · exact absurd h1 hx
  have hcellsB : ∀ b, b ≠ base →
      (rd.next P.length (.alloc c base size label kind purpose dur)).state.cells b = rd.state.cells b := by
    intro b hne
    show (Step.apply rd.state (.alloc c base size label kind purpose dur)).cells b = _
    simp only [Step.apply, State.charge, upd, if_neg hne]
  have noBase : ∀ f gen, ¬ (XL P).Ends f base gen := by
    intro f gen hend
    obtain ⟨e, a, sz, _, gg, oo, ll, kd, pu, du, hat⟩ := hh.endsBy f base gen hend
    obtain ⟨cell, hcell, _⟩ := hc.ofEvent a e.ctx base sz gg oo ll pu du kd hat
    rw [hfresh] at hcell
    cases hcell
  have nend : ∀ b gen, ¬ (XL (P ++ [rd.event (.alloc c base size label kind purpose dur)])).Ends P.length b gen := by
    intro b gen hend
    rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx
  have nlose : ∀ x h, ¬ (XL (P ++ [rd.event (.alloc c base size label kind purpose dur)])).Loses x h P.length := by
    intro x h hlos
    rcases hlos with ⟨_, _, hev⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, hev⟩ | hev <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx
  have ngive : ∀ x h, (XL (P ++ [rd.event (.alloc c base size label kind purpose dur)])).Gives x h P.length →
      x = c ∧ h.base = base ∧ h.gen = g0 := by
    intro x h hgv
    rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev)
    · injection hx with h1 h2 h3 h4
      exact ⟨h1.symm, h2.symm, h4.symm⟩
    · cases hx
    · cases hx
  obtain ⟨huses, hwraps⟩ := usesWraps_step hh hc hg hadm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, huses, hwraps⟩
  · intro x cap hm
    rcases (hheld x cap).mp hm with hm' | ⟨_, rfl⟩
    · exact hh.full x cap hm'
    · exact ⟨rfl, rfl⟩
  · intro x cap hm hl
    rcases (hheld x cap).mp hm with hm' | ⟨rfl, rfl⟩
    · obtain ⟨cell, hcell, hlv, hgc⟩ := hl
      have hne : cap.loc ≠ base := by
        intro heq
        obtain ⟨a, sz, gg, oo, ll, kd, pu, du, hat⟩ := hc.creator x cap hm'
        obtain ⟨cellX, hcX, _⟩ := hc.ofEvent a x cap.loc sz gg oo ll pu du kd hat
        rw [heq, hfresh] at hcX
        cases hcX
      rw [hcellsB _ hne] at hcell
      exact hh_step (hh.held x cap hm' ⟨cell, hcell, hlv, hgc⟩) (nlose x _)
    · refine ⟨P.length, hlen, Or.inl ⟨size, _, label, toKind kind, purpose, dur, hP, rfl⟩, ?_⟩
      intro l hgl hli
      rw [len_append_one] at hli
      exact absurd hli (by omega)
  · intro x h hH
    obtain ⟨g, hgi, hgv, hno⟩ := hH
    rw [len_append_one] at hgi
    rcases lt_succ_cases hgi with hgl | rfl
    · rcases hh.back x h (hh_back hgl hgv hno) with ⟨cap, hm, h1, h2⟩ | ⟨f, hf, hend⟩
      · exact Or.inl ⟨cap, (hheld x cap).mpr (Or.inl hm), h1, h2⟩
      · exact Or.inr ⟨f, by rw [len_append_one]; exact Nat.lt_succ_of_lt hf, ends_lift hend⟩
    · obtain ⟨rfl, h1, h2⟩ := ngive x h hgv
      exact Or.inl ⟨⟨base, g0, true, 0⟩, (hheld x _).mpr (Or.inr ⟨rfl, rfl⟩), h1.symm, h2.symm⟩
  · intro b cell hcell
    by_cases hbb : b = base
    · rw [hbb] at hcell ⊢
      have hc2 : (Step.apply rd.state (.alloc c base size label kind purpose dur)).cells base = some cell := hcell
      rw [cells_alloc] at hc2
      cases hc2
      constructor
      · intro _ f hf hend
        rw [len_append_one] at hf
        rcases lt_succ_cases hf with hl | rfl
        · exact noBase f _ (ends_back hl hend)
        · exact nend _ _ hend
      · intro _
        rfl
    · rw [hcellsB b hbb] at hcell
      constructor
      · intro hl
        exact noEnd_step ((hh.live b cell hcell).mp hl) (nend b cell.gen)
      · intro hne
        apply (hh.live b cell hcell).mpr
        intro f hf hend
        exact hne f (by rw [len_append_one]; exact Nat.lt_succ_of_lt hf) (ends_lift hend)
  · intro f b gen hend
    have hfl : f < (P ++ [rd.event (.alloc c base size label kind purpose dur)]).length := by
      rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
        exact lt_of_get_some hev
    rw [len_append_one] at hfl
    rcases lt_succ_cases hfl with hl | rfl
    · obtain ⟨e, a, sz, he, hat⟩ := hh.endsBy f b gen (ends_back hl hend)
      exact ⟨e, a, sz, get_append_of_some he, allocAt_append hat⟩
    · exact absurd hend (nend b gen)
  · intro x h g hgv
    have hgl : g < (P ++ [rd.event (.alloc c base size label kind purpose dur)]).length := by
      rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;> exact lt_of_get_some hev
    rw [len_append_one] at hgl
    rcases lt_succ_cases hgl with hl | rfl
    · obtain ⟨a, sz, hat⟩ := hh.givesBy x h g (gives_back hl hgv)
      exact ⟨a, sz, allocAt_append hat⟩
    · obtain ⟨rfl, h1, _⟩ := ngive x h hgv
      rw [h1]
      exact ⟨P.length, size, _, _, _, _, _, _, hP⟩

end Gabbro.Core.Bridge
