module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Deterministic286States

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Read-off lemmas for the masked-faults refuter (NV:312): fault and send steps in a run
  are read as fault and send events, and a send step in an emitted run comes from an
  acting send or an environment send.
-/

/-- Reading a run keeps the events already read. -/
theorem readRun_subset_acc : ∀ {s : State} {acc : List Ev} {rs : Run},
    acc ⊆ AB.readRun s acc rs := by
  intro s acc rs
  induction rs generalizing s acc with
  | nil => simp only [AB.readRun, List.Subset.refl]
  | cons r rs ih =>
    show acc ⊆ AB.readRun (r.apply s) (acc ++ [AB.readStep s acc r]) rs
    exact List.Subset.trans (List.subset_append_left acc _) ih

/-- A fault step in a run is read as a fault event. -/
theorem fault_mem_readRun {s : State} {acc : List Ev} {rs : Run} {l v : Nat}
    (h : Step.fault l v ∈ rs) : Ev.fault l v ∈ AB.readRun s acc rs := by
  induction rs generalizing s acc with
  | nil => cases h
  | cons a rs ih =>
    have hread : AB.readRun s acc (a :: rs) =
        AB.readRun (a.apply s) (acc ++ [AB.readStep s acc a]) rs := rfl
    rw [hread]
    rcases List.mem_cons.mp h with rfl | htail
    · have hstep : AB.readStep s acc (.fault l v) = Ev.fault l v := rfl
      have hmem : Ev.fault l v ∈ acc ++ [AB.readStep s acc (.fault l v)] := by
        rw [hstep]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      exact readRun_subset_acc hmem
    · exact ih htail

/-- A send event read off a run comes from a send step or was already read. -/
theorem send_mem_readRun {s : State} {acc : List Ev} {rs : Run} {c : Ctx} {m : Message}
    {ch : Nat} {rel : Bool} {a : Option Nat}
    (h : Ev.send c m ch rel a ∈ AB.readRun s acc rs) :
    Ev.send c m ch rel a ∈ acc ∨
      ∃ m' auth, AB.toMessage m' = m ∧ Step.send c m' ch rel auth ∈ rs := by
  induction rs generalizing s acc with
  | nil =>
    simp only [AB.readRun] at h
    exact Or.inl h
  | cons r rs ih =>
    have hread : AB.readRun s acc (r :: rs) =
        AB.readRun (r.apply s) (acc ++ [AB.readStep s acc r]) rs := rfl
    rw [hread] at h
    rcases ih h with hacc | ⟨m', auth, hm, hstep⟩
    · simp only [List.mem_append, List.mem_singleton] at hacc
      rcases hacc with hacc | hacc
      · exact Or.inl hacc
      · cases r <;> simp only [AB.readStep, Ev.send.injEq, Option.some.injEq,
          reduceCtorEq] at hacc
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hacc
        exact Or.inr ⟨_, _, rfl, List.mem_cons_self⟩
    · exact Or.inr ⟨m', auth, hm, List.mem_cons_of_mem _ hstep⟩

/-- A send step in an emitted run comes from an acting send or an environment send. -/
theorem send_emitted {esY : List (Option CEv)} {c : Ctx} {m : Msg} {ch : Nat} {rel : Bool}
    {auth : Option Msg}
    (h : Step.send c m ch rel auth ∈ emitted CEv.emit esY) :
    (∃ c' v d cell w rd, (some (.act c' (some (.send c m ch rel auth)) v d cell w rd)) ∈ esY) ∨
      (some (.env (.send c m ch rel auth))) ∈ esY := by
  simp only [emitted, List.mem_flatMap] at h
  obtain ⟨label, hlabel, hmem⟩ := h
  cases label with
  | none => simp only [CEv.emit, List.not_mem_nil] at hmem
  | some ev =>
    cases ev with
    | act c' r v d cell w rd =>
      simp only [CEv.emit, List.mem_append, Option.mem_toList, List.mem_cons,
        List.not_mem_nil] at hmem
      rcases hmem with h1 | h1 | h1 | h1
      · subst h1
        exact Or.inl ⟨c', v, d, cell, w, rd, hlabel⟩
      · cases h1
      · cases h1
      · cases h1
    | env r =>
      simp only [CEv.emit, List.mem_singleton, Option.some.injEq] at hmem
      subst hmem
      exact Or.inr hlabel
    | spec c' pc n cell w sc ds =>
      simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
    | noise cell w =>
      simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
    | glitch c' pc r' v' cap =>
      simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem


end Gabbro.Core.Goal.M1.RefNamed
