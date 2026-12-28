module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Orders
public import Core.Trusted.Axiomatic.Thread.Base2

/-
  Lists of events that differ in payloads above an observer alone: a read finds the same update in both, and the
  executions they make are beside each other.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Two lists of events that differ in the payload of answers above `ℓ` and of what is sent on channels above `ℓ`
    alone. -/
def ListBeside (chan : Nat → Nat) (ℓ : Nat) (evs evs' : List Ev) : Prop :=
  evs'.map (Ev.hide chan ℓ) = evs.map (Ev.hide chan ℓ)

namespace ListBeside

variable {chan : Nat → Nat} {ℓ : Nat} {evs evs' : List Ev}

theorem refl (evs : List Ev) : ListBeside chan ℓ evs evs := rfl

theorem append {a a' : List Ev} (h : ListBeside chan ℓ evs evs') (h' : ListBeside chan ℓ a a') :
    ListBeside chan ℓ (evs ++ a) (evs' ++ a') := by
  unfold ListBeside
  rw [List.map_append, List.map_append, h, h']

variable (h : ListBeside chan ℓ evs evs')
include h

theorem symm : ListBeside chan ℓ evs' evs := Eq.symm h

theorem length : evs'.length = evs.length := by
  have h1 := congrArg List.length h
  rwa [List.length_map, List.length_map] at h1

theorem at_ : BesideAt chan ℓ (fun i => evs[i]?) (fun i => evs'[i]?) := fun i => by
  show (evs'[i]?).map _ = (evs[i]?).map _
  rw [← List.getElem?_map, ← List.getElem?_map, h]

theorem cases (i : Nat) : evs'[i]? = evs[i]? ∨
    (∃ c m m' ch rel a, evs[i]? = some (.send c m ch rel a) ∧ evs'[i]? = some (.send c m' ch rel a)) ∨
    ∃ c m m', evs[i]? = some (.recv c m) ∧ evs'[i]? = some (.recv c m') := by
  rcases h.at_.cases i with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, -⟩
  · exact .inl h1
  · exact .inr (.inl ⟨_, _, _, _, _, _, h1, h2⟩)
  · exact .inr (.inr ⟨_, _, _, h1, h2⟩)

theorem cellSizeIn (hd : Handle) : cellSizeIn evs' hd = cellSizeIn evs hd := by
  have h1 : ∀ l : List Ev, Axiomatic.cellSizeIn (l.map (Ev.hide chan ℓ)) hd = Axiomatic.cellSizeIn l hd := by
    intro l
    unfold Axiomatic.cellSizeIn
    rw [List.findSome?_map]
    refine congrArg (List.findSome? · l) (funext fun e => ?_)
    cases e <;> rfl
  rw [← h1, h, h1]

theorem coversIn (hd : Handle) (l : Nat) : coversIn evs' hd l = coversIn evs hd l := by
  unfold Axiomatic.coversIn
  rw [h.cellSizeIn]

theorem lastCreationAt (b : Nat) (u : Nat) : lastCreationAt evs' b u = lastCreationAt evs b u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    unfold Axiomatic.lastCreationAt
    rw [ih]
    rcases h.cases u with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]
    · rw [h1, h2]

theorem zeroesIn (l u : Nat) : zeroesIn evs' l u = zeroesIn evs l u := by
  unfold Axiomatic.zeroesIn resetZeroes
  rw [show Axiomatic.lastCreationAt evs' = Axiomatic.lastCreationAt evs from funext₂ h.lastCreationAt,
    show Axiomatic.coversIn evs' = Axiomatic.coversIn evs from funext₂ h.coversIn]
  rcases h.cases u with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
  · rw [h1]
  · rw [h1, h2]
  · rw [h1, h2]

theorem setsIn (l u : Nat) : setsIn evs' l u = setsIn evs l u := by
  unfold Axiomatic.setsIn faultsIn undWritesIn
  rw [h.zeroesIn]
  rcases h.cases u with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
  · rw [h1]
  · rw [h1, h2]
  · rw [h1, h2]

theorem updatesIn (l u : Nat) : updatesIn evs' l u = updatesIn evs l u := by
  unfold Axiomatic.updatesIn
  rw [h.setsIn]
  rcases h.cases u with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
  · rw [h1]
  · rw [h1, h2]
  · rw [h1, h2]

theorem survivesIn (l u : Nat) : survivesIn evs' l u = survivesIn evs l u := by
  unfold Axiomatic.survivesIn
  have h1 : ∀ k, isCrash evs'[k]? = isCrash evs[k]? := fun k => by
    rcases h.cases k with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
  have h3 : ∀ k, persistsIn evs' l evs'[k]? = persistsIn evs l evs[k]? := fun k => by
    unfold persistsIn
    rw [show Axiomatic.coversIn evs' = Axiomatic.coversIn evs from funext₂ h.coversIn]
    rcases h.cases k with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]
    · rw [h1, h2]
  simp only [h.setsIn, h.length, h1, h3]

theorem keepsIn (dur : Option (Nat × Nat)) (u : Nat) : keepsIn dur evs' u = keepsIn dur evs u := by
  have h1 : ∀ b k, allocAt b evs'[k]? = allocAt b evs[k]? := fun b k => by
    rcases h.cases k with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
  have h2 : ∀ k, allocExtent evs'[k]? = allocExtent evs[k]? := fun k => by
    rcases h.cases k with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
  have h3 : ∀ k, allocKey evs'[k]? = allocKey evs[k]? := fun k => by
    rcases h.cases k with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
  unfold Axiomatic.keepsIn lastKeyAt
  simp only [h1, h2, h3]

theorem noDev (w : Nat) : evs'[w]? = evs[w]? ∨
    (∀ hd e, evs[w]? ≠ some (.devWrite hd e)) ∧ ∀ hd e, evs'[w]? ≠ some (.devWrite hd e) := by
  rcases h.cases w with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
  · exact .inl h1
  all_goals
    rw [h1, h2]
    exact .inr ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem drainedAt (l u : Nat) : drainedAt evs' l u = drainedAt evs l u := by
  have h1 : consumesEntryAt evs' = consumesEntryAt evs := by
    funext hd e w k
    unfold consumesEntryAt
    rw [h.at_.identAlive]
  unfold Axiomatic.drainedAt
  rw [h1]
  rcases h.cases u with h3 | ⟨_, _, _, _, _, _, h3, h4⟩ | ⟨_, _, _, h3, h4⟩
  · rw [h3]
    split
    · refine congrArg (_ && ·) (congrArg (List.any _ ·) (funext fun w => ?_))
      rcases h.noDev w with h5 | ⟨h5, h6⟩
      · rw [h5]
        split
        · refine congrArg (_ && · && _) (congrArg (List.all _ ·) (funext fun w' => ?_))
          rcases h.noDev w' with h7 | ⟨h7, h8⟩
          · rw [h7]
          · split
            · exact absurd ‹_› (h8 _ _)
            · rfl
        · rfl
      · split
        · exact absurd ‹_› (h6 _ _)
        · rfl
    · refine congrArg (_ && ·) (congrArg (List.any _ ·) (funext fun w => ?_))
      rcases h.noDev w with h5 | ⟨h5, h6⟩
      · rw [h5]
      · split
        · exact absurd ‹_› (h6 _ _)
        · rfl
    · rfl
  · rw [h3, h4]
  · rw [h3, h4]

theorem visibleUpdate (dur : Option (Nat × Nat)) (l : Nat) (p : Bytes) :
    visibleUpdate dur evs' l p = visibleUpdate dur evs l p := by
  have h1 : ∀ k, meetsIn p evs'[k]? = meetsIn p evs[k]? := fun k => by
    rcases h.cases k with h1 | ⟨_, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
  unfold Axiomatic.visibleUpdate
  simp only [h.length, h.updatesIn, h.drainedAt, h.keepsIn, h.survivesIn, h1]

end ListBeside

namespace BesideAt

variable {chan : Nat → Nat} {ℓ : Nat} {E E' : Nat → Option Ev} (h : BesideAt chan ℓ E E')
include h

theorem canonicalHandoff (i j : Nat) : canonicalHandoff E' i j ↔ canonicalHandoff E i j := by
  unfold Axiomatic.canonicalHandoff
  refine and_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_
    (or_congr ?_ ?_)))))))
  · simp only [h.all, ne_eq]
  · have h1 : ∀ d, (∃ e, E' j = some e ∧ e.ctx = d ∧ e.ofHw = false) ↔ ∃ e, E j = some e ∧ e.ctx = d ∧ e.ofHw = false :=
      fun d => h.ctx_ j fun a b => a = d ∧ b = false
    simp only [h.all, exists_and_left, h1]
  · have h1 := h.ctx_ i fun _ _ => True
    simp only [and_true] at h1
    simp only [h.all, h1]
  · have h1 : ∀ d, (∃ e, E' j = some e ∧ e.ctx = d ∧ e.ofHw = false) ↔ ∃ e, E j = some e ∧ e.ctx = d ∧ e.ofHw = false :=
      fun d => h.ctx_ j fun a b => a = d ∧ b = false
    simp only [h.all, exists_and_left, h1]
  · simp only [h.all, ne_eq]
  · have h1 : ∀ c q, (∃ m, E' j = some (.recv c m) ∧ m.qid = q) ↔ ∃ m, E j = some (.recv c m) ∧ m.qid = q := by
      intro c q
      rcases h.cases j with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, h3, -⟩
      · rw [h1]
      · rw [h1, h2]
        constructor <;> rintro ⟨_, h3, -⟩ <;> cases h3
      · rw [h1, h2]
        constructor <;> rintro ⟨_, h4, h5⟩ <;> cases h4
        · exact ⟨_, rfl, h3 ▸ h5⟩
        · exact ⟨_, rfl, h3.symm ▸ h5⟩
    simp only [h.all, exists_and_left, h1]
  · have h1 := h.ctx_ j fun _ _ => True
    simp only [and_true] at h1
    simp only [h.all, h1]
  · simp only [h.all]

end BesideAt

/-- The executions two such lists make are beside each other. -/
theorem ListBeside.ofList {chan : Nat → Nat} {ℓ : Nat} {evs evs' : List Ev} (h : ListBeside chan ℓ evs evs')
    (dom0 : Ctx → Nat) (dur : Option (Nat × Nat)) (img ua : Nat → Nat) :
    (Execution.ofList evs dom0 dur img ua).Beside chan ℓ (Execution.ofList evs' dom0 dur img ua) := by
  refine ⟨h.at_, ?_⟩
  have h1 : (Execution.ofList evs' dom0 dur img ua).po = (Execution.ofList evs dom0 dur img ua).po := by
    funext i j
    refine propext (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
      obtain ⟨a', h6, h7, h8⟩ := (h.at_.ctx_ i fun c d => c = b.ctx ∧ d = false).mp ⟨a, h1, h3, h4⟩
      obtain ⟨b', h9, h10, h11⟩ := (h.at_.ctx_ j fun c d => a'.ctx = c ∧ d = false).mp ⟨b, h2, h7, h5⟩
      exact ⟨a', b', h6, h9, h10, h8, h11⟩
    · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
      obtain ⟨a', h6, h7, h8⟩ := (h.at_.ctx_ i fun c d => c = b.ctx ∧ d = false).mpr ⟨a, h1, h3, h4⟩
      obtain ⟨b', h9, h10, h11⟩ := (h.at_.ctx_ j fun c d => a'.ctx = c ∧ d = false).mpr ⟨b, h2, h7, h5⟩
      exact ⟨a', b', h6, h9, h10, h8, h11⟩
  have h2 : (Execution.ofList evs' dom0 dur img ua).handoff = (Execution.ofList evs dom0 dur img ua).handoff :=
    funext₂ fun i j => propext (h.at_.canonicalHandoff i j)
  have h3 : (Execution.ofList evs' dom0 dur img ua).size = (Execution.ofList evs dom0 dur img ua).size := h.length
  unfold Execution.ofList at h1 h2 h3 ⊢
  simp only at h1 h2 h3 ⊢
  rw [h1, h2, h3]

end Gabbro.Core.Axiomatic
