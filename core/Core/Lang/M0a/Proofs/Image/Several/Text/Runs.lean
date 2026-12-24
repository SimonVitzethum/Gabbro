module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Team

/-
  The runs of the text of two contexts from the start of the machine (`Team.books`, `Team.legs`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {π : Plan} {f : Nat} {tr : STrace} {s' : SState}

/-- The place at which the machine starts, for a text that has the free node `f`. -/
def Place.first (os : Os) (f : Nat) : Place where
  at_ := 0
  reg q := word (os.startRegs q)
  flags := (· = os.startFlags)
  own := Covered os.loaded
  val := (SState.start os).mem
  stand _ := .fresh f
  clean := True
  alone := True
  deal := ⟨fun _ _ => True, fun _ => none⟩

/-- The books at the start of the machine: the first thread owns every byte the image was loaded with, and no lock is
    shared. -/
noncomputable def Book.first (os : Os) (f : Nat) : Book :=
  ⟨handed (fun _ => none) (Covered os.loaded) (some 0), fun _ => ⟨false, f, [], false, none⟩, fun _ => [], (· = 0),
    fun _ => none⟩

theorem first_in {b : Nat} (h : Covered os.loaded b) : (Book.first os f).own b = some 0 := if_pos h

theorem first_out {b : Nat} (h : ¬ Covered os.loaded b) : (Book.first os f).own b = none := if_neg h

/-- The start of the machine fits its books. -/
theorem first_fresh : Fresh (Book.first os f) (SState.start os) where
  shared _ := rfl
  pend _ := rfl
  done _ := rfl
  own b k h := by
    by_cases h1 : Covered os.loaded b
    · exact (Option.some.inj ((first_in h1).symm.trans h)).symm
    · cases (first_out h1).symm.trans h
  live k := by
    show k = 0 ↔ ∃ t : Thread, (if k = 0 then some _ else none) = some t ∧ t.done = false
    by_cases hk : k = 0
    · rw [if_pos hk]
      exact ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ => hk⟩
    · rw [if_neg hk]
      exact ⟨fun h => absurd h hk, fun ⟨_, h, _⟩ => nomatch h⟩
  empty k := by
    by_cases hk : k = 0
    · subst hk
      rfl
    · rw [bufOf, show (SState.start os).threads k = none from if_neg hk]
      rfl

/-- A text whose first place is safe runs with books. -/
theorem From.books (h : From img os hw W Never 0 (Place.first os f)) (hr : SRun img os hw (SState.start os) tr s')
    (htame : ∀ (n : Nat) s e, tr[n]? = some (s, e) → Tame e)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) : ∃ G, Books tr img W G := by
  have only : ∀ {k t}, (SState.start os).threads k = some t →
      k = 0 ∧ t = Thread.start os.startRegs os.startFlags := fun {k t} ht => by
    change (if k = 0 then some _ else none) = _ at ht
    split at ht
    · cases ht
      exact ⟨by assumption, rfl⟩
    · cases ht
  have hcrew : Crew tr img os W (Safe img os hw W Never) (fun _ => ⟨fun _ _ => True, fun _ => none⟩) 0 (Book.first os f)
      (SState.start os) := by
    refine ⟨⟨1, fun j hj => if_neg fun h1 => ?_⟩, fun k t ht _ => ?_, ⟨fun _ _ _ _ _ _ h1 => (nomatch h1),
      fun k k' _ _ _ h1 _ h2 _ _ _ => (only h1).1.trans (only h2).1.symm⟩, fun _ _ => ⟨fun _ h1 => h1, fun b => ?_⟩⟩
    · rw [h1] at hj
      exact absurd hj (Nat.not_succ_le_zero 0)
    · obtain ⟨rfl, rfl⟩ := only ht
      refine ⟨⟨_, Covered os.loaded, mask (Covered os.loaded) (SState.start os).mem, fun _ => .fresh f, True, True,
        ⟨fun _ _ => True, fun _ => none⟩⟩, ⟨rfl, fun b => ⟨fun h1 => first_in h1, fun h1 =>
          Classical.byContradiction fun h2 => by cases (first_out h2).symm.trans h1⟩, rfl,
          fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ j => Iff.rfl⟩, h _ ?_, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, fun _ h1 => mask_in h1, rfl, id, id, rfl⟩
    · by_cases h1 : Covered os.loaded b
      · exact .inl h1
      · exact .inr ⟨first_out h1, fun ⟨_, h2, _⟩ => (nomatch h2), fun i hi => absurd hi (Nat.not_lt_zero i),
          fun _ _ h2 => (nomatch h2)⟩
  obtain ⟨G, h1, _⟩ := crew_books hr htame hmap hun hdis first_fresh hcrew fun _ _ h1 hd =>
    (h1.case hd).resolve_left id
  exact ⟨G, h1⟩

/-- **No run of the text of two contexts has a race, also at what context 1 left; the lock has one holder at a time, and
    the discipline of the locks holds**, whatever the bodies are. -/
theorem Team.legs (h : Team img os hw W Never π) (g : π.Sound img os W) (hr : SRun img os hw (SState.start os) tr s')
    (htame : ∀ (n : Nat) s e, tr[n]? = some (s, e) → Tame e)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) :
    RaceFree tr img ∧ LockExclusive tr img ∧ LockDiscipline tr img :=
  let ⟨_, h1⟩ := (h.first_safe g (p := Place.first os π.f) rfl g.loaded (fun _ => rfl) trivial rfl).books
    hr htame hmap hun hdis
  ⟨h1.raceFree, h1.lockExclusive, h1.lockDiscipline⟩

end Gabbro.Core.S.Ledger
