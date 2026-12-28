module

public import Core.Lang.M0a.Proofs.Image.Compare.Told
public import Mathlib.Data.List.Forall2

/-
  The host of the secret-free run (`holding`): a host that lets no answer depend on a secret one is that host itself,
  and under the blind contract every host answers the secret-free run as it answered the first one.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {ℓ : Nat} {c : OsContract}

/-- Two entries of a history are the same call, and differ in the answer only where the question lies outside `ℓ`. -/
def SameQuestion (img : SImage) (ℓ : Nat) (e e' : Nat × Nat × List Nat × Nat × List Pending) : Prop :=
  e = e' ∨ ((e.1, e.2.1, e.2.2.1) = (e'.1, e'.2.1, e'.2.2.1) ∧
    ∃ q, img.io.input e'.2.1 e'.2.2.1 = some q ∧ img.decl.qlabel q &&& ℓ ≠ img.decl.qlabel q)

/-- The host lets nothing it does later depend on an answer it gave to a question outside `ℓ`. -/
def Hides (img : SImage) (os : Os) (ℓ : Nat) : Prop :=
  ∀ h h' : HostHist, List.Forall₂ (SameQuestion img ℓ) h h' → os.answer h = os.answer h' ∧ os.spawn h = os.spawn h'

/-- A history and the one the host goes on from ask the same. -/
theorem held_asks (first h : HostHist) : List.Forall₂ (SameQuestion img ℓ) (held img ℓ first h) h := by
  refine List.forall₂_iff_get.mpr ⟨List.length_mapIdx, fun i h1 h2 => ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [held, List.getElem_mapIdx]
  split
  · rename_i q f hq _
    by_cases hc : img.decl.qlabel q &&& ℓ ≠ img.decl.qlabel q ∧
        (f.1, f.2.1, f.2.2.1) = (h[i].1, h[i].2.1, h[i].2.2.1)
    · rw [if_pos hc]
      exact .inr ⟨hc.2, q, hq, hc.1⟩
    · rw [if_neg hc]
      exact .inl rfl
  · exact .inl rfl

/-- **A host that hides goes on as it is**: for it the secret-free run of `Secure` is a run under the same host. -/
theorem Hides.holding (hh : Hides img os ℓ) (first : HostHist) : holding img os ℓ first = os := by
  have h1 : (fun h => os.answer (held img ℓ first h)) = os.answer := funext fun h => (hh _ _ (held_asks first h)).1
  have h2 : (fun h => os.spawn (held img ℓ first h)) = os.spawn := funext fun h => (hh _ _ (held_asks first h)).2
  show { os with answer := fun h => os.answer (held img ℓ first h)
                 spawn := fun h => os.spawn (held img ℓ first h) } = os
  rw [h1, h2]

/-- The generic host hides: it looks at no answer but the readings of its clock, and those answer no question. -/
theorem hides_genericOs (hio : ∀ n args, img.io.input n args = genericContract.io.input n args) :
    Hides img genericOs ℓ := by
  intro h h' ha
  have key : ∀ c, readings genericContract.io h c = readings genericContract.io h' c := fun c => by
    have go : ∀ l, h.foldl (fun l e => if e.2.1 = 2 ^ 64 then [] else
          if genericContract.io.times e.2.1 = true ∧ e.2.2.1.getD 0 0 = c then l ++ [e.2.2.2.1] else l) l =
        h'.foldl (fun l e => if e.2.1 = 2 ^ 64 then [] else
          if genericContract.io.times e.2.1 = true ∧ e.2.2.1.getD 0 0 = c then l ++ [e.2.2.2.1] else l) l := by
      induction ha with
      | nil => exact fun _ => rfl
      | @cons e e' _ _ h1 _ ih =>
        intro l
        rw [List.foldl_cons, List.foldl_cons]
        rcases h1 with rfl | ⟨h2, q, h3, -⟩
        · exact ih _
        · have h4 : e.2.1 = e'.2.1 := congrArg (·.2.1) h2
          have h5 : genericContract.io.times e'.2.1 = false := by
            rw [hio] at h3
            refine Bool.eq_false_iff.mpr fun h6 => ?_
            rw [show e'.2.1 = 12 from beq_iff_eq.mp h6] at h3
            cases h3
          rw [h4, h5]
          by_cases h6 : e'.2.1 = 2 ^ 64
          · rw [if_pos h6, if_pos h6]
            exact ih _
          · rw [if_neg h6, if_neg h6, if_neg fun h => Bool.false_ne_true h.1, if_neg fun h => Bool.false_ne_true h.1]
            exact ih _
    exact go []
  refine ⟨?_, rfl⟩
  funext n args view mapped r ps
  simp only [genericOs, key]

/-- Two entries are alike to a blind host, but for the answers to questions outside `ℓ`. -/
def AlikeEntry (img : SImage) (ℓ : Nat) (e e' : Nat × Nat × List Nat × Nat × List Pending) : Prop :=
  blindBlankEntry img.io e = blindBlankEntry img.io e' ∨ SameQuestion img ℓ e e'

/-- A history that is alike but for the secrets is blindly alike once the host goes on from what it told. -/
theorem held_blind {first h h' : HostHist} (hp : h <+: first) (ha : List.Forall₂ (AlikeEntry img ℓ) h h')
    (hc : c.io = img.io) : HistBlindEq c h (held img ℓ first h') := by
  obtain ⟨hl, ha⟩ := List.forall₂_iff_get.mp ha
  refine List.ext_getElem (by rw [List.length_map, List.length_map, held, List.length_mapIdx, hl]) fun i h1 h2 => ?_
  rw [List.length_map] at h1
  have h3 : i < h'.length := hl ▸ h1
  have hf : first[i]? = some h[i] := by
    obtain ⟨r, rfl⟩ := hp
    rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
  have := ha i h1 h3
  rw [List.get_eq_getElem, List.get_eq_getElem] at this
  simp only [held, List.getElem_map, List.getElem_mapIdx, hf, hc]
  split
  · rename_i q f hq hs
    cases hs
    by_cases hc : img.decl.qlabel q &&& ℓ ≠ img.decl.qlabel q ∧
        (h[i].1, h[i].2.1, h[i].2.2.1) = (h'[i].1, h'[i].2.1, h'[i].2.2.1)
    · rw [if_pos hc]
    · rw [if_neg hc]
      rcases this with h4 | h4 | ⟨h4, q', h5, h6⟩
      · exact h4
      · rw [h4]
      · cases hq.symm.trans h5
        exact (hc ⟨h6, h4⟩).elim
  · rename_i hn
    rcases this with h4 | h4 | ⟨-, q, h5, -⟩
    · exact h4
    · rw [h4]
    · exact (hn q h[i] h5 rfl).elim

/-- **Every host that keeps a blind contract answers the secret-free run as it answered the first.** -/
theorem OsOk.held_answers (ho : OsOk c os) (hc : c.io = img.io) (hb : c.io.blind = true) {first h h' : HostHist}
    (hp : h <+: first) (ha : List.Forall₂ (AlikeEntry img ℓ) h h') {n : Nat} {args : List Nat} {view : Bytes}
    {mapped : List (Nat × Nat)} {r : Nat} {ps : List Pending} (hi : c.io.input n args = none)
    (h : os.answer h n args view mapped r ps) :
    (holding img os ℓ first).answer h' n args view mapped r ps :=
  ho.blindAnswers _ _ n args args view mapped r ps (held_blind hp ha hc) hb (by rw [hi]; rfl) rfl
    (fun _ _ => rfl) h

end Gabbro.Core.S
