module

public import Core.Lang.M0a.Proofs.Image.Sim.Alloc

/-
  The whole tree from the theorems of its forms: a thread at a line, or anywhere on the way to the next one, has a move
  that is one of the lines, whatever the host answers, and is on such a way again behind it. So a new form needs its
  own theorem and one case here.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {u v w : Mid} {d : Due} {p : Pt}

/-- Steps of the lines no instruction shows. -/
abbrev Quiets : Mid → Mid → Prop := Relation.ReflTransGen fun u v => ∃ e, u.Step e v ∧ Quiet e

/-- After steps nobody sees the thread has a move of the lines, behind which it is on a way to `T`. -/
def Moving (I : Img) (T : Mid → Due → Pt → Prop) (u : Mid) (d : Due) (p : Pt) : Prop :=
  ∃ v, Quiets u v ∧ Takes I (Leads I T) v d p

theorem Leads.moving {l : Nat} (h : Leads I (Next P M l) u d p) (hl : p.rip = l) : Moving I (Rel P M) u d p := by
  obtain ⟨v, h1, h2⟩ := h.moves fun _ _ hn => Nat.ne_of_gt hn.2 hl
  exact ⟨v, h1, h2.mono fun _ _ _ h => h.trans fun _ _ _ h => .here h.1⟩

/-- A thread at a line moves on. -/
theorem ready {d : Due} {p : Pt} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} : ∀ {K : List KCode} {k : KCode},
    Rel P M ⟨R, B, L, k, K, false⟩ d p → Moving I (Rel P M) ⟨R, B, L, k, K, false⟩ d p := by
  intro K
  induction K with
  | nil =>
    intro k
    induction k with
    | done => exact fun h => let ⟨_, hF, _⟩ := h.at_; hF.2.elim
    | set => exact fun h => (set_form h).moving rfl
    | cond => exact fun h => (cond_form h).moving rfl
    | alt => exact fun h => (alt_form h).moving rfl
    | loop => exact fun h => (loop_form h).moving rfl
    | atom a k ih =>
      intro h
      cases a with
      | more x on => exact (x.off on).elim
      | load => exact (load_form h).moving rfl
      | store => exact (store_form h).moving rfl
      | allocS => exact (alloc_form h).moving rfl
      | free => exact (free_form h).moving rfl
      | send => exact (send_form h).moving rfl
      | ask =>
        obtain ⟨e, h1, h2, h3⟩ := ask_form h
        obtain ⟨v, h4, h5⟩ := ih h3
        exact ⟨v, .head ⟨e, h1, h2⟩ h4, h5⟩
      | take => exact (take_form h).moving rfl
      | present => exact (present_form h).moving rfl
      | payload => exact (payload_form h).moving rfl
      | assert => exact (assert_form h).moving rfl
      | stop => exact (stop_form (T := Next P M p.rip) h).moving rfl
  | cons m K ihK =>
    intro k
    induction k with
    | done =>
      intro h
      obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
      obtain ⟨_, l', hj, hF⟩ := hF
      have hs : (⟨R, B, L, .done, m :: K, false⟩ : Mid).Step none ⟨R, B, L, m, K, false⟩ := .pop
      have hf := hs.fine hf rfl
      rcases hj with hj | hj
      · obtain ⟨v, h4, h5⟩ := ihK (k := m)
          (⟨rfl, rfl, hf, ⟨.no, by rw [show p.rip = l' from hj]; exact hF, trivial⟩, hH⟩ :
          Rel P M ⟨R, B, L, m, K, false⟩ .no p)
        exact ⟨v, .head ⟨_, hs, trivial⟩ h4, h5⟩
      · refine ⟨_, .refl, .go (i := .jmp l') hj rfl trivial fun _ => .quiet hs trivial (.here ?_)⟩
        exact ⟨rfl, rfl, hf, ⟨.no, hF, trivial⟩, hH.frame (.of (fun _ _ => rfl) rfl rfl)⟩
    | set => exact fun h => (set_form h).moving rfl
    | cond => exact fun h => (cond_form h).moving rfl
    | alt => exact fun h => (alt_form h).moving rfl
    | loop => exact fun h => (loop_form h).moving rfl
    | atom a k ih =>
      intro h
      cases a with
      | more x on => exact (x.off on).elim
      | load => exact (load_form h).moving rfl
      | store => exact (store_form h).moving rfl
      | allocS => exact (alloc_form h).moving rfl
      | free => exact (free_form h).moving rfl
      | send => exact (send_form h).moving rfl
      | ask =>
        obtain ⟨e, h1, h2, h3⟩ := ask_form h
        obtain ⟨v, h4, h5⟩ := ih h3
        exact ⟨v, .head ⟨e, h1, h2⟩ h4, h5⟩
      | take => exact (take_form h).moving rfl
      | present => exact (present_form h).moving rfl
      | payload => exact (payload_form h).moving rfl
      | assert => exact (assert_form h).moving rfl
      | stop => exact (stop_form (T := Next P M p.rip) h).moving rfl

/-- A thread on the way to a line moves on, and is on such a way again: what every state of a run of the image has. -/
theorem goes_on (h : Leads I (Rel P M) u d p) : Moving I (Rel P M) u d p := by
  induction h with
  | here h =>
    rename_i u d p
    obtain ⟨R, B, L, k, K, o⟩ := u
    cases o with
    | false => exact ready h
    | true => exact absurd h.over nofun
  | quiet h1 h2 _ ih => exact let ⟨v, h3, h4⟩ := ih; ⟨v, .head ⟨_, h1, h2⟩ h3, h4⟩
  | move T' h1 h2 _ => exact ⟨_, .refl, h1.mono h2⟩

end Gabbro.Core.Lang.M0a.OnS
