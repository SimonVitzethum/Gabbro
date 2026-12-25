module

public import Core.Lang.M0a.Proofs.Image.Sim.Hush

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

theorem Leads.moving {l : Nat} (h : Leads I (fun u d q => T u d q ∧ l < q.rip) u d p) (hl : p.rip = l) :
    Moving I T u d p := by
  obtain ⟨v, h1, h2⟩ := h.moves fun _ _ hn => Nat.ne_of_gt hn.2 hl
  exact ⟨v, h1, h2.mono fun _ _ _ h => h.trans fun _ _ _ h => .here h.1⟩

/-- The line acts on the books of more than its own context, with instructions that have to be followed apart: a start,
    a wait, and what takes a lock or gives it back. -/
def _root_.Gabbro.Core.Lang.M0a.Extra.apart : Extra → Bool
  | .spawn .. | .join _ | .lock .. | .unlock _ => true
  | _ => false

/-- A line that is followed apart, or the end of a context another one may wait for. -/
def Shared (I : Img) (u : Mid) : Prop :=
  ∃ a k, u.now = .atom a k ∧ (a = .stop ∧ I.yard ≠ none ∨ ∃ x on, a = .more x on ∧ x.apart = true)

/-- After steps nobody sees the thread has a move of the lines, or is at a line that is followed apart. -/
def Going (I : Img) (T : Mid → Due → Pt → Prop) (u : Mid) (d : Due) (p : Pt) : Prop :=
  ∃ v, Relation.ReflTransGen Hush u v ∧ (Takes I (Leads I T) v d p ∨ T v d p ∧ Shared I v)

theorem Quiets.hush (h : Quiets u v) : Relation.ReflTransGen Hush u v :=
  h.lift id fun _ _ ⟨_, h1, h2⟩ => .quiet h1 h2

theorem Moving.going (h : Moving I T u d p) : Going I T u d p :=
  let ⟨v, h1, h2⟩ := h
  ⟨v, Quiets.hush h1, .inl h2⟩

section lines

variable {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {K : List KCode} {k : KCode}

/-- A line of the thin forms, if the lines behind it go on. -/
theorem more_comes {x : Extra} {on : x.on = true}
    (ih : ∀ {R : Regs}, Rel P M ⟨R, B, L, k, K, false⟩ d p → Going I (Rel P M) ⟨R, B, L, k, K, false⟩ d p)
    (h : Rel P M ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p) :
    Going I (Rel P M) ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p := by
  cases x with
  | spawn | join | lock | unlock => exact ⟨_, .refl, .inr ⟨h, _, _, rfl, .inr ⟨_, on, rfl, rfl⟩⟩⟩
  | mark => exact (point_form (fun _ _ => rfl) .mark .mark h).moving rfl |>.going
  | require => exact (point_form (fun _ _ => rfl) .require .require h).moving rfl |>.going
  | share => exact (share_form h).moving rfl |>.going
  | grant => exact (grant_form h).moving rfl |>.going
  | allocL => exact (place_form h).moving rfl |>.going
  | pick =>
    obtain ⟨V, h0, h⟩ := pick_rel h
    exact let ⟨v, h1, h2⟩ := ih h; ⟨v, .head h0 h1, h2⟩
  | _ => exact let ⟨_, _, _, h⟩ := h.starts nofun; h.fit.2.2.elim

/-- An instruction line, likewise. -/
theorem atom_comes {a : Atom}
    (ih : ∀ {R : Regs}, Rel P M ⟨R, B, L, k, K, false⟩ d p → Going I (Rel P M) ⟨R, B, L, k, K, false⟩ d p)
    (h : Rel P M ⟨R, B, L, .atom a k, K, false⟩ d p) : Going I (Rel P M) ⟨R, B, L, .atom a k, K, false⟩ d p := by
  cases a with
  | more x on => exact more_comes ih h
  | load => exact (load_form h).moving rfl |>.going
  | store => exact (store_form h).moving rfl |>.going
  | allocS => exact (alloc_form h).moving rfl |>.going
  | free a =>
    cases hc : I.cell a with
    | none => exact (free_form hc h).moving rfl |>.going
    | some c => exact (leave_form hc h).moving rfl |>.going
  | send => exact (send_form h).moving rfl |>.going
  | ask =>
    obtain ⟨e, h1, h2, h3⟩ := ask_form h
    obtain ⟨v, h4, h5⟩ := ih h3
    exact ⟨v, .head (.quiet h1 h2) h4, h5⟩
  | take => exact (take_form h).moving rfl |>.going
  | present => exact (present_form h).moving rfl |>.going
  | payload => exact (payload_form h).moving rfl |>.going
  | assert => exact (assert_form h).moving rfl |>.going
  | stop =>
    by_cases hy : I.yard = none
    · exact (stop_form (T := Next P M p.rip) hy h).moving rfl |>.going
    · exact ⟨_, .refl, .inr ⟨h, _, _, rfl, .inl ⟨rfl, hy⟩⟩⟩

end lines

/-- A thread at a line moves on, or is at one that is followed apart. -/
theorem comes {d : Due} {p : Pt} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} : ∀ {K : List KCode} {k : KCode},
    Rel P M ⟨R, B, L, k, K, false⟩ d p → Going I (Rel P M) ⟨R, B, L, k, K, false⟩ d p := by
  intro K
  induction K generalizing R with
  | nil =>
    intro k
    induction k generalizing R with
    | done => exact fun h => let ⟨_, hF, _⟩ := h.at_; hF.2.elim
    | set => exact fun h => (set_form h).moving rfl |>.going
    | cond => exact fun h => (cond_form h).moving rfl |>.going
    | alt => exact fun h => (alt_form h).moving rfl |>.going
    | loop => exact fun h => (loop_form h).moving rfl |>.going
    | atom a k ih => exact atom_comes fun {_} => ih
  | cons m K ihK =>
    intro k
    induction k generalizing R with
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
        exact ⟨v, .head (.quiet hs trivial) h4, h5⟩
      · refine ⟨_, .refl, .inl (.go (i := .jmp l') hj rfl trivial fun _ => .quiet hs trivial (.here ?_))⟩
        exact ⟨rfl, rfl, hf, ⟨.no, hF, trivial⟩, hH.frame (.of (fun _ _ => rfl) rfl rfl)⟩
    | set => exact fun h => (set_form h).moving rfl |>.going
    | cond => exact fun h => (cond_form h).moving rfl |>.going
    | alt => exact fun h => (alt_form h).moving rfl |>.going
    | loop => exact fun h => (loop_form h).moving rfl |>.going
    | atom a k ih => exact atom_comes fun {_} => ih

/-- A thread on the way to a line moves on, and is on such a way again, or is at a line that is followed apart. -/
theorem Leads.going (h : Leads I (Rel P M) u d p) : Going I (Rel P M) u d p := by
  induction h with
  | @here u d p h =>
    obtain ⟨R, B, L, k, K, o⟩ := u
    cases o with
    | false => exact comes h
    | true => exact absurd h.over nofun
  | quiet h1 h2 _ ih => exact let ⟨v, h3, h4⟩ := ih; ⟨v, .head (.quiet h1 h2) h3, h4⟩
  | move T' h1 h2 _ => exact ⟨_, .refl, .inl (h1.mono h2)⟩

/-- In an image without a yard no line is one of a second context, so each has its instructions. -/
theorem Hush.quiets (hy : I.yard = none) (h : Relation.ReflTransGen Hush u v)
    (hf : FineOn (Sound I.yard M) u.rest u.regs u.now) :
    Quiets u v ∧ (v.over = false → FineOn (Sound I.yard M) v.rest v.regs v.now) := by
  induction h with
  | refl => exact ⟨.refl, fun _ => hf⟩
  | tail _ h ih =>
    cases h with
    | quiet h1 h2 => exact ⟨ih.1.tail ⟨_, h1, h2⟩, h1.fine (ih.2 (by cases h1 <;> rfl))⟩
    | pick => exact ((ih.2 rfl).here.2.2 hy).elim

/-- In a program of one context every line is the context's alone: what every state of a run of its image has. -/
theorem goes_on (hy : I.yard = none) (h : Leads I (Rel P M) u d p) : Moving I (Rel P M) u d p := by
  induction h with
  | here h =>
    obtain ⟨v, h1, h2⟩ := (Leads.here h : Leads I (Rel P M) _ _ _).going
    refine ⟨v, (Hush.quiets hy h1 h.fine).1, h2.resolve_right fun ⟨h3, a, k, h4, h5⟩ => ?_⟩
    rcases h5 with ⟨_, h5⟩ | ⟨x, on, rfl, _⟩
    · exact h5 hy
    · have h6 := h3.fine
      rw [h4] at h6
      exact h6.here.2.2 hy
  | quiet h1 h2 _ ih => exact let ⟨v, h3, h4⟩ := ih; ⟨v, .head ⟨_, h1, h2⟩ h3, h4⟩
  | move T' h1 h2 _ => exact ⟨_, .refl, h1.mono h2⟩

end Gabbro.Core.Lang.M0a.OnS
