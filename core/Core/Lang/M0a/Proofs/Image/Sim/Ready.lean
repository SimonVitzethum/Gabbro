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

/-- A line for the order of starts: it has no instruction. -/
def Extra.still : Extra → Bool
  | .mark _ | .require _ => true
  | _ => false

/-- A step of the lines no instruction shows, or a line that has none. -/
inductive Hush : Mid → Mid → Prop where
  | quiet {u v : Mid} {e : Option Deed} : u.Step e v → Quiet e → Hush u v
  | order {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode}
      {K : List KCode} : Extra.still x = true →
      Hush ⟨R, B, L, .atom (.more x on) k, K, false⟩ ⟨R, B, L, k, K, false⟩

/-- A line whose instructions touch what is not the context's alone: they are followed apart. -/
def Shared (I : Img) (u : Mid) : Prop :=
  ∃ a k, u.now = .atom a k ∧ (a = .stop ∧ I.yard ≠ none ∨ ∃ x on, a = .more x on ∧ Extra.still x = false)

/-- After steps nobody sees the thread has a move of the lines, or is at a line that is followed apart. -/
def Going (I : Img) (T : Mid → Due → Pt → Prop) (u : Mid) (d : Due) (p : Pt) : Prop :=
  ∃ v, Relation.ReflTransGen Hush u v ∧ (Takes I (Leads I T) v d p ∨ T v d p ∧ Shared I v)

theorem Quiets.hush (h : Quiets u v) : Relation.ReflTransGen Hush u v :=
  h.lift id fun _ _ ⟨_, h1, h2⟩ => .quiet h1 h2

theorem Moving.going (h : Moving I T u d p) : Going I T u d p :=
  let ⟨v, h1, h2⟩ := h
  ⟨v, Quiets.hush h1, .inl h2⟩

/-- A line without an instruction. -/
theorem order_rel {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode}
    {K : List KCode} (hx : Extra.still x = true) (h : Rel P M ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p) :
    Rel P M ⟨R, B, L, k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨o', ⟨_, rfl, _⟩, ht⟩ := hF.here.typed
  have himg : (Atom.more x on).image I.size I.ends p.rip = [] := by
    show I.ends.more x p.rip = []
    rw [Around.more]
    cases x with
    | mark | require => cases I.ends.yard <;> rfl
    | _ => cases hx
  have hd : ∃ ev, (Atom.more x on).Does R ev R := by
    cases x with
    | mark => exact ⟨_, .more .mark⟩
    | require => exact ⟨_, .more .require⟩
    | _ => cases hx
  obtain ⟨ev, hd⟩ := hd
  have hs := (stand_app.mp hF.here.stand).2
  rw [himg] at hs
  refine ⟨rfl, rfl, hf.past fun _ h => ⟨fun hl => h.at_ (.atom hd hl), fun hl => h.fin (.atom hd hl)⟩,
    ⟨.no, Follow.past (m := .atom (.more x on) k) ⟨hs, ht⟩ ?_ (fun h => h.resolve_left nofun) hF, trivial⟩, hH⟩
  show _ = p.rip + ((Atom.more x on).image I.size I.ends p.rip ++ _).length
  rw [himg]
  rfl

/-- A thread at a line moves on, or is at one that is followed apart. -/
theorem comes {d : Due} {p : Pt} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} : ∀ {K : List KCode} {k : KCode},
    Rel P M ⟨R, B, L, k, K, false⟩ d p → Going I (Rel P M) ⟨R, B, L, k, K, false⟩ d p := by
  intro K
  induction K with
  | nil =>
    intro k
    induction k with
    | done => exact fun h => let ⟨_, hF, _⟩ := h.at_; hF.2.elim
    | set => exact fun h => (set_form h).moving rfl |>.going
    | cond => exact fun h => (cond_form h).moving rfl |>.going
    | alt => exact fun h => (alt_form h).moving rfl |>.going
    | loop => exact fun h => (loop_form h).moving rfl |>.going
    | atom a k ih =>
      intro h
      cases a with
      | more x on =>
        cases hx : Extra.still x with
        | true =>
          obtain ⟨v, h1, h2⟩ := ih (order_rel hx h)
          exact ⟨v, .head (.order hx) h1, h2⟩
        | false => exact ⟨_, .refl, .inr ⟨h, _, _, rfl, .inr ⟨x, on, rfl, hx⟩⟩⟩
      | load => exact (load_form h).moving rfl |>.going
      | store => exact (store_form h).moving rfl |>.going
      | allocS => exact (alloc_form h).moving rfl |>.going
      | free => exact (free_form h).moving rfl |>.going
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
        exact ⟨v, .head (.quiet hs trivial) h4, h5⟩
      · refine ⟨_, .refl, .inl (.go (i := .jmp l') hj rfl trivial fun _ => .quiet hs trivial (.here ?_))⟩
        exact ⟨rfl, rfl, hf, ⟨.no, hF, trivial⟩, hH.frame (.of (fun _ _ => rfl) rfl rfl)⟩
    | set => exact fun h => (set_form h).moving rfl |>.going
    | cond => exact fun h => (cond_form h).moving rfl |>.going
    | alt => exact fun h => (alt_form h).moving rfl |>.going
    | loop => exact fun h => (loop_form h).moving rfl |>.going
    | atom a k ih =>
      intro h
      cases a with
      | more x on =>
        cases hx : Extra.still x with
        | true =>
          obtain ⟨v, h1, h2⟩ := ih (order_rel hx h)
          exact ⟨v, .head (.order hx) h1, h2⟩
        | false => exact ⟨_, .refl, .inr ⟨h, _, _, rfl, .inr ⟨x, on, rfl, hx⟩⟩⟩
      | load => exact (load_form h).moving rfl |>.going
      | store => exact (store_form h).moving rfl |>.going
      | allocS => exact (alloc_form h).moving rfl |>.going
      | free => exact (free_form h).moving rfl |>.going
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

/-- A thread on the way to a line moves on, and is on such a way again, or is at a line that is followed apart. -/
theorem Leads.going (h : Leads I (Rel P M) u d p) : Going I (Rel P M) u d p := by
  induction h with
  | here h =>
    rename_i u d p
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
    | order => exact ((ih.2 rfl).here.2.2 hy).elim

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
