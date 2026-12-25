module

public import Core.Lang.M0a.Proofs.Decls.Program

/-
  What the lines of a program do with locks: each takes a lock with its number as the rank, and makes and takes up only
  places of locks that are declared.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {L : List Nat} {k : KCode} {p : Prog} {c : Ctx} {n : Nat}

/-- The line stops no other context; a lock has its number as its rank, and a place is one of a lock of `L`. -/
def Atom.Held (L : List Nat) : Atom → Prop
  | .more (.preempt _) _ => False
  | .more (.lock l r) _ => r = l
  | .more (.allocL _ _ _ _ _ l) _ | .more (.pick l _) _ => l ∈ L
  | _ => True

theorem Atom.Plain.held : ∀ a : Atom, a.Plain → a.Held L
  | .more _ _, h => h.elim
  | .load .., _ | .store .., _ | .allocS .., _ | .free _, _ | .send .., _ | .ask _, _ | .take .., _ | .present .., _
  | .payload .., _ | .assert _, _ | .stop, _ => trivial

/-- The instruction is one the runs of several contexts are proved for, and keeps the order of the locks and `L`. -/
structure HeldForm (L : List Nat) (i : Instr) : Prop where
  team : TeamForm i
  rank : ∀ l r, i = .lock l r → r = l
  place : ∀ a s w lb k l ly ex, i = .allocS a s w lb k l ly ex → l ≠ 0 → l ∈ L

theorem InstrForm.held {i : Instr} (h : InstrForm i) : HeldForm L i :=
  ⟨h.crew.team, fun _ _ he => (by subst he; exact h.elim), fun _ _ _ _ _ _ _ _ he hl => (by
    subst he; exact absurd h.2.2.1 hl)⟩

theorem heldForm_atom (ρ : Nat → Reg) {a : Atom} (h : a.Held L) : HeldForm L (a.instr ρ) := by
  cases a with
  | more x hx => rcases Extra.ruled hx with ⟨s, c, d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ |
      ⟨l, n, rfl⟩ | ⟨l, rfl⟩ | ⟨a, c, rfl⟩ | ⟨a, i, rfl⟩ | ⟨a, c, rfl⟩ | ⟨a, s, w, p, rfl⟩ <;> first
    | exact h.elim
    | exact ⟨trivial, fun _ _ he => by cases he; exact h, nofun⟩
    | exact ⟨⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ _ _ _ _ _ _ _ he _ => by cases he; exact h⟩
    | exact ⟨trivial, nofun, nofun⟩
    | exact ⟨rfl, nofun, nofun⟩
  | _ => exact InstrForm.held (instrForm_atom ρ _ fun _ _ h => by cases h)

theorem low_held (num : Numbers) (b : Body) (vs : Homes) (n : Nat) : (b.low num vs n).1.All (Atom.Held L) :=
  low_all Atom.Plain.held num (T := b.takes) b vs n (.inr ⟨⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ => rfl, fun _ _ _ => trivial, fun _ _ _ => rfl, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ => rfl, fun _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ _ _ => trivial⟩, fun _ h => h⟩)

theorem close_held (num : Numbers) (n : Nat) : (num.close n).All (Atom.Held L) :=
  close_ind (Q := KCode.All (Atom.Held L)) ⟨trivial, trivial⟩ (fun _ _ hk => hk)
    (fun _ _ _ hk => ⟨rfl, trivial, trivial, hk⟩) fun _ _ _ hk => ⟨trivial, hk⟩

theorem placeAll_held (hk : k.All (Atom.Held L)) : ∀ (ls : List (Nat × Nat)) (d : List Nat), (∀ x ∈ ls, x.1 ∈ L) →
    (placeAll n ls d k).All (Atom.Held L)
  | [], _, _ => hk
  | (l, v) :: ls, d, h => ⟨rfl, lineOf_all (x := .allocL l (n + 1) n 0 0 l) (k := .set _ _ (.cond _ _ _))
      (fun _ => h _ List.mem_cons_self) ⟨⟨trivial, close_held _ _⟩, trivial, trivial,
        placeAll_held hk ls _ fun x hx => h x (List.mem_cons_of_mem _ hx)⟩⟩

theorem pickAll_held (hk : k.All (Atom.Held L)) : ∀ (ls : List Nat) (i : Nat), ls ⊆ L →
    (pickAll n i ls k).All (Atom.Held L)
  | [], _, _ => hk
  | _ :: ls, i, h => ⟨h List.mem_cons_self, pickAll_held hk ls (i + 1) fun _ hx => h (List.mem_cons_of_mem _ hx)⟩

theorem Prog.whole_held (p : Prog) : p.whole.All (Atom.Held (p.latches.map Prod.snd)) := by
  have stop : ∀ (num : Numbers) (b : Body), (p.linesOf num b).All (Atom.Held (p.latches.map Prod.snd)) := fun num b =>
    KCode.All.app (m := .atom .stop .done) ⟨trivial, trivial⟩ (low_held _ b _ _)
  refine KCode.All.app ?_ (openLines_all (fun _ _ => trivial) (fun _ _ => trivial) (placeAll_held (stop _ _) _ _
    fun x hx => ?_) _ _)
  · induction p.crew with
    | nil => exact trivial
    | cons b l ih =>
      refine KCode.All.app ih ?_
      unfold Prog.crewCode pickLines
      split
      · exact requireAll_all (fun _ _ => trivial) (stop _ _) _
      · exact ⟨rfl, pickAll_held (k := .atom (.more (.unlock 0) rfl) _)
        ⟨trivial, requireAll_all (fun _ _ => trivial) (stop _ _) _⟩ _ _
          (p.gifts_sub b)⟩
  · exact p.places_fst ▸ List.mem_map_of_mem hx

/-- What the lines of one context do with locks. -/
theorem Prog.code_held (hc : c ∈ p.contexts) : (p.codeOf c).All (Atom.Held (p.latches.map Prod.snd)) := by
  obtain ⟨m, hw, _⟩ := p.entry_at hc
  have h1 := p.whole_held
  rw [hw] at h1
  exact h1.of_app.2.of_app.1

/-- What the instructions of the text do with locks. -/
theorem Prog.heldForm {pc : Nat} {i : Instr} (h : (elaborateText p.text).instr pc = some i) :
    HeldForm (p.latches.map Prod.snd) i := Prog.text_all InstrForm.held (heldForm_atom _) p.whole_held h

end Gabbro.Core.Lang.M0a
