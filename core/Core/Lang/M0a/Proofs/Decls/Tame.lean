module

public import Core.Lang.M0a.Header
public import Core.Lang.M0a.Proofs.Place.Closed
public import Core.Lang.M0a.Proofs.Text.Ruled
public import Core.Lang.M0a.Proofs.Decls.Forms

/-
  No line of a translated program stops another context, so each of its instructions is one of those the runs of
  several contexts are proved for.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The instruction line stops no other context. -/
def Atom.Tame : Atom → Prop
  | .more (.preempt _) _ => False
  | _ => True

/-- No line of the tree stops another context. -/
def KCode.Tame (k : KCode) : Prop := k.All Atom.Tame

section all

variable {P : Atom → Prop} {vs : Homes} {k : KCode}

theorem KCode.All.app {m : KCode} (h : m.All P) : ∀ {k : KCode}, k.All P → (k.app m).All P
  | .done, _ => h
  | .set _ _ k, h' => h.app (k := k) h'
  | .atom _ _, h' | .cond _ _ _, h' | .loop _ _ _, h' => ⟨h'.1, h.app h'.2⟩
  | .alt _ _ _ _, h' => ⟨h'.1, h'.2.1, h.app h'.2.2⟩

theorem test_all {r : Nat} (h : k.All P) (c : Cond) : (c.test vs r k).All P := by
  have more : ∀ cs : List Cmp, (testMore vs r k cs).All P := by
    intro cs
    induction cs with
    | nil => exact h
    | cons c cs ih => exact ⟨trivial, ih⟩
  exact more c.more

variable (hP : ∀ a : Atom, a.Plain → P a)

include hP

theorem assertAll_all (h : k.All P) : ∀ (n : Nat) (cs : List Cond), (assertAll vs n cs k).All P
  | _, [] => h
  | n, c :: cs => test_all (k := .atom (.assert n) _) ⟨hP _ trivial, assertAll_all h (n + 1) cs⟩ c

theorem measureEnd_all {m : Num} {x n : Nat} (h : k.All P) : (measureEnd vs m x n k).All P := by
  rw [measureEnd]
  split
  · exact ⟨hP _ trivial, h⟩
  · exact ⟨hP _ trivial, hP _ trivial, h⟩

omit hP in
theorem measureStart_all {m : Num} {x : Nat} (h : k.All P) : (measureStart vs m x k).All P := by
  rw [measureStart]
  split
  · exact h
  · exact h

/-- What holds of every plain line, and of the lines of a start and a wait where the body has them, holds of the code.
-/
theorem low_all (num : Name → Nat) : ∀ (b : Body) (vs : Homes) (n : Nat),
    b.plain = true ∨ (∀ s c d h, P (.more (.spawn s c d) h)) ∧ (∀ c h, P (.more (.join c) h)) → (b.low num vs n).1.All P
  | .done, _, _, _ => trivial
  | .ret, _, _, _ => ⟨hP _ trivial, trivial⟩
  | .letNum _ _ _ _ k, _, _, h | .setNum _ _ k, _, _, h => low_all num k _ _ h
  | .letLoad _ _ _ _ k, _, _, h | .setLoad _ _ _ k, _, _, h | .store _ _ _ k, _, _, h | .free _ k, _, _, h
  | .send _ _ k, _, _, h => ⟨hP _ trivial, low_all num k _ _ h⟩
  | .ask _ _ _ k, _, _, h => ⟨hP _ trivial, hP _ trivial, low_all num k _ _ h⟩
  | .alloc _ _ _ e k, _, _, h => ⟨hP _ trivial, low_all num e _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).1),
      low_all num k _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).2)⟩
  | .poll _ _ _ _ e k, _, _, h => ⟨⟨hP _ trivial, hP _ trivial, trivial⟩,
      low_all num e _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).1), hP _ trivial,
      low_all num k _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).2)⟩
  | .ite c t k, _, _, h => test_all (k := .cond _ _ _)
      ⟨low_all num t _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).1),
        low_all num k _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).2)⟩ c
  | .alt c t e k, _, _, h => test_all (k := .alt _ _ _ _)
      ⟨low_all num t _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1),
        low_all num e _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2),
        low_all num k _ _ (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).2)⟩ c
  | .loop c invs m b k, vs, n, h => by
    have h1 := fun vs n => low_all num b vs n (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).1)
    have h2 := fun vs n => low_all num k vs n (h.imp_left fun h => (Bool.and_eq_true_iff.mp h).2)
    refine assertAll_all hP (test_all (k := .loop _ _ _) ⟨measureStart_all (KCode.All.app ?_ (h1 _ _)), h2 _ _⟩ c) n
        invs
    split
    · exact trivial
    · exact assertAll_all hP (measureEnd_all hP (test_all (k := .done) trivial c)) _ _
  | .assert c k, _, _, h => test_all (k := .atom (.assert _) _) ⟨hP _ trivial, low_all num k _ _ h⟩ c
  | .more _ _ _ _ _ e k, _, _, h => by
    rcases h with h | h
    · cases h
    · unfold Body.low
      split
      · exact ⟨h.1 .., low_all num e _ _ (.inr h), low_all num k _ _ (.inr h)⟩
      · exact ⟨h.2 .., low_all num k _ _ (.inr h)⟩
      · exact ⟨hP _ trivial, trivial⟩

end all

theorem Atom.Plain.tame : ∀ a : Atom, a.Plain → a.Tame
  | .more _ _, h => h.elim
  | .load .., _ | .store .., _ | .allocS .., _ | .free _, _ | .send .., _ | .ask _, _ | .take .., _ | .present .., _
  | .payload .., _ | .assert _, _ | .stop, _ => trivial

theorem low_tame (num : Name → Nat) (b : Body) (vs : Homes) (n : Nat) : (b.low num vs n).1.Tame :=
  low_all Atom.Plain.tame num b vs n (.inr ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩)

/-- The code of a body without a statement of a thin form has no line of one. -/
theorem low_plain (num : Name → Nat) (b : Body) (vs : Homes) (n : Nat) (h : b.plain = true) :
    (b.low num vs n).1.All Atom.Plain := low_all (fun _ h => h) num b vs n (.inl h)

theorem lineOf_tame {x : Extra} {k : KCode} (hx : ∀ c, x ≠ .preempt c) (h : k.Tame) : (lineOf x k).Tame := by
  unfold lineOf
  split
  · refine ⟨?_, h⟩
    cases x <;> first | exact trivial | exact absurd rfl (hx _)
  · exact h

theorem requireAll_tame {k : KCode} (h : k.Tame) : ∀ ps : List Nat, (requireAll ps k).Tame
  | [] => h
  | p :: ps => lineOf_tame (x := .require p) (fun _ h => by cases h) (requireAll_tame h ps)

theorem openLines_tame {point : Name → Nat} {k : KCode} (h : k.Tame) : ∀ (n : Nat) (l : List Static),
    (openLines point n l k).Tame
  | _, [] => h
  | n, _ :: l => requireAll_tame (lineOf_tame (x := .mark n) (fun _ h => by cases h) (openLines_tame h (n + 1) l)) _

theorem Prog.whole_tame (p : Prog) : p.whole.Tame := by
  have stop : ∀ b, (p.linesOf b).Tame := fun b => KCode.All.app (m := .atom .stop .done) ⟨trivial, trivial⟩
      (low_tame _ b _ _)
  refine KCode.All.app ?_ (openLines_tame (stop _) _ _)
  induction p.crew with
  | nil => exact trivial
  | cons b l ih => exact KCode.All.app ih (requireAll_tame (stop b) _)

theorem crewForm_atom (ρ : Nat → Reg) {a : Atom} (h : a.Tame) : CrewForm (a.instr ρ) := by
  cases a with
  | more x hx => rcases Extra.ruled hx with ⟨s, c, d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> first
    | exact h.elim
    | exact trivial
    | exact .inr trivial
  | _ => exact InstrForm.crew (instrForm_atom ρ _ fun _ _ h => by cases h)

theorem crewForm_code (ρ : Nat → Reg) (t : Reg) (k : KCode) : k.Tame → ∀ j a, ∀ x ∈ k.instrs ρ t j a, CrewForm x.1 := by
  induction k with
  | done => intro _ j a x hx; cases hx
  | set r e k ih =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact (instrForm_expr ρ e _ _ i hi).crew
    · exact ih h _ _ x hx
  | atom s k ih =>
    intro h j a x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact crewForm_atom ρ h.1
    · exact ih h.2 _ _ x hx
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact InstrForm.crew trivial
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact InstrForm.crew trivial
        · exact ihb h.1 _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact InstrForm.crew trivial
      · exact ihk h.2 _ _ x hx
  | alt r b e k ihb ihe ihk =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact InstrForm.crew trivial
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact InstrForm.crew trivial
          · exact ihb h.1 _ _ x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact InstrForm.crew trivial
        · exact ihe h.2.1 _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact InstrForm.crew trivial
      · exact ihk h.2.2 _ _ x hx

end Gabbro.Core.Lang.M0a
