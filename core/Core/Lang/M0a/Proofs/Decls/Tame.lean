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
def KCode.Tame : KCode → Prop
  | .done => True
  | .set _ _ k => k.Tame
  | .atom a k => a.Tame ∧ k.Tame
  | .cond _ t k | .loop _ t k => t.Tame ∧ k.Tame
  | .alt _ t e k => t.Tame ∧ e.Tame ∧ k.Tame

theorem KCode.Tame.app {m : KCode} (h : m.Tame) : ∀ {k : KCode}, k.Tame → (k.app m).Tame
  | .done, _ => h
  | .set _ _ k, h' => h.app (k := k) h'
  | .atom _ _, h' | .cond _ _ _, h' | .loop _ _ _, h' => ⟨h'.1, h.app h'.2⟩
  | .alt _ _ _ _, h' => ⟨h'.1, h'.2.1, h.app h'.2.2⟩

theorem test_tame {vs : Homes} {r : Nat} {k : KCode} (h : k.Tame) (c : Cond) : (c.test vs r k).Tame := by
  have more : ∀ cs : List Cmp, (testMore vs r k cs).Tame := by
    intro cs
    induction cs with
    | nil => exact h
    | cons c cs ih => exact ⟨trivial, ih⟩
  exact more c.more

theorem assertAll_tame {vs : Homes} {k : KCode} (h : k.Tame) : ∀ (n : Nat) (cs : List Cond), (assertAll vs n cs k).Tame
  | _, [] => h
  | n, c :: cs => test_tame (k := .atom (.assert n) _) ⟨trivial, assertAll_tame h (n + 1) cs⟩ c

theorem measureEnd_tame {vs : Homes} {m : Num} {x n : Nat} {k : KCode} (h : k.Tame) : (measureEnd vs m x n k).Tame := by
  rw [measureEnd]
  split
  · exact ⟨trivial, h⟩
  · exact ⟨trivial, trivial, h⟩

theorem measureStart_tame {vs : Homes} {m : Num} {x : Nat} {k : KCode} (h : k.Tame) : (measureStart vs m x k).Tame := by
  rw [measureStart]
  split
  · exact h
  · exact h

theorem low_tame (num : Name → Nat) : ∀ (b : Body) (vs : Homes) (n : Nat), (b.low num vs n).1.Tame
  | .done, _, _ => trivial
  | .ret, _, _ => ⟨trivial, trivial⟩
  | .letNum _ _ _ _ k, _, _ | .setNum _ _ k, _, _ => low_tame num k _ _
  | .letLoad _ _ _ _ k, _, _ | .setLoad _ _ _ k, _, _ | .store _ _ _ k, _, _ | .free _ k, _, _
  | .send _ _ k, _, _ => ⟨trivial, low_tame num k _ _⟩
  | .ask _ _ _ k, _, _ => ⟨trivial, trivial, low_tame num k _ _⟩
  | .alloc _ _ _ h k, _, _ => ⟨trivial, low_tame num h _ _, low_tame num k _ _⟩
  | .poll _ _ _ _ h k, _, _ => ⟨⟨trivial, trivial, trivial⟩, low_tame num h _ _, trivial, low_tame num k _ _⟩
  | .ite c t k, _, _ => test_tame (k := .cond _ _ _) ⟨low_tame num t _ _, low_tame num k _ _⟩ c
  | .alt c t e k, _, _ =>
    test_tame (k := .alt _ _ _ _) ⟨low_tame num t _ _, low_tame num e _ _, low_tame num k _ _⟩ c
  | .loop c invs m b k, vs, n => by
    refine assertAll_tame (test_tame (k := .loop _ _ _) ⟨measureStart_tame (KCode.Tame.app ?_ (low_tame num b _ _)),
      low_tame num k _ _⟩ c) n invs
    split
    · exact trivial
    · exact assertAll_tame (measureEnd_tame (test_tame (k := .done) trivial c)) _ _
  | .assert c k, _, _ => test_tame (k := .atom (.assert _) _) ⟨trivial, low_tame num k _ _⟩ c
  | .more _ _ _ _ _ e k, _, _ => by
    unfold Body.low
    split
    · exact ⟨trivial, low_tame num e _ _, low_tame num k _ _⟩
    · exact ⟨trivial, low_tame num k _ _⟩
    · exact ⟨trivial, trivial⟩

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
  have stop : ∀ b, (p.linesOf b).Tame := fun b => KCode.Tame.app (m := .atom .stop .done) ⟨trivial, trivial⟩
      (low_tame _ b _ _)
  refine KCode.Tame.app ?_ (openLines_tame (stop _) _ _)
  induction p.crew with
  | nil => exact trivial
  | cons b l ih => exact KCode.Tame.app ih (requireAll_tame (stop b) _)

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
