module

public import Core.Trusted.Proofs.Decl.PrintDeclText

/-
  A text in which every `/` stands before a space and no quote occurs has no comment: stripping it changes nothing.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Different characters. -/
theorem cne {a b : Char} (h : (a == b) = false) : a ≠ b := by
  rintro rfl
  rw [beq_self_eq_true] at h
  exact Bool.noConfusion h

/-- No quote, and a space after every `/`. -/
def Plain : List Char → Prop
  | [] => True
  | c :: r => c ≠ '"' ∧ c ≠ '\'' ∧ (c = '/' → r.head? = some ' ') ∧ Plain r

/-- Putting `a` before a plain text leaves it plain. -/
def Seg (a : List Char) : Prop := ∀ b, Plain b → Plain (a ++ b)

theorem Seg.nil : Seg [] := fun _ h => h

theorem Seg.append {a b : List Char} (ha : Seg a) (hb : Seg b) : Seg (a ++ b) := by
  intro c hc
  rw [List.append_assoc]
  exact ha _ (hb _ hc)

theorem Seg.cons {c : Char} {a : List Char} (h : c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '/') (ha : Seg a) : Seg (c :: a) :=
  fun b hb => ⟨h.1, h.2.1, fun e => absurd e h.2.2, ha b hb⟩

theorem Seg.slash {a : List Char} (ha : Seg a) : Seg ('/' :: ' ' :: a) :=
  fun b hb => ⟨cne rfl, cne rfl, fun _ => rfl, cne rfl, cne rfl, fun e => absurd e (cne rfl), ha b hb⟩

theorem Seg.of_forall {a : List Char} (h : ∀ c ∈ a, c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '/') : Seg a := by
  induction a with
  | nil => exact Seg.nil
  | cons c a ih => exact Seg.cons (h c List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem c hx))

theorem Seg.plain {a : List Char} (h : Seg a) : Plain a := by
  have h := h [] trivial
  rwa [List.append_nil] at h

theorem stripText_char {c : Char} {r : List Char} (h : c = '/' → r.head? = some ' ') :
    stripText 0 (c :: r) = c :: stripText 0 r := by
  by_cases hc : c = '/'
  · subst hc
    cases r with
    | nil => rfl
    | cons d r =>
      have hd : d = ' ' := Option.some.inj (h rfl)
      subst hd
      rfl
  · rw [stripText]
    · exact fun _ h _ => hc h
    · exact fun _ h _ => hc h

theorem stripText?_char {c : Char} {r : List Char} (h1 : c ≠ '"') (h2 : c ≠ '\'')
    (h : c = '/' → r.head? = some ' ') : stripText? 0 (c :: r) = (stripText? 0 r).map (c :: ·) := by
  by_cases hc : c = '/'
  · subst hc
    cases r with
    | nil => rfl
    | cons d r =>
      have hd : d = ' ' := Option.some.inj (h rfl)
      subst hd
      rfl
  · rw [stripText?]
    · exact h2
    · exact h1
    · exact fun _ h _ => hc h
    · exact fun _ h _ => hc h

theorem stripText_plain : ∀ {cs : List Char}, Plain cs → stripText 0 cs = cs
  | [], _ => rfl
  | _ :: _, h => by rw [stripText_char h.2.2.1, stripText_plain h.2.2.2]

theorem stripText?_plain : ∀ {cs : List Char}, Plain cs → stripText? 0 cs = some cs
  | [], _ => rfl
  | _ :: _, h => by rw [stripText?_char h.1 h.2.1 h.2.2.1, stripText?_plain h.2.2.2, Option.map_some]

theorem Seg.joinLines {ls : List (List Char)} (h : ∀ l ∈ ls, Seg l) : Seg (joinLines ls) := by
  induction ls with
  | nil => exact Seg.nil
  | cons l ls ih =>
    unfold Ref.joinLines
    refine Seg.append (h l List.mem_cons_self) ?_
    split
    · exact Seg.nil
    · exact Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (ih fun x hx => h x (List.mem_cons_of_mem l hx))

end Gabbro.Core.Lang.M0a
