module

public import Core.Lang.M0a.Proofs.Sound.Frame
public import Core.Lang.M0a.Proofs.Sound.Place

/-
  The place at the start of every pass of a loop: the variables the body assigns have new values, the others are those
  before the loop.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Name → Nat} {f g : Facts} {σ τ : Nat → Int} {vars vars' : List Slot} {s t : Vals} {ms : List Int}
  {p q : Place} {xs : List Name} {d : Decls}

theorem Vars.length (h : Vars num f σ vars s) : vars.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

/-- The variables have the shapes of the checker, and those not in `xs` stand for their terms. -/
def Loose (num : Name → Nat) (xs : List Name) (f : Facts) (σ : Nat → Int) (vars : List Slot) (s : Vals) : Prop :=
  List.Forall₂ (fun (l : Slot) (v : Name × Val) => (l.name ∉ xs → l.Is num f σ v) ∧ l.name = v.1 ∧
    ∃ n : Int, (0 ≤ n ∧ n ≤ maxWord) ∧ l.shape.Fits num v.2 n) vars s

theorem forget_sound (h : f.Sat σ) (h0 : 0 < f.tab.size) (hl : Loose num xs f σ vars s) :
    ∃ τ, Grows f σ (forget xs vars f).2 τ ∧ Vars num (forget xs vars f).2 τ (forget xs vars f).1 s := by
  induction hl with
  | nil => exact ⟨σ, .refl h, .nil⟩
  | @cons l v vars s hlv _ ih =>
    obtain ⟨τ, h1, h2⟩ := ih
    obtain ⟨h3, h4, n, h5, h6⟩ := hlv
    rw [forget]
    dsimp only
    split
    · obtain ⟨υ, h7, h8, h9⟩ := sat_fresh (x := n) h1.sat (Nat.lt_of_lt_of_le h0 h1.size) h5
      exact ⟨υ, h1.trans h7, .cons ⟨h4, h9, by rw [h8]; exact h5, by rw [h8]; exact h6⟩ (h2.grows h7)⟩
    · rename_i hx
      exact ⟨τ, h1, .cons ((h3 fun hm => hx (List.contains_iff_mem.mpr hm)).grows h1) h2⟩

theorem forget_skeleton (xs : List Name) (f : Facts) : ∀ vars, skeleton (forget xs vars f).1 = skeleton vars
  | [] => rfl
  | l :: vars => by
    have h := forget_skeleton xs f vars
    rw [skeleton] at h
    rw [forget]
    dsimp only
    split <;> rw [skeleton, skeleton, List.map_cons, List.map_cons, h, skeleton]

theorem skeleton_names (h : skeleton vars = skeleton vars') : vars.map Slot.name = vars'.map Slot.name := by
  have h1 : ∀ vars, vars.map Slot.name = (skeleton vars).map Prod.fst := fun vars => by
    rw [skeleton, List.map_map]
    rfl
  rw [h1, h1, h]

theorem find_congr {x : Name} : ∀ {vars vars' : List Slot}, skeleton vars = skeleton vars' →
    (findSlot vars x).map (fun l => (l.name, l.shape)) = (findSlot vars' x).map fun l => (l.name, l.shape)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | l :: vars, l' :: vars', h => by
    rw [skeleton, skeleton, List.map_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have ih := find_congr (x := x) h.2
    rw [findSlot, findSlot, List.find?_cons, List.find?_cons, h.1.1]
    split
    · rw [Option.map_some, Option.map_some, h.1.1, h.1.2]
    · exact ih

theorem Num.ty_congr (h : skeleton vars = skeleton vars') : ∀ e : Num, e.ty d vars = e.ty d vars'
  | .lit n => rfl
  | .var x => by
    have h1 := find_congr (x := x) h
    rw [Num.ty, Num.ty, wrongName, wrongName]
    cases ha : findSlot vars x with
    | none =>
      rw [ha] at h1
      rw [Option.map_eq_none_iff.mp h1.symm]
    | some a =>
      rw [ha] at h1
      obtain ⟨b, hb, h2⟩ := Option.map_eq_some_iff.mp h1.symm
      rw [hb]
      obtain ⟨_, sa, _⟩ := a
      obtain ⟨_, sb, _⟩ := b
      cases (Prod.mk.inj h2).2
      cases sa <;> rfl
  | .len x => by
    have h1 := find_congr (x := x) h
    rw [Num.ty, Num.ty, wrongName, wrongName]
    cases ha : findSlot vars x with
    | none =>
      rw [ha] at h1
      rw [Option.map_eq_none_iff.mp h1.symm]
    | some a =>
      rw [ha] at h1
      obtain ⟨b, hb, h2⟩ := Option.map_eq_some_iff.mp h1.symm
      rw [hb]
      obtain ⟨_, sa, _⟩ := a
      obtain ⟨_, sb, _⟩ := b
      cases (Prod.mk.inj h2).2
      cases sa <;> rfl
  | .paren e => Num.ty_congr h e
  | .cast e t => by rw [Num.ty, Num.ty, Num.ty_congr h e]
  | .bin o a b => by rw [Num.ty, Num.ty, Num.ty_congr h a, Num.ty_congr h b]

theorem Cond.ty_congr (h : skeleton vars = skeleton vars') (c : Cond) : c.ty d vars = c.ty d vars' := by
  have : Cmp.ty d vars = Cmp.ty d vars' := funext fun e => by
    rw [Cmp.ty, Cmp.ty, Num.ty_congr h e.a, Num.ty_congr h e.b]
  rw [Cond.ty, Cond.ty, this]

/-- After passes that assign only `xs` and leave the shapes, the variables are loosely those before the loop. -/
theorem Stays.loose (h : Stays xs s t) : ∀ {vars vars' : List Slot}, Vars num f σ vars s → Vars num g τ vars' t →
    skeleton vars' = skeleton vars → Loose num xs f σ vars t := by
  induction h with
  | nil =>
    intro vars vars' h1 _ _
    cases h1
    exact .nil
  | @cons a b s t hab _ ih =>
    intro vars vars' h1 h2 h3
    cases h1 with
    | @cons l _ vars _ h4 h5 =>
      cases h2 with
      | @cons l' _ vars' _ h6 h7 =>
        rw [skeleton, skeleton, List.map_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h3
        have hf := h6.fits
        rw [h3.1.2] at hf
        refine .cons ⟨fun hx => ⟨h4.name.trans hab.1, h4.known, h4.word, ?_⟩, h4.name.trans hab.1, _, h6.word, hf⟩
          (ih h5 h7 h3.2)
        have hk := hab.2
        have h8 := h4.fits
        rw [h4.name] at hx
        revert hf hk h8
        cases l.shape <;> cases b.2 <;> intro hf <;> first
          | exact hf.elim
          | (cases a.2 <;> intro hk h8 <;> first
              | exact hk.elim
              | exact h8.elim
              | exact trivial
              | exact Eq.trans h8 (congrArg _ (hk.resolve_left hx))
              | exact ⟨Eq.trans h8.1 (congrArg _ hk), hf.2⟩
              | exact hf)

end Gabbro.Core.Lang.M0a
