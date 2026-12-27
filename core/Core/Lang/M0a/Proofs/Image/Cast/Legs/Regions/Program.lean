module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Disjoint
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Latched

/-
  An accepted program that starts contexts keeps its regions apart: where its private memory and the places of its locks
  lie (`Prog.Ok.plots`), and what its lines do with the places (`Prog.Ok.racked`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

section typed

variable {P : Nat → Role → Prop} {X : KExpr → Prop}

/-- A line that asks for a room does so for a register of that role. -/
def Atom.Hands (P : Nat → Role → Prop) : Atom → Prop
  | .allocS a _ _ => P a .hand
  | _ => True

theorem Typed.hands : ∀ {k : KCode} {o : Owed}, Typed P X o k → k.All (Atom.Hands P)
  | .done, _, _ => trivial
  | .set _ _ k, _, .inl ⟨_, _, _, _, h⟩ | .set _ _ k, _, .inr ⟨_, _, _, _, _, _, _, h⟩ => Typed.hands (k := k) h
  | .atom a k, _, ⟨_, h1, h2⟩ => ⟨by cases a <;> first | exact h1.2.2.2.1 | trivial, Typed.hands (k := k) h2⟩
  | .cond _ _ _, _, ⟨_, _, h1, h2⟩ | .loop _ _ _, _, ⟨_, _, h1, h2⟩ => ⟨h1.hands, h2.hands⟩
  | .alt _ _ _ _, _, ⟨_, _, h1, h2, h3⟩ => ⟨h1.hands, h2.hands, h3.hands⟩

end typed

variable {p : Prog} (hp : p.Ok)

include hp in
/-- No line asks for a room behind the handle of the place of a lock. -/
theorem Prog.Ok.clears (c : Ctx) : (p.codeOf c).All (Atom.Clears fun a => ((p.part c).cell a) ≠ none) := by
  refine (Typed.hands (plan_typed_of hp c)).mono fun a h => ?_
  cases a with
  | allocS a s w =>
    intro h1
    obtain ⟨x, h2⟩ := Option.ne_none_iff_exists'.mp h1
    exact ((p.planOf hp c).cells a x h2).1 h.2.1
  | _ => trivial

/-- **Where the memory of the contexts of an accepted program lies.** -/
theorem Prog.Ok.plots (hc : p.code.alone = false) : (p.cast hp).Plots (lockMemory p.text) where
  first _ hx _ _ := Nat.lt_of_lt_of_le (latch_span hp hx).2 (base_least hp)
  under _ h := part_top hp h
  split _ _ := words_apart hp
  pair _ _ := rfl
  locks q hq := by
    obtain ⟨f, gs, h1, h2, h3, _⟩ := hp.forms_crew hc
    rw [lockMemory, h1, List.headD_cons, h3, Option.elim_some] at hq
    obtain ⟨l, h4, rfl⟩ := List.mem_map.mp hq
    exact ⟨l, h4, rfl, rfl⟩

/-- **What the lines of an accepted program do with the places of its locks.** -/
theorem Prog.Ok.racked : (p.cast hp).Racked where
  room h hs := by_contra fun h1 => (Prog.Ok.clears hp _).lines hs.line h1
  names {c t a l S} h hs h1 h2 := hs.carried carried_shelved (Prog.Ok.clears hp c) (fun _ _ h => absurd rfl h) l h1 h2
  free h hs h1 := ((hp.spot h (Regs.begin_new _) hs).2 h1).1
  place h hs := (hp.spot h (Regs.begin_new _) hs).2.2
  bare {t a S} hs := hs.carried carried_given (.of fun _ _ => trivial) (p.giftsTo_zero)
  grant h hs := (hp.spot h (Regs.begin_new _) hs).2.2
  stop hs := (hp.spot p.zero_context (Regs.begin_new _) hs).2.2.2 rfl

end Gabbro.Core.Lang.M0a.OnS
