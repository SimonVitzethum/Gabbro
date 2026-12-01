module

public import Core.Trusted.Proofs.Bridge.Memory.TakeBack

/-
  Holding handles in index form. `HH P c h i` says that some event before `i` gave context `c` the handle
  `h` and no event since took it away; the gives, losses and ends of B are read on the plain event list.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The execution of an event list, for the parts of B that do not look at domains or groups. -/
abbrev XL (P : List Ev) : Execution := Execution.ofList P (fun _ => 0) (fun _ => [])

/-- Context `c` holds handle `h` before index `i`, in index form. -/
def HH (P : List Ev) (c : Ctx) (h : Handle) (i : Nat) : Prop :=
  ∃ g, g < i ∧ (XL P).Gives c h g ∧ ∀ l, g < l → l < i → ¬ (XL P).Loses c h l

/-- No event before `i` ends the cell `(b, gen)`. -/
def NoEndBefore (P : List Ev) (b gen i : Nat) : Prop := ∀ f, f < i → ¬ (XL P).Ends f b gen

theorem toHandle_inj {a b : Cap} (h : toHandle a = toHandle b) : a = b := by
  cases a
  cases b
  simp only [toHandle, Handle.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem gives_lift {P : List Ev} {e : Ev} {c : Ctx} {h : Handle} {g : Nat} (hg : (XL P).Gives c h g) :
    (XL (P ++ [e])).Gives c h g := by
  rcases hg with ⟨size, owner, label, kind, purpose, dur, hev, hw⟩ | ⟨d, a, hev⟩ | ⟨h0, hev, hb, hgn, hwr⟩
  · exact Or.inl ⟨size, owner, label, kind, purpose, dur, get_append_of_some hev, hw⟩
  · exact Or.inr (Or.inl ⟨d, a, get_append_of_some hev⟩)
  · exact Or.inr (Or.inr ⟨h0, get_append_of_some hev, hb, hgn, hwr⟩)

theorem loses_back {P : List Ev} {e : Ev} {c : Ctx} {h : Handle} {l : Nat} (hl : l < P.length)
    (hlos : (XL (P ++ [e])).Loses c h l) : (XL P).Loses c h l := by
  have g : (P ++ [e])[l]? = P[l]? := get_append_lt hl
  rcases hlos with ⟨d, a, hev⟩ | ⟨d, hev⟩ | hev | hev | hev | ⟨r, hev⟩ | hev
  · exact Or.inl ⟨d, a, g.symm.trans hev⟩
  · exact Or.inr (Or.inl ⟨d, g.symm.trans hev⟩)
  · exact Or.inr (Or.inr (Or.inl (g.symm.trans hev)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (g.symm.trans hev))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (g.symm.trans hev)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, g.symm.trans hev⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (g.symm.trans hev))))))

theorem ends_back {P : List Ev} {e : Ev} {f b gen : Nat} (hf : f < P.length)
    (hend : (XL (P ++ [e])).Ends f b gen) : (XL P).Ends f b gen := by
  have g : (P ++ [e])[f]? = P[f]? := get_append_lt hf
  rcases hend with ⟨c, h, d, hev, h1, h2⟩ | ⟨c, h, hev, h1, h2⟩ | ⟨c, h, hev, h1, h2⟩ | ⟨c, h, hev, h1, h2⟩
  · exact Or.inl ⟨c, h, d, g.symm.trans hev, h1, h2⟩
  · exact Or.inr (Or.inl ⟨c, h, g.symm.trans hev, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, h, g.symm.trans hev, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, h, g.symm.trans hev, h1, h2⟩))

theorem ends_lift {P : List Ev} {e : Ev} {f b gen : Nat} (hend : (XL P).Ends f b gen) :
    (XL (P ++ [e])).Ends f b gen := by
  rcases hend with ⟨c, h, d, hev, h1, h2⟩ | ⟨c, h, hev, h1, h2⟩ | ⟨c, h, hev, h1, h2⟩ | ⟨c, h, hev, h1, h2⟩
  · exact Or.inl ⟨c, h, d, get_append_of_some hev, h1, h2⟩
  · exact Or.inr (Or.inl ⟨c, h, get_append_of_some hev, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, h, get_append_of_some hev, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, h, get_append_of_some hev, h1, h2⟩))

/-- Holding before an old index does not see the appended event. -/
theorem hh_append {P : List Ev} {e : Ev} {c : Ctx} {h : Handle} {i : Nat} (hi : i ≤ P.length) :
    HH (P ++ [e]) c h i → HH P c h i := by
  rintro ⟨g, hgi, hgv, hno⟩
  have hgl : g < P.length := Nat.lt_of_lt_of_le hgi hi
  refine ⟨g, hgi, ?_, ?_⟩
  · have gg : (P ++ [e])[g]? = P[g]? := get_append_lt hgl
    rcases hgv with ⟨size, owner, label, kind, purpose, dur, hev, hw⟩ | ⟨d, a, hev⟩ | ⟨h0, hev, hb, hgn, hwr⟩
    · exact Or.inl ⟨size, owner, label, kind, purpose, dur, gg.symm.trans hev, hw⟩
    · exact Or.inr (Or.inl ⟨d, a, gg.symm.trans hev⟩)
    · exact Or.inr (Or.inr ⟨h0, gg.symm.trans hev, hb, hgn, hwr⟩)
  · intro l hgl' hli hlos
    exact hno l hgl' hli (by
      rcases hlos with ⟨d, a, hev⟩ | ⟨d, hev⟩ | hev | hev | hev | ⟨r, hev⟩ | hev
      · exact Or.inl ⟨d, a, get_append_of_some hev⟩
      · exact Or.inr (Or.inl ⟨d, get_append_of_some hev⟩)
      · exact Or.inr (Or.inr (Or.inl (get_append_of_some hev)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (get_append_of_some hev))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (get_append_of_some hev)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, get_append_of_some hev⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (get_append_of_some hev)))))))

theorem hh_lift {P : List Ev} {e : Ev} {c : Ctx} {h : Handle} {i : Nat} (hi : i ≤ P.length) :
    HH P c h i → HH (P ++ [e]) c h i := by
  rintro ⟨g, hgi, hgv, hno⟩
  exact ⟨g, hgi, gives_lift hgv, fun l hgl hli hlos =>
    hno l hgl hli (loses_back (Nat.lt_of_lt_of_le hli hi) hlos)⟩

end Gabbro.Core.Bridge
