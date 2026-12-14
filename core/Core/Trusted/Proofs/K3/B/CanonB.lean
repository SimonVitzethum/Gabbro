module

public import Core.Trusted.Proofs.K3.B.EqvB
public import Core.Trusted.Proofs.K3.B.ProbB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Filling a pick at `p0` (assignment K3-B4): it changes no size, no event away from the filled
  index, and there only zeroes a received payload, which canonical hand-overs cannot see.
-/

/-- No event draws at `p0`: it declares no random question. -/
theorem rndB_none_p0 (dom0 : Ctx → Nat) (hh : List Execution) (x : Execution) :
    rndB (M0.decl p0) dom0 hh x = none := by
  obtain ⟨-, -, hrandom, -, -, -, -, -, -⟩ := p0_decl_probB
  cases hne : newEvent dom0 hh x with
  | none => simp only [rndB, hne, ↓reduceCtorEq]
  | some e =>
      cases e with
      | recv c m => simp only [rndB, hne, hrandom, ↓reduceIte]
      | _ => simp only [rndB, hne]

/-- Filling a pick changes no size. -/
theorem fillB_size (dom0 : Ctx → Nat) (hh : List Execution) (x : Execution) (d : Nat) :
    (fillB dom0 hh x d).size = x.size := by
  cases hne : newEvent dom0 hh x with
  | none => simp only [fillB, hne, ↓reduceCtorEq]
  | some e =>
      cases e with
      | recv c m => simp only [fillB, hne, ↓reduceCtorEq]
      | _ => simp only [fillB, hne, ↓reduceCtorEq]

/-- Filling a pick changes no event away from the filled index. -/
theorem fillB_event_ne {dom0 : Ctx → Nat} {hh : List Execution} {x : Execution} {d i : Nat}
    (hi : i ≠ x.size - 1) : (fillB dom0 hh x d).event i = x.event i := by
  by_cases hsz : (lastExec dom0 hh).size < x.size
  · simp only [fillB, newEvent, hsz, ↓reduceIte]
    cases hev : x.event (x.size - 1) with
    | none => rfl
    | some e =>
        cases e with
        | recv c m => simp only [hi, ↓reduceIte]
        | _ => rfl
  · simp only [fillB, newEvent, hsz, ↓reduceIte]

/-- Filling a pick at its new index only zeroes a received payload. -/
theorem fillB_event_last {dom0 : Ctx → Nat} {hh : List Execution} {x : Execution} {d : Nat}
    (hsz : (lastExec dom0 hh).size < x.size) :
    (fillB dom0 hh x d).event (x.size - 1) =
      match x.event (x.size - 1) with
      | some (Ev.recv c m) => some (Ev.recv c { m with payload := d })
      | e => e := by
  simp only [fillB, newEvent, hsz, ↓reduceIte]
  cases hev : x.event (x.size - 1) with
  | none => simp only [hev, ↓reduceIte]
  | some e =>
      cases e with
      | recv c m => simp only [hev, ↓reduceIte]
      | _ => simp only [hev, ↓reduceIte]

/-- Canonical hand-overs do not see a filled payload: filling a pick changes no hand-over. -/
theorem canonicalHandoff_fillB {dom0 : Ctx → Nat} {hh : List Execution} {x : Execution}
    {d : Nat} (hsz : (lastExec dom0 hh).size < x.size) :
    canonicalHandoff (fillB dom0 hh x d).event = canonicalHandoff x.event := by
  funext i j
  by_cases hi : i = x.size - 1
  · subst hi
    by_cases hj : j = x.size - 1
    · subst hj
      simp only [canonicalHandoff, lt_self_iff_false, false_and]
    · have hfi := fillB_event_last hsz (dom0 := dom0) (hh := hh) (x := x) (d := d)
      have hgj : (fillB dom0 hh x d).event j = x.event j := fillB_event_ne hj
      cases hgi : x.event (x.size - 1) with
      | none =>
          simp only [canonicalHandoff, hfi, hgi, hgj, ↓reduceCtorEq, false_and, or_false,
            and_false]
      | some e =>
          cases e with
          | recv c m =>
              apply propext
              simp only [canonicalHandoff]
              constructor <;> rintro ⟨hij, hcl⟩
              · refine ⟨hij, ?_⟩
                rw [hfi, hgi, hgj] at hcl
                rw [hgi] at ⊢
                rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
                · have he1 := hcl.2.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.2.2.1
                  cases he1
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Ev.recv c m, rfl⟩, hcl.2⟩)))
                · have he1 := hcl.2.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.1
                  cases he1
                · have he1 := hcl.1
                  cases he1
                · have he1 := hcl.2.2.2.1
                  cases he1
              · refine ⟨hij, ?_⟩
                rw [hgi] at hcl
                rw [hfi, hgi] at ⊢
                rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
                · have he1 := hcl.2.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.2.2.1
                  cases he1
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Ev.recv c { m with payload := d }, rfl⟩, hgj.trans hcl.2⟩)))
                · have he1 := hcl.2.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  cases he1
                · have he1 := hcl.2.2.2.1
                  cases he1
                · have he1 := hcl.1
                  cases he1
                · have he1 := hcl.2.2.2.1
                  cases he1
          | _ =>
              have hfun : (fillB dom0 hh x d).event = x.event := by
                funext k
                by_cases hk : k = x.size - 1
                · subst hk
                  simp only [hfi, hgi]
                · exact fillB_event_ne hk
              rw [hfun]
  · by_cases hj : j = x.size - 1
    · subst hj
      have hfi : (fillB dom0 hh x d).event i = x.event i := fillB_event_ne hi
      have hgj := fillB_event_last hsz (dom0 := dom0) (hh := hh) (x := x) (d := d)
      cases hgi : x.event (x.size - 1) with
      | none =>
          simp only [canonicalHandoff, hfi, hgj, hgi, ↓reduceCtorEq, false_and, or_false,
            and_false]
      | some e =>
          cases e with
          | recv c m =>
              apply propext
              simp only [canonicalHandoff]
              constructor <;> rintro ⟨hij, hcl⟩
              · refine ⟨hij, ?_⟩
                rw [hfi, hgj, hgi] at hcl
                rw [hgi] at ⊢
                rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
                · have he2 := hcl.2.2.2.2.2.1
                  cases he2
                · have he2 := hcl.2.2.2.2
                  cases he2
                · have he2 := hcl.2.2.2.2.2.2.1
                  cases he2
                  exact Or.inr (Or.inr (Or.inl ⟨hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1,
                    Ev.recv c m, hcl.2.2.2.2.2.1, rfl, hcl.2.2.2.2.2.2.2⟩))
                · have he2 := hcl.2.2.2
                  cases he2
                · have he2 := hcl.2.2.2.2.2.1
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcl.1, hcl.2.1, hcl.2.2.1,
                    Ev.recv c m, hcl.2.2.2.2.1, rfl, hcl.2.2.2.2.2.2⟩))))
                · have he2 := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  cases he2
                · have he2 := hcl.2.2.2.2.1
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcl.1, hcl.2.1,
                    m, hcl.2.2.2.1, rfl, hcl.2.2.2.2.2⟩))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hcl.2.1, Ev.recv c m, rfl⟩)))))))
                · have he2 := hcl.2.2.2.2
                  cases he2
              · refine ⟨hij, ?_⟩
                rw [← hfi, hgi] at hcl
                rw [hfi, hgj, hgi] at ⊢
                rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
                · obtain ⟨-, -, -, -, -, he2, -⟩ := hcl
                  cases he2
                · obtain ⟨-, -, -, he2, -⟩ := hcl
                  cases he2
                · obtain ⟨c1, d1, hh, a1, e1, he1, he2, hctx⟩ := hcl
                  cases he2
                  exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh, a1, .recv c { m with payload := d },
                    hfi.symm.trans he1, rfl, hctx⟩))
                · obtain ⟨e1, he1, he2⟩ := hcl
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨.recv c { m with payload := d },
                    by rw [hfi] at ⊢; exact he1, rfl⟩)))
                · obtain ⟨c1, d1, hh, e1, he1, he2, hctx⟩ := hcl
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh,
                    .recv c { m with payload := d }, hfi.symm.trans he1, rfl, hctx⟩))))
                · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he2, -, -⟩ := hcl
                  cases he2
                · obtain ⟨c1, q, m1, he1, he2, hqid⟩ := hcl
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q,
                    { m with payload := d }, hfi.symm.trans he1, rfl, hqid⟩))))))
                · obtain ⟨he1, e1, he2⟩ := hcl
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hfi.symm.trans he1, .recv c { m with payload := d }, rfl⟩)))))))
                · obtain ⟨-, -, -, he2, -⟩ := hcl
                  cases he2
          | _ =>
              have hfun : (fillB dom0 hh x d).event = x.event := by
                funext k
                by_cases hk : k = x.size - 1
                · subst hk
                  simp only [hgj, hgi]
                · exact fillB_event_ne hk
              rw [hfun]
    · have hfi : (fillB dom0 hh x d).event i = x.event i := fillB_event_ne hi
      have hgj : (fillB dom0 hh x d).event j = x.event j := fillB_event_ne hj
      simp only [canonicalHandoff, hfi, hgj]

end Gabbro.Core.Goal
