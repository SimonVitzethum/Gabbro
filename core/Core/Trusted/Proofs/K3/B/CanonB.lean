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
          | recv c m =>
              apply propext
              simp only [canonicalHandoff]
              constructor <;> rintro ⟨hij, hcl⟩
              · refine ⟨hij, ?_⟩
                simp only [hfi, hgj, hgi, Option.some.injEq, ↓reduceCtorEq, false_and,
                  or_false, and_false, exists_false, true_and, and_true] at hcl ⊢
                rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
                · obtain ⟨-, -, -, -, he1, -, -⟩ := hcl
                · obtain ⟨-, -, -, he1, -⟩ := hcl
                · obtain ⟨-, -, -, -, -, he1, -, -⟩ := hcl
                · obtain ⟨e1, he1, he2⟩ := hcl
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Ev.recv c m, rfl⟩, he2⟩)))
                · obtain ⟨-, -, -, he1, -, -⟩ := hcl
                · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he1, -, -, -, -, -⟩ := hcl
                · obtain ⟨-, -, -, he1, -, -⟩ := hcl
                · obtain ⟨he1, -, -⟩ := hcl
                · obtain ⟨-, -, -, he1, -⟩ := hcl
              · refine ⟨hij, ?_⟩
                simp only [hgi, Option.some.injEq, ↓reduceCtorEq, false_and, or_false,
                  and_false, exists_false, true_and, and_true] at hcl
                simp only [hfi, hgj, hgi, Option.some.injEq, ↓reduceCtorEq, false_and,
                  or_false, and_false, exists_false, true_and, and_true] at ⊢
                rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
                · obtain ⟨-, -, -, -, he1, -, -⟩ := hcl
                · obtain ⟨-, -, -, he1, -⟩ := hcl
                · obtain ⟨-, -, -, -, -, he1, -, -⟩ := hcl
                · obtain ⟨e1, he1, he2⟩ := hcl
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Ev.recv c { m with payload := d },
                    rfl⟩, he2⟩)))
                · obtain ⟨-, -, -, he1, -, -⟩ := hcl
                · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he1, -, -, -, -, -⟩ := hcl
                · obtain ⟨-, -, -, he1, -, -⟩ := hcl
                · obtain ⟨he1, -, -⟩ := hcl
                · obtain ⟨-, -, -, he1, -⟩ := hcl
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
          simp only [canonicalHandoff, hfi, hgi, hgj, Option.some.injEq, ↓reduceCtorEq,
            false_and, or_false, false_or, and_false, exists_false]
      | some e =>
          cases e with
          | recv c m =>
              apply propext
              simp only [canonicalHandoff]
              constructor <;> rintro ⟨hij, hcl⟩
              · refine ⟨hij, ?_⟩
                simp only [hfi, hgj, hgi, Option.some.injEq, ↓reduceCtorEq, false_and,
                  or_false, and_false, exists_false, true_and, and_true, exists_eq] at hcl ⊢
                obtain ⟨e1, he1, he2⟩ := hcl
                cases he1
                exact ⟨⟨Ev.recv c m, rfl⟩, he2⟩
              · refine ⟨hij, ?_⟩
                simp only [hgi, Option.some.injEq, ↓reduceCtorEq, false_and, or_false,
                  and_false, exists_false, true_and, and_true, exists_eq] at hcl
                simp only [hfi, hgj, hgi, Option.some.injEq, ↓reduceCtorEq, false_and,
                  or_false, and_false, exists_false, true_and, and_true, exists_eq] at ⊢
                obtain ⟨e1, he1, he2⟩ := hcl
                cases he1
                exact ⟨⟨Ev.recv c { m with payload := d }, rfl⟩, he2⟩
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
          simp only [canonicalHandoff, hfi, hgj, hgi, Option.some.injEq, ↓reduceCtorEq,
            false_and, or_false, false_or, and_false, exists_false]
      | some e =>
          cases e with
          | recv c m =>
              apply propext
              simp only [canonicalHandoff]
              constructor <;> rintro ⟨hij, hcl⟩
              · refine ⟨hij, ?_⟩
                simp only [hfi, hgj, hgi, Option.some.injEq, ↓reduceCtorEq, false_and,
                  or_false, and_false, exists_false, true_and, and_true] at hcl ⊢
                rcases hcl with hcl | hcl | hcl | hcl
                · obtain ⟨c1, d1, hh, a1, he1, hctx⟩ := hcl
                  exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh, a1, Ev.recv c m, he1, rfl, hctx⟩))
                · obtain ⟨c1, d1, hh, he1, hctx⟩ := hcl
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh, Ev.recv c m, he1,
                    rfl, hctx⟩))))
                · obtain ⟨c1, q, he1, hqid⟩ := hcl
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q, m, he1,
                    rfl, hqid⟩))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hcl, Ev.recv c m, rfl⟩)))))))
              · refine ⟨hij, ?_⟩
                simp only [hgi, Option.some.injEq, ↓reduceCtorEq, false_and, or_false,
                  and_false, exists_false, true_and, and_true] at hcl
                simp only [hfi, hgj, hgi, Option.some.injEq, ↓reduceCtorEq, false_and,
                  or_false, and_false, exists_false, true_and, and_true] at ⊢
                rcases hcl with hcl | hcl | hcl | hcl
                · obtain ⟨c1, d1, hh, a1, he1, hctx⟩ := hcl
                · obtain ⟨c1, d1, hh, he1, hctx⟩ := hcl
                · obtain ⟨c1, q, he1, hqid⟩ := hcl
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q,
                    { m with payload := d }, he1, rfl, hqid⟩))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hcl, Ev.recv c { m with payload := d }, rfl⟩)))))))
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
      apply propext
      simp only [canonicalHandoff]
      constructor <;> rintro ⟨hij, hcl⟩
      · refine ⟨hij, ?_⟩
        rw [hfi, hgj] at hcl ⊢
        rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
        · obtain ⟨c1, c2, l, rk, he1, he2, h3⟩ := hcl
          exact Or.inl ⟨c1, c2, l, rk, he1, he2, fun k hk1 hk2 c'' r =>
            ⟨fun hv => (h3 k hk1 hk2 c'' r).1 ((fillB_event_ne
              (show k ≠ x.size - 1 by omega)).trans hv),
             fun hv => (h3 k hk1 hk2 c'' r).2 ((fillB_event_ne
              (show k ≠ x.size - 1 by omega)).trans hv)⟩⟩
        · obtain ⟨c1, c2, p, he1, he2⟩ := hcl
          exact Or.inr (Or.inl ⟨c1, c2, p, he1, he2⟩)
        · obtain ⟨c1, d1, hh, a1, e1, he1, he2, hctx⟩ := hcl
          exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh, a1, e1, he1, he2, hctx⟩))
        · obtain ⟨e1, he1, he2⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, he1, he2⟩)))
        · obtain ⟨c1, d1, hh, e1, he1, he2, hctx⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh, e1, he1, he2, hctx⟩))))
        · obtain ⟨c1, hh, d1, sz1, a1, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, hlt,
            hbefore, he2, hb1, hb2⟩ := hcl
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, hh, d1, sz1, a1, c2, b1,
            s1, g1, o1, l1, k1, p1, du1, ly1, he1, hlt, ?_, he2, hb1, hb2⟩))))
          obtain ⟨c3, o3, l3, k3, p3, d3, ly3, he3, hmax⟩ := hbefore
          refine ⟨c3, o3, l3, k3, p3, d3, ly3, ?_, ?_⟩
          · rw [fillB_event_ne (show a1 ≠ x.size - 1 by omega)] at he3
            exact he3
          · intro a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2 hv
            exact hmax a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2
              ((fillB_event_ne (show a' ≠ x.size - 1 by omega)).trans hv)
        · obtain ⟨c1, q, m1, he1, he2, hqid⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q, m1, he1, he2,
            hqid⟩))))))
        · obtain ⟨he1, e1, he2⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨he1, e1, he2⟩)))))))
        · obtain ⟨c1, c2, l, he1, he2⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c1, c2, l, he1, he2⟩))))))))
      · refine ⟨hij, ?_⟩
        rw [← hfi, ← hgj] at hcl ⊢
        rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
        · obtain ⟨c1, c2, l, rk, he1, he2, h3⟩ := hcl
          exact Or.inl ⟨c1, c2, l, rk, he1, he2, fun k hk1 hk2 c'' r =>
            ⟨fun hv => (h3 k hk1 hk2 c'' r).1 ((fillB_event_ne
              (show k ≠ x.size - 1 by omega)).symm.trans hv),
             fun hv => (h3 k hk1 hk2 c'' r).2 ((fillB_event_ne
              (show k ≠ x.size - 1 by omega)).symm.trans hv)⟩⟩
        · obtain ⟨c1, c2, p, he1, he2⟩ := hcl
          exact Or.inr (Or.inl ⟨c1, c2, p, he1, he2⟩)
        · obtain ⟨c1, d1, hh, a1, e1, he1, he2, hctx⟩ := hcl
          exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh, a1, e1, he1, he2, hctx⟩))
        · obtain ⟨e1, he1, he2⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, he1, he2⟩)))
        · obtain ⟨c1, d1, hh, e1, he1, he2, hctx⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh, e1, he1, he2, hctx⟩))))
        · obtain ⟨c1, hh, d1, sz1, a1, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, hlt,
            hbefore, he2, hb1, hb2⟩ := hcl
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, hh, d1, sz1, a1, c2, b1,
            s1, g1, o1, l1, k1, p1, du1, ly1, he1, hlt, ?_, he2, hb1, hb2⟩))))
          obtain ⟨c3, o3, l3, k3, p3, d3, ly3, he3, hmax⟩ := hbefore
          refine ⟨c3, o3, l3, k3, p3, d3, ly3, ?_, ?_⟩
          · rw [← fillB_event_ne (show a1 ≠ x.size - 1 by omega)] at he3 ⊢
            exact he3
          · intro a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2 hv
            exact hmax a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2
              ((fillB_event_ne (show a' ≠ x.size - 1 by omega)).symm.trans hv)
        · obtain ⟨c1, q, m1, he1, he2, hqid⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q, m1, he1, he2,
            hqid⟩))))))
        · obtain ⟨he1, e1, he2⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨he1, e1, he2⟩)))))))
        · obtain ⟨c1, c2, l, he1, he2⟩ := hcl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c1, c2, l, he1, he2⟩))))))))

end Gabbro.Core.Goal
