module

public import Core.Trusted.Proofs.K3.M1.F1.FamB3.EqvF1B
public import Core.Trusted.Axiomatic.ProbB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Filling a pick at `p0` (assignment K3-B4): it changes no size, no event away from the filled
  index, and there only zeroes a received payload, which canonical hand-overs cannot see.
-/

/-- No event draws at a program declaring no random question. -/
theorem rndB_none_f1 {decl : Decl} (hrandom : ∀ q, decl.random q = [])
    (dom0 : Ctx → Nat) (hh : List Execution) (x : Execution) :
    rndB decl dom0 hh x = none := by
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

/-- A lock release is not a received message. -/
theorem lockRelease_ne_recv (a : Ctx) (b : Nat) (c : Ctx) (m : Message) :
    (Ev.lockRelease a b : Ev) ≠ Ev.recv c m := by
  intro h
  simp only [↓reduceCtorEq] at h

/-- A lock acquire is not a received message. -/
theorem lockAcquire_ne_recv (a : Ctx) (b r : Nat) (c : Ctx) (m : Message) :
    (Ev.lockAcquire a b r : Ev) ≠ Ev.recv c m := by
  intro h
  simp only [↓reduceCtorEq] at h

/-- An allocation is not a received message. -/
theorem alloc_ne_recv (c : Ctx) (base size gen owner label : Nat) (kind : CellKind)
    (purpose dur : Nat) (layout : Nat → Option (Nat × Nat)) (shp : Nat) (c' : Ctx) (m : Message) :
    (Ev.alloc c base size gen owner label kind purpose dur layout shp : Ev) ≠ Ev.recv c' m := by
  intro h
  simp only [↓reduceCtorEq] at h

/-- Filling a pick keeps every non-received event of the original at every index. -/
theorem fillB_event_of_x_nonrecv {dom0 : Ctx → Nat} {hh : List Execution} {x : Execution}
    {d k : Nat} {e' : Ev} (hsz : (lastExec dom0 hh).size < x.size)
    (hnr : ∀ c m, e' ≠ Ev.recv c m) (hx : x.event k = some e') :
    (fillB dom0 hh x d).event k = some e' := by
  by_cases hk : k = x.size - 1
  · subst hk
    rw [fillB_event_last hsz, hx]
    cases e' with
    | recv c m => exact (hnr c m rfl).elim
    | _ => rfl
  · rw [fillB_event_ne hk]
    exact hx

/-- Every non-received event of a filled pick was already an event of the original. -/
theorem x_event_of_fillB_nonrecv {dom0 : Ctx → Nat} {hh : List Execution} {x : Execution}
    {d k : Nat} {e' : Ev} (hsz : (lastExec dom0 hh).size < x.size)
    (hnr : ∀ c m, e' ≠ Ev.recv c m) (hf : (fillB dom0 hh x d).event k = some e') :
    x.event k = some e' := by
  by_cases hk : k = x.size - 1
  · subst hk
    rw [fillB_event_last hsz] at hf
    cases hxi : x.event (x.size - 1) with
    | none => simp only [hxi, ↓reduceCtorEq] at hf
    | some e =>
        cases e with
        | recv c m =>
            simp only [hxi, Option.some.injEq] at hf
            exact (hnr c { m with payload := d } hf.symm).elim
        | _ =>
            simp only [hxi, Option.some.injEq] at hf
            cases hf
            rfl
  · exact (fillB_event_ne hk).symm.trans hf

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
            and_false, exists_false, true_and, and_true]
      | some e =>
          cases e with
          | recv c m =>
              apply propext
              simp only [canonicalHandoff]
              constructor <;> rintro ⟨hij, hcl⟩
              · refine ⟨hij, ?_⟩
                rcases hcl with ⟨c1, c2, l, rk, he1, he2, -⟩ | ⟨c1, c2, p, he1, he2⟩ |
                  ⟨c1, d1, hh1, a1, shp1, e1, he1, he2, hctx⟩ | ⟨⟨e1, he1⟩, he2⟩ |
                  ⟨c1, d1, hh1, shp1, e1, he1, he2, hctx⟩ |
                  ⟨c1, hh1, d1, sz1, a1, _, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, -, -,
                    ⟨_, he2, -, -⟩⟩ | ⟨c1, q, m1, he1, he2, hqid⟩ | ⟨he1, e1, he2⟩ |
                  ⟨c1, c2, l, he1, he2⟩
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Ev.recv c m, hgi⟩, hgj.symm.trans he2⟩)))
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hfi, hgi, Option.some.injEq, ↓reduceCtorEq] at he1
              · refine ⟨hij, ?_⟩
                rcases hcl with ⟨c1, c2, l, rk, he1, he2, -⟩ | ⟨c1, c2, p, he1, he2⟩ |
                  ⟨c1, d1, hh1, a1, shp1, e1, he1, he2, hctx⟩ | ⟨⟨e1, he1⟩, he2⟩ |
                  ⟨c1, d1, hh1, shp1, e1, he1, he2, hctx⟩ |
                  ⟨c1, hh1, d1, sz1, a1, _, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, -, -,
                    ⟨_, he2, -, -⟩⟩ | ⟨c1, q, m1, he1, he2, hqid⟩ | ⟨he1, e1, he2⟩ |
                  ⟨c1, c2, l, he1, he2⟩
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Ev.recv c { m with payload := d },
                    by simp only [hfi, hgi]⟩, hgj.trans he2⟩)))
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
                · simp only [hgi, Option.some.injEq, ↓reduceCtorEq] at he1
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
            and_false, exists_false, true_and, and_true]
      | some e =>
          cases e with
          | recv c m =>
              apply propext
              simp only [canonicalHandoff]
              constructor <;> rintro ⟨hij, hcl⟩
              · refine ⟨hij, ?_⟩
                rcases hcl with ⟨c1, c2, l, rk, he1, he2, -⟩ | ⟨c1, c2, p, he1, he2⟩ |
                  ⟨c1, d1, hh1, a1, shp1, e1, he1, he2, hctx⟩ | ⟨⟨e1, he1⟩, he2⟩ |
                  ⟨c1, d1, hh1, shp1, e1, he1, he2, hctx⟩ |
                  ⟨c1, hh1, d1, sz1, a1, _, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, -, -,
                    ⟨_, he2, -, -⟩⟩ | ⟨c1, q, m1, he1, he2, hqid⟩ | ⟨he1, e1, he2⟩ |
                  ⟨c1, c2, l, he1, he2⟩
                · simp only [hgj, hgi, Option.some.injEq, ↓reduceCtorEq] at he2
                · simp only [hgj, hgi, Option.some.injEq, ↓reduceCtorEq] at he2
                · simp only [hgj, hgi] at he2
                  cases he2
                  exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, a1, shp1, Ev.recv c m,
                    hfi.symm.trans he1, hgi, hctx⟩))
                · simp only [hgj, hgi, Option.some.injEq, ↓reduceCtorEq] at he2
                · simp only [hgj, hgi] at he2
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, shp1, Ev.recv c m,
                    hfi.symm.trans he1, hgi, hctx⟩))))
                · simp only [hgj, hgi, Option.some.injEq, ↓reduceCtorEq] at he2
                · simp only [hgj, hgi, Option.some.injEq] at he2
                  injection he2 with hc hm
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q, m,
                    hfi.symm.trans he1, by rw [← hc]; exact hgi,
                    (congrArg Message.qid hm).trans hqid⟩))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hfi.symm.trans he1, Ev.recv c m, hgi⟩)))))))
                · simp only [hgj, hgi, Option.some.injEq, ↓reduceCtorEq] at he2
              · refine ⟨hij, ?_⟩
                rcases hcl with ⟨c1, c2, l, rk, he1, he2, -⟩ | ⟨c1, c2, p, he1, he2⟩ |
                  ⟨c1, d1, hh1, a1, shp1, e1, he1, he2, hctx⟩ | ⟨⟨e1, he1⟩, he2⟩ |
                  ⟨c1, d1, hh1, shp1, e1, he1, he2, hctx⟩ |
                  ⟨c1, hh1, d1, sz1, a1, _, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, -, -,
                    ⟨_, he2, -, -⟩⟩ | ⟨c1, q, m1, he1, he2, hqid⟩ | ⟨he1, e1, he2⟩ |
                  ⟨c1, c2, l, he1, he2⟩
                · rw [hgi] at he2
                  simp only [Option.some.injEq, ↓reduceCtorEq] at he2
                · rw [hgi] at he2
                  simp only [Option.some.injEq, ↓reduceCtorEq] at he2
                · rw [hgi] at he2
                  cases he2
                  exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, a1, shp1, Ev.recv c { m with payload := d },
                    hfi.trans he1, by simp only [hgj, hgi], hctx⟩))
                · rw [hgi] at he2
                  simp only [Option.some.injEq, ↓reduceCtorEq] at he2
                · rw [hgi] at he2
                  cases he2
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, shp1,
                    Ev.recv c { m with payload := d }, hfi.trans he1, by simp only [hgj, hgi],
                    hctx⟩))))
                · rw [hgi] at he2
                  simp only [Option.some.injEq, ↓reduceCtorEq] at he2
                · rw [hgi] at he2
                  have h2 := Option.some.inj he2
                  injection h2 with hc hm
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q,
                    { m with payload := d }, hfi.trans he1, by simp only [hgj, hgi, hc],
                    (congrArg Message.qid hm).trans hqid⟩))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hfi.trans he1, Ev.recv c { m with payload := d },
                    by simp only [hgj, hgi]⟩)))))))
                · rw [hgi] at he2
                  simp only [Option.some.injEq, ↓reduceCtorEq] at he2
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
        rcases hcl with ⟨c1, c2, l, rk, he1, he2, h3⟩ | ⟨c1, c2, p, he1, he2⟩ |
          ⟨c1, d1, hh1, a1, shp1, e1, he1, he2, hctx⟩ | ⟨⟨e1, he1⟩, he2⟩ |
          ⟨c1, d1, hh1, shp1, e1, he1, he2, hctx⟩ |
          ⟨c1, h1, d1, sz1, a1, shp1, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, hlt,
            ⟨c3, o3, l3, k3, p3, d3, shp3, ly3, he3, hmax⟩, ⟨shp2, he2, hb1, hb2⟩⟩ |
          ⟨c1, q, m1, he1, he2, hqid⟩ | ⟨he1, e1, he2⟩ | ⟨c1, c2, l, he1, he2⟩
        · refine Or.inl ⟨c1, c2, l, rk, hfi.symm.trans he1, hgj.symm.trans he2, ?_⟩
          intro k hk1 hk2 c'' r
          exact ⟨fun hv => (h3 k hk1 hk2 c'' r).1
              (fillB_event_of_x_nonrecv hsz (lockRelease_ne_recv c'' l) hv),
            fun hv => (h3 k hk1 hk2 c'' r).2
              (fillB_event_of_x_nonrecv hsz (lockAcquire_ne_recv c'' l r) hv)⟩
        · exact Or.inr (Or.inl ⟨c1, c2, p, hfi.symm.trans he1, hgj.symm.trans he2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, a1, shp1, e1, hfi.symm.trans he1,
            hgj.symm.trans he2, hctx⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e1, hfi.symm.trans he1⟩,
            hgj.symm.trans he2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, shp1, e1, hfi.symm.trans he1,
            hgj.symm.trans he2, hctx⟩))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, h1, d1, sz1, a1, shp1, c2, b1,
            s1, g1, o1, l1, k1, p1, du1, ly1, hfi.symm.trans he1, hlt,
            ⟨c3, o3, l3, k3, p3, d3, shp3, ly3,
              x_event_of_fillB_nonrecv hsz (alloc_ne_recv c3 h1.base sz1 h1.gen o3 l3 k3 p3 d3 ly3 shp3)
                he3, ?_⟩, ⟨shp2, hgj.symm.trans he2, hb1, hb2⟩⟩)))))
          intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 hv
          exact hmax a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2
            (fillB_event_of_x_nonrecv hsz
              (alloc_ne_recv c'' h1.base sz'' h1.gen o'' l'' k'' p'' d'' ly'' shp'') hv)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q, m1,
            hfi.symm.trans he1, hgj.symm.trans he2, hqid⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hfi.symm.trans he1, e1, hgj.symm.trans he2⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨c1, c2, l, hfi.symm.trans he1, hgj.symm.trans he2⟩)))))))
      · refine ⟨hij, ?_⟩
        rcases hcl with ⟨c1, c2, l, rk, he1, he2, h3⟩ | ⟨c1, c2, p, he1, he2⟩ |
          ⟨c1, d1, hh1, a1, shp1, e1, he1, he2, hctx⟩ | ⟨⟨e1, he1⟩, he2⟩ |
          ⟨c1, d1, hh1, shp1, e1, he1, he2, hctx⟩ |
          ⟨c1, h1, d1, sz1, a1, shp1, c2, b1, s1, g1, o1, l1, k1, p1, du1, ly1, he1, hlt,
            ⟨c3, o3, l3, k3, p3, d3, shp3, ly3, he3, hmax⟩, ⟨shp2, he2, hb1, hb2⟩⟩ |
          ⟨c1, q, m1, he1, he2, hqid⟩ | ⟨he1, e1, he2⟩ | ⟨c1, c2, l, he1, he2⟩
        · refine Or.inl ⟨c1, c2, l, rk, hfi.trans he1, hgj.trans he2, ?_⟩
          intro k hk1 hk2 c'' r
          exact ⟨fun hv => (h3 k hk1 hk2 c'' r).1
              (x_event_of_fillB_nonrecv hsz (lockRelease_ne_recv c'' l) hv),
            fun hv => (h3 k hk1 hk2 c'' r).2
              (x_event_of_fillB_nonrecv hsz (lockAcquire_ne_recv c'' l r) hv)⟩
        · exact Or.inr (Or.inl ⟨c1, c2, p, hfi.trans he1, hgj.trans he2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, a1, shp1, e1, hfi.trans he1,
            hgj.trans he2, hctx⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e1, hfi.trans he1⟩, hgj.trans he2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d1, hh1, shp1, e1, hfi.trans he1,
            hgj.trans he2, hctx⟩))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, h1, d1, sz1, a1, shp1, c2, b1,
            s1, g1, o1, l1, k1, p1, du1, ly1, hfi.trans he1, hlt,
            ⟨c3, o3, l3, k3, p3, d3, shp3, ly3,
              fillB_event_of_x_nonrecv hsz (alloc_ne_recv c3 h1.base sz1 h1.gen o3 l3 k3 p3 d3 ly3 shp3)
                he3, ?_⟩, ⟨shp2, hgj.trans he2, hb1, hb2⟩⟩)))))
          intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 hv
          exact hmax a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2
            (x_event_of_fillB_nonrecv hsz
              (alloc_ne_recv c'' h1.base sz'' h1.gen o'' l'' k'' p'' d'' ly'' shp'') hv)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q, m1,
            hfi.trans he1, hgj.trans he2, hqid⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hfi.trans he1, e1, hgj.trans he2⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨c1, c2, l, hfi.trans he1, hgj.trans he2⟩)))))))

end Gabbro.Core.Goal.M1.FamB3
