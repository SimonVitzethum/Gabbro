module

public import Core.Trusted.Axiomatic.Thread.Base2

/- Fold lemmas for the index-based reading helpers of tier 1 (`lastCreationAt`, `keepsIn`):
   moved out of the trusted base, which holds definitions and statements only. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- No creation at `b` in `(a, u)` then the last creation at `b` before `u` is the one at `a`. -/
theorem lastCreationAt_stable {evs : List Ev} {b a c size : Nat} :
    ∀ {u : Nat}, a < u → lastCreationAt evs b (a + 1) = some (c, size) →
      (∀ i, a < i → i < u → ∀ c' sz' g' o' l' k' p' d' y' q',
        evs[i]? ≠ some (.alloc c' b sz' g' o' l' k' p' d' y' q') ∧
        ∀ content, evs[i]? ≠ some (.allocFresh c' b sz' g' o' l' k' p' d' y' q' content)) →
      lastCreationAt evs b u = some (c, size) := by
  intro u
  induction u with
  | zero => intro ha; omega
  | succ u ih =>
    intro ha hcrea hno
    by_cases hau : u = a
    · subst hau
      exact hcrea
    · have hau' : a < u := by omega
      have h1 : lastCreationAt evs b u = some (c, size) :=
        ih hau' hcrea (fun i h1 h2 => hno i h1 (by omega))
      show lastCreationAt evs b (u + 1) = some (c, size)
      simp only [lastCreationAt]
      cases hev : evs[u]? with
      | none => exact h1
      | some e =>
        cases e with
        | alloc c' b' sz' g' o' l' k' p' d' y' q' =>
          by_cases hb : b' = b
          · subst hb
            exact absurd hev (hno u hau' (by omega) c' sz' g' o' l' k' p' d' y' q').1
          · simp only [hb, ↓reduceIte]
            exact h1
        | allocFresh c' b' sz' g' o' l' k' p' d' y' q' content =>
          by_cases hb : b' = b
          · subst hb
            exact absurd hev ((hno u hau' (by omega) c' sz' g' o' l' k' p' d' y' q').2 content)
          · simp only [hb, ↓reduceIte]
            exact h1
        | _ => exact h1

/-- The last creation at `b` before `u` is at some index `a < u` with no later creation at `b` before `u`. -/
theorem lastCreationAt_spec {evs : List Ev} {b u c size : Nat}
    (h : lastCreationAt evs b u = some (c, size)) :
    ∃ a, a < u ∧ lastCreationAt evs b (a + 1) = some (c, size) ∧
      ((∃ gen owner label kind purpose dur ly shp,
        evs[a]? = some (.alloc c b size gen owner label kind purpose dur ly shp)) ∨
        (∃ gen owner label kind purpose dur ly shp content,
          evs[a]? = some (.allocFresh c b size gen owner label kind purpose dur ly shp content))) ∧
      (∀ i, a < i → i < u → ∀ c' sz' g' o' l' k' p' d' y' q',
        evs[i]? ≠ some (.alloc c' b sz' g' o' l' k' p' d' y' q') ∧
        ∀ content, evs[i]? ≠ some (.allocFresh c' b sz' g' o' l' k' p' d' y' q' content)) := by
  induction u generalizing c size with
  | zero => cases h
  | succ u ih =>
    by_cases hu0 : u = 0
    · subst hu0
      simp only [lastCreationAt] at h
      cases hev0 : evs[0]? with
      | none =>
        rw [hev0] at h
        simp only [↓reduceIte] at h
        cases h
      | some e =>
        cases e with
        | alloc c' b' sz' g' o' l' k' p' d' y' q' =>
          by_cases hb : b' = b
          · simp only [hev0, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨0, by omega, by simp only [lastCreationAt, hev0, hb, ↓reduceIte],
              Or.inl ⟨g', o', l', k', p', d', y', q', by rw [hev0, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
          · simp only [hev0, hb, ↓reduceIte] at h
            cases h
        | allocFresh c' b' sz' g' o' l' k' p' d' y' q' content =>
          by_cases hb : b' = b
          · simp only [hev0, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨0, by omega, by simp only [lastCreationAt, hev0, hb, ↓reduceIte],
              Or.inr ⟨g', o', l', k', p', d', y', q', content, by rw [hev0, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
          · simp only [hev0, hb, ↓reduceIte] at h
            cases h
        | _ =>
          simp only [hev0] at h
          cases h
    · simp only [lastCreationAt] at h
      cases hev : evs[u]? with
      | none =>
        simp only [hev] at h
        obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
        refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
        intro c' sz' g' o' l' k' p' d' y' q'
        by_cases hiu : i = u
        · subst hiu
          exact ⟨(fun heq => by rw [hev] at heq; cases heq),
            (fun content heq => by rw [hev] at heq; cases heq)⟩
        · exact hno i h1 (by omega) c' sz' g' o' l' k' p' d' y' q'
      | some e =>
        cases e with
        | alloc c' b' sz' g' o' l' k' p' d' y' q' =>
          by_cases hb : b' = b
          · simp only [hev, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨u, by omega, ?_, Or.inl ⟨g', o', l', k', p', d', y',
              q', by rw [hev, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
            simp only [lastCreationAt, hev]
            rw [if_pos hb]
          · simp only [hev, hb, ↓reduceIte] at h
            obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
            refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
            intro c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
            by_cases hiu : i = u
            · subst hiu
              exact ⟨(fun heq => by rw [hev] at heq; cases heq <;> exact hb rfl),
                (fun content heq => by rw [hev] at heq; cases heq <;> exact hb rfl)⟩
            · exact hno i h1 (by omega) c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
        | allocFresh c' b' sz' g' o' l' k' p' d' y' q' content =>
          by_cases hb : b' = b
          · simp only [hev, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨u, by omega, ?_, Or.inr ⟨g', o', l', k', p', d', y', q',
              content, by rw [hev, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
            simp only [lastCreationAt, hev]
            rw [if_pos hb]
          · simp only [hev, hb, ↓reduceIte] at h
            obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
            refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
            intro c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
            by_cases hiu : i = u
            · subst hiu
              exact ⟨(fun heq => by rw [hev] at heq; cases heq <;> exact hb rfl),
                (fun content2 heq => by rw [hev] at heq; cases heq <;> exact hb rfl)⟩
            · exact hno i h1 (by omega) c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
        | _ =>
          simp only [hev] at h
          obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
          refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
          intro c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
          by_cases hiu : i = u
          · subst hiu
            exact ⟨(fun heq => by rw [hev] at heq; cases heq),
              (fun content heq => by rw [hev] at heq; cases heq)⟩
          · exact hno i h1 (by omega) c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''

/-- `keepsIn` at `u` reads only the first `u + 1` events. -/
theorem keepsIn_take_succ (dR : Option (Nat × Nat)) (evs : List Ev) (u : Nat) :
    keepsIn dR evs u = keepsIn dR (evs.take (u + 1)) u := by
  have htake : ∀ a, a < u + 1 → (evs.take (u + 1))[a]? = evs[a]? := by
    intro a ha
    rw [List.getElem?_take]
    simp only [ha, ↓reduceIte]
  rcases dR with _ | ⟨b, n⟩
  · rfl
  · have hfindgen : ∀ (l : List Nat), (∀ a ∈ l, a < u) →
        l.find? (fun a => allocAt b evs[a]?) = l.find? (fun a => allocAt b (evs.take (u + 1))[a]?) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx : x < u := hl x List.mem_cons_self
        have hxs : ∀ a ∈ xs, a < u := fun a ha => hl a (List.mem_cons_of_mem x ha)
        rw [List.find?_cons, List.find?_cons, htake x (by omega), ih hxs]
    have hlast : lastKeyAt evs b u = lastKeyAt (evs.take (u + 1)) b u := by
      unfold lastKeyAt
      rw [hfindgen _ (fun a ha => by
        rw [List.mem_reverse, List.mem_range] at ha
        exact ha)]
      cases hf : (List.range u).reverse.find? (fun a => allocAt b (evs.take (u + 1))[a]?) with
      | none => rfl
      | some a0 =>
        have ha0 : a0 < u := by
          have hmem : a0 ∈ (List.range u).reverse := List.mem_of_find?_eq_some hf
          rwa [List.mem_reverse, List.mem_range] at hmem
        simp only [Option.bind_some, htake a0 (by omega)]
    show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) =
      (allocAt b (evs.take (u + 1))[u]? && decide (allocExtent (evs.take (u + 1))[u]? = some n) &&
        keyFlowsInto (lastKeyAt (evs.take (u + 1)) b u) (allocKey (evs.take (u + 1))[u]?))
    rw [hlast]
    simp only [List.getElem?_take, show u < u + 1 by omega, ↓reduceIte]

end Gabbro.Core.AB
