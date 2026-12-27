module

public import Core.Trusted.Proofs.Memory.Litmus.SeqA
public import Core.Trusted.Proofs.AB.Read.Forward

/-
  On machine A two loads of a word that find different values have a step between them after which the word holds
  something else than the first of them found (`written_between`). Where a step of a run comes from (`emitted_from`).
-/

public section

namespace Gabbro.Core.Ref

open Gabbro.Core.AB Gabbro.Core.Goal

/-- The step may change the word `l`. -/
@[expose] def Step.sets (l : Loc) : Step → Prop
  | .access _ _ e _ _ => e.kind.writes = true ∧ e.loc = l
  | .alloc _ b n .. => b ≤ l ∧ l < b + n
  | .allocFresh _ b n .. => b ≤ l ∧ l < b + n
  | .crash => True
  | .crashWarm => True
  | .fault a _ => a = l
  | .undWrite a _ => a = l
  | .drainDev _ => True
  | .drainDevTo .. => True
  | .resetDev _ => True
  | .restore _ => True
  | .erase .. => True
  | _ => False

/-- Every other step leaves it as it is. -/
theorem Step.keeps_word {s : State} {r : Step} {l : Loc} (h : ¬ r.sets l) : (r.apply s).word l = s.word l := by
  cases r <;> first
    | rfl
    | exact absurd trivial h
    | (simp only [Step.apply]; first
        | rfl
        | exact if_neg fun g => h (And.right g)
        | exact if_neg fun g => h (Eq.symm g)
        | (split
           · next g => exact if_neg fun e => h ⟨g, e.symm⟩
           · rfl)
        | exact if_neg fun e => h e.symm)

theorem written_between {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) (hinv : ForcedEnded u₀.ref)
    (hres : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es) {i j : Nat} (hij : i < j) {c c' : Ctx} {v v' : Cap}
    {e e' : Event} {a a' : Option Msg} {d d' : Nat}
    (hi : (emitted CEv.emit es)[i]? = some (.access c v e a d))
    (hj : (emitted CEv.emit es)[j]? = some (.access c' v' e' a' d'))
    (h1 : e.kind = .read) (h1' : e'.kind = .read) (h2 : e.part = {}) (h2' : e'.part = {}) (h3 : e'.loc = e.loc)
    (hc : decl.outside c = false) (hc' : decl.outside c' = false) (hne : e'.value ≠ e.value) :
    ∃ k r, i < k ∧ k < j ∧ (emitted CEv.emit es)[k]? = some r ∧ r.sets e.loc ∧
      (r.apply (u₀.ref.after ((emitted CEv.emit es).take k))).word e.loc ≠ e.value := by
  have O := (reaches_origin h hinv hres).2
  have now : ∀ {i c v e a d}, (emitted CEv.emit es)[i]? = some (.access c v e a d) → e.kind = .read → e.part = {} →
      decl.outside c = false → e.value = (u₀.ref.after ((emitted CEv.emit es).take i)).word e.loc := by
    intro i c v e a d g g1 g2 g3
    rcases O i _ g with ⟨_, _, _, _, _, p, _⟩ | p | ⟨p, _⟩
    · rw [p g1, g2, Bytes.keep_whole]
    · exact absurd (p.1.symm.trans g3) nofun
    · cases p
  by_contra hno
  have key : ∀ n, i + 1 + n ≤ j → (u₀.ref.after ((emitted CEv.emit es).take (i + 1 + n))).word e.loc = e.value := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.add_zero, Litmus.after_next hi, Step.keeps_word (by rintro ⟨g, _⟩; rw [h1] at g; cases g)]
      exact (now hi h1 h2 hc).symm
    | succ n ih =>
      intro hn
      cases hk : (emitted CEv.emit es)[i + 1 + n]? with
      | none =>
        exact absurd ((List.getElem?_eq_some_iff.mp hj).1) (by have := List.getElem?_eq_none_iff.mp hk; omega)
      | some r =>
        rw [← Nat.add_assoc, Litmus.after_next hk]
        by_contra hw
        by_cases hs : r.sets e.loc
        · exact hno ⟨_, r, by omega, by omega, hk, hs, hw⟩
        · exact hw ((Step.keeps_word hs).trans (ih (by omega)))
  obtain ⟨n, rfl⟩ : ∃ n, j = i + 1 + n := ⟨j - (i + 1), by omega⟩
  exact hne ((now hj h1' h2' hc').trans (h3 ▸ key n (Nat.le_refl _)))

/-- Where a step of a run comes from: an instruction of a context of the program, the outside, a restore on hardware
    that does not forbid it, or a step that is no access and changes no word. -/
theorem emitted_from {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) {r : Step} (hr : r ∈ emitted CEv.emit es) :
    (∃ s c l d tl i l', Exec hw s c l d tl i (some r) l' ∧ decl.outside c = false) ∨
    (∃ s, OutsideStep decl hw hw.confined hw.faults hw.crashes s r) ∨
      (hw.noRestore = false ∧ ∃ snap, r = .restore snap) ∨
    ((∀ l, ¬ r.sets l) ∧ r.isAccess = false) := by
  induction h with
  | refl => cases hr
  | @cons s t u e es hst _ ih =>
    rcases List.mem_append.mp (show r ∈ CEv.emit e ++ emitted CEv.emit es from hr) with hr | hr
    · cases hst with
      | @act c i r' l _ hout _ _ _ hx =>
        rcases List.mem_append.mp hr with g | g
        · cases r' with
          | none => cases g
          | some r' => cases List.mem_singleton.mp g; exact .inl ⟨_, _, _, _, _, _, _, hx, hout⟩
        · refine .inr (.inr (.inr ?_))
          rcases List.mem_cons.mp g with rfl | g
          · exact ⟨fun _ => id, rfl⟩
          · cases List.mem_singleton.mp g; exact ⟨fun _ => id, rfl⟩
      | env ho _ => cases List.mem_singleton.mp hr; exact .inr (.inl ⟨_, ho⟩)
      | restore hn => cases List.mem_singleton.mp hr; exact .inr (.inr (.inl ⟨hn, _, rfl⟩))
      | _ => cases List.mem_singleton.mp hr; exact .inr (.inr (.inr ⟨fun _ => id, rfl⟩))
    · exact ih hr

/-- On hardware that forbids it no run restores an earlier state. -/
theorem no_restore {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) (hn : hw.noRestore = true) (snap : Snap) :
    .restore snap ∉ emitted CEv.emit es := by
  intro hr
  rcases emitted_from h hr with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, ho⟩ | ⟨g, _⟩ | g
  · cases hx
  · exact ho
  · rw [hn] at g; cases g
  · exact g.1 0 trivial

/-- The access of a step names the context that takes it. -/
theorem access_ctx {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) {c : Ctx} {v : Cap} {e : Event} {a : Option Msg} {d : Nat}
    (hr : .access c v e a d ∈ emitted CEv.emit es) : e.ctx = c := by
  rcases emitted_from h hr with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, ho⟩ | ⟨_, _, g⟩ | g
  · cases hx <;> rfl
  · exact ho.2.2.2.1
  · cases g
  · exact nomatch g.2

end Gabbro.Core.Ref
