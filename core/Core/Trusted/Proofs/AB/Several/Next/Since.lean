module

public import Core.Trusted.Proofs.AB.Several.Next.Adds
public import Core.Trusted.Proofs.AB.Several.Kept.Locks

/-
  What the state of A that stands beside an execution of B says of the events of B since the last start: a context A has
  started was spawned there, one it has ended did end there, a lock that is released was taken before, and an outside
  party holds no cell the next event of the program ends (`Footing.unheld`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {t0 : Ctx → TCtl} {img ua : Nat → Nat} {c : Ctx} {e : Ev}

theorem ended_of_step {st : Step} {s : State} (h : st.tracked = true) (h1 : (st.apply s).ended c = true) :
    s.ended c = true ∨ ∃ shp, st = .endCtx c shp := by
  cases st with
  | endCtx c' shp =>
    by_cases hc : c = c'
    · subst hc; exact .inr ⟨shp, rfl⟩
    · exact .inl ((if_neg hc).symm.trans h1)
  | access _ _ ev _ _ =>
    cases hk : ev.kind <;> first | exact .inl h1 | (simp only [Step.apply, hk] at h1; exact .inl h1)
  | _ => first | exact .inl h1 | cases h

theorem started_of_step {st : Step} {s : State} (h : st.tracked = true) (h1 : (st.apply s).started c = true) :
    s.started c = true ∨ ∃ c₀ d, st = .spawn c₀ c d := by
  cases st with
  | spawn c₀ c' d =>
    by_cases hc : c = c'
    · subst hc; exact .inr ⟨c₀, d, rfl⟩
    · exact .inl ((if_neg hc).symm.trans h1)
  | access _ _ ev _ _ =>
    cases hk : ev.kind <;> first | exact .inl h1 | (simp only [Step.apply, hk] at h1; exact .inl h1)
  | _ => first | exact .inl h1 | cases h

/-- A flag that only one kind of step raises was raised by a step of the run. -/
theorem raised {P : State → Prop} {Q : Step → Prop} (h : ∀ (st : Step) (s : State), st.tracked = true → P (st.apply s) →
    P s ∨ Q st) : ∀ (run : Run) (s : State), (∀ st ∈ run, st.tracked = true) → P (run.foldl Step.apply s) →
      P s ∨ ∃ st ∈ run, Q st
  | [], _, _, h2 => .inl h2
  | st :: run, s, h1, h2 => by
    rcases raised h run (st.apply s) (fun st' h' => h1 st' (List.mem_cons_of_mem _ h')) h2 with h3 | ⟨st', h3, h4⟩
    · rcases h st s (h1 st List.mem_cons_self) h3 with h4 | h4
      · exact .inl h4
      · exact .inr ⟨st, List.mem_cons_self, h4⟩
    · exact .inr ⟨st', List.mem_cons_of_mem _ h3, h4⟩

section footing

variable (H : Footing code decl hw dom x k₀ n R u run ix L)
include H

/-- A step of the run that is no pace has its event since the last start. -/
theorem Footing.stepEvent {st : Step} (h : st ∈ run) (hp : ¬ st.Paces) : ∃ a e, k₀ ≤ a ∧ a < n ∧ x.event a = some e ∧
    Does st e := by
  obtain ⟨i, h1⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨a, h2⟩ := H.track.at h1
  obtain ⟨e, h3, h4⟩ := H.track.does h1 h2 hp
  exact ⟨a, e, H.track.above a (List.mem_of_getElem? h2), H.track.below a (List.mem_of_getElem? h2), h3, h4⟩

theorem Footing.allTracked : ∀ st ∈ run, st.tracked = true := fun st h => by
  obtain ⟨i, h1⟩ := List.mem_iff_getElem?.mp h
  exact H.track.tracked h1

/-- A context A has ended came to its end in B since the last start. -/
theorem Footing.endedEvent (h : u.ref.ended c = true) : ∃ a shp, k₀ ≤ a ∧ a < n ∧ x.event a = some (.endCtx c shp) := by
  rw [H.reached.ref] at h
  rcases raised (P := fun s => s.ended c = true) (fun _ _ => ended_of_step) run _ H.allTracked h with h1 |
    ⟨st, h1, shp, rfl⟩
  · rw [H.root.fallow.ended c] at h1; cases h1
  · obtain ⟨a, e, h2, h3, h4, h5⟩ := H.stepEvent h1 id
    cases h5
    exact ⟨a, shp, h2, h3, h4⟩

/-- A context A has started was spawned in B since the last start, but the first. -/
theorem Footing.startedEvent (h : u.ref.started c = true) (hc : c ≠ 0) : ∃ a c₀ d, k₀ ≤ a ∧ a < n ∧
    x.event a = some (.spawn c₀ c d) := by
  rw [H.reached.ref] at h
  rcases raised (P := fun s => s.started c = true) (fun _ _ => started_of_step) run _ H.allTracked h with h1 |
    ⟨st, h1, c₀, d, rfl⟩
  · rw [H.root.fallow.started c, decide_eq_true_eq] at h1; exact (hc h1).elim
  · obtain ⟨a, e, h2, h3, h4, h5⟩ := H.stepEvent h1 id
    cases h5
    exact ⟨a, c₀, d, h2, h3, h4⟩

end footing

/-- A lock that is released since the last start was taken since then. -/
theorem Watch.taken (W : Watch code decl hw dom t0 img ua x) (hb : x.Base k₀) {i c l : Nat} (hi : k₀ ≤ i)
    (he : x.event i = some (.lockRelease c l)) : ∃ a r, k₀ ≤ a ∧ a < i ∧ x.event a = some (.lockAcquire c l r) ∧
      ∀ j, a < j → j < i → x.event j ≠ some (.lockRelease c l) := by
  have hx := W.several.wf
  obtain ⟨s, r, h1, h2, h3, h4⟩ := W.released he
  refine ⟨s, r, Nat.le_of_not_lt fun h => ?_, hx.hbForward _ _ (.po h1), h2, fun j h5 h6 h7 =>
    h4 j (hx.poSame h2 h7 rfl rfl rfl h5) (hx.poSame h7 he rfl rfl rfl h6) h7⟩
  rcases hb.cut hx he hi h with h5 | ⟨e, h5, h6⟩
  · exact h3 h5
  · cases h2.symm.trans h5
    cases h6

/-- An outside party that held a cell the next event of the program ends lost it before the last start. -/
theorem Footing.unheld (S : Several code decl hw dom x) (H : Footing code decl hw dom x k₀ x.size R u run ix L)
    (ha : e.AddsOf c) (hg : e.Granted decl.outside u.ref c) (d i : Nat) (h : Handle) (hd : decl.outside d = true)
    (hi : i < x.size) (hh : x.Holds d h i) (he : (x.snoc c e).Ends x.size h.base h.gen) :
    Hb (x.snoc c e) i x.size := by
  have hy : (x.snoc c e).WellFormed := (snoc_kin S.wf S.handoff ha).wy
  have hB : (x.snoc c e).Base k₀ := by
    rcases H.base with h1 | ⟨j, rfl, h1⟩
    · exact .inl h1
    · exact .inr ⟨j, rfl, (snoc_event (S.wf.lt_size h1)).trans h1⟩
  rcases Nat.lt_or_ge i k₀ with h1 | h1
  · exact hB.across hy i x.size h1 H.le (Nat.lt_succ_self _)
  · exfalso
    obtain ⟨s, h2, h3, h4⟩ := hh
    have h5 := S.wf.hbForward _ _ h2
    have h6 : k₀ ≤ s := Nat.le_of_not_lt fun h6 => by
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp ((S.wf.domain i).mpr hi)
      rcases H.base.cut S.wf he' h1 h6 with ⟨k, h7, h8, h9⟩ | ⟨e₁, h7, h8⟩
      · exact h4 k h8 h9 (.inr (.inr (.inr (.inr (.inr (.inr (h7.elim .inl fun h => .inr (.inl h))))))))
      · rcases h3 with ⟨_, _, _, _, _, _, _, _, h9, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h9, _⟩ | ⟨_, _, _, h9⟩ |
          ⟨_, _, h9⟩ | ⟨_, _, h9, _⟩ | ⟨_, _, _, h9, _⟩ <;> (cases h7.symm.trans h9; cases h8)
    have h7 := H.beyond.given d ⟨h.base, h.gen, h.write⟩ s hd h6 (Nat.lt_trans h5 hi) h3
    rcases he with ⟨c', h', d', shp, h8, h9, h10, -⟩ | ⟨_, _, _, h8, -⟩ | ⟨_, _, _, h8, -⟩ <;>
      cases (snoc_last (x := x) (c := c) (e := e)).symm.trans h8
    · exact hg d _ hd h7 h9.symm h10.symm
    · exact ha
    · exact ha

end Gabbro.Core.Axiomatic
