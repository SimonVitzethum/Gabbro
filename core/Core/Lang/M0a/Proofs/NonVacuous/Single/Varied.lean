module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Plain
public import Core.Lang.M0a.Proofs.Refuted.Alone

/-
  A refused text that is to do the same in all runs, on hardware on which a party nobody declared sets a register: two
  runs without an input whose courses differ.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The hardware on which a party nobody declared may set a register. -/
noncomputable abbrev unruledHw (p : String) : Hw := { shakyHw p false with noUndeclaredAccess := false }

theorem Unrowed.loose (P : Unrowed ds ss) : stage.rowsHold (refText ds ss) (unruledHw (refText ds ss)) := by
  refine ⟨fun i hi => ?_, ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl⟩
  have hi : i ∈ rowsOfText (refText ds ss) := hi
  rw [P.rows] at hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact rfl
  · rcases List.mem_singleton.mp hi with rfl
    exact rfl

/-- Register `0` of context `0` is set to `v`. -/
abbrev setEv (n v : Nat) : Axiomatic.Ev := .undSet 0 n 0 v ⟨0, 0, false⟩ n

/-- The execution of one such step. -/
theorem set_execution (S : Solo ds ss) {v : Nat} (hv : v < 2 ^ 64) (hn : ds.length < 2 ^ 64) :
    stage.execsA (refText ds ss) (unruledHw (refText ds ss)) (aloneX ds (setEv ds.length v)) := by
  have h1 : stage.step (refText ds ss) (unruledHw (refText ds ss)) (beginAt ds) _ _ :=
    CStep.undSet (u := beginAt ds) (c := 0) (r := 0) (v := v) (cap := noCap) (npc := ds.length)
      (fun h => nomatch h 0 rfl S.inside) rfl S.inside rfl rfl hv hn
  refine ⟨_, _, by rw [S.init]; exact .cons _ h1 (.refl _), ?_⟩
  rw [S.start, S.dom, S.durable]
  rfl

/-- Nothing comes from outside in it. -/
theorem set_input {n v : Nat} {outside : Ctx → Bool} (ho : outside 0 = false) (i : Nat) :
    ¬ (aloneX ds (setEv n v)).InputAt outside i := by
  have no : ∀ {j : Nat} {e : Axiomatic.Ev}, (aloneX ds (setEv n v)).event j = some e → setEv n v = e :=
    fun h => (alone_at h).2
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, h | h⟩ |
    ⟨_, _, _, _, h, _⟩ | ⟨e, h, h1, _⟩ | ⟨e, j, h, h1, _⟩)
  · cases no h
  · cases no h
  · rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases no h
  · cases no h
  · cases no h
  · cases no h
  · cases no h
  · cases no h
    exact nomatch ho.symm.trans h1
  · cases no h
    exact h1

/-- The inputs of a context are blanks. -/
theorem set_blank {n v : Nat} {outside : Ctx → Bool} (ho : outside 0 = false) {c : Nat}
    {vs : List (Option Axiomatic.Ev)}
    (h : (aloneX ds (setEv n v)).InputViewIn outside c 0 vs) : ∃ k, vs = List.replicate k none := by
  obtain ⟨is, _, _, rfl⟩ := h
  refine ⟨is.length, ?_⟩
  rw [← List.map_const']
  exact List.map_congr_left fun i _ => if_neg (set_input ho i)

/-- The course of context `0` is that step. -/
theorem set_course {n v : Nat} {outside : Ctx → Bool} :
    (aloneX ds (setEv n v)).CourseIn outside 0 0 [setEv n v] := by
  have h0 : (aloneX ds (setEv n v)).startOf 0 = 0 := by
    unfold Execution.startOf
    refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun k _ h => ?_)
    rcases (@decide_eq_true_iff _ (_)).mp h |>.1 with h | h <;> cases (alone_at h).2
  refine ⟨[0], List.pairwise_singleton _ _, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, rfl⟩
  · cases List.mem_singleton.mp hi
    exact ⟨⟨_, rfl, .inl rfl, rfl, rfl, h0⟩, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · obtain ⟨⟨e, h, _⟩, _⟩ := hi
    exact List.mem_singleton.mpr (alone_at h).1

/-- **Two runs without an input whose courses differ.** -/
theorem determined_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧
    (stage.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (InEnvelopeB (stage.decl p) (stage.execsA p h)) (stage.decl p).outside := by
  have P : Unrowed [.deterministic] [.const (.num 0) 0, .stop] := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.loose, by field S, rfl, fun h => ?_⟩
  have hf : (stage.decl (refText [.deterministic] [.const (.num 0) 0, .stop])).faults = none := by field S
  have run : ∀ v, v < 2 ^ 64 → InEnvelopeB (stage.decl (refText [.deterministic] [.const (.num 0) 0, .stop]))
      (stage.execsA (refText [.deterministic] [.const (.num 0) 0, .stop])
        (unruledHw (refText [.deterministic] [.const (.num 0) 0, .stop]))) (aloneX [.deterministic] (setEv 1 v)) :=
    fun v hv => ⟨set_execution S hv (Nat.one_lt_two_pow (by omega)), fun _ _ h => nomatch hf.symm.trans h⟩
  have same : InputsAgree (stage.decl (refText [.deterministic] [.const (.num 0) 0, .stop])).outside
      (aloneX [.deterministic] (setEv 1 0)) (aloneX [.deterministic] (setEv 1 1)) 0 id := by
    refine ⟨fun _ _ h => h, fun c vs vs' h1 h2 => ?_⟩
    obtain ⟨k, rfl⟩ := set_blank S.inside h1
    obtain ⟨l, rfl⟩ := set_blank S.inside h2
    rw [List.map_replicate]
    exact (Nat.le_total k l).imp (fun h => List.prefix_replicate_iff.mpr ⟨by rw [List.length_replicate]; exact h, by
      rw [List.length_replicate]; rfl⟩) fun h => List.prefix_replicate_iff.mpr ⟨by
        rw [List.length_replicate]; exact h, by rw [List.length_replicate]; rfl⟩
  obtain ⟨θ, _, h1⟩ := h _ _ (run 0 (Nat.two_pow_pos 64)) (run 1 (Nat.one_lt_two_pow (by omega))) 0 ⟨id, same⟩
  rcases (h1 0 _ _ set_course set_course).1 with h2 | h2 <;> cases (List.cons_prefix_cons.mp h2).1

end Gabbro.Core.Lang.M0a
