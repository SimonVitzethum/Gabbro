module

public import Core.Lang.M0a.Proofs.NonVacuous.Race.Runs

/-
  Two contexts of the program that race for a shared cell break `DeterministicRuns` on A and on B: they are told the
  same and the first loads another word.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- Two prefix-comparable lists agree where both have a member. -/
theorem prefix_at {α : Type} {l l' : List α} (h : l <+: l' ∨ l' <+: l) {n : Nat} {a b : α} (h1 : l[n]? = some a)
    (h2 : l'[n]? = some b) : a = b := by
  rcases h with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, h1] at h2; exact Option.some.inj h2
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1, h2] at h1; exact (Option.some.inj h1).symm

/-- Every instance keeps its name, and the key store its keys. -/
theorem keysAgree_self {x : Execution} {k : Nat → Nat → Nat} : KeysAgree x k k id := by
  intro i b size g o l p _
  show k b g = k (Nat.unpair (Nat.pair b g)).1 (Nat.unpair (Nat.pair b g)).2
  rw [Nat.unpair_pair]

/-- The course of context `0` differs in the two runs under every renaming, though the inputs agree. -/
theorem race_apart (S : Solo twinHead twinText) {o : Ctx → Bool} (h0 : o 0 = false) (h1 : o 1 = false)
    (hc : (stage.decl (refText twinHead twinText)).outside 1 = false) :
    ∃ es es', TwinRun es ∧ TwinRun es' ∧ InputsAgree o (readOf twinHead es) (readOf twinHead es') 0 id ∧
      ∀ θ, ∃ fs fs', (readOf twinHead es).CourseIn o 0 0 fs ∧ (readOf twinHead es').CourseIn o 0 0 fs' ∧
        ¬ ((fs.map (Ev.renamed θ)) <+: fs' ∨ fs' <+: (fs.map (Ev.renamed θ))) := by
  have ho : ∀ {L : List Axiomatic.Ev}, TwinSeen L → ∀ e ∈ L, homely e = true ∧ (e.ctx = 0 ∨ e.ctx = 1) := by
    intro L T e he
    have h := List.all_eq_true.mp T.homely e he
    rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    exact h
  have ho' : ∀ {L : List Axiomatic.Ev}, TwinSeen L → ∀ e ∈ L, homely e = true ∧ o e.ctx = false := fun T e he =>
    ⟨(ho T e he).1, (ho T e he).2.elim (fun h => h ▸ h0) fun h => h ▸ h1⟩
  have H : Homely o (readOf twinHead mineFirst) (eventsOf twinHead mineFirst) := ⟨fun _ => rfl, ho' seen_mine⟩
  have H' : Homely o (readOf twinHead yoursFirst) (eventsOf twinHead yoursFirst) := ⟨fun _ => rfl, ho' seen_yours⟩
  refine ⟨mineFirst, yoursFirst, ⟨run_mine S hc, seen_mine.confined (by omega)⟩,
    ⟨run_yours S hc, seen_yours.confined (by omega)⟩, ⟨fun _ _ h => h, fun c vs vs' g g' => ?_⟩, fun θ =>
    ⟨_, _, H.course.mpr rfl, H'.course.mpr rfl, fun h => ?_⟩⟩
  · rw [H.view g, H'.view g']
    by_cases h2 : c = 0
    · subst h2
      rw [told_mine, told_yours]
      exact .inl (List.prefix_refl _)
    · refine .inl ?_
      have : toldOf c (eventsOf twinHead mineFirst) = [] := by
        by_cases h3 : c = 1
        · subst h3; exact told_mine_second
        · unfold toldOf Port.thread
          rw [List.filter_eq_nil_iff.mpr fun e he h => ?_]
          · rfl
          · rcases (ho seen_mine e he).2 with h4 | h4
            · exact h2 ((Port.seenBy_iff.mp h).1.symm.trans h4)
            · exact h3 ((Port.seenBy_iff.mp h).1.symm.trans h4)
      rw [this]
      exact List.nil_prefix
  · obtain ⟨a, ha, ha'⟩ := Option.map_eq_some_iff.mp word_mine
    obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.mp word_yours
    have h2 := prefix_at (n := 8) h (by rw [List.getElem?_map, ha]; rfl) hb
    have h3 := congrArg wordIn h2
    rw [wordIn_renamed, ha', hb'] at h3
    cases h3

/-- What both refuters say: a refused text on quiet hardware breaks the leg. -/
def Raced (E : String → Hw → Execution → Prop) : Prop :=
  ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧ (stage.decl p).deterministic = true ∧
    ¬ DeterministicRuns (fun h => InEnvelopeB (stage.decl p) (E p h)) (stage.decl p).outside h h

theorem raced_of {E : String → Hw → Execution → Prop}
    (hE : ∀ (_ : Solo twinHead twinText) es, TwinRun es → E (refText twinHead twinText) twinHw (readOf twinHead es)) :
    Raced E := by
  have F := full_of full_twin
  have S := F.solo
  have ho : ∀ c, (stage.decl (refText twinHead twinText)).outside c = false := fun c => by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  have hf : (stage.decl (refText twinHead twinText)).faults = none := by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  have hd : (stage.decl (refText twinHead twinText)).deterministic = true := by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  obtain ⟨es, es', r, r', hi, hn⟩ := race_apart S (ho 0) (ho 1) (ho 1)
  have he : ∀ es, TwinRun es → InEnvelopeB (stage.decl (refText twinHead twinText))
      (E (refText twinHead twinText) twinHw) (readOf twinHead es) := fun es r =>
    ⟨hE S es r, fun _ _ h => nomatch hf.symm.trans h⟩
  refine ⟨_, twinHw, ⟨F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, F.holds, rfl⟩, rfl, hd, fun h => ?_⟩
  obtain ⟨θ, _, _, h5⟩ := h rfl rfl _ _ (he es r) (he es' r') 0 ⟨id, hi, keysAgree_self⟩
  obtain ⟨fs, fs', h6, h7, h8⟩ := hn θ
  exact h8 (h5 0 (ho 0) _ _ h6 h7).1

/-- On machine A. -/
theorem race_breaks_A : Raced stage.execsA :=
  raced_of fun S es r => by
    obtain ⟨u, r⟩ := r.1
    refine ⟨es, u, by rw [S.init]; exact r.run, ?_⟩
    rw [S.start, S.dom, S.durable]

/-- On machine B. -/
theorem race_breaks_B : Raced stage.execsB :=
  raced_of fun S es r => by
    obtain ⟨⟨u, r⟩, c1, c2⟩ := r
    have h9 := AB.coupled_fit (hw := twinHw) stage (p := refText twinHead twinText) rfl
      (by rw [S.init]; exact r.run) (by rw [S.start]; exact r.kept.keeps) (by rw [S.dom, S.durable]; exact c1)
      (by rw [S.dom, S.durable]; exact c2)
    rw [S.dom, S.durable] at h9
    exact h9

end Gabbro.Core.Lang.M0a
