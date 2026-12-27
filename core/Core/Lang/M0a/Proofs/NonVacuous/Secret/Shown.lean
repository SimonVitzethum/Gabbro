module

public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Spy

/-
  The read of the spying text is shown at level `0` and the write of the outside party before it is no input there, so
  noninterference fails for it, on machine A and on machine B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB

variable {h : Hw} {es tl : List (Option CEv)} {u : CSys}

/-- The write of the party comes at the ninth event. -/
theorem Spied.outer_at (R : Spied h es tl u) {i : Nat} {e : Axiomatic.Ev}
    (he : (readOf spyHead (es ++ tl)).event i = some e)
    (ho : isOuter e = true) : i = 8 := by
  rcases Nat.lt_trichotomy i 8 with h1 | h1 | h1
  · have h2 := List.any_eq_false.mp R.before e (List.mem_of_getElem? (i := i) ((List.getElem?_take_of_lt h1).trans he))
    exact absurd ho h2
  · exact h1
  · exact absurd ho (Bool.eq_false_iff.mp (noEvAfter (p := isOuter) (w := 8) R.after h1 he))

/-- The word it writes lies in a cell of label `1`. -/
theorem Spied.above (R : Spied h es tl u) : (readOf spyHead (es ++ tl)).LocAbove 8 0 0 := by
  have nocrash : ∀ {a b}, ¬ (readOf spyHead (es ++ tl)).CrashBetween a b := by
    rintro a b ⟨k, hk | hk, _⟩ <;> cases noEv R.low hk
  have noend : ∀ {f b g}, ¬ (readOf spyHead (es ++ tl)).Ends f b g := by
    rintro f b g (⟨_, _, _, _, hk, _⟩ | ⟨_, _, _, hk, _⟩ | ⟨_, _, _, hk, _⟩) <;> cases noEv R.low hk
  rintro lb (⟨a, base, size, gen, owner, kind, purpose, h1, -⟩ | ⟨h1, -⟩) h2
  · rcases h1 with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ <;>
    · have h3 := (Bool.or_eq_false_iff.mp (noEv R.low h1)).2
      have h4 : lb = 1 := bne_eq_false_iff_eq.mp h3
      subst h4
      cases h2
  · obtain ⟨o, p, d, ly, q, h3⟩ := R.made
    exact h1 2 0 1 0 o 1 .data p (.inl ⟨_, _, _, _, h3⟩) (Nat.le_refl _) Nat.one_pos (by omega) nocrash
      fun f hf => absurd hf noend

/-- No event is a public input. -/
theorem Spied.input (R : Spied h es tl u) {outside : Ctx → Bool} {clearance : Ctx → Nat} {wall : List (Ctx × Nat) → Nat}
    {iso : Nat → Bool} (h0 : outside 0 = false) :
    (readOf spyHead (es ++ tl)).lowInputs outside clearance wall iso 0 = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun i _ => Option.map_eq_none_iff.mpr ?_
  cases he : (readOf spyHead (es ++ tl)).event i with
  | none => rfl
  | some e =>
    have h1 := noEv R.low he
    have zero : ∀ {c : Ctx} {b : Bool}, (c != 0 || b) = false → outside c = false := fun {c b} h => by
      have h2 := bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp h).1
      rw [h2]
      exact h0
    have zero' : ∀ {c : Ctx}, (c != 0) = false → outside c = false := fun {c} h => by
      rw [bne_eq_false_iff_eq.mp h]
      exact h0
    cases e with
    | access hd e a d =>
      refine if_neg fun h2 => ?_
      cases h3 : (e.ctx != 0) with
      | false => exact absurd (h2.1.symm.trans (zero' h3)) nofun
      | true =>
        have h4 : (e.ctx != 0 && (e.ctx != 1 || e.loc != 0)) = false := h1
        rw [h3, Bool.true_and] at h4
        have h5 := Bool.or_eq_false_iff.mp h4
        have h6 := bne_eq_false_iff_eq.mp h5.1
        have h7 := R.outer_at he (beq_iff_eq.mpr h6)
        rw [h7, bne_eq_false_iff_eq.mp h5.2] at h2
        exact h2.2.2 R.above
    | alloc | allocFresh => exact if_neg fun h2 => absurd (h2.1.symm.trans (zero h1)) nofun
    | grant | share => exact if_neg fun h2 => absurd (h2.1.symm.trans (zero' h1)) nofun
    | recv | crash | crashWarm | fault | ctEq => cases h1
    | _ => rfl

/-- The read is shown. -/
theorem Spied.shown (R : Spied h es tl u) {hw : Hw} {outside conf : Ctx → Bool} {clearance : Ctx → Nat}
    {release : Ctx → Nat → Bool} {chan level : Nat → Nat} {iso : Nat → Bool} (h0 : outside 0 = false)
    (h1 : level 0 = 0) : ∃ t, (Axiomatic.Obs.read 0 0 1, t) ∈
      (readOf spyHead (es ++ tl)).lowOutputs hw outside conf clearance release chan level iso 0 := by
  obtain ⟨hd, e, a, d, he, h2, h3, h4, h5⟩ := R.seen
  refine ⟨_, List.mem_flatMap.mpr ⟨9, List.mem_range.mpr R.long, List.mem_append_right _
    (List.mem_map.mpr ⟨_, Option.mem_toList.mpr ?_, rfl⟩)⟩⟩
  unfold Axiomatic.Execution.viewOf
  rw [he]
  dsimp only
  rw [if_pos ⟨by rw [h2]; exact h0, by rw [h3]; exact nofun, 0, .inr ⟨fun _ _ _ _ hk => (by cases noEv R.low hk),
    .inr ⟨fun _ _ _ hk => (by cases noEv R.low hk), rfl⟩⟩, by rw [h1]; rfl⟩, h2, h4, h5]

/-- The text writes no word. -/
theorem spy_none (S : Solo spyHead spyText) :
    ∀ pc i, (stage.code (refText spyHead spyText)).instr pc = some i → writesNone i = true := by
  intro pc i hi
  rw [S.instr] at hi
  match pc, hi with
  | 0, hi | 1, hi => cases hi
  | 2, hi | 3, hi | 4, hi | 5, hi | 6, hi | 7, hi => cases hi; rfl
  | n + 8, hi => cases hi

/-- The text puts its contexts in a domain of level zero. -/
theorem spy_level (S : Solo spyHead spyText) : (stage.decl (refText spyHead spyText)).level 0 = 0 := by
  show levelOfText _ 0 = 0
  unfold levelOfText
  rw [S.lines]
  rfl

/-- The whole run as an execution of B. -/
theorem Spied.onB (S : Solo spyHead spyText) (hh : SpyHw h) (R : Spied h es tl u) {v : CSys}
    (W : TestRun spyHead spyText h (beginAt spyHead) (es ++ tl) v) :
    stage.execsB (refText spyHead spyText) h (readOf spyHead (es ++ tl)) := by
  have h3 := coupled_fit (hw := h) stage (p := refText spyHead spyText) hh.shut.coherent
    (by rw [S.init]; exact W.run) (by rw [S.start]; exact W.kept.keeps)
    (by rw [S.dom, S.durable]; exact R.confined.1) (by rw [S.dom, S.durable]; exact R.confined.2)
  rw [S.dom, S.durable] at h3
  exact h3

/-- On such hardware the spying text is no secret keeper: noninterference fails on machine A and on machine B. -/
theorem spy_leaks (S : Solo spyHead spyText) (hh : SpyHw h) :
    ¬ stage.SecureA (refText spyHead spyText) h 0 ∧
      ¬ stage.Secure (refText spyHead spyText) h 0 (stage.execsB (refText spyHead spyText)) := by
  obtain ⟨es, u, R⟩ := spied S hh
  replace R := R [] (.inl rfl)
  have W : TestRun spyHead spyText h (beginAt spyHead) (es ++ []) u := (List.append_nil es).symm ▸ R.run
  obtain ⟨t, h2⟩ := R.shown (hw := h) (conf := h.confined)
    (clearance := (stage.decl (refText spyHead spyText)).clearance)
    (release := (stage.decl (refText spyHead spyText)).release)
    (chan := (stage.decl (refText spyHead spyText)).channelLevel) (iso := h.isolated) S.inside (spy_level S)
  refine ⟨not_secureA (spy_none S) hh.shut (fun a => by rw [S.init]; rfl) (by rw [S.init]; exact W.run)
    (x := readOf spyHead (es ++ [])) ?_ (R.input S.inside) Nat.one_ne_zero h2,
    not_secure (spy_none S) hh.shut (R.onB S hh W) (R.input S.inside) Nat.one_ne_zero h2⟩
  rw [S.start, S.init, S.dom, S.durable]
  rfl

theorem refHw_spies (p : String) : SpyHw (refHw p false false) :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The text opens no timing. -/
theorem spy_time (S : Solo spyHead spyText) (h : Hw) : timeKept (refText spyHead spyText) h := by
  unfold timeKept opensTiming
  rw [S.lines]
  exact nofun

theorem spy_ok : testText spyHead spyText = true := rfl

/-- Noninterference over A is no empty leg: a refused text breaks it. -/
theorem secureA_refuted : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ timeKept p h ∧ ∃ ℓ, ¬ stage.SecureA p h ℓ := by
  obtain ⟨h1, h2, h3, h4⟩ := testText_iff spy_ok
  exact ⟨_, _, fun h => absurd (h4.symm.trans h) nofun, refText_well h1, refHw_rows h1 h3 false false, rfl, rfl,
    spy_time (solo_of h1 h2) _, 0, (spy_leaks (solo_of h1 h2) (refHw_spies _)).1⟩

/-- Nor is it over B. -/
theorem secure_refuted : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ timeKept p h ∧ ∃ ℓ, ¬ stage.Secure p h ℓ (stage.execsB p) := by
  obtain ⟨h1, h2, h3, h4⟩ := testText_iff spy_ok
  exact ⟨_, _, fun h => absurd (h4.symm.trans h) nofun, refText_well h1, refHw_rows h1 h3 false false, rfl, rfl,
    spy_time (solo_of h1 h2) _, 0, (spy_leaks (solo_of h1 h2) (refHw_spies _)).2⟩

end Gabbro.Core.Lang.M0a
