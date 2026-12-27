module

public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Shown
public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Mid

/-
  Hardware whose division forwards a stale quotient: after the read of the secret, a transient run of the division takes
  what a register of the context holds, above the level of the observer, and the timing cell keeps a trace of it. On
  that hardware noninterference of the text fails, on machine A and on machine B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB

/-- The quotient leaves its number in the timing cell. -/
def staleTouch : Instr → Touch → Nat
  | .arith _ r _ _, t => t.after r
  | _, _ => 0

/-- Hardware with stale quotients, which otherwise speculates along the code only. -/
noncomputable def staleHw (p : String) : Hw :=
  { refHw p false with divStaleSafe := false, specWindow := 1, touch := fun _ i t => staleTouch i t }

theorem staleHw_spies (p : String) : SpyHw (staleHw p) :=
  ⟨rfl, rfl, fun _ i _ h => (by cases i <;> first | rfl | exact absurd rfl (h _ _ _ _)), rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The division behind the read. -/
def spyDiv : Instr := .arith .div 5 4 1

theorem Spied.divides (S : Solo spyHead spyText) {h : Hw} {es tl : List (Option CEv)} {u : CSys}
    (R : Spied h es tl u) : (stage.code (refText spyHead spyText)).instr (u.ctl 0).pc = some spyDiv := by
  rw [S.instr, R.pc]
  rfl

/-- Such a division runs transiently with what register `3` of the context holds, for every program: the numbers of the
    text stay unread. -/
theorem stale_step {code : Code} {decl : Decl} {p : String} {u : CSys} (h1 : ¬ CodeFinal decl u)
    (h2 : decl.outside 0 = false) (h3 : u.ref.started 0 = true) (h4 : u.ref.ended 0 = false)
    (h5 : code.instr (u.ctl 0).pc = some spyDiv) : ∃ w ds v, CStep code decl (staleHw p) u
      (some (.spec 0 (u.ctl 0).pc 1 ((staleHw p).timingCell (u.ref.dom 0)) w [.divStale (some 0) 3] ds)) v :=
  ⟨_, _, _, .spec h1 h2 h3 h4 rfl (Nat.le_refl 1) (.inl (.divStale (some 0) 3 h5 (.inl rfl) (.inr (.inr rfl)) rfl rfl
    .stop))⟩

/-- The transient run: the division with what register `3` of the context holds. -/
theorem Spied.stale (S : Solo spyHead spyText) {p : String} {es tl : List (Option CEv)} {u : CSys}
    (R : Spied (staleHw p) es tl u) : ∃ w ds v, stage.step (refText spyHead spyText) (staleHw p) u
      (some (.spec 0 (u.ctl 0).pc 1 ((staleHw p).timingCell (u.ref.dom 0)) w [.divStale (some 0) 3] ds)) v :=
  stale_step (fun hf => by have h1 := R.alive.2; rw [hf 0 R.alive.1 S.inside] at h1; cases h1) S.inside R.alive.1
    R.alive.2 (R.divides S)

/-- The register file of a context that is not outside is its own. -/
theorem regOf_own {decl : Decl} {u : CSys} (h : decl.outside 0 = false) (r : Reg) :
    (u.ref.withRegs decl u.ctl).regOf 0 r = ((u.ctl 0).reg r, (u.ctl 0).lab r) := by
  show (if decl.outside 0 = true then _ else _) = _
  rw [h]
  rfl

/-- A quotient of `1` leaves another trace than one of `0`. -/
theorem stale_differs {f : Nat → Nat} {x : Nat} (hx : x = 1) (hf : ∀ v, f v = v % 2 ^ 64) : f x ≠ f 0 := by
  have h1 : (1 : Nat) < 2 ^ 64 := Nat.one_lt_two_pow (Nat.ne_of_beq_eq_false rfl)
  rw [hf, hf, hx, Nat.zero_mod, Nat.mod_eq_of_lt h1]
  exact nofun

theorem reaches_of_by {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v : Sys} {es : List (Option Ev)}
    (h : ReachesBy step u es v) : Reaches step u v := by
  induction h with
  | refl => exact .refl _
  | cons e h1 _ ih => exact .cons e h1 ih

/-- The quotient shows in the trace of the division, whatever its label. -/
theorem stale_trace {p : String} {u : CSys} {q : Nat × Nat} (h : q.1 = 1) {w lb : Nat} :
    (staleHw p).touch w (.arith .div 5 4 1) (touchOf u.ref (u.ctl 0) ((u.ctl 0).set 5 q.1 lb).next
      (.arith .div 5 4 1)) ≠
    (staleHw p).touch w (.arith .div 5 4 1) (touchOf u.ref (u.ctl 0) ((u.ctl 0).set 5 0 lb).next
      (.arith .div 5 4 1)) :=
  stale_differs (f := fun x => x % 2 ^ 64) h fun _ => rfl

/-- A stale quotient above the level of the observer occurs in a run of A, on hardware on which noninterference over A
    fails. -/
theorem stale_onA : ∃ p h ℓ s t c pc n cell w sc ds c' rr o r a b, h.divStaleSafe = false ∧
    h.bufferSampling = false ∧ h.specFollowsCode = true ∧
    Reaches (stage.step p h) (stage.init p) s ∧ stage.step p h s (some (.spec c pc n cell w sc ds)) t ∧
    (stage.code p).instr (s.ctl c).pc = some (.arith o r a b) ∧ (o = .div ∨ o = .mod) ∧
    TChoice.divStale (some c') rr ∈ sc ∧ TakenWhole n sc ∧
    ℓ < ((s.ref.withRegs (stage.decl p) s.ctl).regOf c' rr).2 ∧
    h.touch w (.arith o r a b) (touchOf s.ref (s.ctl c) (((s.ctl c).set r
      ((s.ref.withRegs (stage.decl p) s.ctl).regOf c' rr).1
      (joinLabel ((s.ref.withRegs (stage.decl p) s.ctl).regOf c' rr).2
        (joinLabel (joinLabel ((s.ctl c).lab a) ((s.ctl c).lab b)) (s.ctl c).ctlLab))).next)
      (.arith o r a b)) ≠
    h.touch w (.arith o r a b) (touchOf s.ref (s.ctl c) (((s.ctl c).set r 0
      (joinLabel ((s.ref.withRegs (stage.decl p) s.ctl).regOf c' rr).2
        (joinLabel (joinLabel ((s.ctl c).lab a) ((s.ctl c).lab b)) (s.ctl c).ctlLab))).next)
      (.arith o r a b)) ∧
    timeKept p h ∧ ¬ stage.SecureA p h ℓ := by
  have S := spy_full.solo
  obtain ⟨es, u, R⟩ := spied S (staleHw_spies (refText spyHead spyText))
  replace R := R [] (.inl rfl)
  obtain ⟨w, ds, v, h5⟩ := R.stale S
  have h6 := regOf_own (u := u) S.inside 3
  refine ⟨_, _, 0, u, v, 0, _, 1, _, w, _, ds, 0, 3, .div, 5, 4, 1, rfl, rfl, rfl, ?_, h5, R.divides S, .inl rfl,
    .head _, ⟨rfl, Nat.one_pos, rfl⟩, by rw [h6, R.reg.2]; exact Nat.one_pos,
    ?_,
    spy_time S _, (spy_leaks S (staleHw_spies _)).1⟩
  · rw [S.init]
    exact reaches_of_by R.run.run
  · exact stale_trace (by rw [h6]; exact R.reg.1)

/-- A transient run behind a run of the text. -/
theorem TestRun.spec {ds : List DeclLine} {ss : List Stmt} {h : Hw} {u₀ u v : CSys} {es : List (Option CEv)}
    {c : Ctx} {pc n cell w d : Nat} {sc : List TChoice} (h1 : TestRun ds ss h u₀ es u)
    (h2 : stage.step (refText ds ss) h u (some (.spec c pc n cell w sc d)) v) :
    TestRun ds ss h u₀ (es ++ [some (.spec c pc n cell w sc d)]) v := by
  refine ⟨h1.run.append (.cons _ h2 (.refl _)), ?_⟩
  have h3 : ∀ {s : State} {rs : Ref.Run}, KeepsAll (stage.decl (refText ds ss)) s rs →
      KeepsAll (stage.decl (refText ds ss)) s (rs ++ [.spec c pc n cell w sc d]) := by
    intro s rs
    induction rs generalizing s with
    | nil => exact fun _ => ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩
    | cons r rs ih => exact fun hk => ⟨hk.1, ih hk.2⟩
  have h4 := h3 h1.kept
  rw [show emitted CEv.emit (es ++ [some (.spec c pc n cell w sc d)]) =
    emitted CEv.emit es ++ [.spec c pc n cell w sc d] from List.flatMap_append]
  exact h4

/-- It is the event at its place. -/
theorem spec_at {ds : List DeclLine} {es : List (Option CEv)} {c : Ctx} {pc n cell w d : Nat} {sc : List TChoice} :
    (readOf ds (es ++ [some (.spec c pc n cell w sc d)])).event (emitted CEv.emit es).length =
      some (.spec c pc n cell w sc d) := by
  have h1 : emitted CEv.emit (es ++ [some (.spec c pc n cell w sc d)]) =
    emitted CEv.emit es ++ [.spec c pc n cell w sc d] := List.flatMap_append
  show (readRun _ [] (emitted CEv.emit (es ++ [some (.spec c pc n cell w sc d)])))[_]? = _
  rw [h1, readRun_get _ _ _ (by rw [List.length_append]; exact Nat.lt_succ_self _)]
  simp only [List.getElem_concat_length]
  rfl

/-- The same on B: the quotient is read from the control the events of the context leave. -/
theorem stale_onB : ∃ p h ℓ x i c pc n cell w sc ds c' rr o r a b t t0a evsa t0s ts evss,
    h.divStaleSafe = false ∧ h.bufferSampling = false ∧ h.specFollowsCode = true ∧
    stage.execsB p h x ∧ x.event i = some (.spec c pc n cell w sc ds) ∧ pc = t.pc ∧
    (stage.code p).instr t.pc = some (.arith o r a b) ∧ (o = .div ∨ o = .mod) ∧
    TChoice.divStale (some c') rr ∈ sc ∧ TakenWhole n sc ∧
    Axiomatic.RestartTCtlOk (stage.code p) c t0a ∧ Axiomatic.CtrlFold x (stage.code p) h c t0a evsa t ∧
    (∀ q ∈ evsa, q.1 < i ∧ x.event q.1 = some q.2 ∧ ((q.2.ctx = c ∧ q.2.ofHw = false) ∨
      q.2 = .crash ∨ q.2 = .crashWarm)) ∧
    (∀ j e, x.event j = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨
      e = .crashWarm) → j < i → (j, e) ∈ evsa) ∧
    Axiomatic.RestartTCtlOk (stage.code p) c' t0s ∧ Axiomatic.CtrlFold x (stage.code p) h c' t0s evss ts ∧
    (∀ q ∈ evss, q.1 < i ∧ x.event q.1 = some q.2 ∧ ((q.2.ctx = c' ∧ q.2.ofHw = false) ∨
      q.2 = .crash ∨ q.2 = .crashWarm)) ∧
    (∀ j e, x.event j = some e → ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨
      e = .crashWarm) → j < i → (j, e) ∈ evss) ∧
    ℓ < ts.lab rr ∧
    h.touch w (.arith o r a b) (t.touchOf x i ((t.put r (ts.reg rr)
      (joinLabel (ts.lab rr) (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab))).next)
      (.arith o r a b)) ≠
    h.touch w (.arith o r a b) (t.touchOf x i ((t.put r 0
      (joinLabel (ts.lab rr) (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab))).next)
      (.arith o r a b)) ∧
    timeKept p h ∧ ¬ stage.Secure p h ℓ (stage.execsB p) := by
  have S := spy_full.solo
  have H := staleHw_spies (refText spyHead spyText)
  obtain ⟨es, u, R₀⟩ := spied S H
  have R := R₀ [] (.inl rfl)
  obtain ⟨w, ds, v, h5⟩ := R.stale S
  have R' := R₀ [some (.spec 0 (u.ctl 0).pc 1 ((staleHw (refText spyHead spyText)).timingCell (u.ref.dom 0)) w
    [.divStale (some 0) 3] ds)] (.inr ⟨_, _, _, _, _, _, rfl⟩)
  have W := R.run.spec h5
  have h6 := W.run
  have h7 := R.run.run
  have h8 : beginAt spyHead = codeInit (stage.code (refText spyHead spyText)) (fun _ => 0) (durableIn spyHead) := by
    rw [← S.init, ← S.dom, ← S.durable]
    rfl
  rw [h8] at h6 h7
  obtain ⟨t, evs, h9, h10, h11, h12, h13, h14⟩ := mid_control h7 h6 W.kept.keeps H.shut.coherent S.inside R.alive.2
  have hd := R.divides S
  rw [h12] at hd
  exact ⟨_, _, 0, _, _, 0, _, 1, _, w, _, ds, 0, 3, .div, 5, 4, 1, t, _, evs, _, t, evs, rfl, rfl, rfl,
    R'.onB S H W, spec_at, h12, hd, .inl rfl, .head _, ⟨rfl, Nat.one_pos, rfl⟩, .inr rfl, h9, h10, h11, .inr rfl, h9,
    h10, h11, by rw [← h14, R.reg.2]; exact Nat.one_pos,
    stale_differs (f := fun x => x % 2 ^ 64) (by rw [← h13]; exact R.reg.1) fun _ => rfl,
    spy_time S _, (spy_leaks S H).2⟩

end Gabbro.Core.Lang.M0a
