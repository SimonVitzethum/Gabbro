module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Rests
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Twin
public import Core.Lang.M0a.Proofs.Image.Forward.Realises

/-
  **Every run of machine A of a program of several contexts is one of the script** (`script_of`), if the outside answers
  what was asked, and only a context that looks for the answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {r : Ref.Run}
  {w u v u₀ : CSys} {X Y : Ctx → List Exchange} {Z : Posture} {c : Ctx} {es : List (Option CEv)} {e : Option CEv}

/-- An answer comes only to an open question, and to a context that runs and looks for it. -/
def Asked (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (es : List (Option CEv)) : Prop :=
  ∀ es₁ c m es₂, es = es₁ ++ some (.env (.recv c m)) :: es₂ → Opened c m.qid (emitted CEv.emit es₁) = true ∧
    ∃ v i q, ReachesBy (CStep code decl hw) u₀ es₁ v ∧ code.instr (v.ctl c).pc = some i ∧ i.answerRead = some q ∧
      (v.ctl c).reg q = m.qid ∧ v.ref.ended c = false

/-- What the outside answers as the goal says, it answers so. -/
theorem asked_of {M : CodeModel} {p : String} {h : Hw} (ha : M.AnswersAsked p h u₀ es u) :
    Asked (M.code p) (M.decl p) h u₀ es := by
  intro es₁ c m es₂ he
  obtain ⟨j, h1, h2, v, i, q, h3, _, h4, h5, h6, h7⟩ := ha es₁ c m es₂ he
  exact ⟨opened_of h1 h2, v, i, q, h3, h4, h5, h6, h7⟩

/-- A state in which nothing is there yet. -/
theorem Runs.fresh (A : Able G code decl hw ρ t W) (h1 : World decl hw.pageWords u.ref)
    (h2 : ∀ b x, u.ref.cells b = some x → x.state = .freed) (h3 : ∀ c, u.ref.ended c = false)
    (h4 : ∀ c, AdmissibleCtlOne code c (u.ctl c) ∨ u.ctl c = Ctl.init code c) (h5 : u.ref.askedBy = [])
    (h6 : u.ref.received = []) (h7 : ∀ l, u.ref.locks l = none) (h8 : ∀ c q, Opened c q r = false) :
    Runs G code decl hw ρ t W r u (fun _ => []) (fun _ => []) (dawnOf G) u :=
  .begin A (h1.many A.ok.calm.main) h1.started (fun c _ => .of_ctl (h3 c) (fun b x hx => by
    have := hx.2.1
    rw [h2 b x hx.1] at this
    cases this) (h4 c) (fun l r hr => by rw [h7] at hr; cases hr) fun _ => bare_place h2) h5 h6 (bare_place h2) h7 h8

/-- After a crash the script begins again. -/
theorem Runs.crash (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (h1 : v.ref = Step.apply u.ref .crash) (h2 : RestartCtlOk code v.ctl) :
    Runs G code decl hw ρ t W (r ++ [.crash]) v (fun _ => []) (fun _ => []) (dawnOf G) v := by
  have hf : ∀ b x, (Step.apply u.ref .crash).cells b = some x → x.state = .freed := fun b x hx => by
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    rfl
  obtain ⟨g1, _⟩ := bare_world (decl := decl) (s := Step.apply u.ref .crash) h.world.main (fun _ => rfl)
    h.world.durable hf (fun _ => rfl) rfl rfl (fun _ => rfl) hw.pageWords
  refine .fresh A ?_ ?_ ?_ h2 ?_ ?_ ?_ fun c q => ?_
  · rw [h1]; exact g1
  · rw [h1]; exact hf
  · rw [h1]; exact fun _ => rfl
  · rw [h1]; rfl
  · rw [h1]; rfl
  · rw [h1]; exact fun _ => rfl
  · rw [Opened, List.foldl_append]
    rfl

/-- The instruction at which a context looks for an answer. -/
theorem team_looks {i : Instr} (h : TeamForm i) {q : Reg} (hq : i.answerRead = some q) : ∃ b, i = .take b q := by
  cases i with
  | take b q' => cases hq; exact ⟨b, rfl⟩
  | store _ _ _ _ _ _ au => rw [Instr.answerRead, h.2.2.2] at hq; cases hq
  | send _ _ _ _ _ au => rw [Instr.answerRead, h.2.2] at hq; cases hq
  | grant => cases hq; cases h
  | _ => first | exact h.elim | cases hq

/-- One event. -/
theorem Runs.event (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hS : Said G decl hw.crashes r Z) (hs : CStep code decl hw u e v)
    (ha : ∀ c m, e = some (.env (.recv c m)) → Opened c m.qid r = true ∧ ∃ b q, code.instr (u.ctl c).pc =
      some (.take b q) ∧ (u.ctl c).reg q = m.qid ∧ u.ref.ended c = false) :
    ∃ w X Y Z, Runs G code decl hw ρ t W (r ++ CEv.emit e) w X Y Z v ∧
      Said G decl hw.crashes (r ++ CEv.emit e) Z := by
  by_cases hcr : Crash e
  · rcases hcr with rfl | rfl
    · obtain ⟨g1, g2⟩ := crash_step hs
      have hh : hw.crashes = true := by
        cases hs with
        | env h _ => exact h.resolve_right fun h => by rw [A.ok.calm.stable] at h; cases h
      exact ⟨_, _, _, _, h.crash A g1 g2, hS.crash hh rfl fun c => by
        show (if _ then ([] : List (Nat × Nat)) else []) ++ [] = []
        rw [ite_self]
        rfl⟩
    · exact (warm_step A.ok.calm hs).elim
  · cases turned A.ok.calm h.world hs hcr with
    | still g1 g2 g3 g4 => exact ⟨_, _, _, _, h.still A g1 g2 g4, hS.rest g3⟩
    | @hears c m g1 g2 g3 g4 =>
      obtain ⟨k1, b, q, k2, k3, k4⟩ := ha c m g1
      subst g1
      obtain ⟨Y', Z', k5, k6⟩ := h.hears A hS g2 g3 g4 k1 k2 k3 k4
      exact ⟨_, _, _, _, k5, k6⟩
    | does g1 g2 _ g4 g5 =>
      obtain ⟨X', Y', Z', k1, k2⟩ := h.did A hS g1 g2 g4 g5
      exact ⟨_, _, _, _, k1, k2⟩

/-- **Every run of machine A is one of the script.** -/
theorem script_of (A : Able G code decl hw ρ t W) (h₀ : Runs G code decl hw ρ t W [] u₀ (fun _ => []) (fun _ => [])
      (dawnOf G) u₀) (hc₀ : RestartCtlOk code u₀.ctl) (es : List (Option CEv)) : Asked code decl hw u₀ es → ∀ u,
    ReachesBy (CStep code decl hw) u₀ es u → ∃ w X Y Z, Runs G code decl hw ρ t W (emitted CEv.emit es) w X Y Z u ∧
      Said G decl hw.crashes (emitted CEv.emit es) Z := by
  induction es using snoc_ind with
  | nil =>
    intro _ u h
    cases h
    exact ⟨_, _, _, _, h₀, [], _, .nil, fun _ _ => rfl⟩
  | snoc es e ih =>
    intro ha v hv
    obtain ⟨u, hu, hs⟩ := reaches_snoc hv
    obtain ⟨w, X, Y, Z, h1, h2⟩ := ih (fun es₁ c m es₂ h => ha es₁ c m (es₂ ++ [e]) (by
      rw [h, List.append_assoc]; rfl)) u hu
    have he : emitted CEv.emit (es ++ [e]) = emitted CEv.emit es ++ CEv.emit e := by
      rw [emitted_append]
      exact congrArg _ (List.append_nil _)
    rw [he]
    refine h1.event A h2 hs fun c m hem => ?_
    obtain ⟨g1, x, i, q, g2, g3, g4, g5, g6⟩ := ha es c m [] (by rw [hem])
    have T := twins_run A.ok.calm (fun _ _ => A.ok.ok.form) A.ok.reads hu (twins_start hc₀ hc₀ rfl) g2
    obtain ⟨D, K, k1, k2⟩ := T.regs c
    rw [k2.pc] at g3
    obtain ⟨b, rfl⟩ := team_looks (A.ok.ok.form g3) g4
    refine ⟨g1, b, q, g3, ?_, by rw [← T.ref]; exact g6⟩
    rw [← k2.reg q ((A.ok.reads _ _ _ _ k1 g3).1 q (.head _))]
    exact g5

/-- From the start of a program on. -/
theorem script_run (A : Able G code decl hw ρ t W) {dom : Ctx → Domain} {m : Loc → Nat}
    (ha : Asked code decl hw (startA code dom m) es) (hr : ReachesBy (CStep code decl hw) (startA code dom m) es u) :
    ∃ w X Y Z, Runs G code decl hw ρ t W (emitted CEv.emit es) w X Y Z u ∧
      Said G decl hw.crashes (emitted CEv.emit es) Z :=
  script_of A (.fresh A (.empty A.ok.calm.main (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl fun _ => rfl)
    (fun _ _ h => by cases h) (fun _ => rfl) (fun _ => .inr rfl) rfl rfl (fun _ => rfl) fun _ _ => rfl)
    (fun _ => .inr rfl) es ha u hr

end Gabbro.Core.Lang.M0a.OnS.Script
